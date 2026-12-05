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

public import Mathlib.Data.Nat.GCD.BigOperators
public import Papers.arxiv_1904_12229.Foliations

import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Weighted Projective Spaces `ℙ(ω)`

Well-formed weighted projective spaces `ℙ(ω) = ℙ(ω₀, …, ωₙ)` as complete simplicial toric
orbifolds on `N = ℤ^{n+1} / ℤω` inside `N_ℝ = ℝ^{n+1} / ℝω`, with divisor class group
`Cl(ℙ(ω)) ≃+ ℤ`, irrelevant locus `{0}`, and weighted Euler derivation `∑ j, ω_j z_j ∂/∂z_j`.

## Main declarations

- `Papers.arxiv_1904_12229.IsWellFormedWeights`, `IsWellFormedWeights.gcd_eq_one`,
  `IsWellFormedWeights.stdProj`, `IsWellFormedWeights.of_pairwise_coprime`: well-formed weights.
- `Papers.arxiv_1904_12229.WeightedProjLattice`, `WeightedProjSpace`, `weightedProjLatticeMap`,
  `isIntegralLattice_weightedProjLatticeMap`, `finrank_weightedProjSpace`: quotient lattice and
  `n`-dimensional real scalar extension.
- `Papers.arxiv_1904_12229.weightedProjGenerator`, `isPrimitive_weightedProjGenerator`,
  `weightedProjectiveFan`, `isComplete_weightedProjectiveFan`,
  `isSimplicial_weightedProjectiveFan`, `weightedProjectiveRayEquiv`: complete simplicial fan and
  canonical ray bijection `Fin (n + 1) ≃ Ray`.
- `Papers.arxiv_1904_12229.weightedProjectiveClassGroupEquiv`,
  `weightedProjective_degree_nonneg`, `coxIrrelevantLocus_weightedProjectiveFan`,
  `isQuasiSmoothHypersurface_weightedProjective_iff`: `Cl(ℙ(ω)) ≃+ ℤ`, degree nonnegativity,
  `{0}` irrelevant locus, and equivalence of quasi-smoothness and strong quasi-smoothness.
- `Papers.arxiv_1904_12229.weightedProjectiveRadialRelation`,
  `eulerWeight_weightedProjectiveRadialRelation`, `mem_lieAlgebraSpan_weightedProjective_iff`,
  `mem_radialModule_weightedProjective_iff`: weighted Euler relation, Euler weight, `Lie(G)`, and
  `S · Lie(G)`.

## Formalization Notes

Compiled source `main.tex` (`arXiv:1904.12229v2`):
- Section 2.4, Example 1 (lines 436–454) and Section 3.1, Example 1 (lines 609–621).
-/

public section

namespace Papers.arxiv_1904_12229

open scoped TensorProduct
open TauCeti TauCeti.Toric

private lemma nonneg_of_smul_mem_salient {V : Type*} [AddCommGroup V] [Module ℝ V]
    {C : PointedCone ℝ V} (hsal : (C : ConvexCone ℝ V).Salient) {v : V} (hv : v ∈ C)
    (hv0 : v ≠ 0) {t : ℝ} (htv : t • v ∈ C) : 0 ≤ t := by
  by_contra hlt; push Not at hlt
  have hneg : -(t • v) ∈ C :=
    neg_smul t v ▸ PointedCone.smul_mem C (by linarith : (0 : ℝ) ≤ -t) hv
  exact hsal (t • v) htv (smul_ne_zero (ne_of_lt hlt) hv0) hneg

/-! ### 1. Well-Formed Weight Tuples -/

/-- A weight vector `ω : Fin (n + 1) → ℕ` is *well-formed* when `1 ≤ n`, every weight is
strictly positive, and every omission of a single weight leaves coprime weights. -/
def IsWellFormedWeights {n : ℕ} (ω : Fin (n + 1) → ℕ) : Prop :=
  1 ≤ n ∧ (∀ j, 0 < ω j) ∧ (∀ j, (Finset.univ.erase j).gcd ω = 1)
theorem isWellFormedWeights_def {n : ℕ} (ω : Fin (n + 1) → ℕ) : IsWellFormedWeights ω ↔
    1 ≤ n ∧ (∀ j, 0 < ω j) ∧ (∀ j, (Finset.univ.erase j).gcd ω = 1) := Iff.rfl
@[simp, grind =] theorem isWellFormedWeights_iff {n : ℕ} {ω : Fin (n + 1) → ℕ} :
    IsWellFormedWeights ω ↔
      1 ≤ n ∧ (∀ j, 0 < ω j) ∧ (∀ j, (Finset.univ.erase j).gcd ω = 1) := Iff.rfl
theorem IsWellFormedWeights.one_le {n : ℕ} {ω : Fin (n + 1) → ℕ}
    (hω : IsWellFormedWeights ω) : 1 ≤ n := hω.1
theorem IsWellFormedWeights.pos {n : ℕ} {ω : Fin (n + 1) → ℕ}
    (hω : IsWellFormedWeights ω) (j : Fin (n + 1)) : 0 < ω j := hω.2.1 j
theorem IsWellFormedWeights.gcd_erase_eq_one {n : ℕ} {ω : Fin (n + 1) → ℕ}
    (hω : IsWellFormedWeights ω) (j : Fin (n + 1)) : (Finset.univ.erase j).gcd ω = 1 := hω.2.2 j
/-- Well-formed weights have overall greatest common divisor equal to `1`. -/
theorem IsWellFormedWeights.gcd_eq_one {n : ℕ} {ω : Fin (n + 1) → ℕ}
    (hω : IsWellFormedWeights ω) : Finset.univ.gcd ω = 1 := by
  have hdvd : Finset.univ.gcd ω ∣ (Finset.univ.erase (0 : Fin (n + 1))).gcd ω :=
    Finset.dvd_gcd fun j hj ↦ Finset.gcd_dvd (Finset.mem_of_mem_erase hj)
  rw [hω.gcd_erase_eq_one 0, Nat.dvd_one] at hdvd; exact hdvd
/-- Standard projective space weights `(1, …, 1)` are well-formed for `1 ≤ n`. -/
theorem IsWellFormedWeights.stdProj {n : ℕ} (hn : 1 ≤ n) :
    IsWellFormedWeights (fun _ : Fin (n + 1) ↦ 1) := by
  refine ⟨hn, fun _ ↦ zero_lt_one, fun j ↦ ?_⟩
  let k : Fin (n + 1) := ⟨(j.1 + 1) % (n + 1), Nat.mod_lt _ (by omega)⟩
  have hkj : k ≠ j := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [k] at hv
    by_cases hj : j.1 + 1 < n + 1
    · rw [Nat.mod_eq_of_lt hj] at hv; omega
    · rw [show j.1 + 1 = n + 1 by omega, Nat.mod_self] at hv; omega
  exact Nat.dvd_one.1 (Finset.gcd_dvd (Finset.mem_erase.2 ⟨hkj, Finset.mem_univ k⟩))
/-- Any family of `n + 1` (`2 ≤ n`) positive pairwise coprime weights is well-formed. -/
theorem IsWellFormedWeights.of_pairwise_coprime {n : ℕ} {ω : Fin (n + 1) → ℕ}
    (hn : 2 ≤ n) (hpos : ∀ j, 0 < ω j)
    (hpw : Pairwise (fun i j ↦ Nat.Coprime (ω i) (ω j))) : IsWellFormedWeights ω := by
  refine ⟨by omega, hpos, fun j ↦ ?_⟩
  have hcard : 1 < (Finset.univ.erase j).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]; omega
  obtain ⟨i, hi, k, hk, hik⟩ := Finset.one_lt_card.1 hcard
  have hdvd := Nat.dvd_gcd (Finset.gcd_dvd (f := ω) hi) (Finset.gcd_dvd (f := ω) hk)
  rw [(hpw hik).gcd_eq_one, Nat.dvd_one] at hdvd; exact hdvd
private lemma exists_int_linear_combination_eq_one {ι : Type*}
    (s : Finset ι) (f : ι → ℕ) (hgcd : s.gcd f = 1) :
    ∃ α : ι → ℤ, ∑ j ∈ s, α j * (f j : ℤ) = 1 := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp at hgcd
  | @insert a t ha ih =>
    rw [Finset.gcd_insert] at hgcd
    rcases eq_or_ne (t.gcd f) 0 with hg0 | hg0
    · have hfa : f a = 1 := by simpa [hg0] using hgcd
      let e : ι → ℤ := Pi.single a 1
      have h0 : ∑ j ∈ t, e j * (f j : ℤ) = 0 := Finset.sum_eq_zero fun j hj ↦ by
        simp [e, Pi.single_eq_of_ne (fun h : j = a ↦ ha (h ▸ hj))]
      exact ⟨e, by rw [Finset.sum_insert ha, h0, add_zero]; simp [e, hfa]⟩
    · set g := t.gcd f
      have hgcd_div : t.gcd (fun j ↦ f j / g) = 1 := by
        have hmul : (t.gcd fun j ↦ g * (f j / g)) = g * t.gcd (fun j ↦ f j / g) := by
          rw [Finset.gcd_mul_left]; simp
        rw [Finset.gcd_congr rfl fun j hj ↦ Nat.mul_div_cancel' (Finset.gcd_dvd hj)] at hmul
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hg0) (hmul.symm.trans (mul_one g).symm)
      obtain ⟨β, hβ⟩ := ih (fun j ↦ f j / g) hgcd_div
      refine ⟨fun j ↦ if j = a then Nat.gcdA (f a) g else Nat.gcdB (f a) g * β j, ?_⟩
      rw [Finset.sum_insert ha]; simp only [↓reduceIte]
      have hsum_t : (∑ j ∈ t, (if j = a then Nat.gcdA (f a) g else Nat.gcdB (f a) g * β j) *
          (f j : ℤ)) = Nat.gcdB (f a) g * (g : ℤ) := by
        have hc : (∑ j ∈ t, (if j = a then Nat.gcdA (f a) g else Nat.gcdB (f a) g * β j) *
            (f j : ℤ)) = ∑ j ∈ t, Nat.gcdB (f a) g * (β j * (f j : ℤ)) :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [ite_eq_right_iff.mpr (fun h : j = a ↦ (ha (h ▸ hj)).elim)]; ring
        rw [hc, ← Finset.mul_sum]; congr 1
        have hcast : (∑ j ∈ t, β j * (f j : ℤ)) =
            (g : ℤ) * ∑ j ∈ t, β j * ((f j / g : ℕ) : ℤ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hdiv : ((f j / g : ℕ) : ℤ) * (g : ℤ) = (f j : ℤ) := by
            exact_mod_cast Nat.div_mul_cancel (Finset.gcd_dvd hj)
          rw [← hdiv]; ring
        rw [hcast, hβ, mul_one]
      have hbez : ((Nat.gcd (f a) g : ℕ) : ℤ) =
          (f a : ℤ) * Nat.gcdA (f a) g + (g : ℤ) * Nat.gcdB (f a) g := Nat.gcd_eq_gcd_ab (f a) g
      have hgcd_nat : Nat.gcd (f a) g = 1 := hgcd
      rw [hgcd_nat, Nat.cast_one] at hbez; rw [hsum_t]; linarith

/-! ### 2. Quotient Cocharacter Lattice, Ambient Space, and Primitive Generators -/

/-- The integer weight vector `(ω₀, …, ωₙ) : Fin (n + 1) → ℤ`. -/
@[expose] def weightedProjWeightZ {n : ℕ} (ω : Fin (n + 1) → ℕ) : Fin (n + 1) → ℤ :=
  fun j ↦ (ω j : ℤ)
@[simp, grind =] theorem weightedProjWeightZ_apply {n : ℕ} (ω : Fin (n + 1) → ℕ)
    (j : Fin (n + 1)) : weightedProjWeightZ ω j = (ω j : ℤ) := (rfl)
/-- The real weight vector `(ω₀, …, ωₙ) : Fin (n + 1) → ℝ`. -/
@[expose] def weightedProjWeightR {n : ℕ} (ω : Fin (n + 1) → ℕ) : Fin (n + 1) → ℝ :=
  fun j ↦ (ω j : ℝ)
@[simp, grind =] theorem weightedProjWeightR_apply {n : ℕ} (ω : Fin (n + 1) → ℕ)
    (j : Fin (n + 1)) : weightedProjWeightR ω j = (ω j : ℝ) := (rfl)
/-- The cocharacter lattice `N = ℤ^{n+1} / ℤω` of the weighted projective space `ℙ(ω)`. -/
abbrev WeightedProjLattice {n : ℕ} (ω : Fin (n + 1) → ℕ) : Type :=
  (Fin (n + 1) → ℤ) ⧸ Submodule.span ℤ {weightedProjWeightZ ω}
/-- The ambient real vector space `N_ℝ = ℝ^{n+1} / ℝω` of the weighted projective space `ℙ(ω)`. -/
abbrev WeightedProjSpace {n : ℕ} (ω : Fin (n + 1) → ℕ) : Type :=
  (Fin (n + 1) → ℝ) ⧸ Submodule.span ℝ {weightedProjWeightR ω}
/-- For any weight vector `ω` with at least one positive entry, `WeightedProjSpace ω` has real
dimension `n`. -/
theorem finrank_weightedProjSpace_of_exists_pos {n : ℕ} {ω : Fin (n + 1) → ℕ}
    (hpos : ∃ j, 0 < ω j) : Module.finrank ℝ (WeightedProjSpace ω) = n := by
  obtain ⟨j, hj⟩ := hpos
  have hw_ne : weightedProjWeightR ω ≠ 0 := fun h0 ↦ (Nat.cast_ne_zero.2 hj.ne') (congrFun h0 j)
  have hq := LinearMap.finrank_range_add_finrank_ker
    (Submodule.mkQ (Submodule.span ℝ {weightedProjWeightR ω}))
  rw [Submodule.range_mkQ, finrank_top, Submodule.ker_mkQ, finrank_span_singleton hw_ne,
    Module.finrank_fin_fun] at hq
  exact Nat.add_right_cancel hq
/-- For well-formed weights `ω : Fin (n + 1) → ℕ`, `WeightedProjSpace ω` has real dimension `n`. -/
theorem finrank_weightedProjSpace {n : ℕ} {ω : Fin (n + 1) → ℕ}
    (hω : IsWellFormedWeights ω) : Module.finrank ℝ (WeightedProjSpace ω) = n :=
  finrank_weightedProjSpace_of_exists_pos ⟨0, hω.pos 0⟩
private noncomputable def weightedProjAmbientMap (n : ℕ) :
    (Fin (n + 1) → ℤ) →ₗ[ℤ] (Fin (n + 1) → ℝ) where
  toFun x j := (x j : ℝ)
  map_add' _ _ := by ext j; simp
  map_smul' _ _ := by ext j; simp
/-- The canonical lattice embedding `WeightedProjLattice ω →+ WeightedProjSpace ω`. -/
noncomputable def weightedProjLatticeMap {n : ℕ} (ω : Fin (n + 1) → ℕ) :
    WeightedProjLattice ω →+ WeightedProjSpace ω :=
  (Submodule.liftQ (Submodule.span ℤ {weightedProjWeightZ ω})
    (((Submodule.mkQ (Submodule.span ℝ {weightedProjWeightR ω})).restrictScalars ℤ).comp
      (weightedProjAmbientMap n))
    (by rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
        exact (Submodule.Quotient.mk_eq_zero _).2
          (Submodule.subset_span (Set.mem_singleton _)))).toAddMonoidHom
@[simp, grind =] theorem weightedProjLatticeMap_mk {n : ℕ} (ω : Fin (n + 1) → ℕ)
    (x : Fin (n + 1) → ℤ) :
    weightedProjLatticeMap ω (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (fun j ↦ (x j : ℝ)) := (rfl)
private theorem torsionFree_weightedProjLattice {n : ℕ} {ω : Fin (n + 1) → ℕ}
    (hω : IsWellFormedWeights ω) : Module.IsTorsionFree ℤ (WeightedProjLattice ω) := by
  rw [Module.isTorsionFree_iff_smul_eq_zero]; intro k u hku
  rcases eq_or_ne k 0 with rfl | hk
  · exact Or.inl rfl
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_span_singleton] at hku
  obtain ⟨c, hc⟩ := hku
  have hdvd : k.natAbs ∣ c.natAbs := by
    have h := Finset.dvd_gcd (f := fun j ↦ c.natAbs * ω j) (s := Finset.univ) fun j _ ↦ by
      have habs := congrArg Int.natAbs (congrFun hc j)
      simp only [Pi.smul_apply, weightedProjWeightZ_apply, smul_eq_mul] at habs
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at habs
      exact ⟨(x j).natAbs, habs⟩
    rw [Finset.gcd_mul_left, hω.gcd_eq_one, mul_one] at h; simpa using h
  obtain ⟨q, hq⟩ := Int.natAbs_dvd_natAbs.1 hdvd
  refine Or.inr ((Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton.2
    ⟨q, funext fun j ↦ mul_left_cancel₀ hk ?_⟩))
  have hcj := congrFun hc j; rw [hq] at hcj
  calc k * (q • weightedProjWeightZ ω) j = (k * q) * (ω j : ℤ) := by simp [mul_assoc]
    _ = k * x j := hcj

/-- `weightedProjLatticeMap ω` exhibits `WeightedProjSpace ω` as the real scalar extension of
`WeightedProjLattice ω`. -/
theorem isIntegralLattice_weightedProjLatticeMap {n : ℕ} {ω : Fin (n + 1) → ℕ}
    (hω : IsWellFormedWeights ω) : IsIntegralLattice (weightedProjLatticeMap ω) := by
  have _ : Module.IsTorsionFree ℤ (WeightedProjLattice ω) := torsionFree_weightedProjLattice hω
  have _ : Module.Finite ℤ (WeightedProjLattice ω) :=
    Module.Finite.of_surjective (Submodule.mkQ _).toAddMonoidHom.toIntLinearMap
      (Submodule.Quotient.mk_surjective _)
  refine isIntegralLattice_iff.2 ⟨Module.free_of_finite_type_torsion_free', inferInstance, ?_⟩
  let qZ := Submodule.mkQ (Submodule.span ℤ {weightedProjWeightZ ω})
  let qR := Submodule.mkQ (Submodule.span ℝ {weightedProjWeightR ω})
  let fwd : ℝ ⊗[ℤ] WeightedProjLattice ω →ₗ[ℝ] WeightedProjSpace ω :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun r ↦
          { toFun := fun u ↦ r • (weightedProjLatticeMap ω).toIntLinearMap u
            map_add' := fun _ _ ↦ by simp [smul_add]
            map_smul' := fun c u ↦ by
              simp only [map_zsmul, RingHom.id_apply]
              rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, smul_comm] }
        map_add' := fun _ _ ↦ by ext u; simp [add_smul]
        map_smul' := fun _ _ ↦ by ext u; simp [mul_smul] }
  let bwd₀ : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ ⊗[ℤ] WeightedProjLattice ω :=
    { toFun := fun y ↦ ∑ j, y j • ((1 : ℝ) ⊗ₜ[ℤ] qZ (Pi.single j (1 : ℤ)))
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [mul_smul, Finset.smul_sum] }
  have hbwd_ker : Submodule.span ℝ {weightedProjWeightR ω} ≤ LinearMap.ker bwd₀ := by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    have ht (j : Fin (n + 1)) : (ω j : ℝ) • ((1 : ℝ) ⊗ₜ[ℤ] qZ (Pi.single j (1 : ℤ))) =
        (1 : ℝ) ⊗ₜ[ℤ] qZ ((ω j : ℤ) • Pi.single j (1 : ℤ)) := by
      have hc : (ω j : ℝ) = ((ω j : ℤ) : ℝ) := by norm_cast
      rw [hc, Int.cast_smul_eq_zsmul ℝ, TensorProduct.smul_tmul', TensorProduct.smul_tmul,
        map_zsmul]
    change ∑ j, (ω j : ℝ) • ((1 : ℝ) ⊗ₜ[ℤ] qZ (Pi.single j (1 : ℤ))) = 0
    simp_rw [ht, ← TensorProduct.tmul_sum, ← map_sum]
    have hsum : (∑ j, (ω j : ℤ) • Pi.single j (1 : ℤ)) = weightedProjWeightZ ω := by
      ext k; simp [Pi.single_apply]
    have hqZ0 : qZ (weightedProjWeightZ ω) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Set.mem_singleton _))
    rw [hsum, hqZ0, TensorProduct.tmul_zero]
  let bwd := Submodule.liftQ _ bwd₀ hbwd_ker
  refine ⟨LinearEquiv.ofLinearMap fwd bwd ?_ ?_, fun u ↦ one_smul ℝ _⟩
  · apply LinearMap.ext; intro v; obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    change fwd (bwd₀ y) = qR y; dsimp [bwd₀]; rw [map_sum]
    have hs (j : Fin (n + 1)) :
        fwd (y j • ((1 : ℝ) ⊗ₜ[ℤ] qZ (Pi.single j (1 : ℤ)))) = qR (y j • Pi.single j (1 : ℝ)) := by
      let e : Fin (n + 1) → ℤ := Pi.single j 1
      rw [map_smul]
      change y j • ((1 : ℝ) • weightedProjLatticeMap ω (Submodule.Quotient.mk e)) = _
      rw [one_smul, weightedProjLatticeMap_mk]
      change y j • qR (fun k ↦ (e k : ℝ)) = _
      rw [← map_smul]; congr 1; ext k; simp [e, Pi.single_apply]
    simp_rw [hs, ← map_sum]; congr 1; ext k; simp [Pi.single_apply]
  · apply LinearMap.restrictScalars_injective ℤ; apply TensorProduct.ext'; intro r u
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    change bwd (r • qR (fun j ↦ (x j : ℝ))) = r ⊗ₜ[ℤ] qZ x; rw [← map_smul]
    have ht (j : Fin (n + 1)) :
        (r * (x j : ℝ)) • ((1 : ℝ) ⊗ₜ[ℤ] qZ (Pi.single j (1 : ℤ))) =
          r ⊗ₜ[ℤ] qZ (x j • Pi.single j (1 : ℤ)) := by
      rw [mul_smul, Int.cast_smul_eq_zsmul ℝ, TensorProduct.smul_tmul', TensorProduct.smul_tmul,
        map_zsmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    change ∑ j, (r * (x j : ℝ)) • ((1 : ℝ) ⊗ₜ[ℤ] qZ (Pi.single j (1 : ℤ))) = _
    simp_rw [ht, ← TensorProduct.tmul_sum, ← map_sum]; congr 2; ext k; simp [Pi.single_apply]

/-- The `j`-th ray generator `ē_j` in `WeightedProjLattice ω`. -/
noncomputable def weightedProjGenerator {n : ℕ} (ω : Fin (n + 1) → ℕ)
    (j : Fin (n + 1)) : WeightedProjLattice ω := Submodule.Quotient.mk (Pi.single j 1)
theorem weightedProjGenerator_def {n : ℕ} (ω : Fin (n + 1) → ℕ) (j : Fin (n + 1)) :
    weightedProjGenerator ω j = Submodule.Quotient.mk (Pi.single j 1) := (rfl)

/-- The fundamental weight relation `∑ j, ω_j • ē_j = 0` in `WeightedProjLattice ω`. -/
theorem sum_weightedProjGenerator {n : ℕ} (ω : Fin (n + 1) → ℕ) :
    ∑ j : Fin (n + 1), (ω j : ℤ) • weightedProjGenerator ω j = 0 := by
  let qZ := Submodule.mkQ (Submodule.span ℤ {weightedProjWeightZ ω})
  have ht (j : Fin (n + 1)) :
      (ω j : ℤ) • weightedProjGenerator ω j = qZ ((ω j : ℤ) • Pi.single j (1 : ℤ)) := rfl
  simp_rw [ht, ← map_sum]
  exact (Submodule.Quotient.mk_eq_zero _).2
    (Submodule.mem_span_singleton.2 ⟨1, funext fun k ↦ by simp [Pi.single_apply]⟩)

/-- Every generator `ē_j` is primitive in `WeightedProjLattice ω` for well-formed weights `ω`. -/
theorem isPrimitive_weightedProjGenerator {n : ℕ} {ω : Fin (n + 1) → ℕ}
    (hω : IsWellFormedWeights ω) (j : Fin (n + 1)) : IsPrimitive (weightedProjGenerator ω j) := by
  obtain ⟨α, hα⟩ := exists_int_linear_combination_eq_one (Finset.univ.erase j) ω
    (hω.gcd_erase_eq_one j)
  let f₀ : (Fin (n + 1) → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := fun x ↦ x j - (ω j : ℤ) * ∑ k ∈ Finset.univ.erase j, α k * x k
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun c x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hs : (∑ k ∈ Finset.univ.erase j, α k * (c * x k)) =
            c * ∑ k ∈ Finset.univ.erase j, α k * x k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hs]; ring }
  have hker : Submodule.span ℤ {weightedProjWeightZ ω} ≤ LinearMap.ker f₀ := by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    change (ω j : ℤ) - (ω j : ℤ) * ∑ k ∈ Finset.univ.erase j, α k * (ω k : ℤ) = 0
    rw [hα, mul_one, sub_self]
  refine isPrimitive_def.2 ⟨Submodule.liftQ _ f₀ hker, ?_⟩
  let e : Fin (n + 1) → ℤ := Pi.single j 1
  change e j - (ω j : ℤ) * (∑ k ∈ Finset.univ.erase j, α k * e k) = 1
  have h0 : (∑ k ∈ Finset.univ.erase j, α k * e k) = 0 := Finset.sum_eq_zero fun k hk ↦ by
    simp [e, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk)]
  simp [e, h0]

private theorem sum_smul_weightedProjGenerator_eq_zero_iff {n : ℕ} (ω : Fin (n + 1) → ℕ)
    (c : Fin (n + 1) → ℝ) :
    (∑ j : Fin (n + 1), c j • weightedProjLatticeMap ω (weightedProjGenerator ω j)) = 0 ↔
      ∃ t : ℝ, ∀ j, c j = t * (ω j : ℝ) := by
  let qR := Submodule.mkQ (Submodule.span ℝ {weightedProjWeightR ω})
  have ht (j : Fin (n + 1)) : c j • weightedProjLatticeMap ω (weightedProjGenerator ω j) =
      qR (c j • Pi.single j (1 : ℝ)) := by
    rw [weightedProjGenerator_def, weightedProjLatticeMap_mk]
    change c j • qR _ = qR _; rw [← map_smul]; congr 1; ext k; simp [Pi.single_apply]
  simp_rw [ht, ← map_sum]; change Submodule.Quotient.mk _ = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
  have hvec : (∑ j : Fin (n + 1), c j • Pi.single j (1 : ℝ)) = c := by ext k; simp [Pi.single_apply]
  rw [hvec]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, fun j ↦ (congrFun ht j).symm⟩,
    fun ⟨t, ht⟩ ↦ ⟨t, funext fun j ↦ (ht j).symm⟩⟩

/-- Any proper subset of the weighted projective ray generators is `ℝ`-linearly independent. -/
theorem linearIndepOn_weightedProjGenerator {n : ℕ} {ω : Fin (n + 1) → ℕ}
    (hω : IsWellFormedWeights ω) {S : Set (Fin (n + 1))} (hS : S ≠ Set.univ) :
    LinearIndepOn ℝ (fun j ↦ weightedProjLatticeMap ω (weightedProjGenerator ω j)) S := by
  rw [linearIndepOn_iff]; intro l hlS hl; rw [Finsupp.mem_supported'] at hlS
  obtain ⟨k, hk⟩ := (Set.ne_univ_iff_exists_notMem S).1 hS
  have hsum0 : (∑ j, l j • weightedProjLatticeMap ω (weightedProjGenerator ω j)) = 0 := by
    rw [← hl, Finsupp.linearCombination_apply,
      l.sum_fintype _ (fun i ↦ zero_smul ℝ (weightedProjLatticeMap ω (weightedProjGenerator ω i)))]
  obtain ⟨t, ht⟩ := (sum_smul_weightedProjGenerator_eq_zero_iff ω l).1 hsum0
  have ht0 : t = 0 := (mul_eq_zero.1 ((ht k).symm.trans (hlS k hk))).resolve_right
    (Nat.cast_ne_zero.2 (hω.pos k).ne')
  ext j; simp [ht j, ht0]

/-! ### 3. Cones, Complete Simplicial Fan, and Ray Bijection -/

/-- The cone of the weighted projective fan spanned by a subset `S ⊆ Fin (n + 1)`. -/
noncomputable def weightedProjCone {n : ℕ} (ω : Fin (n + 1) → ℕ)
    (S : Set (Fin (n + 1))) : PointedCone ℝ (WeightedProjSpace ω) :=
  PointedCone.hull ℝ ((fun j ↦ weightedProjLatticeMap ω (weightedProjGenerator ω j)) '' S)
theorem weightedProjCone_def {n : ℕ} (ω : Fin (n + 1) → ℕ) (S : Set (Fin (n + 1))) :
    weightedProjCone ω S =
      PointedCone.hull ℝ ((fun j ↦ weightedProjLatticeMap ω (weightedProjGenerator ω j)) '' S) :=
  (rfl)

/-- Membership in `weightedProjCone ω S` as a nonnegative combination supported on `S`. -/
theorem mem_weightedProjCone_iff {n : ℕ} (ω : Fin (n + 1) → ℕ) {S : Set (Fin (n + 1))}
    {x : WeightedProjSpace ω} :
    x ∈ weightedProjCone ω S ↔ ∃ c : Fin (n + 1) → ℝ, (∀ j ∉ S, c j = 0) ∧ (∀ j, 0 ≤ c j) ∧
      ∑ j, c j • weightedProjLatticeMap ω (weightedProjGenerator ω j) = x := by
  rw [weightedProjCone_def, PointedCone.mem_hull_image_iff_linearCombination]
  refine ⟨fun ⟨c, hcS, hc0, hx⟩ ↦ ⟨c, (Finsupp.mem_supported' ℝ c).1 hcS, hc0, ?_⟩,
    fun ⟨c, hcS, hc0, hx⟩ ↦ ⟨Finsupp.equivFunOnFinite.symm c,
      (Finsupp.mem_supported' ℝ _).2 hcS, hc0, ?_⟩⟩
  · rw [← hx, Finsupp.linearCombination_apply,
      c.sum_fintype _ (fun i ↦ zero_smul ℝ (weightedProjLatticeMap ω (weightedProjGenerator ω i)))]
  · rw [← hx, Finsupp.linearCombination_apply, (Finsupp.equivFunOnFinite.symm c).sum_fintype _
      (fun i ↦ zero_smul ℝ (weightedProjLatticeMap ω (weightedProjGenerator ω i)))]; rfl

/-- Every cone of `weightedProjectiveFan` (`S ≠ Set.univ`) is a simplicial toric cone. -/
theorem isSimplicialCone_weightedProjCone {n : ℕ} {ω : Fin (n + 1) → ℕ}
    (hω : IsWellFormedWeights ω) {S : Set (Fin (n + 1))} (hS : S ≠ Set.univ) :
    IsSimplicialCone (weightedProjLatticeMap ω) (weightedProjCone ω S) := by
  classical
  have hli := linearIndepOn_weightedProjGenerator hω hS
  have hrat : IsLatticeRational (weightedProjLatticeMap ω) (weightedProjCone ω S) :=
    isLatticeRational_iff.2 ⟨(Finset.univ.filter (· ∈ S)).image (weightedProjGenerator ω), by
      rw [weightedProjCone_def]; congr 1; ext x; simp⟩
  have hcone_eq : weightedProjCone ω S = PointedCone.hull ℝ (Set.range fun j : S ↦
      weightedProjLatticeMap ω (weightedProjGenerator ω j.1)) := by
    rw [weightedProjCone_def]; congr 1; ext x; simp
  exact ⟨⟨hrat, hcone_eq ▸ PointedCone.salient_hull_range hli⟩,
    ⟨_, Set.toFinite _, hli.image_of_comp _ id, rfl⟩⟩

/-- Two cones of `weightedProjectiveFan` intersect in the cone of their index intersection. -/
theorem weightedProjCone_inf {n : ℕ} {ω : Fin (n + 1) → ℕ} (hω : IsWellFormedWeights ω)
    {S T : Set (Fin (n + 1))} (hS : S ≠ Set.univ) (hT : T ≠ Set.univ) :
    weightedProjCone ω S ⊓ weightedProjCone ω T = weightedProjCone ω (S ∩ T) := by
  refine le_antisymm (fun x ⟨hxS, hxT⟩ ↦ ?_)
    (le_inf (Submodule.span_mono (Set.image_mono Set.inter_subset_left))
      (Submodule.span_mono (Set.image_mono Set.inter_subset_right)))
  obtain ⟨c, hcS, hc0, hc⟩ := (mem_weightedProjCone_iff ω).1 hxS
  obtain ⟨d, hdT, hd0, hd⟩ := (mem_weightedProjCone_iff ω).1 hxT
  obtain ⟨t, ht⟩ := (sum_smul_weightedProjGenerator_eq_zero_iff ω (fun j ↦ c j - d j)).1 (by
    simp only [sub_smul, Finset.sum_sub_distrib, hc, hd, sub_self])
  obtain ⟨k, hk⟩ := (Set.ne_univ_iff_exists_notMem S).1 hS
  obtain ⟨l, hl⟩ := (Set.ne_univ_iff_exists_notMem T).1 hT
  have hk' : -d k = t * (ω k : ℝ) := by simpa [hcS k hk] using ht k
  have hl' : c l = t * (ω l : ℝ) := by simpa [hdT l hl] using ht l
  have ht0 : t = 0 := le_antisymm
    (nonpos_of_mul_nonpos_left (by linarith [hd0 k]) (Nat.cast_pos.2 (hω.pos k)))
    (nonneg_of_mul_nonneg_left (by linarith [hc0 l]) (Nat.cast_pos.2 (hω.pos l)))
  refine (mem_weightedProjCone_iff ω).2 ⟨c, fun j hj ↦ ?_, hc0, hc⟩
  rcases not_and_or.1 hj with hjS | hjT
  · exact hcS j hjS
  · have := ht j; rw [ht0, zero_mul] at this; linarith [hdT j hjT]

/-- The complete simplicial fan of the weighted projective space `ℙ(ω)`. -/
noncomputable def weightedProjectiveFan {n : ℕ} {ω : Fin (n + 1) → ℕ}
    (hω : IsWellFormedWeights ω) : Fan (weightedProjLatticeMap ω) where
  lattice := isIntegralLattice_weightedProjLatticeMap hω
  cones := weightedProjCone ω '' {S : Set (Fin (n + 1)) | S ≠ Set.univ}
  finite_cones := Set.toFinite _
  isToricCone := by rintro _ ⟨S, hS, rfl⟩; exact (isSimplicialCone_weightedProjCone hω hS).1
  mem_of_isFaceOf := by
    rintro _ τ ⟨S, hS, rfl⟩ hτ
    obtain ⟨k, hk⟩ := (Set.ne_univ_iff_exists_notMem S).1 hS
    refine ⟨{j | j ∈ S ∧ weightedProjLatticeMap ω (weightedProjGenerator ω j) ∈ τ},
      (Set.ne_univ_iff_exists_notMem _).2 ⟨k, fun h ↦ hk h.1⟩, ?_⟩
    refine Eq.trans ?_ (hτ.eq_hull_inter_of_eq_hull (weightedProjCone_def ω S)).symm
    rw [weightedProjCone_def]; congr 1; ext x
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨j, ⟨hjS, hjτ⟩, hjx⟩ ↦ ⟨⟨j, hjS, hjx⟩, hjx ▸ hjτ⟩,
      fun ⟨⟨j, hjS, hjx⟩, hxτ⟩ ↦ ⟨j, ⟨hjS, hjx.symm ▸ hxτ⟩, hjx⟩⟩
  inf_isFaceOf_left := by
    rintro _ _ ⟨S, hS, rfl⟩ ⟨T, hT, rfl⟩
    rw [weightedProjCone_inf hω hS hT, weightedProjCone_def, weightedProjCone_def]
    have h := PointedCone.isFaceOf_hull_image (linearIndepOn_weightedProjGenerator hω hS)
      (C := PointedCone.hull ℝ
        ((fun j ↦ weightedProjLatticeMap ω (weightedProjGenerator ω j)) '' S))
      (by congr 1; ext x; simp) {j : S | j.1 ∈ T}
    convert h using 2; ext x
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq, Subtype.exists,
      exists_and_right, exists_prop]
@[simp] theorem mem_weightedProjectiveFan_cones {n : ℕ} {ω : Fin (n + 1) → ℕ}
    (hω : IsWellFormedWeights ω) {σ : PointedCone ℝ (WeightedProjSpace ω)} :
    σ ∈ (weightedProjectiveFan hω).cones ↔ ∃ S ≠ Set.univ, weightedProjCone ω S = σ := Iff.rfl
/-- The weighted projective fan `weightedProjectiveFan hω` is complete. -/
theorem isComplete_weightedProjectiveFan {n : ℕ} {ω : Fin (n + 1) → ℕ}
    (hω : IsWellFormedWeights ω) : (weightedProjectiveFan hω).IsComplete := by
  rw [Fan.isComplete_iff]; intro v; obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  let r : Fin (n + 1) → ℝ := fun j ↦ y j / (ω j : ℝ)
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min r
  refine ⟨weightedProjCone ω {j₀}ᶜ,
    ⟨{j₀}ᶜ, (Set.ne_univ_iff_exists_notMem _).2 ⟨j₀, by simp⟩, rfl⟩,
    (mem_weightedProjCone_iff ω).2
      ⟨fun j ↦ y j - r j₀ * (ω j : ℝ), fun j hj ↦ ?_, fun j ↦ ?_, ?_⟩⟩
  · rw [Set.mem_compl_iff, not_not, Set.mem_singleton_iff] at hj; subst hj; dsimp [r]
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (hω.pos j).ne'), sub_self]
  · have hj₀j : r j₀ ≤ y j / (ω j : ℝ) := hj₀ j
    have hmul := (le_div_iff₀ (Nat.cast_pos.2 (hω.pos j) : (0 : ℝ) < ω j)).1 hj₀j; linarith
  · let qR := Submodule.mkQ (Submodule.span ℝ {weightedProjWeightR ω})
    have ht (j : Fin (n + 1)) :
        (y j - r j₀ * (ω j : ℝ)) • weightedProjLatticeMap ω (weightedProjGenerator ω j) =
          qR ((y j - r j₀ * (ω j : ℝ)) • Pi.single j (1 : ℝ)) := by
      rw [weightedProjGenerator_def, weightedProjLatticeMap_mk]
      change _ • qR _ = qR _; rw [← map_smul]; congr 1; ext k; simp [Pi.single_apply]
    simp_rw [ht, ← map_sum]; change Submodule.Quotient.mk _ = Submodule.Quotient.mk y
    rw [Submodule.Quotient.eq, Submodule.mem_span_singleton]
    exact ⟨-r j₀, funext fun k ↦ by simp [Pi.single_apply]⟩
/-- The weighted projective fan `weightedProjectiveFan hω` is simplicial. -/
theorem isSimplicial_weightedProjectiveFan {n : ℕ} {ω : Fin (n + 1) → ℕ}
    (hω : IsWellFormedWeights ω) : (weightedProjectiveFan hω).IsSimplicial := by
  rw [Fan.isSimplicial_iff]; rintro _ ⟨S, hS, rfl⟩; exact isSimplicialCone_weightedProjCone hω hS
private theorem singleton_ne_univ_fin {n : ℕ} (hn : 1 ≤ n) (j : Fin (n + 1)) :
    ({j} : Set (Fin (n + 1))) ≠ Set.univ :=
  (Set.ne_univ_iff_exists_notMem _).2 ⟨⟨(j.1 + 1) % (n + 1), Nat.mod_lt _ (by omega)⟩, fun h ↦ by
    rw [Set.mem_singleton_iff] at h; have hv := congrArg Fin.val h; dsimp at hv
    by_cases hj : j.1 + 1 < n + 1
    · rw [Nat.mod_eq_of_lt hj] at hv; omega
    · rw [show j.1 + 1 = n + 1 by omega, Nat.mod_self] at hv; omega⟩
private noncomputable def weightedProjectiveRay {n : ℕ} {ω : Fin (n + 1) → ℕ}
    (hω : IsWellFormedWeights ω) (j : Fin (n + 1)) : (weightedProjectiveFan hω).Ray :=
  ⟨⟨weightedProjCone ω {j}, ⟨{j}, singleton_ne_univ_fin hω.one_le j, rfl⟩⟩, by
    change Module.finrank ℝ
      (Submodule.span ℝ (weightedProjCone ω {j} : Set (WeightedProjSpace ω))) = 1
    rw [weightedProjCone_def, Set.image_singleton]
    exact PointedCone.finrank_span_coe_hull_singleton fun h0 ↦
      (isPrimitive_weightedProjGenerator hω j).ne_zero
        ((isIntegralLattice_weightedProjLatticeMap hω).injective (by simpa using h0))⟩
private theorem toCone_weightedProjectiveRay {n : ℕ} {ω : Fin (n + 1) → ℕ}
    (hω : IsWellFormedWeights ω) (j : Fin (n + 1)) :
    (weightedProjectiveRay hω j).toCone.1 =
      PointedCone.hull ℝ {weightedProjLatticeMap ω (weightedProjGenerator ω j)} := by
  change weightedProjCone ω {j} = _; rw [weightedProjCone_def, Set.image_singleton]
/-- Canonical bijection `Fin (n + 1) ≃ (weightedProjectiveFan hω).Ray`. -/
noncomputable def weightedProjectiveRayEquiv {n : ℕ} {ω : Fin (n + 1) → ℕ}
    (hω : IsWellFormedWeights ω) : Fin (n + 1) ≃ (weightedProjectiveFan hω).Ray :=
  Equiv.ofBijective (weightedProjectiveRay hω)
    ⟨fun j k hjk ↦ by
      have hcone := congrArg (fun ρ : (weightedProjectiveFan hω).Ray ↦ ρ.toCone.1) hjk
      rw [toCone_weightedProjectiveRay, toCone_weightedProjectiveRay] at hcone
      obtain ⟨t, ht0, ht⟩ := PointedCone.mem_hull_singleton.1
        (hcone ▸ PointedCone.subset_hull (Set.mem_singleton _))
      have hsum : (∑ l : Fin (n + 1),
          ((if l = j then (1 : ℝ) else 0) - (if l = k then t else 0)) •
          weightedProjLatticeMap ω (weightedProjGenerator ω l)) = 0 := by
        simp [sub_smul, Finset.sum_sub_distrib, ite_smul, ht]
      obtain ⟨c, hc⟩ := (sum_smul_weightedProjGenerator_eq_zero_iff ω _).1 hsum
      by_contra hne; have hcj := hc j; have hck := hc k
      simp only [↓reduceIte, hne, Ne.symm hne, sub_zero, zero_sub] at hcj hck
      have hcpos : 0 < c := by nlinarith [(Nat.cast_pos.2 (hω.pos j) : (0 : ℝ) < ω j)]
      have hwk : (0 : ℝ) < ω k := Nat.cast_pos.2 (hω.pos k)
      nlinarith,
    fun ρ ↦ by
      obtain ⟨S, _, hScone⟩ := (mem_weightedProjectiveFan_cones hω).1 ρ.toCone.2
      have hSne : S.Nonempty := by
        by_contra he; rw [Set.not_nonempty_iff_eq_empty] at he
        refine (Fan.Ray.toCone_ne_bot _ ρ ?_).elim
        rw [← hScone, he, weightedProjCone_def, Set.image_empty]; exact Submodule.span_empty
      obtain ⟨j, hjS⟩ := hSne
      have hle : (weightedProjectiveRay hω j).toCone.1 ≤ ρ.toCone.1 := by
        rw [toCone_weightedProjectiveRay, ← hScone, weightedProjCone_def]
        exact Submodule.span_mono (Set.singleton_subset_iff.2 ⟨j, hjS, rfl⟩)
      have hspan_eq := Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono hle)
        ((weightedProjectiveRay hω j).finrank_span.trans ρ.finrank_span.symm)
      refine ⟨j, Subtype.ext (Subtype.ext (le_antisymm hle fun x hx ↦ ?_))⟩
      have hxs : x ∈ Submodule.span ℝ ((weightedProjectiveRay hω j).toCone.1 :
          Set (WeightedProjSpace ω)) := hspan_eq ▸ Submodule.subset_span hx
      rw [toCone_weightedProjectiveRay, Submodule.span_span_of_tower,
        Submodule.mem_span_singleton] at hxs
      obtain ⟨t, rfl⟩ := hxs
      have ht0 := nonneg_of_smul_mem_salient
        ((weightedProjectiveFan hω).isToricCone ρ.toCone.2).salient
        (hle (by rw [toCone_weightedProjectiveRay]
                 exact PointedCone.subset_hull (Set.mem_singleton _)))
        (fun h0 ↦ (isPrimitive_weightedProjGenerator hω j).ne_zero
          ((isIntegralLattice_weightedProjLatticeMap hω).injective (by simpa using h0))) hx
      rw [toCone_weightedProjectiveRay]
      exact PointedCone.smul_mem _ ht0 (PointedCone.subset_hull (Set.mem_singleton _))⟩
/-- The primitive ray generator of the `j`-th ray of `weightedProjectiveFan hω` is `ē_j`. -/
@[simp, grind =] theorem rayGenerator_weightedProjectiveRayEquiv {n : ℕ} {ω : Fin (n + 1) → ℕ}
    (hω : IsWellFormedWeights ω) (j : Fin (n + 1)) :
    (weightedProjectiveFan hω).rayGenerator (weightedProjectiveRayEquiv hω j) =
      weightedProjGenerator ω j := by
  rw [Fan.rayGenerator_def]; symm
  have hmem : weightedProjLatticeMap ω (weightedProjGenerator ω j) ∈
      ((weightedProjectiveRayEquiv hω j).toToricRay (weightedProjectiveFan hω)
        (weightedProjectiveRayEquiv hω j).toCone le_rfl).toPointedCone := by
    rw [Fan.Ray.toPointedCone_toToricRay]
    change weightedProjLatticeMap ω (weightedProjGenerator ω j) ∈
      (weightedProjectiveRay hω j).toCone.1
    rw [toCone_weightedProjectiveRay]; exact PointedCone.subset_hull (Set.mem_singleton _)
  exact (isPrimitiveGenerator_iff.2 ⟨hmem, isPrimitive_weightedProjGenerator hω j⟩
    ).eq_primitiveGenerator _ _

/-! ### 4. Divisor Class Group `ℤ`, Irrelevant Locus, and Quasi-Smoothness -/

private noncomputable def weightedProjectiveDegreeHom {n : ℕ} {ω : Fin (n + 1) → ℕ}
    (hω : IsWellFormedWeights ω) : ((weightedProjectiveFan hω).Ray →₀ ℤ) →+ ℤ where
  toFun D := ∑ j : Fin (n + 1), D (weightedProjectiveRayEquiv hω j) * (ω j : ℤ)
  map_zero' := by simp
  map_add' _ _ := by simp [add_mul, Finset.sum_add_distrib]
/-- Class-group isomorphism `Cl(ℙ(ω)) ≃+ ℤ` sending `[D_j] ↦ ω_j`. -/
noncomputable def weightedProjectiveClassGroupEquiv {n : ℕ} {ω : Fin (n + 1) → ℕ}
    (hω : IsWellFormedWeights ω) : (weightedProjectiveFan hω).ToricClassGroup ≃+ ℤ :=
  AddEquiv.ofBijective
    ((weightedProjectiveFan hω).liftToricClassGroup (weightedProjectiveDegreeHom hω) fun m ↦ by
      simp only [weightedProjectiveDegreeHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        Fan.principalDivisorHom_apply, rayGenerator_weightedProjectiveRayEquiv]
      have ht (j : Fin (n + 1)) : m (weightedProjGenerator ω j) * (ω j : ℤ) =
          m ((ω j : ℤ) • weightedProjGenerator ω j) := by simp [mul_comm]
      simp_rw [ht, ← map_sum, sum_weightedProjGenerator, map_zero])
    ⟨by
      rw [injective_iff_map_eq_zero]; intro c hc
      obtain ⟨D, rfl⟩ := (weightedProjectiveFan hω).toToricClassGroup_surjective c
      rw [Fan.liftToricClassGroup_toToricClassGroup] at hc
      change (∑ j, D (weightedProjectiveRayEquiv hω j) * (ω j : ℤ)) = 0 at hc
      let m₀ : (Fin (n + 1) → ℤ) →ₗ[ℤ] ℤ :=
        { toFun := fun x ↦ ∑ j, x j * D (weightedProjectiveRayEquiv hω j)
          map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun r x ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring }
      have hm₀_ker : Submodule.span ℤ {weightedProjWeightZ ω} ≤ LinearMap.ker m₀ := by
        rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
        have ht (j : Fin (n + 1)) : (ω j : ℤ) * D (weightedProjectiveRayEquiv hω j) =
            D (weightedProjectiveRayEquiv hω j) * (ω j : ℤ) := mul_comm _ _
        change (∑ j, (ω j : ℤ) * D (weightedProjectiveRayEquiv hω j)) = 0; simp_rw [ht]; exact hc
      rw [Fan.toToricClassGroup_eq_zero_iff]
      refine ⟨(Submodule.liftQ _ m₀ hm₀_ker).toAddMonoidHom, Finsupp.ext fun ρ ↦ ?_⟩
      obtain ⟨j, rfl⟩ := (weightedProjectiveRayEquiv hω).surjective ρ
      rw [Fan.principalDivisorHom_apply, rayGenerator_weightedProjectiveRayEquiv,
        weightedProjGenerator_def]
      change m₀ (Pi.single j (1 : ℤ)) = D (weightedProjectiveRayEquiv hω j)
      simp [m₀, Pi.single_apply],
    fun k ↦ by
      obtain ⟨α, hα⟩ := exists_int_linear_combination_eq_one Finset.univ ω hω.gcd_eq_one
      refine ⟨(weightedProjectiveFan hω).toToricClassGroup
        (∑ j, (k * α j) • (weightedProjectiveFan hω).primeDivisor
          (weightedProjectiveRayEquiv hω j)), ?_⟩
      rw [Fan.liftToricClassGroup_toToricClassGroup]
      change (∑ l, (∑ j, (k * α j) • (weightedProjectiveFan hω).primeDivisor
        (weightedProjectiveRayEquiv hω j)) (weightedProjectiveRayEquiv hω l) * (ω l : ℤ)) = k
      have heval (l : Fin (n + 1)) : (∑ j, (k * α j) • (weightedProjectiveFan hω).primeDivisor
          (weightedProjectiveRayEquiv hω j)) (weightedProjectiveRayEquiv hω l) = k * α l := by
        have hsum_app := map_sum (Finsupp.lapply (R := ℤ) (weightedProjectiveRayEquiv hω l))
          (fun j : Fin (n + 1) ↦ (k * α j) •
            (weightedProjectiveFan hω).primeDivisor (weightedProjectiveRayEquiv hω j)) Finset.univ
        simp only [Finsupp.lapply_apply] at hsum_app; rw [hsum_app, Finset.sum_eq_single l]
        · simp
        · intro j _ hjl
          simp [(weightedProjectiveRayEquiv hω).injective.ne hjl.symm, Fan.primeDivisor_apply_of_ne]
        · intro hl; exact absurd (Finset.mem_univ l) hl
      simp_rw [heval, mul_assoc, ← Finset.mul_sum, hα, mul_one]⟩
@[simp, grind =] theorem weightedProjectiveClassGroupEquiv_toToricClassGroup {n : ℕ}
    {ω : Fin (n + 1) → ℕ} (hω : IsWellFormedWeights ω) (D : (weightedProjectiveFan hω).Ray →₀ ℤ) :
    weightedProjectiveClassGroupEquiv hω ((weightedProjectiveFan hω).toToricClassGroup D) =
      ∑ j : Fin (n + 1), D (weightedProjectiveRayEquiv hω j) * (ω j : ℤ) := by
  change ((weightedProjectiveFan hω).liftToricClassGroup (weightedProjectiveDegreeHom hω) _)
    ((weightedProjectiveFan hω).toToricClassGroup D) = _
  rw [Fan.liftToricClassGroup_toToricClassGroup]; rfl
@[grind =] theorem weightedProjectiveClassGroupEquiv_coxRayWeight {n : ℕ}
    {ω : Fin (n + 1) → ℕ} (hω : IsWellFormedWeights ω) (j : Fin (n + 1)) :
    weightedProjectiveClassGroupEquiv hω
      ((weightedProjectiveFan hω).coxRayWeight (weightedProjectiveRayEquiv hω j)) = (ω j : ℤ) := by
  rw [Fan.coxRayWeight_apply, weightedProjectiveClassGroupEquiv_toToricClassGroup,
    Finset.sum_eq_single j]
  · simp
  · intro l _ hlj
    rw [Fan.primeDivisor_apply_of_ne _ ((weightedProjectiveRayEquiv hω).injective.ne hlj), zero_mul]
  · intro hj; exact absurd (Finset.mem_univ j) hj
theorem weightedProjectiveClassGroupEquiv_coxDegreeHom {n : ℕ}
    {ω : Fin (n + 1) → ℕ} (hω : IsWellFormedWeights ω) (b : (weightedProjectiveFan hω).Ray →₀ ℕ) :
    weightedProjectiveClassGroupEquiv hω ((weightedProjectiveFan hω).coxDegreeHom b) =
      ∑ j : Fin (n + 1), (b (weightedProjectiveRayEquiv hω j) : ℤ) * (ω j : ℤ) := by
  rw [Fan.coxDegreeHom_apply, weightedProjectiveClassGroupEquiv_toToricClassGroup]
  simp [Fan.coxDivisorHom_apply]
/-- Every nonzero Cox-homogeneous polynomial on `ℙ(ω)` has nonnegative integer degree. -/
theorem weightedProjective_degree_nonneg {n : ℕ} {ω : Fin (n + 1) → ℕ}
    (hω : IsWellFormedWeights ω) {R : Type*} [CommSemiring R]
    {α : (weightedProjectiveFan hω).ToricClassGroup} {P : (weightedProjectiveFan hω).CoxRing R}
    (hP : P ∈ (weightedProjectiveFan hω).coxHomogeneousSubmodule R α) (hP0 : P ≠ 0) :
    0 ≤ weightedProjectiveClassGroupEquiv hω α := by
  obtain ⟨b, hb⟩ := MvPolynomial.support_nonempty.2 hP0
  rw [← ((weightedProjectiveFan hω).mem_coxHomogeneousSubmodule_iff.1 hP) b hb,
    weightedProjectiveClassGroupEquiv_coxDegreeHom]
  exact Finset.sum_nonneg fun j _ ↦ by positivity
/-- The Cox irrelevant locus of `ℙ(ω)` over `ℂ` is `{0}`. -/
theorem coxIrrelevantLocus_weightedProjectiveFan {n : ℕ} {ω : Fin (n + 1) → ℕ}
    (hω : IsWellFormedWeights ω) : (weightedProjectiveFan hω).coxIrrelevantLocus ℂ = {0} := by
  have _ : Nonempty (weightedProjectiveFan hω).Ray := ⟨weightedProjectiveRayEquiv hω 0⟩
  have hrk : Module.finrank ℚ (ℚ ⊗[ℤ] (weightedProjectiveFan hω).ToricClassGroup) = 1 := by
    rw [((weightedProjectiveClassGroupEquiv hω).toIntLinearEquiv.baseChange ℤ ℚ _ _).finrank_eq]
    simp
  exact (isComplete_weightedProjectiveFan hω).coxIrrelevantLocus_eq_singleton_zero_of_finrank_eq_one
    hrk ℂ
/-- Because the Cox irrelevant locus of `ℙ(ω)` is `{0}`, quasi-smoothness and strong
quasi-smoothness coincide for every Cox polynomial `f`. -/
theorem isQuasiSmoothHypersurface_weightedProjective_iff {n : ℕ} {ω : Fin (n + 1) → ℕ}
    (hω : IsWellFormedWeights ω) (f : (weightedProjectiveFan hω).CoxRing ℂ) :
    IsQuasiSmoothHypersurface (weightedProjectiveFan hω) f ↔
      IsStronglyQuasiSmoothHypersurface (weightedProjectiveFan hω) f := by
  simp only [isQuasiSmoothHypersurface_def, isStronglyQuasiSmoothHypersurface_def,
    Fan.mem_coxRegularOpen_iff, coxIrrelevantLocus_weightedProjectiveFan hω, Set.mem_singleton_iff]

/-! ### 5. Weighted Euler Radial Relation, Euler Weight, `Lie(G)`, and `S · Lie(G)` -/

/-- The integral ray relation `(ω₀, …, ωₙ)` on `weightedProjectiveFan hω`. -/
noncomputable def weightedProjectiveRadialRelation {n : ℕ} {ω : Fin (n + 1) → ℕ}
    (hω : IsWellFormedWeights ω) : (weightedProjectiveFan hω).Ray → ℤ :=
  fun ρ ↦ (ω ((weightedProjectiveRayEquiv hω).symm ρ) : ℤ)
@[simp, grind =] theorem weightedProjectiveRadialRelation_apply {n : ℕ} {ω : Fin (n + 1) → ℕ}
    (hω : IsWellFormedWeights ω) (j : Fin (n + 1)) :
    weightedProjectiveRadialRelation hω (weightedProjectiveRayEquiv hω j) = (ω j : ℤ) := by
  simp [weightedProjectiveRadialRelation]
/-- `(ω₀, …, ωₙ)` is an integral ray relation of `weightedProjectiveFan hω`. -/
theorem isRayRelation_weightedProjectiveRadialRelation {n : ℕ} {ω : Fin (n + 1) → ℕ}
    (hω : IsWellFormedWeights ω) :
    (weightedProjectiveFan hω).IsRayRelation ℤ (weightedProjectiveRadialRelation hω) := by
  rw [Fan.isRayRelation_int_iff]; dsimp only
  let _ := Fintype.ofFinite (weightedProjectiveFan hω).Ray
  rw [← Equiv.sum_comp (weightedProjectiveRayEquiv hω)]
  simp only [weightedProjectiveRadialRelation_apply, rayGenerator_weightedProjectiveRayEquiv,
    sum_weightedProjGenerator]
/-- The radial derivation `R = ∑ j, ω_j z_j ∂/∂z_j` acts on `X ρ_j` by `ω_j • X ρ_j`. -/
theorem radialDerivation_weightedProjective_X {n : ℕ} {ω : Fin (n + 1) → ℕ}
    (hω : IsWellFormedWeights ω) (R : Type*) [CommRing R] (j : Fin (n + 1)) :
    (weightedProjectiveFan hω).radialDerivation
      (fun ρ ↦ (weightedProjectiveRadialRelation hω ρ : R))
      (MvPolynomial.X (weightedProjectiveRayEquiv hω j)) =
      (ω j : R) • MvPolynomial.X (weightedProjectiveRayEquiv hω j) := by simp
/-- The Euler weight of `weightedProjectiveRadialRelation hω` coincides with
`weightedProjectiveClassGroupEquiv hω`. -/
theorem eulerWeight_weightedProjectiveRadialRelation {n : ℕ} {ω : Fin (n + 1) → ℕ}
    (hω : IsWellFormedWeights ω) (α : (weightedProjectiveFan hω).ToricClassGroup) :
    (weightedProjectiveFan hω).eulerWeight (weightedProjectiveRadialRelation hω)
      (isRayRelation_weightedProjectiveRadialRelation hω) α =
      weightedProjectiveClassGroupEquiv hω α := by
  obtain ⟨D, rfl⟩ := (weightedProjectiveFan hω).toToricClassGroup_surjective α
  let _ := Fintype.ofFinite (weightedProjectiveFan hω).Ray
  rw [Fan.eulerWeight_toToricClassGroup,
    D.sum_fintype _ (fun ρ ↦ zero_smul ℤ (weightedProjectiveRadialRelation hω ρ)),
    ← Equiv.sum_comp (weightedProjectiveRayEquiv hω),
    weightedProjectiveClassGroupEquiv_toToricClassGroup]; simp
private noncomputable def weightedProjectiveRayRelationBasis {n : ℕ} {ω : Fin (n + 1) → ℕ}
    (hω : IsWellFormedWeights ω) :
    Module.Basis (Fin 1) ℤ (weightedProjectiveFan hω).intRayRelationSubgroup :=
  let v : Fin 1 → (weightedProjectiveFan hω).intRayRelationSubgroup :=
    fun _ ↦ ⟨weightedProjectiveRadialRelation hω, isRayRelation_weightedProjectiveRadialRelation hω⟩
  have hli : LinearIndependent ℤ v := Fintype.linearIndependent_iff.2 fun c hc i ↦ by
    rw [Fin.eq_zero i]
    have h0 := congrFun (congrArg Subtype.val hc) (weightedProjectiveRayEquiv hω 0)
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, v,
      AddSubgroup.coe_zsmul, Pi.smul_apply, weightedProjectiveRadialRelation_apply, zsmul_eq_mul,
      AddSubgroup.coe_zero, Pi.zero_apply] at h0
    exact (mul_eq_zero.1 h0).resolve_right (Nat.cast_ne_zero.2 (hω.pos 0).ne')
  Module.Basis.mk hli fun ⟨a, ha⟩ _ ↦ by
    have ha' := (Fan.isRayRelation_int_iff _ a).1 ((Fan.mem_intRayRelationSubgroup_iff _).1 ha)
    dsimp only at ha'; let _ := Fintype.ofFinite (weightedProjectiveFan hω).Ray
    let qZ := Submodule.mkQ (Submodule.span ℤ {weightedProjWeightZ ω})
    rw [← Equiv.sum_comp (weightedProjectiveRayEquiv hω)] at ha'
    have ht (j : Fin (n + 1)) : a (weightedProjectiveRayEquiv hω j) •
        (weightedProjectiveFan hω).rayGenerator (weightedProjectiveRayEquiv hω j) =
        qZ (a (weightedProjectiveRayEquiv hω j) • Pi.single j (1 : ℤ)) := by
      rw [rayGenerator_weightedProjectiveRayEquiv, weightedProjGenerator_def]; rfl
    simp_rw [ht, ← map_sum] at ha'
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1 ha')
    have ha_eq : (⟨a, ha⟩ : (weightedProjectiveFan hω).intRayRelationSubgroup) = c • v 0 := by
      apply Subtype.ext; funext ρ; obtain ⟨j, rfl⟩ := (weightedProjectiveRayEquiv hω).surjective ρ
      simpa [v, Pi.single_apply] using (congrFun hc j).symm
    rw [ha_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
private lemma mem_submodule_of_fin_one_basis {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {S : Submodule R M} (b : Module.Basis (Fin 1) R S) {v₀ : M}
    (hb0 : (b 0 : M) = v₀) {x : M} : x ∈ S ↔ ∃ c : R, x = c • v₀ :=
  ⟨fun hx ↦ ⟨b.repr ⟨x, hx⟩ 0, by
    simpa [Finset.univ_unique, Fin.default_eq_zero, hb0] using
      congrArg Subtype.val (b.sum_repr ⟨x, hx⟩).symm⟩,
   fun ⟨c, hc⟩ ↦ hc ▸ hb0 ▸ Submodule.smul_mem _ c (b 0).2⟩
/-- Over `ℂ`, `(weightedProjectiveFan hω).lieAlgebraSpan ℂ` is spanned by the weighted Euler
derivation `∑ j, ω_j z_j ∂/∂z_j`. -/
theorem mem_lieAlgebraSpan_weightedProjective_iff {n : ℕ} {ω : Fin (n + 1) → ℕ}
    (hω : IsWellFormedWeights ω)
    {R : Derivation ℂ ((weightedProjectiveFan hω).CoxRing ℂ)
      ((weightedProjectiveFan hω).CoxRing ℂ)} :
    R ∈ (weightedProjectiveFan hω).lieAlgebraSpan ℂ ↔
      ∃ c : ℂ, R = c • (weightedProjectiveFan hω).radialDerivation
        (fun ρ ↦ (weightedProjectiveRadialRelation hω ρ : ℂ)) :=
  mem_submodule_of_fin_one_basis
    ((weightedProjectiveFan hω).lieAlgebraSpanBasis ℂ (weightedProjectiveRayRelationBasis hω))
    (by simp [weightedProjectiveRayRelationBasis])
/-- Over `ℂ`, `(weightedProjectiveFan hω).radialModule ℂ` (`S · Lie(G)`) is the principal
`(weightedProjectiveFan hω).CoxRing ℂ`-submodule generated by `∑ j, ω_j z_j ∂/∂z_j`. -/
theorem mem_radialModule_weightedProjective_iff {n : ℕ} {ω : Fin (n + 1) → ℕ}
    (hω : IsWellFormedWeights ω)
    {D : Derivation ℂ ((weightedProjectiveFan hω).CoxRing ℂ)
      ((weightedProjectiveFan hω).CoxRing ℂ)} :
    D ∈ (weightedProjectiveFan hω).radialModule ℂ ↔
      ∃ g : (weightedProjectiveFan hω).CoxRing ℂ,
        D = g • (weightedProjectiveFan hω).radialDerivation
          (fun ρ ↦ (weightedProjectiveRadialRelation hω ρ : ℂ)) :=
  mem_submodule_of_fin_one_basis
    ((weightedProjectiveFan hω).radialModuleBasis ℂ (weightedProjectiveRayRelationBasis hω))
    (by simp [weightedProjectiveRayRelationBasis])

end Papers.arxiv_1904_12229
