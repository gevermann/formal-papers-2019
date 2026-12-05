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

public import PaperLib.AlgebraicGeometry.Toric.CoxQuotient.Geometry
public import PaperLib.AlgebraicGeometry.Toric.SupportFunction.Convexity
public import PaperLib.Geometry.Toric.NormalFan

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Normed.Module.FiniteDimension

/-!
# The Octahedron Toric Threefold (Retained Section 2.4 Remark)

This module formalizes the octahedron toric threefold remark commented out in `arXiv:1904.12229v2`
(`main.tex`, Section 2.4, lines 531–533): for the regular
octahedron `P = Conv(±e₁, ±e₂, ±e₃) ⊂ M_ℝ ≃ ℝ³`, the inward normal fan `octahedronNormalFan`
defines a complete projective toric threefold (`∃ ψ, ψ.IsStrictlyUpperConvex`) that is **not** a
toric orbifold (`¬ octahedronNormalFan.IsSimplicial`, hence non-injective
`coxQuotientToComplexPoint`) and has Weil divisor class group `Cl(ℙ_Δ) ≃+ ℤ⁵ × ZMod 2 × ZMod 2`.

## Main declarations
- `Papers.arxiv_1904_12229.octaDual`, `Papers.arxiv_1904_12229.octahedronNormal`,
  `Papers.arxiv_1904_12229.octahedronSupport`,
  `Papers.arxiv_1904_12229.octahedronVertices`,
  `Papers.arxiv_1904_12229.mem_facetPolyhedron_octahedron_iff`,
  `Papers.arxiv_1904_12229.convexHull_octahedronVertices_eq_facetPolyhedron`.
- `Papers.arxiv_1904_12229.octahedronNormalFan`,
  `Papers.arxiv_1904_12229.isComplete_octahedronNormalFan`,
  `Papers.arxiv_1904_12229.octahedronRayEquiv`,
  `Papers.arxiv_1904_12229.rayGenerator_octahedronRayEquiv`,
  `Papers.arxiv_1904_12229.exists_isStrictlyUpperConvex_octahedronNormalFan`.
- `Papers.arxiv_1904_12229.not_isSimplicial_octahedronNormalFan`,
  `Papers.arxiv_1904_12229.surjective_and_not_injective_coxQuotient_octahedron`,
  `Papers.arxiv_1904_12229.octahedronClassGroupEquiv`.

## Formalization Notes
In `main.tex` (`arXiv:1904.12229v2`), the octahedron threefold
remark in Section 2.4 is commented out (`lines 531–533`); this module is retained as a verified
supplementary result.
-/

public section

namespace Papers.arxiv_1904_12229

open TauCeti TauCeti.Toric

section OctahedronThreefold

/-! ### 1. Octahedron Polytope `P = Conv(±e₁, ±e₂, ±e₃)` and Facet Presentation -/

/-- Sign map `Bool → ℤ` sending `true ↦ 1` and `false ↦ -1`. -/
def octaSgn (b : Bool) : ℤ := if b then 1 else -1

/-- Value of `octaSgn` on `true`. -/
@[simp] theorem octaSgn_true : octaSgn true = 1 := by unfold octaSgn; rfl

/-- Value of `octaSgn` on `false`. -/
@[simp] theorem octaSgn_false : octaSgn false = -1 := by unfold octaSgn; rfl

private lemma octaSgn_mul_self (b₁ b₂ : Bool) :
    (octaSgn b₁ : ℝ) * (octaSgn b₂ : ℝ) = if b₁ = b₂ then 1 else -1 := by
  cases b₁ <;> cases b₂ <;> norm_num

/-- Embed `y : Fin 3 → ℝ` as the continuous linear functional `v ↦ ∑ k, y k * v k` in `(ℝ³)*`. -/
noncomputable def octaDual (y : Fin 3 → ℝ) : StrongDual ℝ (Fin 3 → ℝ) :=
  ∑ k : Fin 3, y k • ContinuousLinearMap.proj k

@[simp] theorem octaDual_apply (y v : Fin 3 → ℝ) :
    octaDual y v = ∑ k : Fin 3, y k * v k := by
  simp [octaDual, sum_apply, smul_apply, smul_eq_mul]

/-- Evaluating `octaDual y` on standard basis vector `e_j` yields `y j`. -/
theorem octaDual_apply_single (y : Fin 3 → ℝ) (j : Fin 3) :
    octaDual y (Pi.single j 1) = y j := by
  simp [Pi.single_apply]

private lemma eq_octaDual (x : StrongDual ℝ (Fin 3 → ℝ)) :
    x = octaDual fun k ↦ x (Pi.single k 1) := by
  ext v
  have hv : v = ∑ k : Fin 3, v k • Pi.single k (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul, octaDual_apply]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- The `8` inward facet normals `(±1, ±1, ±1)` of the regular octahedron in `ℤ³`, indexed by
`s : Fin 3 → Bool`. -/
def octahedronNormal (s : Fin 3 → Bool) : Fin 3 → ℤ := fun k ↦ -octaSgn (s k)

/-- Unfolding equation for `octahedronNormal`. -/
theorem octahedronNormal_apply (s : Fin 3 → Bool) (k : Fin 3) :
    octahedronNormal s k = -octaSgn (s k) := by unfold octahedronNormal; rfl

/-- Constant support value `-1` on every facet of the regular octahedron. -/
def octahedronSupport : (Fin 3 → Bool) → ℝ := fun _ ↦ -1

/-- The `6` vertices `±e₁, ±e₂, ±e₃` of the regular octahedron inside `(ℝ³)*`. -/
noncomputable def octahedronVertex (k : Fin 3) (b : Bool) : StrongDual ℝ (Fin 3 → ℝ) :=
  octaDual (Pi.single k (octaSgn b : ℝ))

/-- The set `{±e₁, ±e₂, ±e₃} ⊂ (ℝ³)*` of vertices of the regular octahedron. -/
noncomputable def octahedronVertices : Set (StrongDual ℝ (Fin 3 → ℝ)) :=
  Set.range fun p : Fin 3 × Bool ↦ octahedronVertex p.1 p.2

@[simp] theorem octahedronVertex_apply (k : Fin 3) (b : Bool) (v : Fin 3 → ℝ) :
    octahedronVertex k b v = (octaSgn b : ℝ) * v k := by
  simp only [octahedronVertex, octaDual_apply]
  rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Pi.single_eq_of_ne hjk])
    (fun h ↦ absurd (Finset.mem_univ k) h)]
  simp

private lemma intCast_fin3_eq (v : Fin 3 → ℤ) :
    (Int.castAddHom ℝ).compLeft (Fin 3) v =
      ∑ k : Fin 3, (v k : ℝ) • Pi.single k (1 : ℝ) := by
  ext j; simp [Finset.sum_apply, Pi.single_apply]

private lemma apply_octahedronNormal (x : StrongDual ℝ (Fin 3 → ℝ)) (s : Fin 3 → Bool) :
    x ((Int.castAddHom ℝ).compLeft (Fin 3) (octahedronNormal s)) =
      -∑ k : Fin 3, (octaSgn (s k) : ℝ) * x (Pi.single k 1) := by
  rw [intCast_fin3_eq, map_sum]
  simp_rw [map_smul, smul_eq_mul, octahedronNormal_apply, Int.cast_neg, neg_mul]
  rw [Finset.sum_neg_distrib]

/-- Coordinate characterization of the regular octahedron
`{x ∈ (ℝ³)* | |x₀| + |x₁| + |x₂| ≤ 1}`. -/
theorem mem_facetPolyhedron_octahedron_iff {x : StrongDual ℝ (Fin 3 → ℝ)} :
    x ∈ facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 3))
        octahedronNormal octahedronSupport ↔
      |x (Pi.single 0 1)| + |x (Pi.single 1 1)| + |x (Pi.single 2 1)| ≤ 1 := by
  classical
  simp only [mem_facetPolyhedron, apply_octahedronNormal, octahedronSupport, neg_le_neg_iff]
  refine ⟨fun h ↦ ?_, fun h s ↦ ?_⟩
  · let s0 : Fin 3 → Bool := fun k ↦ decide (0 ≤ x (Pi.single k 1))
    have hs0 := h s0
    have hterm (k : Fin 3) : (octaSgn (s0 k) : ℝ) * x (Pi.single k 1) = |x (Pi.single k 1)| := by
      by_cases hk : 0 ≤ x (Pi.single k 1)
      · simp [s0, hk, abs_of_nonneg hk]
      · have hlt : x (Pi.single k 1) < 0 := not_le.1 hk
        simp [s0, hk, abs_of_neg hlt]
    simp only [Fin.sum_univ_three, hterm] at hs0
    exact hs0
  · have hterm (k : Fin 3) : (octaSgn (s k) : ℝ) * x (Pi.single k 1) ≤ |x (Pi.single k 1)| := by
      cases s k
      · simp only [octaSgn_false, Int.cast_neg, Int.cast_one, neg_one_mul]
        exact neg_le_abs _
      · simp only [octaSgn_true, Int.cast_one, one_mul]
        exact le_abs_self _
    have hs := Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin 3))) ↦ hterm k
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_three] at hs
    exact hs.trans h

/-- Convex-hull identification: the facet polyhedron of `octahedronNormal` and `octahedronSupport`
equals `convexHull ℝ {±e₁, ±e₂, ±e₃}`. -/
theorem convexHull_octahedronVertices_eq_facetPolyhedron :
    convexHull ℝ octahedronVertices =
      facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 3))
        octahedronNormal octahedronSupport := by
  refine le_antisymm (convexHull_min (fun _ hy ↦ ?_) convex_facetPolyhedron) fun x hx ↦ ?_
  · rcases hy with ⟨⟨k, b⟩, rfl⟩
    rw [mem_facetPolyhedron_octahedron_iff]
    have hval (j : Fin 3) : |octahedronVertex k b (Pi.single j 1)| = if j = k then 1 else 0 := by
      rw [octahedronVertex_apply, Pi.single_apply]
      by_cases hjk : j = k
      · subst hjk; cases b <;> simp
      · simp [hjk, Ne.symm hjk]
    simp only [hval]; fin_cases k <;> norm_num
  · have hle := mem_facetPolyhedron_octahedron_iff.1 hx
    let r : ℝ := (1 - (|x (Pi.single 0 1)| + |x (Pi.single 1 1)| + |x (Pi.single 2 1)|)) / 2
    have hr0 : 0 ≤ r := by dsimp [r]; linarith
    let w : Fin 3 × Bool → ℝ := fun p ↦ match p with
      | (k, true) => max (x (Pi.single k 1)) 0 + if k = 0 then r else 0
      | (k, false) => max (-x (Pi.single k 1)) 0 + if k = 0 then r else 0
    have hw0 : ∀ p ∈ (Finset.univ : Finset (Fin 3 × Bool)), 0 ≤ w p := by
      rintro ⟨k, _ | _⟩ _
      · dsimp [w]; split_ifs <;> linarith [le_max_right (-(x (Pi.single k 1))) 0]
      · dsimp [w]; split_ifs <;> linarith [le_max_right (x (Pi.single k 1)) 0]
    have hwsum : ∑ p : Fin 3 × Bool, w p = 1 := by
      rw [Fintype.sum_prod_type]
      have hpair (k : Fin 3) : w (k, true) + w (k, false) =
          |x (Pi.single k 1)| + if k = 0 then 2 * r else 0 := by
        dsimp [w]
        have habs : max (x (Pi.single k 1)) 0 + max (-x (Pi.single k 1)) 0 =
            |x (Pi.single k 1)| := by
          rcases le_total 0 (x (Pi.single k 1)) with h | h
          · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), abs_of_nonneg h]; ring
          · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), abs_of_nonpos h]; ring
        split_ifs <;> linarith
      simp only [Fintype.sum_bool, hpair, Fin.sum_univ_three]
      dsimp [r]; norm_num; ring
    have hx_eq : Finset.univ.centerMass w (fun p : Fin 3 × Bool ↦ octahedronVertex p.1 p.2) =
        x := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hwsum, eq_octaDual x]
      ext v
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
        octaDual_apply, octahedronVertex_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fintype.sum_bool]
      simp only [octaSgn_true, Int.cast_one, one_mul, octaSgn_false, Int.cast_neg, neg_one_mul]
      have hdiff : w (k, true) - w (k, false) = x (Pi.single k 1) := by
        dsimp [w]
        rcases le_total 0 (x (Pi.single k 1)) with h | h
        · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring
        · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
      linear_combination (v k) * hdiff
    rw [← hx_eq]
    refine Finset.centerMass_mem_convexHull _ hw0 (by linarith) fun p _ ↦ ⟨p, rfl⟩

/-- The regular octahedron is bounded in `(ℝ³)*`. -/
theorem isBounded_facetPolyhedron_octahedron :
    Bornology.IsBounded (facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 3))
      octahedronNormal octahedronSupport) := by
  refine (Pi.basisFun ℝ (Fin 3)).isBounded_of_norm_apply_le (M := 1) fun x hx ↦ ?_
  have h := mem_facetPolyhedron_octahedron_iff.1 hx
  intro k
  rw [Pi.basisFun_apply, Real.norm_eq_abs]
  fin_cases k <;>
    [change |x (Pi.single 0 1)| ≤ 1; change |x (Pi.single 1 1)| ≤ 1;
      change |x (Pi.single 2 1)| ≤ 1] <;>
    linarith [abs_nonneg (x (Pi.single 0 1)),
      abs_nonneg (x (Pi.single 1 1)), abs_nonneg (x (Pi.single 2 1))]

/-- The origin lies strictly inside the regular octahedron (`activeSet = ∅`). -/
theorem exists_activeSet_octahedron_eq_empty :
    ∃ x₀ ∈ facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 3))
        octahedronNormal octahedronSupport,
      activeSet (facetPairing ((Int.castAddHom ℝ).compLeft (Fin 3)) octahedronNormal)
        octahedronSupport x₀ = ∅ := by
  refine ⟨0, mem_facetPolyhedron_octahedron_iff.2 (by simp), ?_⟩
  ext s
  simp [mem_activeSet, facetPairing_apply, octahedronSupport]

/-! ### 2. Normal Fan, Completeness, Ray Correspondence, and Projectivity -/

/-- The normal fan of the regular octahedron `P = Conv(±e₁, ±e₂, ±e₃)` in `ℤ³ ⊂ ℝ³`. -/
noncomputable def octahedronNormalFan : Fan ((Int.castAddHom ℝ).compLeft (Fin 3)) :=
  normalFan (isIntegralLattice_intCast 3) isBounded_facetPolyhedron_octahedron
    exists_activeSet_octahedron_eq_empty

/-- Unfolding equation for `octahedronNormalFan`. -/
theorem octahedronNormalFan_def : octahedronNormalFan =
    normalFan (isIntegralLattice_intCast 3) isBounded_facetPolyhedron_octahedron
      exists_activeSet_octahedron_eq_empty := by unfold octahedronNormalFan; rfl

/-- `octahedronNormalFan` is complete. -/
theorem isComplete_octahedronNormalFan : octahedronNormalFan.IsComplete :=
  isComplete_normalFan (isIntegralLattice_intCast 3) isBounded_facetPolyhedron_octahedron
    exists_activeSet_octahedron_eq_empty

/-- `octahedronNormalFan` has spanning rays. -/
theorem hasSpanningRays_octahedronNormalFan : octahedronNormalFan.HasSpanningRays :=
  isComplete_octahedronNormalFan.hasSpanningRays

/-- Every inward facet normal `(±1, ±1, ±1)` of the octahedron is primitive in `ℤ³`. -/
theorem isPrimitive_octahedronNormal (s : Fin 3 → Bool) : IsPrimitive (octahedronNormal s) := by
  refine isPrimitive_def.2 ⟨(-octaSgn (s 0)) • LinearMap.proj (R := ℤ) (0 : Fin 3), ?_⟩
  simp only [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, octahedronNormal_apply]
  cases s 0 <;> decide

private theorem exists_activeSet_octahedron_eq_singleton (s : Fin 3 → Bool) :
    ∃ x ∈ facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 3))
        octahedronNormal octahedronSupport,
      activeSet (facetPairing ((Int.castAddHom ℝ).compLeft (Fin 3)) octahedronNormal)
        octahedronSupport x = {s} := by
  let x := ((1 / 3 : ℝ)) • octaDual fun k ↦ (octaSgn (s k) : ℝ)
  have hx_coord (k : Fin 3) : x (Pi.single k 1) = (1 / 3 : ℝ) * (octaSgn (s k) : ℝ) := by
    simp only [x, smul_apply, smul_eq_mul, octaDual_apply_single]
  have hx_eval (t : Fin 3 → Bool) :
      x ((Int.castAddHom ℝ).compLeft (Fin 3) (octahedronNormal t)) =
        -(1 / 3 : ℝ) * ∑ k : Fin 3, (if s k = t k then (1 : ℝ) else -1) := by
    rw [apply_octahedronNormal]
    have hterm (k : Fin 3) : (octaSgn (t k) : ℝ) * x (Pi.single k 1) =
        (1 / 3 : ℝ) * if s k = t k then 1 else -1 := by
      rw [hx_coord, mul_left_comm, octaSgn_mul_self]
      cases s k <;> cases t k <;> simp
    simp_rw [hterm, ← Finset.mul_sum]
    ring
  have hmem : x ∈ facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 3))
      octahedronNormal octahedronSupport := by
    rw [mem_facetPolyhedron_octahedron_iff]
    have habs (k : Fin 3) : |x (Pi.single k 1)| = 1 / 3 := by
      rw [hx_coord]; cases s k <;> norm_num
    simp only [habs]; norm_num
  refine ⟨x, hmem, Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun t ht ↦ ?_⟩⟩
  · rw [mem_activeSet, facetPairing_apply, hx_eval]
    simp [octahedronSupport]
  · rw [mem_activeSet, facetPairing_apply, hx_eval] at ht
    change _ = (-1 : ℝ) at ht
    by_contra hts
    have hex : ∃ k : Fin 3, s k ≠ t k := by
      by_contra hall; push Not at hall; exact hts (funext hall).symm
    obtain ⟨k₀, hk₀⟩ := hex
    have hsum : (∑ k : Fin 3, (if s k = t k then (1 : ℝ) else -1)) ≤ 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
      have hk_term : (if s k₀ = t k₀ then (1 : ℝ) else -1) = -1 := by simp [hk₀]
      have hrest : (∑ k ∈ Finset.univ.erase k₀, if s k = t k then (1 : ℝ) else -1) ≤ 2 := by
        calc (∑ k ∈ Finset.univ.erase k₀, if s k = t k then (1 : ℝ) else -1)
            ≤ ∑ _k ∈ Finset.univ.erase k₀, (1 : ℝ) :=
              Finset.sum_le_sum fun k _ ↦ by split_ifs <;> norm_num
          _ = 2 := by simp [Finset.card_erase_of_mem (Finset.mem_univ k₀)]
      linarith
    linarith

private noncomputable def octahedronRay (s : Fin 3 → Bool) : octahedronNormalFan.Ray := by
  refine ⟨⟨PointedCone.hull ℝ {(Int.castAddHom ℝ).compLeft (Fin 3) (octahedronNormal s)}, ?_⟩,
    ?_⟩
  · obtain ⟨x, hx, hact⟩ := exists_activeSet_octahedron_eq_singleton s
    refine (mem_normalFan_cones (isIntegralLattice_intCast 3) isBounded_facetPolyhedron_octahedron
      exists_activeSet_octahedron_eq_empty).2 ⟨x, hx, ?_⟩
    rw [activeNormalCone_def, hact, facetNormalCone_singleton]
  · refine PointedCone.finrank_span_coe_hull_singleton fun h0 ↦ ?_
    exact (isPrimitive_octahedronNormal s).ne_zero ((isIntegralLattice_intCast 3).injective
      (by simpa using h0))

private theorem octahedronRay_injective : Function.Injective octahedronRay := by
  intro s t hst
  have hcone : PointedCone.hull ℝ {(Int.castAddHom ℝ).compLeft (Fin 3) (octahedronNormal s)} =
      PointedCone.hull ℝ {(Int.castAddHom ℝ).compLeft (Fin 3) (octahedronNormal t)} :=
    congrArg (fun ρ : octahedronNormalFan.Ray ↦ ρ.toCone.1) hst
  obtain ⟨x, hx, hxs⟩ := exists_activeSet_octahedron_eq_singleton s
  obtain ⟨y, hy, hyt⟩ := exists_activeSet_octahedron_eq_singleton t
  have hmem_t : (Int.castAddHom ℝ).compLeft (Fin 3) (octahedronNormal t) ∈
      activeNormalCone ((Int.castAddHom ℝ).compLeft (Fin 3))
        octahedronNormal octahedronSupport x := by
    rw [activeNormalCone_def, hxs, facetNormalCone_singleton, hcone]
    exact PointedCone.subset_hull rfl
  have hle := apply_le_of_mem_activeNormalCone hy hmem_t
  have hyt_eq : y ((Int.castAddHom ℝ).compLeft (Fin 3) (octahedronNormal t)) =
      octahedronSupport t := by
    have ht_mem : t ∈ activeSet (facetPairing ((Int.castAddHom ℝ).compLeft (Fin 3))
        octahedronNormal) octahedronSupport y := hyt ▸ Set.mem_singleton t
    simpa using mem_activeSet.1 ht_mem
  have hxt_le : x ((Int.castAddHom ℝ).compLeft (Fin 3) (octahedronNormal t)) ≤
      octahedronSupport t := hle.trans hyt_eq.le
  have hx_ge := mem_facetPolyhedron.1 hx t
  have ht_act : t ∈ activeSet (facetPairing ((Int.castAddHom ℝ).compLeft (Fin 3))
      octahedronNormal) octahedronSupport x :=
    mem_activeSet.2 (by simpa using le_antisymm hxt_le hx_ge)
  exact (Set.mem_singleton_iff.1 (hxs ▸ ht_act)).symm

private theorem octahedronRay_surjective : Function.Surjective octahedronRay := by
  intro ρ
  obtain ⟨x, -, hcone⟩ := (mem_normalFan_cones (isIntegralLattice_intCast 3)
    isBounded_facetPolyhedron_octahedron exists_activeSet_octahedron_eq_empty).1 ρ.toCone.2
  have hface : ρ.toCone.1.IsFaceOf (activeNormalCone ((Int.castAddHom ℝ).compLeft (Fin 3))
      octahedronNormal octahedronSupport x) := hcone ▸ PointedCone.IsFaceOf.refl _
  set G := ((Int.castAddHom ℝ).compLeft (Fin 3) ∘ octahedronNormal) ''
    activeSet (facetPairing ((Int.castAddHom ℝ).compLeft (Fin 3)) octahedronNormal)
      octahedronSupport x
  have hρ_hull : ρ.toCone.1 = PointedCone.hull ℝ (G ∩ ρ.toCone.1) :=
    hface.eq_hull_inter_of_eq_hull (by rw [activeNormalCone_def, facetNormalCone_def])
  have hne : (G ∩ ρ.toCone.1).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.1 hemp] at hρ_hull
    exact Fan.Ray.toCone_ne_bot octahedronNormalFan ρ (by simpa using hρ_hull)
  obtain ⟨_, ⟨⟨s, -, rfl⟩, hsρ⟩⟩ := hne
  have hs_ne : (Int.castAddHom ℝ).compLeft (Fin 3) (octahedronNormal s) ≠ 0 :=
    fun h0 ↦ (isPrimitive_octahedronNormal s).ne_zero ((isIntegralLattice_intCast 3).injective
      (by simpa using h0))
  let r : ToricRay ρ.toCone.1 := ⟨⟨ρ.toCone.1, PointedCone.IsFaceOf.refl _⟩, ρ.2⟩
  have hsal : (ρ.toCone.1 : ConvexCone ℝ (Fin 3 → ℝ)).Salient :=
    (octahedronNormalFan.isToricCone ρ.toCone.2).salient
  have heq : ρ.toCone.1 =
      PointedCone.hull ℝ {(Int.castAddHom ℝ).compLeft (Fin 3) (octahedronNormal s)} :=
    r.eq_hull_singleton hsal hsρ hs_ne
  exact ⟨s, Subtype.ext (Subtype.ext heq.symm)⟩

/-- Canonical bijection `(Fin 3 → Bool) ≃ octahedronNormalFan.Ray` matching each facet index
`s` to the ray generated by `octahedronNormal s`. -/
noncomputable def octahedronRayEquiv : (Fin 3 → Bool) ≃ octahedronNormalFan.Ray :=
  Equiv.ofBijective octahedronRay ⟨octahedronRay_injective, octahedronRay_surjective⟩

/-- Cone underlying `octahedronRayEquiv s`. -/
@[simp, grind =] theorem toCone_octahedronRayEquiv (s : Fin 3 → Bool) :
    (octahedronRayEquiv s).toCone.1 =
      PointedCone.hull ℝ {(Int.castAddHom ℝ).compLeft (Fin 3) (octahedronNormal s)} := by
  dsimp [octahedronRayEquiv, octahedronRay]; rfl

/-- Primitive lattice generator of `octahedronRayEquiv s`. -/
@[simp, grind =] theorem rayGenerator_octahedronRayEquiv (s : Fin 3 → Bool) :
    octahedronNormalFan.rayGenerator (octahedronRayEquiv s) = octahedronNormal s := by
  rw [Fan.rayGenerator_def]; symm
  refine (isPrimitiveGenerator_iff.2 ⟨?_, isPrimitive_octahedronNormal s⟩).eq_primitiveGenerator
    octahedronNormalFan.lattice (octahedronNormalFan.isToricCone (octahedronRayEquiv s).toCone.2)
  change (Int.castAddHom ℝ).compLeft (Fin 3) (octahedronNormal s) ∈
    ((octahedronRayEquiv s).toToricRay octahedronNormalFan
      (octahedronRayEquiv s).toCone le_rfl).toPointedCone
  rw [Fan.Ray.toPointedCone_toToricRay, toCone_octahedronRayEquiv]
  exact PointedCone.subset_hull rfl

/-- **Projectivity witness**: `octahedronNormalFan` admits a strictly upper convex integral
support function (`6 • min_{y ∈ P} ⟨y, ·⟩`), proving `ℙ_Δ` is a projective toric variety. -/
theorem exists_isStrictlyUpperConvex_octahedronNormalFan :
    ∃ ψ : octahedronNormalFan.SupportFunction, ψ.IsStrictlyUpperConvex := by
  classical
  let minVert : (Fin 3 → ℝ) → ℝ := fun v ↦ -max (|v 0|) (max (|v 1|) (|v 2|))
  have hle_vert (v : Fin 3 → ℝ) (p : Fin 3 × Bool) :
      minVert v ≤ octahedronVertex p.1 p.2 v := by
    rcases p with ⟨k, b⟩
    rw [octahedronVertex_apply]
    have habs : |v k| ≤ max (|v 0|) (max (|v 1|) (|v 2|)) := by
      fin_cases k
      · exact le_max_left _ _
      · exact le_max_of_le_right (le_max_left _ _)
      · exact le_max_of_le_right (le_max_right _ _)
    cases b
    · simp only [octaSgn_false, Int.cast_neg, Int.cast_one, neg_one_mul, minVert, neg_le_neg_iff]
      exact (le_abs_self _).trans habs
    · simp only [octaSgn_true, Int.cast_one, one_mul, minVert]
      exact (neg_le_neg habs).trans (neg_abs_le _)
  have hchar : ∀ (σ : PointedCone ℝ (Fin 3 → ℝ)) (_ : σ ∈ octahedronNormalFan.cones),
      ∃ m : (Fin 3 → ℤ) →+ ℤ,
        (∀ x ∈ σ, 6 * minVert x = octahedronNormalFan.lattice.realCharacter m x) ∧
        ∀ y : octahedronNormalFan.support,
          y.1 ∉ σ → 6 * minVert y.1 < octahedronNormalFan.lattice.realCharacter m y.1 := by
    intro σ hσ
    obtain ⟨x, hx, rfl⟩ := (mem_normalFan_cones (isIntegralLattice_intCast 3)
      isBounded_facetPolyhedron_octahedron exists_activeSet_octahedron_eq_empty).1 hσ
    have hxc : x ∈ convexHull ℝ
        (Set.range fun p : Fin 3 × Bool ↦ octahedronVertex p.1 p.2) := by
      simpa [octahedronVertices] using
        (convexHull_octahedronVertices_eq_facetPolyhedron ▸ hx :
          x ∈ convexHull ℝ octahedronVertices)
    rw [convexHull_range_eq_exists_affineCombination] at hxc
    obtain ⟨s_sub, w_sub, hw0_sub, hwsum_sub, hw_eq_sub⟩ := hxc
    let w : Fin 3 × Bool → ℝ := fun p ↦ if p ∈ s_sub then w_sub p else 0
    have hw0 (p : Fin 3 × Bool) : 0 ≤ w p := by
      dsimp [w]; split_ifs with hp
      · exact hw0_sub p hp
      · exact le_rfl
    have hwsum : ∑ p : Fin 3 × Bool, w p = 1 := by
      calc ∑ p : Fin 3 × Bool, w p
          = ∑ p ∈ s_sub, w_sub p := by simp [w, Finset.sum_ite_mem]
        _ = 1 := hwsum_sub
    have hw_eq : ∑ p : Fin 3 × Bool, w p • octahedronVertex p.1 p.2 = x := by
      calc ∑ p : Fin 3 × Bool, w p • octahedronVertex p.1 p.2
          = ∑ p ∈ s_sub, w_sub p • octahedronVertex p.1 p.2 := by
            simp [w, ite_smul, Finset.sum_ite_mem]
        _ = Finset.affineCombination ℝ s_sub
              (fun p : Fin 3 × Bool ↦ octahedronVertex p.1 p.2) w_sub :=
            (Finset.affineCombination_eq_linear_combination s_sub _ w_sub hwsum_sub).symm
        _ = x := hw_eq_sub
    let Sx : Finset (Fin 3 × Bool) := Finset.univ.filter fun p ↦ 0 < w p
    have hSx_ne : Sx.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
      have h0 : ∑ p : Fin 3 × Bool, w p = 0 := Finset.sum_eq_zero fun p _ ↦
        le_antisymm (not_lt.1 (hemp (Finset.mem_univ p))) (hw0 p)
      linarith
    have hx_eval (v : Fin 3 → ℝ) : x v = ∑ p ∈ Sx, w p * octahedronVertex p.1 p.2 v := by
      have h0 : x = ∑ p : Fin 3 × Bool, w p • octahedronVertex p.1 p.2 := hw_eq.symm
      rw [h0, sum_apply]
      simp_rw [smul_apply, smul_eq_mul]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp ↦ ?_).symm
      have hwp0 : w p = 0 := le_antisymm
        (not_lt.1 (by simpa [Sx] using hp)) (hw0 p)
      simp [hwp0]
    have hx_sum : ∑ p ∈ Sx, w p = 1 := by
      rw [← hwsum]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp ↦ ?_
      exact le_antisymm (not_lt.1 (by simpa [Sx] using hp)) (hw0 p)
    have hmin_of_mem {v : Fin 3 → ℝ}
        (hv : v ∈ activeNormalCone ((Int.castAddHom ℝ).compLeft (Fin 3))
          octahedronNormal octahedronSupport x) :
        ∀ p ∈ Sx, octahedronVertex p.1 p.2 v = minVert v := by
      have hxv_le : ∀ q : Fin 3 × Bool, x v ≤ octahedronVertex q.1 q.2 v := fun q ↦
        apply_le_of_mem_activeNormalCone
          (convexHull_octahedronVertices_eq_facetPolyhedron ▸
            subset_convexHull ℝ octahedronVertices ⟨q, rfl⟩) hv
      have hx_le_min : x v ≤ minVert v := by
        have hmin0 : x v ≤ octahedronVertex 0 true v := hxv_le (0, true)
        have hmin1 : x v ≤ octahedronVertex 0 false v := hxv_le (0, false)
        have hmin2 : x v ≤ octahedronVertex 1 true v := hxv_le (1, true)
        have hmin3 : x v ≤ octahedronVertex 1 false v := hxv_le (1, false)
        have hmin4 : x v ≤ octahedronVertex 2 true v := hxv_le (2, true)
        have hmin5 : x v ≤ octahedronVertex 2 false v := hxv_le (2, false)
        simp only [octahedronVertex_apply, octaSgn_true, octaSgn_false, Int.cast_one,
          Int.cast_neg, one_mul, neg_one_mul] at hmin0 hmin1 hmin2 hmin3 hmin4 hmin5
        simp only [minVert] at *
        have ha0 : |v 0| ≤ -x v := abs_le.2 ⟨by linarith, by linarith⟩
        have ha1 : |v 1| ≤ -x v := abs_le.2 ⟨by linarith, by linarith⟩
        have ha2 : |v 2| ≤ -x v := abs_le.2 ⟨by linarith, by linarith⟩
        linarith [max_le ha0 (max_le ha1 ha2)]
      have hdiff_sum : ∑ p ∈ Sx, w p * (octahedronVertex p.1 p.2 v - minVert v) = 0 := by
        have h1 : ∑ p ∈ Sx, w p * (octahedronVertex p.1 p.2 v - minVert v) =
            x v - minVert v := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hx_sum, one_mul, hx_eval]
        have h2 : minVert v ≤ x v := by
          calc minVert v = ∑ p ∈ Sx, w p * minVert v := by rw [← Finset.sum_mul, hx_sum, one_mul]
            _ ≤ ∑ p ∈ Sx, w p * octahedronVertex p.1 p.2 v := Finset.sum_le_sum fun p hp ↦
                mul_le_mul_of_nonneg_left (hle_vert v p) (hw0 p)
            _ = x v := (hx_eval v).symm
        linarith
      intro p hp
      have hterm0 : w p * (octahedronVertex p.1 p.2 v - minVert v) = 0 :=
        Finset.sum_eq_zero_iff_of_nonneg (fun q _ ↦ mul_nonneg (hw0 q)
          (sub_nonneg.2 (hle_vert v q))) |>.1 hdiff_sum p hp
      have hwp_pos : 0 < w p := (Finset.mem_filter.1 hp).2
      exact sub_eq_zero.1 ((mul_eq_zero.1 hterm0).resolve_left hwp_pos.ne')
    by_cases hbot : activeNormalCone ((Int.castAddHom ℝ).compLeft (Fin 3))
        octahedronNormal octahedronSupport x = ⊥
    · refine ⟨0, fun v hv ↦ ?_, fun y hy ↦ ?_⟩
      · rw [hbot, Submodule.mem_bot] at hv; subst hv; simp [minVert]
      · have hy0 : y.1 ≠ 0 := fun h0 ↦ hy (by rw [hbot]; exact h0 ▸ Submodule.zero_mem _)
        have hmax_pos : 0 < max (|y.1 0|) (max (|y.1 1|) (|y.1 2|)) := by
          by_contra hle; push Not at hle
          have h0 : y.1 0 = 0 := abs_nonpos_iff.1 ((le_max_left _ _).trans hle)
          have h1 : y.1 1 = 0 := abs_nonpos_iff.1
            ((le_max_left _ _).trans ((le_max_right _ _).trans hle))
          have h2 : y.1 2 = 0 := abs_nonpos_iff.1
            ((le_max_right _ _).trans ((le_max_right _ _).trans hle))
          exact hy0 (funext fun k ↦ by fin_cases k <;> assumption)
        simp only [map_zero, LinearMap.zero_apply, minVert]; linarith
    · have hex_ne0 : ∃ v₀ ∈ activeNormalCone ((Int.castAddHom ℝ).compLeft (Fin 3))
          octahedronNormal octahedronSupport x, v₀ ≠ 0 := by
        by_contra hall; push Not at hall
        exact hbot (le_antisymm (fun v hv ↦ by simp [hall v hv]) bot_le)
      obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := hex_ne0
      let S : Finset (Fin 3 × Bool) := Finset.univ.filter fun p ↦
        ∀ v ∈ activeNormalCone ((Int.castAddHom ℝ).compLeft (Fin 3))
          octahedronNormal octahedronSupport x, octahedronVertex p.1 p.2 v = minVert v
      have hSx_sub : Sx ⊆ S := fun p hp ↦ Finset.mem_filter.2 ⟨Finset.mem_univ p,
        fun v hv ↦ hmin_of_mem hv p hp⟩
      have hS_ne : S.Nonempty := hSx_ne.mono hSx_sub
      have hmax0_pos : 0 < max (|v₀ 0|) (max (|v₀ 1|) (|v₀ 2|)) := by
        by_contra hle; push Not at hle
        exact hv₀_ne (funext fun k ↦ by
          fin_cases k
          · exact abs_nonpos_iff.1 ((le_max_left _ _).trans hle)
          · exact abs_nonpos_iff.1 ((le_max_left _ _).trans ((le_max_right _ _).trans hle))
          · exact abs_nonpos_iff.1 ((le_max_right _ _).trans ((le_max_right _ _).trans hle)))
      have hS_inj : ∀ k : Fin 3, ¬ ((k, true) ∈ S ∧ (k, false) ∈ S) := by
        rintro k ⟨ht, hf⟩
        have h1 := (Finset.mem_filter.1 ht).2 v₀ hv₀_mem
        have h2 := (Finset.mem_filter.1 hf).2 v₀ hv₀_mem
        simp only [octahedronVertex_apply, octaSgn_true, octaSgn_false, Int.cast_one, Int.cast_neg,
          one_mul, neg_one_mul, minVert] at h1 h2
        linarith
      have hS_card_le : S.card ≤ 3 := by
        have hinj : Set.InjOn Prod.fst (S : Set (Fin 3 × Bool)) := by
          intro ⟨k₁, b₁⟩ h1 ⟨k₂, b₂⟩ h2 hfst
          dsimp at hfst; subst hfst
          cases b₁ <;> cases b₂
          · rfl
          · exact absurd ⟨Finset.mem_coe.1 h2, Finset.mem_coe.1 h1⟩ (hS_inj k₁)
          · exact absurd ⟨Finset.mem_coe.1 h1, Finset.mem_coe.1 h2⟩ (hS_inj k₁)
          · rfl
        simpa using Finset.card_le_card_of_injOn Prod.fst
          (fun _ _ ↦ Finset.mem_univ _) hinj
      have hS_card_pos : 0 < S.card := hS_ne.card_pos
      have hdiv : ((6 : ℕ) / S.card) * S.card = 6 := by
        have hc1 : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
        rcases hc1 with h | h | h <;> simp [h]
      let c : ℕ := 6 / S.card
      have hc_nat : 0 < c := Nat.div_pos (by omega) hS_card_pos
      have hc_pos : 0 < (c : ℝ) := by exact_mod_cast hc_nat
      have hc_mul : (c : ℝ) * (S.card : ℝ) = 6 := by exact_mod_cast hdiv
      let m : (Fin 3 → ℤ) →+ ℤ :=
        { toFun := fun v ↦ (c : ℤ) * ∑ p ∈ S, octaSgn p.2 * v p.1
          map_zero' := by simp
          map_add' := fun u v ↦ by
            simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib] }
      have hm_real (v : Fin 3 → ℝ) :
          octahedronNormalFan.lattice.realCharacter m v =
            (c : ℝ) * ∑ p ∈ S, octahedronVertex p.1 p.2 v := by
        have hv : v = ∑ k : Fin 3, v k • Pi.single k (1 : ℝ) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        have heq : octahedronNormalFan.lattice.realCharacter m v =
            ∑ k : Fin 3, v k * octahedronNormalFan.lattice.realCharacter m
              ((Int.castAddHom ℝ).compLeft (Fin 3) (Pi.single k 1)) := by
          conv_lhs => rw [hv, map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_smul, smul_eq_mul]
          exact congrArg (v k * ·)
            (congrArg (octahedronNormalFan.lattice.realCharacter m)
              (by ext j; simp [Pi.single_apply]))
        rw [heq]
        have hlat (k : Fin 3) : octahedronNormalFan.lattice.realCharacter m
            ((Int.castAddHom ℝ).compLeft (Fin 3) (Pi.single k 1)) =
            (m (Pi.single k 1) : ℝ) :=
          octahedronNormalFan.lattice.realCharacter_apply m (Pi.single k 1)
        simp_rw [hlat]
        have hsum_m : ∀ k : Fin 3, (m (Pi.single k 1) : ℝ) =
            (c : ℝ) * ∑ p ∈ S, (octaSgn p.2 : ℝ) * (if p.1 = k then 1 else 0) := by
          intro k
          simp only [m, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.single_apply, Int.cast_mul,
            Int.cast_natCast, Int.cast_sum]
          congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
          by_cases hp : p.1 = k <;> simp [hp]
        simp_rw [hsum_m, Finset.mul_sum]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, octahedronVertex_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hs : (∑ k : Fin 3, v k * ((c : ℝ) * ((octaSgn p.2 : ℝ) *
            if p.1 = k then (1 : ℝ) else 0))) =
            (c : ℝ) * ((octaSgn p.2 : ℝ) * v p.1) := by
          rw [Finset.sum_eq_single p.1 (fun k _ hkp ↦ by simp [hkp.symm])
            (fun h ↦ absurd (Finset.mem_univ p.1) h)]
          simp only [↓reduceIte, mul_one]; ring
        exact hs
      refine ⟨m, fun v hv ↦ ?_, fun y hy ↦ ?_⟩
      · rw [hm_real]
        have hsum : ∑ p ∈ S, octahedronVertex p.1 p.2 v = (S.card : ℝ) * minVert v := by
          calc ∑ p ∈ S, octahedronVertex p.1 p.2 v
              = ∑ _p ∈ S, minVert v :=
                Finset.sum_congr rfl fun p hp ↦ (Finset.mem_filter.1 hp).2 v hv
            _ = (S.card : ℝ) * minVert v := by simp [nsmul_eq_mul]
        rw [hsum, ← mul_assoc, hc_mul]
      · rw [hm_real]
        have hnot : ¬ ∀ p ∈ S, octahedronVertex p.1 p.2 y.1 = minVert y.1 := by
          intro hall
          have hy_mem : y.1 ∈ activeNormalCone ((Int.castAddHom ℝ).compLeft (Fin 3))
              octahedronNormal octahedronSupport x := by
            rw [mem_activeNormalCone_iff_forall_le hx]
            intro z hz
            have hyx : x y.1 = minVert y.1 := by
              rw [hx_eval]
              calc ∑ p ∈ Sx, w p * octahedronVertex p.1 p.2 y.1
                  = ∑ p ∈ Sx, w p * minVert y.1 := Finset.sum_congr rfl fun p hp ↦ by
                    rw [hall p (hSx_sub hp)]
                _ = minVert y.1 := by rw [← Finset.sum_mul, hx_sum, one_mul]
            have hzc : z ∈ convexHull ℝ octahedronVertices :=
              convexHull_octahedronVertices_eq_facetPolyhedron ▸ hz
            have hmin_z : minVert y.1 ≤ z y.1 := by
              change z ∈ {u : StrongDual ℝ (Fin 3 → ℝ) | minVert y.1 ≤ u y.1}
              refine convexHull_min (fun _ hq ↦ ?_) ?_ hzc
              · rcases hq with ⟨p, rfl⟩; exact hle_vert y.1 p
              · intro u₁ hu₁ u₂ hu₂ a b ha hb hab
                simp only [Set.mem_ofPred_eq, add_apply, smul_apply, smul_eq_mul] at hu₁ hu₂ ⊢
                calc minVert y.1 = a * minVert y.1 + b * minVert y.1 := by
                      rw [← add_mul, hab, one_mul]
                  _ ≤ a * u₁ y.1 + b * u₂ y.1 :=
                      add_le_add (mul_le_mul_of_nonneg_left hu₁ ha)
                        (mul_le_mul_of_nonneg_left hu₂ hb)
            linarith
          exact hy hy_mem
        push Not at hnot
        obtain ⟨p₀, hp₀, hp₀_ne⟩ := hnot
        have hp₀_lt : minVert y.1 < octahedronVertex p₀.1 p₀.2 y.1 :=
          (hle_vert y.1 p₀).lt_of_ne hp₀_ne.symm
        have hsum_lt : (S.card : ℝ) * minVert y.1 < ∑ p ∈ S, octahedronVertex p.1 p.2 y.1 := by
          rw [show (S.card : ℝ) * minVert y.1 = ∑ _p ∈ S, minVert y.1 by simp [nsmul_eq_mul]]
          exact Finset.sum_lt_sum (fun p _ ↦ hle_vert y.1 p) ⟨p₀, hp₀, hp₀_lt⟩
        calc 6 * minVert y.1 = (c : ℝ) * ((S.card : ℝ) * minVert y.1) := by rw [← mul_assoc, hc_mul]
          _ < (c : ℝ) * ∑ p ∈ S, octahedronVertex p.1 p.2 y.1 :=
            mul_lt_mul_of_pos_left hsum_lt hc_pos
  refine ⟨⟨fun y ↦ 6 * minVert y.1, fun σ hσ ↦ (hchar σ hσ).imp fun m hm ↦ hm.1⟩, ?_⟩
  rw [Fan.SupportFunction.isStrictlyUpperConvex_iff]
  exact hchar

/-! ### 3. Failure of Orbifold Simpliciality and Cox Quotient Injectivity -/

/-- The octahedron toric threefold is **not** an orbifold: the maximal normal cone at vertex `e₀`
has `4` rays in `ℝ³`, so `octahedronNormalFan` is not simplicial. -/
theorem not_isSimplicial_octahedronNormalFan : ¬ octahedronNormalFan.IsSimplicial := by
  intro hsim
  let e₀ : StrongDual ℝ (Fin 3 → ℝ) := octahedronVertex 0 true
  have he₀_mem : e₀ ∈ facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 3))
      octahedronNormal octahedronSupport :=
    convexHull_octahedronVertices_eq_facetPolyhedron ▸
      subset_convexHull ℝ octahedronVertices ⟨(0, true), rfl⟩
  let σ₀ := activeNormalCone ((Int.castAddHom ℝ).compLeft (Fin 3))
    octahedronNormal octahedronSupport e₀
  have hσ₀_mem : σ₀ ∈ octahedronNormalFan.cones :=
    (mem_normalFan_cones (isIntegralLattice_intCast 3) isBounded_facetPolyhedron_octahedron
      exists_activeSet_octahedron_eq_empty).2 ⟨e₀, he₀_mem, rfl⟩
  have hσ₀_sim : IsSimplicialCone ((Int.castAddHom ℝ).compLeft (Fin 3)) σ₀ :=
    (Fan.isSimplicial_iff.1 hsim) σ₀ hσ₀_mem
  let mkS : Bool × Bool → Fin 3 → Bool := fun (b₁, b₂) k ↦ match k with
    | 0 => true | 1 => b₁ | 2 => b₂
  have hmkS_inj : Function.Injective mkS := by
    intro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h
    have h1 : a₁ = b₁ := congrFun h 1
    have h2 : a₂ = b₂ := congrFun h 2
    simp [h1, h2]
  have hmem_act (p : Bool × Bool) : mkS p ∈ activeSet (facetPairing
      ((Int.castAddHom ℝ).compLeft (Fin 3)) octahedronNormal) octahedronSupport e₀ := by
    rw [mem_activeSet, facetPairing_apply, apply_octahedronNormal]
    simp [e₀, octahedronSupport, Fin.sum_univ_three, mkS]
  have hle_σ₀ (p : Bool × Bool) :
      (octahedronRayEquiv (mkS p)).toCone ≤ ⟨σ₀, hσ₀_mem⟩ := by
    change PointedCone.hull ℝ
        {(Int.castAddHom ℝ).compLeft (Fin 3) (octahedronNormal (mkS p))} ≤ σ₀
    dsimp only [σ₀]
    rw [Submodule.span_le, activeNormalCone_def, facetNormalCone_def]
    rintro _ rfl
    exact PointedCone.subset_hull ⟨mkS p, hmem_act p, rfl⟩
  let toRay : Bool × Bool → ToricRay σ₀ := fun p ↦
    (octahedronRayEquiv (mkS p)).toToricRay octahedronNormalFan ⟨σ₀, hσ₀_mem⟩ (hle_σ₀ p)
  have htoRay_inj : Function.Injective toRay := by
    intro p₁ p₂ hp
    have hcone : (octahedronRayEquiv (mkS p₁)).toCone.1 =
        (octahedronRayEquiv (mkS p₂)).toCone.1 := by
      have hp' := congrArg ToricRay.toPointedCone hp
      simpa [toRay, Fan.Ray.toPointedCone_toToricRay] using hp'
    exact hmkS_inj (octahedronRayEquiv.injective (Subtype.ext (Subtype.ext hcone)))
  have h4_le : 4 ≤ Nat.card (ToricRay σ₀) := by
    have _ := ToricRay.finite_of_fg (octahedronNormalFan.isToricCone hσ₀_mem).fg
    let _ := Fintype.ofFinite (ToricRay σ₀)
    have hcard : Fintype.card (Bool × Bool) = 4 := by decide
    rw [Nat.card_eq_fintype_card, ← hcard]
    exact Fintype.card_le_of_injective toRay htoRay_inj
  have hfin : Nat.card (ToricRay σ₀) ≤ 3 := by
    rw [← hσ₀_sim.finrank_span]
    exact (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ (n := 3))
  omega

/-- Negative Cox quotient witness: for `octahedronNormalFan`, `coxQuotientToComplexPoint` is
surjective onto complex scheme points, yet fails to be injective because the fan is not
simplicial. -/
theorem surjective_and_not_injective_coxQuotient_octahedron :
    Function.Surjective (octahedronNormalFan.coxQuotientToComplexPoint
        hasSpanningRays_octahedronNormalFan) ∧
      ¬ Function.Injective (octahedronNormalFan.coxQuotientToComplexPoint
        hasSpanningRays_octahedronNormalFan) := by
  have hsurj := octahedronNormalFan.surjective_coxQuotientToComplexPoint
    hasSpanningRays_octahedronNormalFan
  refine ⟨hsurj, fun hinj ↦ not_isSimplicial_octahedronNormalFan ?_⟩
  exact (octahedronNormalFan.bijective_coxQuotientToComplexPoint_iff_isSimplicial
    hasSpanningRays_octahedronNormalFan).1 ⟨hinj, hsurj⟩

/-! ### 4. Weil Divisor Class Group `Cl(ℙ_Δ) ≃+ ℤ⁵ × ZMod 2 × ZMod 2` -/

private noncomputable def octaR (b₀ b₁ b₂ : Bool) : octahedronNormalFan.Ray :=
  octahedronRayEquiv ![b₀, b₁, b₂]

private lemma octaR_inj {a₀ a₁ a₂ b₀ b₁ b₂ : Bool}
    (h : octaR a₀ a₁ a₂ = octaR b₀ b₁ b₂) : a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ := by
  have hvec := octahedronRayEquiv.injective h
  exact ⟨by simpa using congrFun hvec 0, by simpa using congrFun hvec 1,
    by simpa using congrFun hvec 2⟩

private lemma octahedronNormal_vec (b₀ b₁ b₂ : Bool) :
    octahedronNormal ![b₀, b₁, b₂] =
      ![-octaSgn b₀, -octaSgn b₁, -octaSgn b₂] := by
  ext k; fin_cases k <;> rfl

private noncomputable def octahedronClassHom :
    (octahedronNormalFan.Ray →₀ ℤ) →+ (Fin 5 → ℤ) × ZMod 2 × ZMod 2 where
  toFun D :=
    (![D (octaR false false false) + D (octaR true true true),
       D (octaR true false false) + D (octaR false true true),
       D (octaR false true false) + D (octaR true false true),
       D (octaR false false true) + D (octaR true true false),
       D (octaR false false false) - D (octaR true false false) -
         D (octaR false true false) + D (octaR true true false)],
      (((D (octaR false false false) - D (octaR true false false) : ℤ) : ZMod 2),
       ((D (octaR false false false) - D (octaR false true false) : ℤ) : ZMod 2)))
  map_zero' := by ext k <;> [fin_cases k <;> simp; simp; simp]
  map_add' D₁ D₂ := by
    ext k
    · fin_cases k <;> (simp only [Finsupp.coe_add, Pi.add_apply, Prod.fst_add]; dsimp; ring)
    · simp only [Finsupp.coe_add, Pi.add_apply, Prod.snd_add, Prod.fst_add, Int.cast_add,
        Int.cast_sub]
      ring
    · simp only [Finsupp.coe_add, Pi.add_apply, Prod.snd_add, Int.cast_add, Int.cast_sub]
      ring

/-- Class-group isomorphism `Cl(ℙ_Δ) ≃+ ℤ⁵ × ZMod 2 × ZMod 2` for the octahedron toric
threefold `octahedronNormalFan`. -/
noncomputable def octahedronClassGroupEquiv :
    octahedronNormalFan.ToricClassGroup ≃+ (Fin 5 → ℤ) × ZMod 2 × ZMod 2 :=
  AddEquiv.ofBijective
    (octahedronNormalFan.liftToricClassGroup octahedronClassHom fun m ↦ by
      have hm_eval (b₀ b₁ b₂ : Bool) :
          m (octahedronNormal ![b₀, b₁, b₂]) =
            (-octaSgn b₀) * m (Pi.single 0 1) + (-octaSgn b₁) * m (Pi.single 1 1) +
              (-octaSgn b₂) * m (Pi.single 2 1) := by
        have hv : octahedronNormal ![b₀, b₁, b₂] =
            (-octaSgn b₀) • Pi.single 0 (1 : ℤ) + (-octaSgn b₁) • Pi.single 1 (1 : ℤ) +
              (-octaSgn b₂) • Pi.single 2 (1 : ℤ) := by
          ext k; fin_cases k <;> simp [octahedronNormal_apply]
        rw [hv, map_add, map_add, map_zsmul, map_zsmul, map_zsmul]
        simp only [zsmul_eq_mul, Int.cast_id]
      simp only [octahedronClassHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        Fan.principalDivisorHom_apply, octaR, rayGenerator_octahedronRayEquiv, hm_eval]
      have hz : (2 : ZMod 2) = 0 := by decide
      ext k
      · fin_cases k <;> (dsimp; simp only [octaSgn_false, octaSgn_true]; ring)
      · have hmod : ((1 * m (Pi.single 0 1) + 1 * m (Pi.single 1 1) +
            1 * m (Pi.single 2 1) - (-1 * m (Pi.single 0 1) + 1 * m (Pi.single 1 1) +
              1 * m (Pi.single 2 1)) : ℤ) : ZMod 2) = (2 : ZMod 2) * m (Pi.single 0 1) := by
          push_cast; ring
        dsimp [octaSgn] at hmod ⊢; rw [hmod, hz, zero_mul]
      · have hmod : ((1 * m (Pi.single 0 1) + 1 * m (Pi.single 1 1) +
            1 * m (Pi.single 2 1) - (1 * m (Pi.single 0 1) + -1 * m (Pi.single 1 1) +
              1 * m (Pi.single 2 1)) : ℤ) : ZMod 2) = (2 : ZMod 2) * m (Pi.single 1 1) := by
          push_cast; ring
        dsimp [octaSgn] at hmod ⊢; rw [hmod, hz, zero_mul])
    ⟨by
      rw [injective_iff_map_eq_zero]; intro c hc
      obtain ⟨D, rfl⟩ := octahedronNormalFan.toToricClassGroup_surjective c
      rw [Fan.liftToricClassGroup_toToricClassGroup] at hc
      have h0 : D (octaR false false false) + D (octaR true true true) = 0 :=
        congrFun (congrArg Prod.fst hc) 0
      have h1 : D (octaR true false false) + D (octaR false true true) = 0 :=
        congrFun (congrArg Prod.fst hc) 1
      have h2 : D (octaR false true false) + D (octaR true false true) = 0 :=
        congrFun (congrArg Prod.fst hc) 2
      have h3 : D (octaR false false true) + D (octaR true true false) = 0 :=
        congrFun (congrArg Prod.fst hc) 3
      have h4 : D (octaR false false false) - D (octaR true false false) -
          D (octaR false true false) + D (octaR true true false) = 0 :=
        congrFun (congrArg Prod.fst hc) 4
      have hmod0 : ((D (octaR false false false) - D (octaR true false false) : ℤ) :
          ZMod 2) = 0 := congrArg (Prod.fst ∘ Prod.snd) hc
      have hmod1 : ((D (octaR false false false) - D (octaR false true false) : ℤ) :
          ZMod 2) = 0 := congrArg (Prod.snd ∘ Prod.snd) hc
      obtain ⟨q₀, hq₀⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hmod0
      obtain ⟨q₁, hq₁⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hmod1
      norm_num at hq₀ hq₁
      let m : (Fin 3 → ℤ) →+ ℤ :=
        { toFun := fun v ↦ v 0 * q₀ + v 1 * q₁ +
            v 2 * (D (octaR false false false) - q₀ - q₁)
          map_zero' := by simp
          map_add' := fun _ _ ↦ by simp; ring }
      rw [Fan.toToricClassGroup_eq_zero_iff]
      refine ⟨m, Finsupp.ext fun ρ ↦ ?_⟩
      obtain ⟨s, rfl⟩ := octahedronRayEquiv.surjective ρ
      rw [Fan.principalDivisorHom_apply, rayGenerator_octahedronRayEquiv]
      have hs_eq : s = ![s 0, s 1, s 2] := by ext k; fin_cases k <;> rfl
      have hEval (b₀ b₁ b₂ : Bool) :
          octahedronNormal ![b₀, b₁, b₂] 0 * q₀ +
            octahedronNormal ![b₀, b₁, b₂] 1 * q₁ +
            octahedronNormal ![b₀, b₁, b₂] 2 * (D (octaR false false false) - q₀ - q₁) =
            D (octaR b₀ b₁ b₂) := by
        cases b₀ <;> cases b₁ <;> cases b₂ <;> simp [octahedronNormal_apply] <;> linarith
      calc m (octahedronNormal s)
          = m (octahedronNormal ![s 0, s 1, s 2]) := by rw [← hs_eq]
        _ = D (octaR (s 0) (s 1) (s 2)) := hEval (s 0) (s 1) (s 2)
        _ = D (octahedronRayEquiv s) := by rw [octaR, ← hs_eq],
    fun ⟨v, t₁, t₂⟩ ↦ by
      let d₀ : ℤ := 0
      let d₇ : ℤ := v 0
      let d₁ : ℤ := -(t₁.val : ℤ)
      let d₄ : ℤ := v 1 + (t₁.val : ℤ)
      let d₂ : ℤ := -(t₂.val : ℤ)
      let d₅ : ℤ := v 2 + (t₂.val : ℤ)
      let d₆ : ℤ := v 4 - (t₁.val : ℤ) - (t₂.val : ℤ)
      let d₃ : ℤ := v 3 - v 4 + (t₁.val : ℤ) + (t₂.val : ℤ)
      let fD : octahedronNormalFan.Ray → ℤ := fun ρ ↦
        let s := octahedronRayEquiv.symm ρ
        match s 0, s 1, s 2 with
        | false, false, false => d₀
        | true,  true,  true  => d₇
        | true,  false, false => d₁
        | false, true,  true  => d₄
        | false, true,  false => d₂
        | true,  false, true  => d₅
        | false, false, true  => d₃
        | true,  true,  false => d₆
      let D : octahedronNormalFan.Ray →₀ ℤ := Finsupp.equivFunOnFinite.symm fD
      have hEval (b₀ b₁ b₂ : Bool) : D (octaR b₀ b₁ b₂) = match b₀, b₁, b₂ with
        | false, false, false => d₀
        | true,  true,  true  => d₇
        | true,  false, false => d₁
        | false, true,  true  => d₄
        | false, true,  false => d₂
        | true,  false, true  => d₅
        | false, false, true  => d₃
        | true,  true,  false => d₆ := by
        simp [D, fD, octaR]
      refine ⟨octahedronNormalFan.toToricClassGroup D, ?_⟩
      rw [Fan.liftToricClassGroup_toToricClassGroup]
      dsimp only [octahedronClassHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      simp only [hEval]
      ext k
      · fin_cases k <;> dsimp [d₀, d₁, d₂, d₃, d₄, d₅, d₆, d₇] <;> ring
      · dsimp [d₀, d₁]; simp
      · dsimp [d₀, d₂]; simp⟩

end OctahedronThreefold

end Papers.arxiv_1904_12229
