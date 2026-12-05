module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoran Zhu, "The k-aggregation Closure for Covering Sets", arXiv:1911.12943v4,
https://arxiv.org/abs/1911.12943. Original paper copyright (c) 2019 the author, licensed under CC
BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_1911_12943.ConicalConvergence
public import Papers.arxiv_1911_12943.CuttingPlaneClosure

import Mathlib.Tactic.Positivity

/-!
# Finitely-Irredundant Inequalities and Extreme-Ray Characterization

This module formalizes finitely-irredundant inequalities (FIIs) for convex sets in $\mathbb{R}^n$,
their separation from facet-defining inequalities on curved planar examples, the repaired
characterization of FIIs of a cutting-plane closure via nonzero extreme ray generators of
`closedConicHull Ω`, the resulting FII-finiteness polyhedrality criterion, and the characterization
of extreme rays of `closedConicHull Ω` via `Ω` and conically convergent sequences in `Ω`.

## Main declarations

- `Papers.arxiv_1911_12943.SameRayIneq`, `Papers.arxiv_1911_12943.IsFII`,
  `Papers.arxiv_1911_12943.sameRayIneq_iff_ray_eq`, `Papers.arxiv_1911_12943.IsFII.ne_zero_left`,
  `Papers.arxiv_1911_12943.isFII_smul_iff`: positive ray equivalence and
  finitely-irredundant inequalities with definitional and scaling APIs.
- `Papers.arxiv_1911_12943.twoDiskSet`, `Papers.arxiv_1911_12943.convex_twoDiskSet`,
  `Papers.arxiv_1911_12943.interior_twoDiskSet_nonempty`,
  `Papers.arxiv_1911_12943.isFacetDefining_twoDiskSet_top`,
  `Papers.arxiv_1911_12943.not_isFII_twoDiskSet_top`: two-disk intersection example with a
  facet-defining inequality that is not finitely-irredundant.
- `Papers.arxiv_1911_12943.semicircleSet`, `Papers.arxiv_1911_12943.convex_semicircleSet`,
  `Papers.arxiv_1911_12943.interior_semicircleSet_nonempty`,
  `Papers.arxiv_1911_12943.not_isFacetDefining_semicircleSet_right`,
  `Papers.arxiv_1911_12943.isFII_semicircleSet_right`: upper semicircle example with a
  finitely-irredundant inequality that is not facet-defining.
- `Papers.arxiv_1911_12943.erratum_lemma2_counterexample`,
  `Papers.arxiv_1911_12943.isFII_cuttingPlaneClosure_iff_ne_zero_and_isExtremeRayGen`,
  `Papers.arxiv_1911_12943.isFII_cuttingPlaneClosure_iff_isExtremeRayGen`,
  `Papers.arxiv_1911_12943.fiiRays`,
  `Papers.arxiv_1911_12943.isConvexPolyhedron_cuttingPlaneClosure_iff_finite_fiiRays`:
  counterexample for the omitted $\alpha \neq 0$ condition in the excluded FII draft lemma,
  repaired FII–extreme-ray equivalence, and polyhedrality via finiteness of FII rays.
- `Papers.arxiv_1911_12943.extremeRayGen_mem_or_exists_conicallyConverges`,
  `Papers.arxiv_1911_12943.extremeRayGen_mem_or_exists_conicallyConverges_of_isSalient`,
  `Papers.arxiv_1911_12943.extremeRayGen_mem_or_exists_conicallyConverges_of_interior_nonempty`:
  extreme-ray characterization via conical convergence (general `v4` projected version and
  pointed/full-dimensional specializations).

## Source correspondence

Read against `elsarticle_closure.tex` (`arXiv:1911.12943v4`):
- **Active v4 Lemma 3** (`\label{lem: main}`, lines 579–582, 608–634):
  `extremeRayGen_mem_or_exists_conicallyConverges` (for general `Ω` via orthogonal projection onto
  `(linealitySpace (closedConicHull Ω))ᗮ`), plus salient specialization
  `extremeRayGen_mem_or_exists_conicallyConverges_of_isSalient` and full-dimensional specialization
  `extremeRayGen_mem_or_exists_conicallyConverges_of_interior_nonempty`.
- **Excluded pre-v4 FII draft subsection** (`\iffalse ... \fi` block, lines 435–559, omitted
  from the compiled `v4` manuscript and distinct from active `v4` Lemma 2 `\label{lem:
  cone_direct_sum}`): `SameRayIneq` & `IsFII` (`\label{eq: not subset}`), `twoDiskSet`
  (`\label{exam: 1}`), `semicircleSet` (`\label{exam: 2}`), and the FII–extreme-ray results
  (`erratum_lemma2_counterexample`, `isFII_cuttingPlaneClosure_iff_ne_zero_and_isExtremeRayGen`,
  `isConvexPolyhedron_cuttingPlaneClosure_iff_finite_fiiRays`) for draft
  `\label{lem: FI and extreme ray}` (where `(0, 1) ∈ Ω` yields trivial `0 ⬝ᵥ x ≤ 1`, requiring
  `α ≠ 0`).
-/

public section

open Set Filter Topology

namespace Papers.arxiv_1911_12943

/-! ### Section 1: Positive ray equivalence and finitely-irredundant inequalities -/

section FinitelyIrredundantDefs

variable {n : ℕ}

/-- Two inequality pairs `p, q : (Fin n → ℝ) × ℝ` represent the same ray up to positive scaling if
`p = c • q` for some `0 < c`. -/
@[expose] def SameRayIneq (p q : (Fin n → ℝ) × ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ p = c • q

/-- Definitional equality for `SameRayIneq`. -/
lemma sameRayIneq_def (p q : (Fin n → ℝ) × ℝ) :
    SameRayIneq p q = ∃ c : ℝ, 0 < c ∧ p = c • q := rfl

/-- Characterization of `SameRayIneq`: `p = c • q` for some strictly positive scalar `c`. -/
@[simp, grind =]
lemma sameRayIneq_iff {p q : (Fin n → ℝ) × ℝ} :
    SameRayIneq p q ↔ ∃ c : ℝ, 0 < c ∧ p = c • q := .rfl

/-- `SameRayIneq` is reflexive. -/
theorem SameRayIneq.refl (p : (Fin n → ℝ) × ℝ) : SameRayIneq p p :=
  ⟨1, zero_lt_one, (one_smul ℝ p).symm⟩

/-- `SameRayIneq` is symmetric. -/
theorem SameRayIneq.symm {p q : (Fin n → ℝ) × ℝ} (h : SameRayIneq p q) : SameRayIneq q p := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c⁻¹, inv_pos.mpr hc, (inv_smul_smul₀ hc.ne' q).symm⟩

/-- `SameRayIneq` is transitive. -/
theorem SameRayIneq.trans {p q r : (Fin n → ℝ) × ℝ}
    (hpq : SameRayIneq p q) (hqr : SameRayIneq q r) : SameRayIneq p r := by
  obtain ⟨c₁, hc₁, rfl⟩ := hpq
  obtain ⟨c₂, hc₂, rfl⟩ := hqr
  exact ⟨c₁ * c₂, mul_pos hc₁ hc₂, smul_smul c₁ c₂ r⟩

/-- For a nonzero inequality pair `p`, `SameRayIneq p q` holds if and only if `p` and `q`
generate the same pointed cone ray. -/
theorem sameRayIneq_iff_ray_eq {p q : (Fin n → ℝ) × ℝ} (hp : p ≠ 0) :
    SameRayIneq p q ↔ (ℝ ∙₊ p : PointedCone ℝ ((Fin n → ℝ) × ℝ)) = ℝ ∙₊ q := by
  rw [sameRayIneq_iff, ray_eq_ray_iff_exists_pos_smul hp]

/-- An inequality `α ⬝ᵥ x ≤ β` is a *finitely-irredundant inequality* (FII) of `S ⊆ Fin n → ℝ`
if it is valid for `S` and no finite collection of valid inequalities for `S` outside the ray of
`(α, β)` has half-space intersection contained in `{x | α ⬝ᵥ x ≤ β}`. -/
@[expose] def IsFII (S : Set (Fin n → ℝ)) (α : Fin n → ℝ) (β : ℝ) : Prop :=
  IsValidInequality S α β ∧
    ∀ (k : ℕ) (ineqs : Fin k → (Fin n → ℝ) × ℝ),
      (∀ i, IsValidInequality S (ineqs i).1 (ineqs i).2 ∧ ¬ SameRayIneq (ineqs i) (α, β)) →
      ¬ (⋂ i, {x : Fin n → ℝ | (ineqs i).1 ⬝ᵥ x ≤ (ineqs i).2}) ⊆
          {x : Fin n → ℝ | α ⬝ᵥ x ≤ β}

/-- Definitional equality for `IsFII`. -/
lemma isFII_def (S : Set (Fin n → ℝ)) (α : Fin n → ℝ) (β : ℝ) :
    IsFII S α β =
      (IsValidInequality S α β ∧
        ∀ (k : ℕ) (ineqs : Fin k → (Fin n → ℝ) × ℝ),
          (∀ i, IsValidInequality S (ineqs i).1 (ineqs i).2 ∧ ¬ SameRayIneq (ineqs i) (α, β)) →
          ¬ (⋂ i, {x : Fin n → ℝ | (ineqs i).1 ⬝ᵥ x ≤ (ineqs i).2}) ⊆
              {x : Fin n → ℝ | α ⬝ᵥ x ≤ β}) := rfl

/-- Characterization of `IsFII`. -/
@[simp, grind =]
lemma isFII_iff {S : Set (Fin n → ℝ)} {α : Fin n → ℝ} {β : ℝ} :
    IsFII S α β ↔
      IsValidInequality S α β ∧
        ∀ (k : ℕ) (ineqs : Fin k → (Fin n → ℝ) × ℝ),
          (∀ i, IsValidInequality S (ineqs i).1 (ineqs i).2 ∧ ¬ SameRayIneq (ineqs i) (α, β)) →
          ¬ (⋂ i, {x : Fin n → ℝ | (ineqs i).1 ⬝ᵥ x ≤ (ineqs i).2}) ⊆
              {x : Fin n → ℝ | α ⬝ᵥ x ≤ β} := .rfl

/-- Every finitely-irredundant inequality of `S` is valid for `S`. -/
theorem IsFII.isValidInequality {S : Set (Fin n → ℝ)} {α : Fin n → ℝ} {β : ℝ}
    (h : IsFII S α β) : IsValidInequality S α β := h.1

/-- If `0 ⬝ᵥ x ≤ β` is finitely-irredundant for `S`, then `β < 0` (witnessed by the empty
collection of inequalities). -/
theorem IsFII.lt_zero_of_zero_left {S : Set (Fin n → ℝ)} {β : ℝ} (h : IsFII S 0 β) : β < 0 := by
  by_contra hnonneg
  push Not at hnonneg
  have hnot := (isFII_iff.mp h).2 0 Fin.elim0 (fun i ↦ Fin.elim0 i)
  apply hnot
  intro x _
  rw [Set.mem_ofPred_eq, zero_dotProduct]
  exact hnonneg

/-- Every finitely-irredundant inequality of a nonempty set `S` has nonzero normal vector. -/
theorem IsFII.ne_zero_left {S : Set (Fin n → ℝ)} {α : Fin n → ℝ} {β : ℝ}
    (h : IsFII S α β) (hS : S.Nonempty) : α ≠ 0 := by
  rintro rfl
  obtain ⟨x, hx⟩ := hS
  have h0le : 0 ≤ β := by
    have hv := h.isValidInequality x hx
    rwa [zero_dotProduct] at hv
  linarith [h.lt_zero_of_zero_left]

/-- Positive scaling preserves being a finitely-irredundant inequality. -/
theorem isFII_smul_iff {S : Set (Fin n → ℝ)} {α : Fin n → ℝ} {β c : ℝ} (hc : 0 < c) :
    IsFII S (c • α) (c * β) ↔ IsFII S α β := by
  have hval : IsValidInequality S (c • α) (c * β) ↔ IsValidInequality S α β :=
    ⟨fun h x hx ↦ by
      have hcx := h x hx
      rw [smul_dotProduct, smul_eq_mul] at hcx
      exact le_of_mul_le_mul_left hcx hc,
      isValidInequality_smul hc.le⟩
  have hset : {x : Fin n → ℝ | (c • α) ⬝ᵥ x ≤ c * β} = {x : Fin n → ℝ | α ⬝ᵥ x ≤ β} := by
    ext x
    simp only [Set.mem_ofPred_eq, smul_dotProduct, smul_eq_mul]
    exact mul_le_mul_iff_right₀ hc
  have hray (p : (Fin n → ℝ) × ℝ) : SameRayIneq p (c • α, c * β) ↔ SameRayIneq p (α, β) := by
    rw [show (c • α, c * β) = c • (α, β) from Prod.ext rfl rfl]
    exact ⟨fun hp ↦ hp.trans ⟨c, hc, rfl⟩,
      fun hp ↦ hp.trans ⟨c⁻¹, inv_pos.mpr hc, by rw [inv_smul_smul₀ hc.ne']⟩⟩
  simp only [isFII_iff, hval, hset, hray]

end FinitelyIrredundantDefs

/-! ### Section 2: Planar geometry helper and two-disk counterexample -/

section PlanarExamples

/-- Exact algebraic identity for convex combinations in planar disks, giving both convexity and
strict midpoint interiority. -/
private lemma disk_comb_identity (c₀ c₁ a b : ℝ) (hab : a + b = 1) (x y : Fin 2 → ℝ) :
    (a * x 0 + b * y 0 - c₀) ^ 2 + (a * x 1 + b * y 1 - c₁) ^ 2 =
      a * ((x 0 - c₀) ^ 2 + (x 1 - c₁) ^ 2) + b * ((y 0 - c₀) ^ 2 + (y 1 - c₁) ^ 2) -
        a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  have h0 : a * x 0 + b * y 0 - c₀ = a * (x 0 - c₀) + b * (y 0 - c₀) := by
    linear_combination c₀ * hab
  have h1 : a * x 1 + b * y 1 - c₁ = a * (x 1 - c₁) + b * (y 1 - c₁) := by
    linear_combination c₁ * hab
  have hab0 : a + b - 1 = 0 := by linarith
  have key (u v : ℝ) : (a * u + b * v) ^ 2 = a * u ^ 2 + b * v ^ 2 - a * b * (u - v) ^ 2 := by
    linear_combination (a * u ^ 2 + b * v ^ 2) * hab0
  rw [h0, h1, key (x 0 - c₀) (y 0 - c₀), key (x 1 - c₁) (y 1 - c₁)]
  simp only [sub_sub_sub_cancel_right]
  ring

/-- Planar intersection of two radius-2 closed disks centered at `(-1, 2)` and `(1, 2)`. -/
@[expose] def twoDiskSet : Set (Fin 2 → ℝ) :=
  {x | (x 0 + 1) ^ 2 + (x 1 - 2) ^ 2 ≤ 4 ∧ (x 0 - 1) ^ 2 + (x 1 - 2) ^ 2 ≤ 4}

/-- Definitional equality for `twoDiskSet`. -/
lemma twoDiskSet_def :
    twoDiskSet =
      {x : Fin 2 → ℝ |
        (x 0 + 1) ^ 2 + (x 1 - 2) ^ 2 ≤ 4 ∧ (x 0 - 1) ^ 2 + (x 1 - 2) ^ 2 ≤ 4} := rfl

/-- Membership characterization for `twoDiskSet`. -/
@[simp, grind =]
lemma mem_twoDiskSet_iff {x : Fin 2 → ℝ} :
    x ∈ twoDiskSet ↔
      (x 0 + 1) ^ 2 + (x 1 - 2) ^ 2 ≤ 4 ∧ (x 0 - 1) ^ 2 + (x 1 - 2) ^ 2 ≤ 4 := .rfl

/-- The two-disk intersection `twoDiskSet` is convex. -/
theorem convex_twoDiskSet : Convex ℝ twoDiskSet := by
  intro x hx y hy a b ha hb hab
  rw [mem_twoDiskSet_iff] at hx hy ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hid₁ := disk_comb_identity (-1) 2 a b hab x y
  have hid₂ := disk_comb_identity 1 2 a b hab x y
  simp only [sub_neg_eq_add] at hid₁
  have hdiff_nonneg : 0 ≤ a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by positivity
  constructor
  · rw [hid₁]
    nlinarith [hx.1, hy.1]
  · rw [hid₂]
    nlinarith [hx.2, hy.2]

/-- The two-disk intersection `twoDiskSet` has nonempty interior (witnessed by `![0, 2]`). -/
theorem interior_twoDiskSet_nonempty : (interior twoDiskSet).Nonempty :=
  ⟨![0, 2], mem_interior.mpr ⟨{x : Fin 2 → ℝ |
    (x 0 + 1) ^ 2 + (x 1 - 2) ^ 2 < 4 ∧ (x 0 - 1) ^ 2 + (x 1 - 2) ^ 2 < 4},
    fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩,
    (isOpen_lt (by fun_prop : Continuous fun x : Fin 2 → ℝ ↦ (x 0 + 1) ^ 2 + (x 1 - 2) ^ 2)
        continuous_const).inter
      (isOpen_lt (by fun_prop : Continuous fun x : Fin 2 → ℝ ↦ (x 0 - 1) ^ 2 + (x 1 - 2) ^ 2)
        continuous_const),
    by norm_num⟩⟩

private lemma twoDiskSet_snd_le {x : Fin 2 → ℝ} (hx : x ∈ twoDiskSet) :
    x 1 ≤ 2 + Real.sqrt 3 := by
  rw [mem_twoDiskSet_iff] at hx
  have hsq : (x 1 - 2) ^ 2 ≤ 3 := by
    by_cases h0 : 0 ≤ x 0
    · nlinarith [hx.1, sq_nonneg (x 0)]
    · nlinarith [hx.2, sq_nonneg (x 0)]
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  by_contra hgt
  push Not at hgt
  nlinarith

private lemma eq_top_point_of_mem_twoDiskSet {x : Fin 2 → ℝ} (hx : x ∈ twoDiskSet)
    (hx1 : x 1 = 2 + Real.sqrt 3) : x = ![0, 2 + Real.sqrt 3] := by
  rw [mem_twoDiskSet_iff] at hx
  have hsq3 : (x 1 - 2) ^ 2 = 3 := by
    rw [hx1, add_sub_cancel_left, Real.sq_sqrt (by norm_num)]
  have hx0 : x 0 = 0 := by nlinarith [hx.1, hx.2, sq_nonneg (x 0)]
  ext i
  fin_cases i
  · exact hx0
  · exact hx1

/-- The top horizontal supporting inequality `x 1 ≤ 2 + √3` is facet-defining for `twoDiskSet`.
-/
theorem isFacetDefining_twoDiskSet_top :
    IsFacetDefining twoDiskSet ![0, 1] (2 + Real.sqrt 3) := by
  let p₀ : Fin 2 → ℝ := ![0, 2 + Real.sqrt 3]
  have hp₀_mem : p₀ ∈ twoDiskSet := by
    rw [mem_twoDiskSet_iff]
    have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    simp [p₀]
    norm_num [hsq3]
  have hval : IsValidInequality twoDiskSet ![0, 1] (2 + Real.sqrt 3) := by
    intro x hx
    simpa [dotProduct, Fin.sum_univ_two] using twoDiskSet_snd_le hx
  have hne0 : ![0, 1] ≠ (0 : Fin 2 → ℝ) := by
    intro h
    have h1 := congrFun h 1
    norm_num at h1
  have hface_eq : twoDiskSet ∩ {x | ![0, 1] ⬝ᵥ x = 2 + Real.sqrt 3} = {p₀} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, zero_mul, Matrix.cons_val_one, one_mul, zero_add]
    exact ⟨fun ⟨hx, hx1⟩ ↦ eq_top_point_of_mem_twoDiskSet hx hx1,
      fun h ↦ h ▸ ⟨hp₀_mem, by simp [p₀]⟩⟩
  rw [isFacetDefining_iff, isFacet_iff, hface_eq, Set.isMaximalProperFace_iff]
  refine ⟨hval, hne0, ?_, ?_, ?_⟩
  · rw [Set.isConvexFace_iff]
    refine ⟨convex_singleton p₀, ⟨Set.singleton_subset_iff.mpr hp₀_mem, ?_⟩⟩
    rintro x hx y hy z hz ⟨a, b, ha, hb, hab, hmix⟩
    rw [Set.mem_singleton_iff] at hz ⊢
    rw [hz] at hmix
    have h1 : a * x 1 + b * y 1 = 2 + Real.sqrt 3 := by
      have hcoord := congrFun hmix 1; simpa [p₀] using hcoord
    have hx1 : x 1 = 2 + Real.sqrt 3 := by
      have hxle := twoDiskSet_snd_le hx
      have hyle := twoDiskSet_snd_le hy
      have hdiff0 : a * (2 + Real.sqrt 3 - x 1) + b * (2 + Real.sqrt 3 - y 1) = 0 := by
        linear_combination (2 + Real.sqrt 3) * hab - h1
      have hax : a * (2 + Real.sqrt 3 - x 1) = 0 := by nlinarith
      linarith [(mul_eq_zero.mp hax).resolve_left ha.ne']
    exact eq_top_point_of_mem_twoDiskSet hx hx1
  · intro heq
    have h02 : (![0, 2] : Fin 2 → ℝ) ∈ twoDiskSet := by rw [mem_twoDiskSet_iff]; norm_num
    rw [← heq, Set.mem_singleton_iff] at h02
    have hc := congrFun h02 1
    have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    simp only [p₀, Matrix.cons_val_one, Matrix.cons_val_zero] at hc
    linarith
  · intro G hG hGne hp₀G
    refine Set.Subset.antisymm (fun y hyG ↦ ?_) hp₀G
    rw [Set.mem_singleton_iff]
    by_contra hyp₀
    let m : Fin 2 → ℝ := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • y
    have hmG : m ∈ G := hG.convex (hp₀G (Set.mem_singleton p₀)) hyG
      (by norm_num) (by norm_num) (by norm_num)
    have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hp₀_eq1 : (p₀ 0 + 1) ^ 2 + (p₀ 1 - 2) ^ 2 = 4 := by simp [p₀]; linarith
    have hp₀_eq2 : (p₀ 0 - 1) ^ 2 + (p₀ 1 - 2) ^ 2 = 4 := by simp [p₀]; linarith
    have hdiff_pos : 0 < (p₀ 0 - y 0) ^ 2 + (p₀ 1 - y 1) ^ 2 := by
      have hne_coord : p₀ 0 ≠ y 0 ∨ p₀ 1 ≠ y 1 := by
        by_contra hboth; push Not at hboth
        exact hyp₀ (by ext i; fin_cases i <;> [exact hboth.1.symm; exact hboth.2.symm])
      rcases hne_coord with h0 | h1
      · linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h0), sq_nonneg (p₀ 1 - y 1)]
      · linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h1), sq_nonneg (p₀ 0 - y 0)]
    have hyD := hG.subset hyG
    rw [mem_twoDiskSet_iff] at hyD
    have hmU : m ∈ {x : Fin 2 → ℝ |
        (x 0 + 1) ^ 2 + (x 1 - 2) ^ 2 < 4 ∧ (x 0 - 1) ^ 2 + (x 1 - 2) ^ 2 < 4} := by
      have hid₁ := disk_comb_identity (-1) 2 (1 / 2) (1 / 2) (by norm_num) p₀ y
      have hid₂ := disk_comb_identity 1 2 (1 / 2) (1 / 2) (by norm_num) p₀ y
      simp only [sub_neg_eq_add] at hid₁
      dsimp only [m]
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hid₁, hid₂]
      exact ⟨by nlinarith [hp₀_eq1, hyD.1], by nlinarith [hp₀_eq2, hyD.2]⟩
    have hm_int : m ∈ interior twoDiskSet := mem_interior.mpr ⟨{x : Fin 2 → ℝ |
        (x 0 + 1) ^ 2 + (x 1 - 2) ^ 2 < 4 ∧ (x 0 - 1) ^ 2 + (x 1 - 2) ^ 2 < 4},
      fun _ hz ↦ ⟨hz.1.le, hz.2.le⟩,
      (isOpen_lt (by fun_prop : Continuous fun x : Fin 2 → ℝ ↦ (x 0 + 1) ^ 2 + (x 1 - 2) ^ 2)
          continuous_const).inter
        (isOpen_lt (by fun_prop : Continuous fun x : Fin 2 → ℝ ↦ (x 0 - 1) ^ 2 + (x 1 - 2) ^ 2)
          continuous_const), hmU⟩
    exact hGne (hG.eq_self_of_inter_interior_nonempty ⟨m, hmG, hm_int⟩)

/-- The top horizontal supporting inequality `x 1 ≤ 2 + √3` is not finitely-irredundant for
`twoDiskSet`, as it is implied by the two valid inequalities `-x 0 + √3 * x 1 ≤ 3 + 2 * √3` and
`x 0 + √3 * x 1 ≤ 3 + 2 * √3`. -/
theorem not_isFII_twoDiskSet_top :
    ¬ IsFII twoDiskSet ![0, 1] (2 + Real.sqrt 3) := by
  intro hfii
  let ineqs : Fin 2 → (Fin 2 → ℝ) × ℝ :=
    ![(![-1, Real.sqrt 3], 3 + 2 * Real.sqrt 3), (![1, Real.sqrt 3], 3 + 2 * Real.sqrt 3)]
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hineqs : ∀ i : Fin 2,
      IsValidInequality twoDiskSet (ineqs i).1 (ineqs i).2 ∧
        ¬ SameRayIneq (ineqs i) (![0, 1], 2 + Real.sqrt 3) := by
    intro i
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · constructor
      · intro x hx
        rw [mem_twoDiskSet_iff] at hx
        have hcs : (-x 0 + 1 + Real.sqrt 3 * (x 1 - 2)) ^ 2 ≤ 16 := by
          have hid : (Real.sqrt 3 * (x 0 - 1) + (x 1 - 2)) ^ 2 +
              (-x 0 + 1 + Real.sqrt 3 * (x 1 - 2)) ^ 2 =
              4 * ((x 0 - 1) ^ 2 + (x 1 - 2) ^ 2) := by
            linear_combination ((x 0 - 1) ^ 2 + (x 1 - 2) ^ 2) * hsq3
          nlinarith [hx.2, sq_nonneg (Real.sqrt 3 * (x 0 - 1) + (x 1 - 2))]
        have hlin : -x 0 + 1 + Real.sqrt 3 * (x 1 - 2) ≤ 4 := by
          by_contra hgt; push Not at hgt; nlinarith
        dsimp only [ineqs]
        simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith
      · rintro ⟨c, -, hc⟩; have hc0 := congrFun (congrArg Prod.fst hc) 0; norm_num [ineqs] at hc0
    · constructor
      · intro x hx
        rw [mem_twoDiskSet_iff] at hx
        have hcs : (x 0 + 1 + Real.sqrt 3 * (x 1 - 2)) ^ 2 ≤ 16 := by
          have hid : (Real.sqrt 3 * (x 0 + 1) - (x 1 - 2)) ^ 2 +
              (x 0 + 1 + Real.sqrt 3 * (x 1 - 2)) ^ 2 =
              4 * ((x 0 + 1) ^ 2 + (x 1 - 2) ^ 2) := by
            linear_combination ((x 0 + 1) ^ 2 + (x 1 - 2) ^ 2) * hsq3
          nlinarith [hx.1, sq_nonneg (Real.sqrt 3 * (x 0 + 1) - (x 1 - 2))]
        have hlin : x 0 + 1 + Real.sqrt 3 * (x 1 - 2) ≤ 4 := by
          by_contra hgt; push Not at hgt; nlinarith
        dsimp only [ineqs]
        simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith
      · rintro ⟨c, -, hc⟩; have hc0 := congrFun (congrArg Prod.fst hc) 0; norm_num [ineqs] at hc0
  apply (isFII_iff.mp hfii).2 2 ineqs hineqs
  intro x hx
  simp only [Set.mem_iInter, Set.mem_ofPred_eq, dotProduct, Fin.sum_univ_two] at hx ⊢
  have h0 := hx 0; have h1 := hx 1
  simp only [ineqs, Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul, one_mul] at h0 h1
  have hsum : 2 * Real.sqrt 3 * x 1 ≤ 2 * Real.sqrt 3 * (2 + Real.sqrt 3) := by
    linear_combination h0 + h1 - 2 * hsq3
  simpa using le_of_mul_le_mul_left hsum (by positivity)

/-- The closed upper unit semicircle `{x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 ≤ 1 ∧ 0 ≤ x 1}`. -/
@[expose] def semicircleSet : Set (Fin 2 → ℝ) := {x | x 0 ^ 2 + x 1 ^ 2 ≤ 1 ∧ 0 ≤ x 1}

/-- Definitional equality for `semicircleSet`. -/
lemma semicircleSet_def :
    semicircleSet = {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 ≤ 1 ∧ 0 ≤ x 1} := rfl

/-- Membership characterization for `semicircleSet`. -/
@[simp, grind =]
lemma mem_semicircleSet_iff {x : Fin 2 → ℝ} :
    x ∈ semicircleSet ↔ x 0 ^ 2 + x 1 ^ 2 ≤ 1 ∧ 0 ≤ x 1 := .rfl

/-- The upper unit semicircle `semicircleSet` is convex. -/
theorem convex_semicircleSet : Convex ℝ semicircleSet := by
  intro x hx y hy a b ha hb hab
  rw [mem_semicircleSet_iff] at hx hy ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hid := disk_comb_identity 0 0 a b hab x y
  simp only [sub_zero] at hid
  have hdiff_nonneg : 0 ≤ a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by positivity
  exact ⟨by rw [hid]; nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩

/-- The upper unit semicircle `semicircleSet` has nonempty interior (witnessed by `![0, 1 / 2]`). -/
theorem interior_semicircleSet_nonempty : (interior semicircleSet).Nonempty :=
  ⟨![0, 1 / 2], mem_interior.mpr ⟨{x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 < 1 ∧ 0 < x 1},
    fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩,
    (isOpen_lt (by fun_prop : Continuous fun x : Fin 2 → ℝ ↦ x 0 ^ 2 + x 1 ^ 2)
      continuous_const).inter (isOpen_lt continuous_const (continuous_apply 1)),
    by norm_num⟩⟩

/-- The supporting inequality `x 0 ≤ 1` is not facet-defining for `semicircleSet`, because its
exposed face `{![1, 0]}` is strictly contained in the proper convex face
`semicircleSet ∩ {x | x 1 = 0}`. -/
theorem not_isFacetDefining_semicircleSet_right :
    ¬ IsFacetDefining semicircleSet ![1, 0] 1 := by
  intro hfd
  let F : Set (Fin 2 → ℝ) := semicircleSet ∩ {x | ![1, 0] ⬝ᵥ x = 1}
  let G : Set (Fin 2 → ℝ) := semicircleSet ∩ {x | x 1 = 0}
  have hG_face : Set.IsConvexFace semicircleSet G := by
    rw [Set.isConvexFace_iff]
    refine ⟨?_, ⟨Set.inter_subset_left, ?_⟩⟩
    · intro x hx y hy a b ha hb hab
      refine ⟨convex_semicircleSet hx.1 hy.1 ha hb hab, ?_⟩
      have hx1 : x 1 = 0 := hx.2; have hy1 : y 1 = 0 := hy.2
      change a * x 1 + b * y 1 = 0
      rw [hx1, hy1, mul_zero, mul_zero, add_zero]
    · rintro x hx y hy z hz ⟨a, b, ha, hb, _, hmix⟩
      refine ⟨hx, ?_⟩
      have hz1 : z 1 = 0 := hz.2
      have hcoord : a * x 1 + b * y 1 = 0 := by have h1 := congrFun hmix 1; simpa [hz1] using h1
      have hax : a * x 1 = 0 := by nlinarith [hx.2, hy.2]
      exact (mul_eq_zero.mp hax).resolve_left ha.ne'
  have hG_ne : G ≠ semicircleSet := fun heq ↦ by
    have hmem : (![0, 1 / 2] : Fin 2 → ℝ) ∈ semicircleSet := by rw [mem_semicircleSet_iff]; norm_num
    rw [← heq] at hmem; have h0 : (1 / 2 : ℝ) = 0 := hmem.2; norm_num at h0
  have hFG : F ⊆ G := by
    rintro x ⟨hxS, hxdot⟩
    refine ⟨hxS, ?_⟩
    rw [mem_semicircleSet_iff] at hxS
    simp only [Set.mem_ofPred_eq, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, one_mul,
      Matrix.cons_val_one, zero_mul, add_zero] at hxdot
    have hx1sq : x 1 ^ 2 = 0 := by nlinarith [hxS.1, sq_nonneg (x 1), hxdot]
    exact sq_eq_zero_iff.mp hx1sq
  have hGF := (isFacet_iff.mp (isFacetDefining_iff.mp hfd).2.2).eq_of_subset hG_face hG_ne hFG
  have hm1 : (![-1, 0] : Fin 2 → ℝ) ∈ G := ⟨by rw [mem_semicircleSet_iff]; norm_num, by simp⟩
  rw [hGF] at hm1
  have hbad := hm1.2
  simp only [Set.mem_ofPred_eq, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, one_mul,
    Matrix.cons_val_one, zero_mul, add_zero] at hbad
  norm_num at hbad

private lemma semicircle_ineq_props {ineq : (Fin 2 → ℝ) × ℝ}
    (hval : IsValidInequality semicircleSet ineq.1 ineq.2)
    (hray : ¬ SameRayIneq ineq (![1, 0], 1)) :
    ineq.1 0 ≤ ineq.2 ∧ 0 ≤ ineq.2 ∧ (ineq.1 0 = 0 → ineq.2 = 0 → ineq.1 1 ≤ 0) ∧
      (ineq.1 0 = ineq.2 → 0 < ineq.1 0 → ineq.1 1 < 0) := by
  have hp10 : (![1, 0] : Fin 2 → ℝ) ∈ semicircleSet := by rw [mem_semicircleSet_iff]; norm_num
  have hp00 : (![0, 0] : Fin 2 → ℝ) ∈ semicircleSet := by rw [mem_semicircleSet_iff]; norm_num
  have hp01 : (![0, 1] : Fin 2 → ℝ) ∈ semicircleSet := by rw [mem_semicircleSet_iff]; norm_num
  have ha_le : ineq.1 0 ≤ ineq.2 := by
    have hv := hval ![1, 0] hp10; simpa [dotProduct, Fin.sum_univ_two] using hv
  have h0_le : 0 ≤ ineq.2 := by
    have hv := hval ![0, 0] hp00; simpa [dotProduct, Fin.sum_univ_two] using hv
  refine ⟨ha_le, h0_le, fun ha0 hβ0 ↦ ?_, fun hab ha_pos ↦ ?_⟩
  · have hv := hval ![0, 1] hp01
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, mul_zero,
      Matrix.cons_val_one, mul_one, zero_add] at hv
    linarith
  · have hb_nonpos : ineq.1 1 ≤ 0 := by
      by_contra hb_pos; push Not at hb_pos
      let t : ℝ := ineq.1 1 / (2 * ineq.1 0)
      have ht_pos : 0 < t := by positivity
      let pt : Fin 2 → ℝ := ![(1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)]
      have hden_pos : 0 < 1 + t ^ 2 := by positivity
      have hpt_mem : pt ∈ semicircleSet := by
        rw [mem_semicircleSet_iff]
        refine ⟨?_, div_nonneg (by positivity) hden_pos.le⟩
        simp only [pt, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact (by field_simp; ring :
          ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 + (2 * t / (1 + t ^ 2)) ^ 2 = 1).le
      have hv := hval pt hpt_mem
      simp only [dotProduct, Fin.sum_univ_two, pt, Matrix.cons_val_zero, Matrix.cons_val_one] at hv
      rw [← hab] at hv
      have hv_mul := mul_le_mul_of_nonneg_right hv hden_pos.le
      have hcalc : (ineq.1 0 * ((1 - t ^ 2) / (1 + t ^ 2)) +
          ineq.1 1 * (2 * t / (1 + t ^ 2))) * (1 + t ^ 2) =
          ineq.1 0 * (1 - t ^ 2) + 2 * ineq.1 1 * t := by field_simp
      rw [hcalc] at hv_mul
      have hdiv : 2 * t * ineq.1 1 ≤ 2 * t * (ineq.1 0 * t) := by linarith
      have hbt' : ineq.1 1 ≤ ineq.1 0 * t := le_of_mul_le_mul_left hdiv (by positivity)
      have hat : ineq.1 0 * t = ineq.1 1 / 2 := by dsimp only [t]; field_simp
      linarith
    refine lt_of_le_of_ne hb_nonpos fun hb0 ↦ hray ⟨ineq.1 0, ha_pos, Prod.ext ?_ (by simp [hab])⟩
    ext j; fin_cases j <;> simp [hb0]

private lemma inv_one_add_sum_mul_le {k : ℕ} (f : Fin k → ℝ) (hf : ∀ j, 0 ≤ f j) (i : Fin k)
    {num den : ℝ} (hnum : 0 < num) (hden : 0 < den) (hfi : f i = num / den) :
    (1 + ∑ j, f j)⁻¹ * num ≤ den := by
  have hterm_le : num / den ≤ 1 + ∑ j, f j := by
    have hle := Finset.single_le_sum (fun j _ ↦ hf j) (Finset.mem_univ i)
    linarith [hfi]
  have hinv : (1 + ∑ j, f j)⁻¹ ≤ (num / den)⁻¹ := inv_anti₀ (div_pos hnum hden) hterm_le
  rw [inv_div] at hinv
  have hmul := mul_le_mul_of_nonneg_right hinv hnum.le
  have hcalc : den / num * num = den := by field_simp
  rwa [hcalc] at hmul

/-- The inequality `x 0 ≤ 1` is finitely-irredundant for `semicircleSet`. -/
theorem isFII_semicircleSet_right : IsFII semicircleSet ![1, 0] 1 := by
  rw [isFII_iff]
  refine ⟨fun x hx ↦ ?_, fun k ineqs hineqs hsub ↦ ?_⟩
  · rw [mem_semicircleSet_iff] at hx
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, one_mul,
      Matrix.cons_val_one, zero_mul, add_zero]
    nlinarith [hx.1, sq_nonneg (x 1)]
  · let a : Fin k → ℝ := fun i ↦ (ineqs i).1 0
    let b : Fin k → ℝ := fun i ↦ (ineqs i).1 1
    let β : Fin k → ℝ := fun i ↦ (ineqs i).2
    have hprops (i : Fin k) := semicircle_ineq_props (hineqs i).1 (hineqs i).2
    let fδ : Fin k → ℝ := fun i ↦ if a i < β i then 2 * (|b i| + 1) / (β i - a i) else 0
    have hfδ_nn : ∀ i, 0 ≤ fδ i := fun i ↦ by
      dsimp only [fδ]
      split_ifs with hlt
      · exact div_nonneg (by positivity) (sub_pos.mpr hlt).le
      · exact le_rfl
    have hsumδ_nn : 0 ≤ ∑ i, fδ i := Finset.sum_nonneg fun i _ ↦ hfδ_nn i
    let δ : ℝ := (1 + ∑ i, fδ i)⁻¹
    have hδ_pos : 0 < δ := inv_pos.mpr (by linarith)
    let fε : Fin k → ℝ := fun i ↦
      if a i < β i then 2 * (|a i| + 1) / (β i - a i)
      else if 0 < a i then a i / ((-b i) * δ) else 0
    have hfε_nn : ∀ i, 0 ≤ fε i := fun i ↦ by
      dsimp only [fε]
      split_ifs with hlt ha_pos
      · exact div_nonneg (by positivity) (sub_pos.mpr hlt).le
      · have heq : a i = β i := le_antisymm (hprops i).1 (not_lt.mp hlt)
        have hbn : 0 < -b i := neg_pos.mpr ((hprops i).2.2.2 heq ha_pos)
        exact div_nonneg ha_pos.le (mul_pos hbn hδ_pos).le
      · exact le_rfl
    have hsumε_nn : 0 ≤ ∑ i, fε i := Finset.sum_nonneg fun i _ ↦ hfε_nn i
    let ε : ℝ := (1 + ∑ i, fε i)⁻¹
    have hε_pos : 0 < ε := inv_pos.mpr (by linarith)
    have hx_mem : (![1 + ε, δ] : Fin 2 → ℝ) ∈
        ⋂ i, {x : Fin 2 → ℝ | (ineqs i).1 ⬝ᵥ x ≤ (ineqs i).2} := by
      rw [Set.mem_iInter]
      intro i
      simp only [Set.mem_ofPred_eq, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      change a i * (1 + ε) + b i * δ ≤ β i
      by_cases hlt : a i < β i
      · have hmulδ := inv_one_add_sum_mul_le fδ hfδ_nn i
          (by positivity : 0 < 2 * (|b i| + 1)) (sub_pos.mpr hlt) (by simp [fδ, hlt])
        have hmulε := inv_one_add_sum_mul_le fε hfε_nn i
          (by positivity : 0 < 2 * (|a i| + 1)) (sub_pos.mpr hlt) (by simp [fε, hlt])
        have hbδ : b i * δ ≤ (β i - a i) / 2 := by
          have := le_abs_self (b i); nlinarith
        have haε : a i * ε ≤ (β i - a i) / 2 := by
          have := le_abs_self (a i); nlinarith
        linarith
      · have heq : a i = β i := le_antisymm (hprops i).1 (not_lt.mp hlt)
        have ha_nn : 0 ≤ a i := by rw [heq]; exact (hprops i).2.1
        rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
        · have hb_np : b i ≤ 0 := (hprops i).2.2.1 ha0.symm (by linarith)
          have hbδ : b i * δ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb_np hδ_pos.le
          rw [← ha0, zero_mul, zero_add, ← heq, ← ha0]
          exact hbδ
        · have hbn : 0 < -b i := neg_pos.mpr ((hprops i).2.2.2 heq ha_pos)
          have hmulε := inv_one_add_sum_mul_le fε hfε_nn i ha_pos (mul_pos hbn hδ_pos)
            (by simp [fε, hlt, ha_pos])
          change ε * a i ≤ -b i * δ at hmulε
          linarith
    have hx_sub := hsub hx_mem
    simp only [Set.mem_ofPred_eq, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, one_mul,
      Matrix.cons_val_one, zero_mul, add_zero] at hx_sub
    linarith

end PlanarExamples

/-! ### Section 3: Erratum counterexample, repaired FII characterization, and polyhedrality -/

section RepairedLemma2

/-- Counterexample showing that `0 ⬝ᵥ x ≤ 1` can generate an extreme ray of `closedConicHull Ω`
for a full-dimensional cutting-plane closure with `(0, 1) ∈ Ω`, yet fail to be
finitely-irredundant. -/
theorem erratum_lemma2_counterexample :
    let Ω : Set ((Fin 1 → ℝ) × ℝ) := {(-![1], (0 : ℝ)), ((0 : Fin 1 → ℝ), (1 : ℝ))}
    ((0 : Fin 1 → ℝ), (1 : ℝ)) ∈ Ω ∧
      (interior (cuttingPlaneClosure Ω)).Nonempty ∧
      IsValidInequality (cuttingPlaneClosure Ω) 0 1 ∧
      IsExtremeRayGen (closedConicHull Ω) ((0 : Fin 1 → ℝ), (1 : ℝ)) ∧
      ¬ IsFII (cuttingPlaneClosure Ω) 0 1 := by
  intro Ω
  have h01 : ((0 : Fin 1 → ℝ), (1 : ℝ)) ∈ Ω := Set.mem_insert_of_mem _ rfl
  have hclo_eq : cuttingPlaneClosure Ω = {x : Fin 1 → ℝ | 0 ≤ x 0} := by
    ext x
    simp only [Ω, mem_cuttingPlaneClosure_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq, dotProduct, Fin.sum_univ_one, Pi.neg_apply,
      Matrix.cons_val_zero, neg_mul, one_mul, neg_nonpos, Pi.zero_apply, zero_mul,
      Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, zero_le_one⟩⟩
  have hfull : (interior (cuttingPlaneClosure Ω)).Nonempty := by
    rw [hclo_eq]
    refine ⟨![1], mem_interior.mpr ⟨{x : Fin 1 → ℝ | 0 < x 0}, ?_,
      isOpen_lt continuous_const (continuous_apply 0), by norm_num⟩⟩
    intro x hx; change 0 < x 0 at hx; exact hx.le
  have hcone_prop : ∀ p ∈ closedConicHull Ω, p.1 0 ≤ 0 ∧ 0 ≤ p.2 := by
    intro p hp
    change p ∈ (closedConicHull Ω).toSubmodule at hp
    rw [closedConicHull_eq_hull_of_finite ((Set.finite_singleton _).insert _)] at hp
    refine Submodule.span_induction (p := fun q _ ↦ q.1 0 ≤ 0 ∧ 0 ≤ q.2)
      (by rintro q (rfl | rfl) <;> norm_num) ⟨le_rfl, le_rfl⟩
      (fun _ _ _ _ h₁ h₂ ↦ ⟨add_nonpos h₁.1 h₂.1, add_nonneg h₁.2 h₂.2⟩)
      (fun ⟨c, hc⟩ _ _ hq ↦ ⟨mul_nonpos_of_nonneg_of_nonpos hc hq.1, mul_nonneg hc hq.2⟩) hp
  have hray : IsExtremeRayGen (closedConicHull Ω) ((0 : Fin 1 → ℝ), (1 : ℝ)) := by
    rw [isExtremeRayGen_iff_forall_add]
    refine ⟨subset_closedConicHull Ω h01,
      fun h0 ↦ by have h02 := congrArg Prod.snd h0; norm_num at h02, fun x hx y hy hxy ↦ ?_⟩
    obtain ⟨hx1, hx2⟩ := hcone_prop x hx
    obtain ⟨hy1, hy2⟩ := hcone_prop y hy
    have h1sum : x.1 0 + y.1 0 = 0 := congrFun (congrArg Prod.fst hxy) 0
    have hx10 : x.1 = 0 := by ext i; fin_cases i; simp; linarith
    have hy10 : y.1 = 0 := by ext i; fin_cases i; simp; linarith
    exact ⟨⟨x.2, hx2, Prod.ext (by simpa using hx10) (by simp)⟩,
      ⟨y.2, hy2, Prod.ext (by simpa using hy10) (by simp)⟩⟩
  have hnot : ¬ IsFII (cuttingPlaneClosure Ω) 0 1 := by
    intro hfii
    let ineqs : Fin 1 → (Fin 1 → ℝ) × ℝ := fun _ ↦ (-![1], 0)
    have hineqs : ∀ i : Fin 1,
        IsValidInequality (cuttingPlaneClosure Ω) (ineqs i).1 (ineqs i).2 ∧
          ¬ SameRayIneq (ineqs i) ((0 : Fin 1 → ℝ), 1) := fun _ ↦
      ⟨fun x hx ↦ mem_cuttingPlaneClosure_iff.mp hx (-![1], 0) (Set.mem_insert _ _), by
        rintro ⟨c, -, hc⟩
        have hc0 := congrFun (congrArg Prod.fst hc) 0
        norm_num [ineqs] at hc0⟩
    exact (isFII_iff.mp hfii).2 1 ineqs hineqs
      (fun x _ ↦ by rw [Set.mem_ofPred_eq, zero_dotProduct]; exact zero_le_one)
  exact ⟨h01, hfull, isValidInequality_zero_one _, hray, hnot⟩

/-- Repaired characterization of finitely-irredundant inequalities of a full-dimensional
cutting-plane closure: when `(0, 1) ∈ Ω` and `interior (cuttingPlaneClosure Ω)` is nonempty, a
valid inequality `α ⬝ᵥ x ≤ β` is finitely-irredundant if and only if `α ≠ 0` and `(α, β)` is an
extreme ray generator of `closedConicHull Ω`. -/
theorem isFII_cuttingPlaneClosure_iff_ne_zero_and_isExtremeRayGen {n : ℕ}
    {Ω : Set ((Fin n → ℝ) × ℝ)} (h01 : ((0 : Fin n → ℝ), (1 : ℝ)) ∈ Ω)
    (hfull : (interior (cuttingPlaneClosure Ω)).Nonempty) {α : Fin n → ℝ} {β : ℝ}
    (hval : IsValidInequality (cuttingPlaneClosure Ω) α β) :
    IsFII (cuttingPlaneClosure Ω) α β ↔
      α ≠ 0 ∧ IsExtremeRayGen (closedConicHull Ω) (α, β) := by
  have hne : (cuttingPlaneClosure Ω).Nonempty := hfull.mono interior_subset
  have hsal : (closedConicHull Ω).IsSalient :=
    (interior_cuttingPlaneClosure_nonempty_iff_isSalient h01 hne).mp hfull
  have hKmem : (α, β) ∈ closedConicHull Ω :=
    (isValidInequality_cuttingPlaneClosure_iff h01 hne α β).mp hval
  constructor
  · intro hfii
    have hα : α ≠ 0 := hfii.ne_zero_left hne
    refine ⟨hα, ?_⟩
    by_contra hnot_ray
    have hp_ne : ((α, β) : (Fin n → ℝ) × ℝ) ≠ 0 := fun h0 ↦ hα (congrArg Prod.fst h0)
    rw [isExtremeRayGen_iff_forall_add] at hnot_ray
    push Not at hnot_ray
    obtain ⟨x, hx, y, hy, hxy, hnot_mult⟩ := hnot_ray hKmem hp_ne
    have hnot_smul_self : ∀ u v : (Fin n → ℝ) × ℝ,
        u ∈ closedConicHull Ω → v ∈ closedConicHull Ω → u + v = (α, β) →
        (∃ c : ℝ, 0 ≤ c ∧ u = c • (α, β)) →
        (∃ c : ℝ, 0 ≤ c ∧ v = c • (α, β)) := by
      rintro u v _ hv huv ⟨c, hc0, rfl⟩
      have hv_eq : v = (1 - c) • (α, β) := by
        have h1 : c • (α, β) + v = (α, β) := huv
        have h2 : v = (α, β) - c • (α, β) := eq_sub_of_add_eq' h1
        rw [h2, sub_smul, one_smul]
      by_cases hc1 : c ≤ 1
      · exact ⟨1 - c, sub_nonneg.mpr hc1, hv_eq⟩
      · push Not at hc1
        have hneg_mem : -(α, β) ∈ closedConicHull Ω := by
          have hcm1 : 0 < c - 1 := sub_pos.mpr hc1
          have heq : -(α, β) = (c - 1)⁻¹ • v := by
            rw [hv_eq, smul_smul]
            have hneg1 : (c - 1)⁻¹ * (1 - c) = -1 := by
              rw [show 1 - c = -(c - 1) by ring, mul_neg, inv_mul_cancel₀ hcm1.ne']
            rw [hneg1, neg_one_smul]
          rw [heq]
          exact (closedConicHull Ω).smul_mem hv (inv_pos.mpr hcm1).le
        exact False.elim (hp_ne (hsal hKmem hneg_mem))
    have hx_not : ¬ SameRayIneq x (α, β) := by
      rintro ⟨c, hc, hxc⟩
      obtain ⟨d, hd, hyd⟩ := hnot_smul_self x y hx hy hxy ⟨c, hc.le, hxc⟩
      exact hnot_mult ⟨c, hc.le, hxc⟩ d hd hyd
    have hy_not : ¬ SameRayIneq y (α, β) := by
      rintro ⟨c, hc, hyc⟩
      obtain ⟨d, hd, hxd⟩ := hnot_smul_self y x hy hx (by rw [add_comm, hxy]) ⟨c, hc.le, hyc⟩
      exact hnot_mult ⟨d, hd, hxd⟩ c hc.le hyc
    let ineqs : Fin 2 → (Fin n → ℝ) × ℝ := ![x, y]
    have hineqs : ∀ i : Fin 2,
        IsValidInequality (cuttingPlaneClosure Ω) (ineqs i).1 (ineqs i).2 ∧
          ¬ SameRayIneq (ineqs i) (α, β) := fun i ↦ by
      fin_cases i
      · exact ⟨(isValidInequality_cuttingPlaneClosure_iff h01 hne x.1 x.2).mpr hx, hx_not⟩
      · exact ⟨(isValidInequality_cuttingPlaneClosure_iff h01 hne y.1 y.2).mpr hy, hy_not⟩
    apply (isFII_iff.mp hfii).2 2 ineqs hineqs
    intro z hz
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hz ⊢
    have hz0 := hz 0
    have hz1 := hz 1
    simp only [ineqs, Matrix.cons_val_zero, Matrix.cons_val_one] at hz0 hz1
    have hsum : (x.1 + y.1) ⬝ᵥ z ≤ x.2 + y.2 := by rw [add_dotProduct]; exact add_le_add hz0 hz1
    have hα_eq : x.1 + y.1 = α := congrArg Prod.fst hxy
    have hβ_eq : x.2 + y.2 = β := congrArg Prod.snd hxy
    rwa [hα_eq, hβ_eq] at hsum
  · rintro ⟨hα, hray⟩
    rw [isFII_iff]
    refine ⟨hval, fun k ineqs hineqs hsub ↦ ?_⟩
    let Ωbar : Set ((Fin n → ℝ) × ℝ) := insert ((0 : Fin n → ℝ), (1 : ℝ)) (Set.range ineqs)
    have hΩbar_sub : Ωbar ⊆ (closedConicHull Ω : Set ((Fin n → ℝ) × ℝ)) := by
      rintro p (rfl | ⟨i, rfl⟩)
      · exact subset_closedConicHull Ω h01
      · exact (isValidInequality_cuttingPlaneClosure_iff h01 hne (ineqs i).1 (ineqs i).2).mp
          (hineqs i).1
    have hne_bar : (cuttingPlaneClosure Ωbar).Nonempty := hne.mono fun z hz ↦
      mem_cuttingPlaneClosure_iff.mpr fun p hp ↦
        (isValidInequality_cuttingPlaneClosure_iff h01 hne p.1 p.2).mpr (hΩbar_sub hp) z hz
    have hval_bar : IsValidInequality (cuttingPlaneClosure Ωbar) α β := fun z hz ↦
      hsub (Set.mem_iInter.mpr fun i ↦ mem_cuttingPlaneClosure_iff.mp hz (ineqs i)
        (Set.mem_insert_of_mem _ (Set.mem_range_self i)))
    have hmem_cone_bar : (α, β) ∈ closedConicHull Ωbar :=
      (isValidInequality_cuttingPlaneClosure_iff (Set.mem_insert _ _) hne_bar α β).mp hval_bar
    change (α, β) ∈ (closedConicHull Ωbar).toSubmodule at hmem_cone_bar
    rw [closedConicHull_eq_hull_of_finite ((Set.finite_range ineqs).insert _)] at hmem_cone_bar
    obtain ⟨ω, hω, c, hc_pos, hω_eq⟩ :=
      hray.exists_mem_of_mem_hull_finset hΩbar_sub hmem_cone_bar
    rcases hω with rfl | ⟨i, rfl⟩
    · exact hα (by simpa using congrArg Prod.fst hω_eq)
    · exact (hineqs i).2 ⟨c⁻¹, inv_pos.mpr hc_pos, by rw [hω_eq, inv_smul_smul₀ hc_pos.ne']⟩

/-- When `α ≠ 0`, a valid inequality `α ⬝ᵥ x ≤ β` for a full-dimensional cutting-plane closure
with `(0, 1) ∈ Ω` is finitely-irredundant if and only if `(α, β)` is an extreme ray generator of
`closedConicHull Ω`. -/
theorem isFII_cuttingPlaneClosure_iff_isExtremeRayGen {n : ℕ}
    {Ω : Set ((Fin n → ℝ) × ℝ)} (h01 : ((0 : Fin n → ℝ), (1 : ℝ)) ∈ Ω)
    (hfull : (interior (cuttingPlaneClosure Ω)).Nonempty) {α : Fin n → ℝ} {β : ℝ}
    (hval : IsValidInequality (cuttingPlaneClosure Ω) α β) (hα : α ≠ 0) :
    IsFII (cuttingPlaneClosure Ω) α β ↔ IsExtremeRayGen (closedConicHull Ω) (α, β) := by
  rw [isFII_cuttingPlaneClosure_iff_ne_zero_and_isExtremeRayGen h01 hfull hval]
  exact and_iff_right hα

/-- The set of pointed cone rays `ℝ ∙₊ (α, β)` corresponding to finitely-irredundant inequalities
of `S ⊆ Fin n → ℝ`. -/
@[expose] def fiiRays {n : ℕ} (S : Set (Fin n → ℝ)) : Set (PointedCone ℝ ((Fin n → ℝ) × ℝ)) :=
  {R | ∃ α β, IsFII S α β ∧ R = ℝ ∙₊ (α, β)}

/-- Definitional equality for `fiiRays`. -/
lemma fiiRays_def {n : ℕ} (S : Set (Fin n → ℝ)) :
    fiiRays S = {R | ∃ α β, IsFII S α β ∧ R = ℝ ∙₊ (α, β)} := rfl

/-- Membership characterization for `fiiRays`. -/
@[simp, grind =]
lemma mem_fiiRays_iff {n : ℕ} {S : Set (Fin n → ℝ)} {R : PointedCone ℝ ((Fin n → ℝ) × ℝ)} :
    R ∈ fiiRays S ↔ ∃ α β, IsFII S α β ∧ R = ℝ ∙₊ (α, β) := .rfl

/-- **FII polyhedrality characterization**: for a full-dimensional cutting-plane closure with
`(0, 1) ∈ Ω`, `cuttingPlaneClosure Ω` is a convex polyhedron if and only if it has finitely many
finitely-irredundant inequality rays. -/
theorem isConvexPolyhedron_cuttingPlaneClosure_iff_finite_fiiRays {n : ℕ}
    {Ω : Set ((Fin n → ℝ) × ℝ)} (h01 : ((0 : Fin n → ℝ), (1 : ℝ)) ∈ Ω)
    (hfull : (interior (cuttingPlaneClosure Ω)).Nonempty) :
    TauCeti.IsConvexPolyhedron (cuttingPlaneClosure Ω) ↔
      (fiiRays (cuttingPlaneClosure Ω)).Finite := by
  rw [isConvexPolyhedron_cuttingPlaneClosure_iff_finite_extremeRays_of_interior_nonempty h01 hfull]
  have hne : (cuttingPlaneClosure Ω).Nonempty := hfull.mono interior_subset
  have hfii_sub : fiiRays (cuttingPlaneClosure Ω) ⊆ extremeRays (closedConicHull Ω) := by
    rintro R ⟨α, β, hfii, rfl⟩
    have hray := ((isFII_cuttingPlaneClosure_iff_ne_zero_and_isExtremeRayGen
      h01 hfull hfii.isValidInequality).mp hfii).2
    exact mem_extremeRays_iff.mpr ⟨(α, β), hray, rfl⟩
  have hext_sub : extremeRays (closedConicHull Ω) ⊆
      insert (ℝ ∙₊ ((0 : Fin n → ℝ), (1 : ℝ))) (fiiRays (cuttingPlaneClosure Ω)) := by
    rintro R ⟨⟨α, β⟩, hray, rfl⟩
    have hval : IsValidInequality (cuttingPlaneClosure Ω) α β :=
      (isValidInequality_cuttingPlaneClosure_iff h01 hne α β).mpr hray.mem
    by_cases hα : α = 0
    · left
      subst hα
      have hβ_ne : β ≠ 0 := fun hβ0 ↦ hray.ne_zero (Prod.ext rfl hβ0)
      obtain ⟨x, hx⟩ := hne
      have hβ_nn : 0 ≤ β := by
        have hv := hval x hx
        rwa [zero_dotProduct] at hv
      have hβ_pos : 0 < β := lt_of_le_of_ne hβ_nn (Ne.symm hβ_ne)
      change (ℝ ∙₊ ((0 : Fin n → ℝ), β) : PointedCone ℝ ((Fin n → ℝ) × ℝ)) = ℝ ∙₊ (0, 1)
      rw [ray_eq_ray_iff_exists_pos_smul hray.ne_zero]
      exact ⟨β, hβ_pos, Prod.ext (by simp) (by simp)⟩
    · right
      have hfii : IsFII (cuttingPlaneClosure Ω) α β :=
        (isFII_cuttingPlaneClosure_iff_isExtremeRayGen h01 hfull hval hα).mpr hray
      exact mem_fiiRays_iff.mpr ⟨α, β, hfii, rfl⟩
  exact ⟨fun hfin ↦ hfin.subset hfii_sub, fun hfin ↦ (hfin.insert _).subset hext_sub⟩

end RepairedLemma2

/-! ### Section 4: Extreme rays of `closedConicHull Ω` via `Ω` and conical convergence -/

section ExtremeRayCharacterization

private lemma closedConicHull_slice_eq_closure_convexHull {n : ℕ}
    {Ω : Set ((Fin n → ℝ) × ℝ)} {h : StrongDual ℝ ((Fin n → ℝ) × ℝ)}
    (hh_Ω : ∀ ω ∈ Ω, 0 < h ω) :
    {x | h x = 1} ∩ (closedConicHull Ω : Set ((Fin n → ℝ) × ℝ)) =
      closure (convexHull ℝ ((fun ω ↦ (h ω)⁻¹ • ω) '' Ω)) := by
  let normed : (Fin n → ℝ) × ℝ → (Fin n → ℝ) × ℝ := fun ω ↦ (h ω)⁻¹ • ω
  let Ω' : Set ((Fin n → ℝ) × ℝ) := normed '' Ω
  let H : Set ((Fin n → ℝ) × ℝ) := {x | h x = 1}
  have hsub_hull :
      H ∩ (PointedCone.hull ℝ Ω : Set ((Fin n → ℝ) × ℝ)) ⊆ convexHull ℝ Ω' := by
    rintro β ⟨hβH, hβcone⟩
    rw [SetLike.mem_coe, PointedCone.mem_hull_set] at hβcone
    obtain ⟨f, hfsupp, hf0, hfsum⟩ := hβcone
    let w : (Fin n → ℝ) × ℝ → ℝ := fun ω ↦ f ω * h ω
    have hw_nn : ∀ ω ∈ f.support, 0 ≤ w ω := fun ω hω ↦
      mul_nonneg (hf0 ω) (hh_Ω ω (hfsupp hω)).le
    have hsum_w : ∑ ω ∈ f.support, w ω = 1 := by
      have hmap : h β = ∑ ω ∈ f.support, f ω * h ω := by
        have hβ' : β = ∑ ω ∈ f.support, f ω • ω := hfsum.symm
        conv_lhs => rw [hβ', map_sum]
        exact Finset.sum_congr rfl fun ω _ ↦ by rw [map_smul, smul_eq_mul]
      have hβ1 : h β = 1 := hβH
      linarith
    have hcomb_eq : ∑ ω ∈ f.support, w ω • normed ω = β := by
      rw [← hfsum, Finsupp.sum]
      refine Finset.sum_congr rfl fun ω hω ↦ ?_
      have hhω : h ω ≠ 0 := (hh_Ω ω (hfsupp hω)).ne'
      dsimp only [w, normed]; rw [smul_smul, mul_assoc, mul_inv_cancel₀ hhω, mul_one]
    rw [← hcomb_eq]
    exact (convex_convexHull ℝ Ω').sum_mem hw_nn hsum_w
      fun ω hω ↦ subset_convexHull ℝ Ω' ⟨ω, hfsupp hω, rfl⟩
  refine Set.Subset.antisymm ?_ ?_
  · rintro αstar ⟨hαH, hαcl⟩
    rw [SetLike.mem_coe, mem_closedConicHull_iff, mem_closure_iff_seq_limit] at hαcl
    obtain ⟨α, hα_mem, hα_lim⟩ := hαcl
    have hh_lim : Tendsto (fun i ↦ h (α i)) atTop (𝓝 (h αstar)) :=
      (h.continuous.tendsto αstar).comp hα_lim
    have hα1 : h αstar = 1 := hαH
    rw [hα1] at hh_lim
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hh_lim.eventually (Ioi_mem_nhds zero_lt_one))
    let β : ℕ → (Fin n → ℝ) × ℝ := fun i ↦ (h (α (i + N)))⁻¹ • α (i + N)
    have hβ_mem : ∀ i, β i ∈ convexHull ℝ Ω' := fun i ↦ by
      have hpos : 0 < h (α (i + N)) := hN (i + N) (Nat.le_add_left N i)
      exact hsub_hull
        ⟨by change h ((h (α (i + N)))⁻¹ • α (i + N)) = 1;
            rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hpos.ne'],
          Submodule.smul_mem (PointedCone.hull ℝ Ω) ⟨_, inv_nonneg.mpr hpos.le⟩ (hα_mem (i + N))⟩
    have hshift : Tendsto (fun i : ℕ ↦ i + N) atTop atTop := tendsto_add_atTop_nat N
    have hβ_lim : Tendsto β atTop (𝓝 αstar) := by
      have h1 : Tendsto (fun i ↦ (h (α (i + N)))⁻¹) atTop (𝓝 ((1 : ℝ)⁻¹)) :=
        (hh_lim.comp hshift).inv₀ one_ne_zero
      change Tendsto (fun i ↦ (h (α (i + N)))⁻¹ • α (i + N)) atTop (𝓝 αstar)
      simpa only [Function.comp_apply, inv_one, one_smul] using h1.smul (hα_lim.comp hshift)
    exact mem_closure_of_tendsto hβ_lim (Eventually.of_forall hβ_mem)
  · have hΩ'_H : Ω' ⊆ H := fun _ ⟨ω, hω, hωe⟩ ↦ by
      rw [← hωe]; change h ((h ω)⁻¹ • ω) = 1
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (hh_Ω ω hω).ne']
    have hΩ'_K : Ω' ⊆ (closedConicHull Ω : Set ((Fin n → ℝ) × ℝ)) := fun _ ⟨ω, hω, hωe⟩ ↦
      hωe ▸ (closedConicHull Ω).smul_mem (subset_closedConicHull Ω hω)
        (inv_nonneg.mpr (hh_Ω ω hω).le)
    exact fun x hx ↦
      ⟨closure_minimal (convexHull_min hΩ'_H ((convex_singleton (1 : ℝ)).linear_preimage
        h.toLinearMap)) (isClosed_singleton.preimage h.continuous) hx,
      closure_minimal (convexHull_min hΩ'_K (closedConicHull Ω).convex)
        (closedConicHull Ω).isClosed hx⟩

/-- When `closedConicHull Ω` is salient, every extreme ray generator `r` of `closedConicHull Ω` is
either a positive scalar multiple of some element of `Ω` or the conical limit of a sequence of
pairwise non-proportional elements of `Ω`. -/
theorem extremeRayGen_mem_or_exists_conicallyConverges_of_isSalient {n : ℕ}
    {Ω : Set ((Fin n → ℝ) × ℝ)} (hsal : (closedConicHull Ω).IsSalient) {r : (Fin n → ℝ) × ℝ}
    (hr : IsExtremeRayGen (closedConicHull Ω) r) :
    (∃ ω ∈ Ω, ∃ c : ℝ, 0 < c ∧ r = c • ω) ∨
      ∃ s : ℕ → (Fin n → ℝ) × ℝ, (∀ i, s i ∈ Ω) ∧ Function.Injective s ∧
        (∀ i j, i ≠ j → ¬ SameRayIneq (s i) (s j)) ∧ ConicallyConverges s r := by
  classical
  let Ω₀ : Set ((Fin n → ℝ) × ℝ) := Ω \ {0}
  have hHull_eq : closedConicHull Ω₀ = closedConicHull Ω := by
    refine le_antisymm (closedConicHull_mono Set.sdiff_subset)
      (closure_minimal (Submodule.span_le.mpr fun ω hω ↦ ?_) (closedConicHull Ω₀).isClosed)
    by_cases h0 : ω = 0
    · exact h0 ▸ (closedConicHull Ω₀).zero_mem
    · exact subset_closedConicHull Ω₀ ⟨hω, h0⟩
  have hsal₀ : (closedConicHull Ω₀).IsSalient := hHull_eq ▸ hsal
  have hr₀ : IsExtremeRayGen (closedConicHull Ω₀) r := hHull_eq ▸ hr
  obtain ⟨h, hh⟩ := exists_strict_supporting_functional_of_isSalient hsal₀
  have hh_Ω₀ : ∀ ω ∈ Ω₀, 0 < h ω := fun ω hω ↦ hh ω (subset_closedConicHull Ω₀ hω) hω.2
  let normed : (Fin n → ℝ) × ℝ → (Fin n → ℝ) × ℝ := fun ω ↦ (h ω)⁻¹ • ω
  let Ω' : Set ((Fin n → ℝ) × ℝ) := normed '' Ω₀
  let H : Set ((Fin n → ℝ) × ℝ) := {x | h x = 1}
  have hclaim1 : H ∩ (closedConicHull Ω₀ : Set ((Fin n → ℝ) × ℝ)) =
      closure (convexHull ℝ Ω') := closedConicHull_slice_eq_closure_convexHull hh_Ω₀
  have hhr : 0 < h r := hh r hr₀.mem hr₀.ne_zero
  let r' : (Fin n → ℝ) × ℝ := (h r)⁻¹ • r
  have hr'_ext_ray : IsExtremeRayGen (closedConicHull Ω₀) r' :=
    (isExtremeRayGen_smul_iff (inv_pos.mpr hhr)).mpr hr₀
  have hr'_slice : r' ∈ H ∩ (closedConicHull Ω₀ : Set ((Fin n → ℝ) × ℝ)) :=
    ⟨by change h ((h r)⁻¹ • r) = 1; rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hhr.ne'],
      hr'_ext_ray.mem⟩
  have hr'_cl : r' ∈ closure (convexHull ℝ Ω') := by rwa [← hclaim1]
  have hr'_ext_pt : r' ∈ (closure (convexHull ℝ Ω')).extremePoints ℝ := by
    rw [mem_extremePoints_iff_left]
    refine ⟨hr'_cl, fun x hx y hy hseg ↦ ?_⟩
    rw [← hclaim1] at hx hy
    obtain ⟨a, b, ha, hb, _, hmix⟩ := hseg
    obtain ⟨⟨cx, -, hcx⟩, _⟩ := (isExtremeRayGen_iff_forall_add.mp hr'_ext_ray).2.2
      (a • x) ((closedConicHull Ω₀).smul_mem hx.2 ha.le)
      (b • y) ((closedConicHull Ω₀).smul_mem hy.2 hb.le) hmix
    have hcx_eq_a : cx = a := by
      have hmap := congrArg h hcx
      have hx1 : h x = 1 := hx.1; have hr'1 : h r' = 1 := hr'_slice.1
      rw [map_smul, smul_eq_mul, hx1, mul_one, map_smul, smul_eq_mul, hr'1, mul_one] at hmap
      exact hmap.symm
    exact smul_right_injective _ ha.ne' (hcx_eq_a ▸ hcx)
  have hr'_closure_Ω' : r' ∈ closure Ω' := by
    rw [← closure_convexHull_closure_eq Ω'] at hr'_ext_pt
    exact extremePoints_closure_convexHull_subset_of_isClosed isClosed_closure hr'_ext_pt
  by_cases hr'_mem : r' ∈ Ω'
  · obtain ⟨ω, hω, hω_eq⟩ := hr'_mem
    refine Or.inl ⟨ω, hω.1, h r / h ω, div_pos hhr (hh_Ω₀ ω hω), ?_⟩
    have heq : r = h r • r' := by dsimp only [r']; rw [smul_inv_smul₀ hhr.ne']
    conv_lhs => rw [heq, ← hω_eq]
    dsimp only [normed]; rw [smul_smul, div_eq_mul_inv]
  · obtain ⟨s', hs'_mem, hs'_inj, hs'_lim⟩ :=
      exists_injective_tendsto_of_mem_closure_diff hr'_closure_Ω' hr'_mem
    choose s hs_mem hs_eq using fun i ↦ hs'_mem i
    refine Or.inr ⟨s, fun i ↦ (hs_mem i).1,
      fun i j hij ↦ hs'_inj (by rw [← hs_eq i, ← hs_eq j, hij]),
      fun i j hij ⟨c, hc, hsc⟩ ↦ hij <| hs'_inj ?_,
      ⟨fun i ↦ (hs_mem i).2, hr₀.ne_zero,
        fun i ↦ h r * (h (s i))⁻¹, fun i ↦ mul_pos hhr (inv_pos.mpr (hh_Ω₀ (s i) (hs_mem i))), ?_⟩⟩
    · rw [← hs_eq i, ← hs_eq j]
      dsimp only [normed]; rw [hsc, map_smul, smul_eq_mul, smul_smul]; congr 1; field_simp
    · have hmul_lim : Tendsto (fun i ↦ h r • s' i) atTop (𝓝 r) := by
        simpa only [r', smul_inv_smul₀ hhr.ne'] using hs'_lim.const_smul (h r)
      exact hmul_lim.congr fun i ↦ by rw [← hs_eq i]; dsimp only [normed]; rw [smul_smul]

/-- **Full-dimensional specialization of Lemma 3**: when `(0, 1) ∈ Ω` and
`cuttingPlaneClosure Ω` is full-dimensional, every extreme ray generator `r` of
`closedConicHull Ω` is either a positive scalar multiple of some element of `Ω` or the conical
limit of a sequence of pairwise non-proportional elements of `Ω`. -/
theorem extremeRayGen_mem_or_exists_conicallyConverges_of_interior_nonempty {n : ℕ}
    {Ω : Set ((Fin n → ℝ) × ℝ)} (h01 : ((0 : Fin n → ℝ), (1 : ℝ)) ∈ Ω)
    (hfull : (interior (cuttingPlaneClosure Ω)).Nonempty) {r : (Fin n → ℝ) × ℝ}
    (hr : IsExtremeRayGen (closedConicHull Ω) r) :
    (∃ ω ∈ Ω, ∃ c : ℝ, 0 < c ∧ r = c • ω) ∨
      ∃ s : ℕ → (Fin n → ℝ) × ℝ, (∀ i, s i ∈ Ω) ∧ Function.Injective s ∧
        (∀ i j, i ≠ j → ¬ SameRayIneq (s i) (s j)) ∧ ConicallyConverges s r :=
  extremeRayGen_mem_or_exists_conicallyConverges_of_isSalient
    ((interior_cuttingPlaneClosure_nonempty_iff_isSalient
      h01 (hfull.mono interior_subset)).mp hfull)
    hr

/-- **General Lemma 3** (`\label{lem: main}`): for any `Ω ⊆ (Fin n → ℝ) × ℝ`, every extreme ray
generator `r` of `closedConicHull (prodLinealityOrthProj Ω '' Ω)` is either a positive scalar
multiple of `prodLinealityOrthProj Ω ω` for some `ω ∈ Ω`, or the conical limit of projections of
pairwise distinct elements of `Ω` (with pairwise non-proportional projections). -/
theorem extremeRayGen_mem_or_exists_conicallyConverges {n : ℕ}
    {Ω : Set ((Fin n → ℝ) × ℝ)} {r : (Fin n → ℝ) × ℝ}
    (hr : IsExtremeRayGen (closedConicHull (prodLinealityOrthProj Ω '' Ω)) r) :
    (∃ ω ∈ Ω, ∃ c : ℝ, 0 < c ∧ r = c • prodLinealityOrthProj Ω ω) ∨
      ∃ s : ℕ → (Fin n → ℝ) × ℝ, (∀ i, s i ∈ Ω) ∧ Function.Injective s ∧
        (∀ i j, i ≠ j →
          ¬ SameRayIneq (prodLinealityOrthProj Ω (s i)) (prodLinealityOrthProj Ω (s j))) ∧
        ConicallyConverges (fun i ↦ prodLinealityOrthProj Ω (s i)) r := by
  classical
  rcases extremeRayGen_mem_or_exists_conicallyConverges_of_isSalient
      (isSalient_closedConicHull_prodLinealityOrthProj Ω) hr with
      ⟨_, ⟨ω, hω, rfl⟩, c, hc, rfl⟩ | ⟨s', hs'_mem, hs'_inj, hs'_nray, hs'_conv⟩
  · exact Or.inl ⟨ω, hω, c, hc, rfl⟩
  · choose s hs_mem hs_eq using fun i ↦ hs'_mem i
    exact Or.inr ⟨s, hs_mem, fun i j hij ↦ hs'_inj (by rw [← hs_eq i, ← hs_eq j, hij]),
      fun i j hij ↦ by simpa only [hs_eq] using hs'_nray i j hij,
      by simpa only [hs_eq] using hs'_conv⟩

end ExtremeRayCharacterization

end Papers.arxiv_1911_12943
