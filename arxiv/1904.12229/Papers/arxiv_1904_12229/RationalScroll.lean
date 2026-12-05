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

public import PaperLib.Geometry.Toric.PlanarFan
public import Papers.arxiv_1904_12229.Foliations

/-!
# Rational Scrolls, Cox Bigrading, Irrelevant Locus, and Radial Relations

This module formalizes `n`-dimensional rational scrolls `𝔽(a_1, ..., a_n)` (`2 ≤ n`,
`a : Fin n → ℤ`) as complete regular toric varieties on `Fin n → ℤ`, together with the `n + 2` ray
bijection `Fin 2 ⊕ Fin n ≃ (rationalScrollFan hn a).Ray`, the `ℤ × ℤ` Weil divisor class-group
isomorphism, bigrading nonnegativity, the Cox irrelevant locus, and the two radial derivations.

## Main declarations
- `Papers.arxiv_1904_12229.ScrollRayIdx`, `Papers.arxiv_1904_12229.scrollGenerator`,
  `Papers.arxiv_1904_12229.rationalScrollFan`, `Papers.arxiv_1904_12229.rationalScrollRayEquiv`,
  `Papers.arxiv_1904_12229.rationalScrollClassGroupEquiv`,
  `Papers.arxiv_1904_12229.rationalScroll_snd_degree_nonneg`,
  `Papers.arxiv_1904_12229.rationalScroll_fst_degree_nonneg_of_nonpos`,
  `Papers.arxiv_1904_12229.mem_coxIrrelevantLocus_rationalScrollFan_iff`,
  `Papers.arxiv_1904_12229.rationalScrollRadialRelation1`,
  `Papers.arxiv_1904_12229.rationalScrollRadialRelation2`.

## Formalization Notes
Compiled source `main.tex` (`arXiv:1904.12229v2`):
- Section 2.4, Example 3 (`Rational normal scrolls`, lines 476–505).
- Section 3.1, Example 3 (`Rational normal scrolls`, lines 637–646).
-/

public section

namespace Papers.arxiv_1904_12229

open TauCeti TauCeti.Toric

section RationalScroll

/-! ### 1. Ray Generators, Fundamental Relations, and Maximal Cone Bases -/

/-- Ray index type `Fin 2 ⊕ Fin n` (`n + 2` rays) of the rational scroll `𝔽(a_1, ..., a_n)`. -/
abbrev ScrollRayIdx (n : ℕ) : Type := Fin 2 ⊕ Fin n
/-- The `n + 2` primitive ray generators of `𝔽(a_1, ..., a_n)` in `Fin n → ℤ` (`2 ≤ n`). -/
def scrollGenerator {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ) : ScrollRayIdx n → (Fin n → ℤ)
  | Sum.inl 0 => Pi.single ⟨0, by omega⟩ 1
  | Sum.inl 1 => fun k ↦ if k = ⟨0, by omega⟩ then -1 else a k - a ⟨0, by omega⟩
  | Sum.inr i =>
    if i = ⟨0, by omega⟩ then -∑ l : Fin n, if l = ⟨0, by omega⟩ then 0 else Pi.single l 1
    else Pi.single i 1
/-- First base-section ray generator `u_{1,0} = e_0`. -/
@[simp, grind =] theorem scrollGenerator_inl_zero {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ) :
    scrollGenerator hn a (Sum.inl 0) = Pi.single ⟨0, by omega⟩ 1 := by rfl
/-- Second base-section ray generator `u_{1,1}` evaluated at `k : Fin n`. -/
@[simp, grind =] theorem scrollGenerator_inl_one {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ) (k : Fin n) :
    scrollGenerator hn a (Sum.inl 1) k =
      if k = ⟨0, by omega⟩ then -1 else a k - a ⟨0, by omega⟩ := by rfl
/-- Fiber ray generator `u_{2,i}` (`i : Fin n`). -/
theorem scrollGenerator_inr {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ) (i : Fin n) :
    scrollGenerator hn a (Sum.inr i) =
      if i = ⟨0, by omega⟩ then -∑ l : Fin n, if l = ⟨0, by omega⟩ then 0 else Pi.single l 1
      else Pi.single i 1 := by rfl
@[simp] private lemma scrollGenerator_inr_apply {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ)
    (i k : Fin n) : scrollGenerator hn a (Sum.inr i) k =
      if k = ⟨0, by omega⟩ then 0 else if i = ⟨0, by omega⟩ then -1
      else if k = i then 1 else 0 := by
  rw [scrollGenerator_inr]; by_cases hi : i = ⟨0, by omega⟩
  · simp only [hi, ↓reduceIte, Pi.neg_apply, Finset.sum_apply]; by_cases hk : k = ⟨0, by omega⟩
    · simp only [hk, ↓reduceIte, neg_eq_zero]
      exact Finset.sum_eq_zero fun l _ ↦ by by_cases hl : l = ⟨0, by omega⟩ <;> simp [hl]
    · simp only [hk, ↓reduceIte]; rw [Finset.sum_eq_single k]
      · simp [hk]
      · intro l _ hlk; by_cases hl : l = ⟨0, by omega⟩ <;>
          [simp [hl]; (simp only [hl, ↓reduceIte]; exact Pi.single_eq_of_ne hlk.symm 1)]
      · intro hnot; exact absurd (Finset.mem_univ k) hnot
  · by_cases hk : k = ⟨0, by omega⟩ <;> simp [hi, hk, Pi.single_apply]
/-- The `n` fiber ray generators sum to `0` in `Fin n → ℤ`. -/
theorem sum_scrollGenerator_inr {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ) :
    ∑ i : Fin n, scrollGenerator hn a (Sum.inr i) = 0 := by
  let z0 : Fin n := ⟨0, by omega⟩; ext k; rw [Finset.sum_apply, Pi.zero_apply]
  by_cases hk : k = ⟨0, by omega⟩; · simp [hk]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0), Finset.sum_eq_single k]
  · simp [hk, z0]
  · intro i hi hik; simp [hk, show i ≠ ⟨0, by omega⟩ from Finset.ne_of_mem_erase hi, hik.symm]
  · intro hnot; exact absurd (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩) hnot
/-- First fundamental ray relation `u_{1,0} + u_{1,1} - ∑_i a_i u_{2,i} = 0`. -/
theorem sum_scrollGenerator_rel1 {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ) :
    scrollGenerator hn a (Sum.inl 0) + scrollGenerator hn a (Sum.inl 1) +
      ∑ i : Fin n, (-a i) • scrollGenerator hn a (Sum.inr i) = 0 := by
  let z0 : Fin n := ⟨0, by omega⟩
  ext k; simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  by_cases hk : k = ⟨0, by omega⟩; · simp [hk]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0), Finset.sum_eq_single k]
  · simp only [scrollGenerator_inl_zero, Pi.single_eq_of_ne hk, scrollGenerator_inl_one,
      scrollGenerator_inr_apply, z0, hk, ↓reduceIte]; ring
  · intro i hi hik; simp [hk, show i ≠ ⟨0, by omega⟩ from Finset.ne_of_mem_erase hi, hik.symm]
  · intro hnot; exact absurd (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩) hnot
/-- Every ray generator of `rationalScrollFan` is primitive in `Fin n → ℤ`. -/
theorem isPrimitive_scrollGenerator {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ) (r : ScrollRayIdx n) :
    IsPrimitive (scrollGenerator hn a r) := by
  cases r with
  | inl ε =>
    fin_cases ε
    · exact isPrimitive_def.2 ⟨LinearMap.proj (⟨0, by omega⟩ : Fin n), by simp⟩
    · exact isPrimitive_def.2 ⟨-LinearMap.proj (⟨0, by omega⟩ : Fin n), by simp⟩
  | inr i =>
    by_cases hi : i = ⟨0, by omega⟩
    · let e1 : Fin n := ⟨1, by omega⟩
      exact isPrimitive_def.2 ⟨-LinearMap.proj e1, by simp [hi, e1]⟩
    · exact isPrimitive_def.2 ⟨LinearMap.proj i, by simp [hi]⟩
private theorem scrollGenerator_injective {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ) :
    Function.Injective (scrollGenerator hn a) := by
  intro r₁ r₂ hdvd; cases r₁ with
  | inl ε₁ => cases r₂ with
    | inl ε₂ => fin_cases ε₁ <;> fin_cases ε₂ <;> first | rfl |
        (exfalso; have h0 := congrFun hdvd ⟨0, by omega⟩; simp at h0)
    | inr _ => exfalso; have h0 := congrFun hdvd ⟨0, by omega⟩; fin_cases ε₁ <;> simp at h0
  | inr i₁ => cases r₂ with
    | inl ε₂ => exfalso; have h0 := congrFun hdvd ⟨0, by omega⟩; fin_cases ε₂ <;> simp at h0
    | inr i₂ =>
      congr 1; by_cases h10 : i₁ = ⟨0, by omega⟩ <;> by_cases h20 : i₂ = ⟨0, by omega⟩
      · exact h10.trans h20.symm
      · exfalso; have h2 := congrFun hdvd i₂; simp [h10, h20] at h2
      · exfalso; have h1 := congrFun hdvd i₁; simp [h10, h20] at h1
      · have h1 := congrFun hdvd i₁
        simp only [scrollGenerator_inr_apply, h10, h20, ↓reduceIte] at h1
        split_ifs at h1 with h12 <;> [exact h12; omega]
private def scrollMaxBasisFun {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ) (ε : Fin 2) (j k : Fin n) :
    Fin n → ℤ :=
  if k = ⟨0, by omega⟩ then scrollGenerator hn a (Sum.inl ε)
  else scrollGenerator hn a (Sum.inr (if k = j then ⟨0, by omega⟩ else k))
private lemma linearIndependent_scrollMaxBasisFun {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ)
    (ε : Fin 2) (j : Fin n) : LinearIndependent ℤ (scrollMaxBasisFun hn a ε j) := by
  refine Fintype.linearIndependent_iff.2 fun c hc k ↦ ?_
  have hc0 : c ⟨0, by omega⟩ = 0 := by
    have h0 := congrFun hc ⟨0, by omega⟩
    rw [Finset.sum_apply, Pi.zero_apply, Finset.sum_eq_single ⟨0, by omega⟩] at h0
    · fin_cases ε <;> simp [scrollMaxBasisFun] at h0 <;> omega
    · intro l _ hl0; simp [scrollMaxBasisFun, hl0]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hcj : c j = 0 := by
    by_cases hj0 : j = ⟨0, by omega⟩; · exact hj0 ▸ hc0
    have hj := congrFun hc j; rw [Finset.sum_apply, Pi.zero_apply, Finset.sum_eq_single j] at hj
    · simp [scrollMaxBasisFun, hj0] at hj; omega
    · intro l _ hlj; by_cases hl0 : l = ⟨0, by omega⟩
      · simp [hl0, hc0]
      · simp [scrollMaxBasisFun, hl0, hlj, hj0, hlj.symm]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  by_cases hk0 : k = ⟨0, by omega⟩; · exact hk0 ▸ hc0
  by_cases hkj : k = j; · exact hkj ▸ hcj
  have hk := congrFun hc k; rw [Finset.sum_apply, Pi.zero_apply, Finset.sum_eq_single k] at hk
  · simpa [scrollMaxBasisFun, hk0, hkj] using hk
  · intro l _ hlk
    by_cases hl0 : l = ⟨0, by omega⟩; · simp [hl0, hc0]
    by_cases hlj : l = j; · simp [hlj, hcj]
    simp [scrollMaxBasisFun, hl0, hlj, hk0, hlk.symm]
  · intro hnot; exact absurd (Finset.mem_univ k) hnot
private lemma top_le_span_scrollMaxBasisFun {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ)
    (ε : Fin 2) (j : Fin n) : ⊤ ≤ Submodule.span ℤ (Set.range (scrollMaxBasisFun hn a ε j)) := by
  intro v _; let z0 : Fin n := ⟨0, by omega⟩
  let c0 : ℤ := if ε = 0 then v z0 else -v z0
  let y : Fin n → ℤ := v - c0 • scrollGenerator hn a (Sum.inl ε)
  have hy0 : y z0 = 0 := by fin_cases ε <;> simp [y, c0, z0]
  have hy_eq : ∑ i : Fin n, (y i - y j) • scrollGenerator hn a (Sum.inr i) = y := by
    ext s; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hs0 : s = ⟨0, by omega⟩
    · subst hs0; simp [show y ⟨0, by omega⟩ = 0 from hy0]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0), Finset.sum_eq_single s]
      · simp [hs0, z0, show y ⟨0, by omega⟩ = 0 from hy0]
      · intro i hi his; simp [hs0, show i ≠ ⟨0, by omega⟩ from Finset.ne_of_mem_erase hi, his.symm]
      · intro hnot; exact absurd (Finset.mem_erase.2 ⟨hs0, Finset.mem_univ s⟩) hnot
  have hv : v = c0 • scrollGenerator hn a (Sum.inl ε) +
      ∑ i : Fin n, (y i - y j) • scrollGenerator hn a (Sum.inr i) := by rw [hy_eq]; simp [y]
  rw [hv]; refine Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨z0, by simp [scrollMaxBasisFun, z0]⟩))
    (Submodule.sum_mem _ fun i _ ↦ ?_)
  by_cases hij : i = j; · subst hij; simp
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  by_cases hi0 : i = ⟨0, by omega⟩
  · subst hi0; exact ⟨j, by simp [scrollMaxBasisFun, Ne.symm hij]⟩
  · exact ⟨i, by simp [scrollMaxBasisFun, hi0, hij]⟩
private noncomputable def scrollMaxBasis {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ)
    (ε : Fin 2) (j : Fin n) : Module.Basis (Fin n) ℤ (Fin n → ℤ) :=
  Module.Basis.mk (linearIndependent_scrollMaxBasisFun hn a ε j)
    (top_le_span_scrollMaxBasisFun hn a ε j)
private theorem range_scrollMaxBasis {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ)
    (ε : Fin 2) (j : Fin n) : Set.range (scrollMaxBasis hn a ε j) =
      insert (scrollGenerator hn a (Sum.inl ε))
        ((scrollGenerator hn a ∘ Sum.inr) '' ({j}ᶜ : Set (Fin n))) := by
  rw [scrollMaxBasis, Module.Basis.coe_mk]
  ext x; simp only [Set.mem_range, scrollMaxBasisFun, Set.mem_insert_iff, Set.mem_image,
    Function.comp_apply, Set.mem_compl_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, ?_⟩
  · subst hk; by_cases hk0 : k = ⟨0, by omega⟩; · simp [hk0]
    simp only [hk0, ↓reduceIte]; refine Or.inr ⟨if k = j then ⟨0, by omega⟩ else k, ?_, rfl⟩
    split_ifs with hkj <;> [exact fun h ↦ hk0 (hkj.trans h.symm); exact ‹_›]
  · rintro (rfl | ⟨i, hij, rfl⟩); · exact ⟨⟨0, by omega⟩, by simp⟩
    by_cases hi0 : i = ⟨0, by omega⟩
    · subst hi0; exact ⟨j, by simp [Ne.symm hij]⟩
    · exact ⟨i, by simp [hi0, hij]⟩

/-! ### 2. Cones, Complete Regular Fan, and Ray Bijection -/

private noncomputable def scrollCone {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ)
    (ε : Fin 2) (S : Set (Fin n)) : PointedCone ℝ (Fin n → ℝ) :=
  PointedCone.hull ℝ (insert (intCastVec (scrollGenerator hn a (Sum.inl ε)))
    ((intCastVec ∘ scrollGenerator hn a ∘ Sum.inr) '' S))
private noncomputable def scrollFiberCone {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ)
    (S : Set (Fin n)) : PointedCone ℝ (Fin n → ℝ) :=
  PointedCone.hull ℝ ((intCastVec ∘ scrollGenerator hn a ∘ Sum.inr) '' S)
private lemma isFaceOf_scrollMaxCone_of_subset {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ)
    (ε : Fin 2) (j : Fin n) {G : Set (Fin n → ℝ)}
    (hG : G ⊆ insert (intCastVec (scrollGenerator hn a (Sum.inl ε)))
      ((intCastVec ∘ scrollGenerator hn a ∘ Sum.inr) '' ({j}ᶜ : Set (Fin n)))) :
    (PointedCone.hull ℝ G).IsFaceOf (scrollCone hn a ε {j}ᶜ) := by
  let M := insert (intCastVec (scrollGenerator hn a (Sum.inl ε)))
    ((intCastVec ∘ scrollGenerator hn a ∘ Sum.inr) '' ({j}ᶜ : Set (Fin n)))
  have hli : LinearIndepOn ℝ id M := by
    have h0 := ((isIntegralLattice_intCastVec n).linearIndependent_basis
      (scrollMaxBasis hn a ε j)).linearIndepOn_id
    change LinearIndepOn ℝ id (Set.range (intCastVec ∘ scrollMaxBasis hn a ε j)) at h0
    rwa [Set.range_comp, range_scrollMaxBasis, Set.image_insert_eq, Set.image_image] at h0
  have h := PointedCone.isFaceOf_hull_image hli (C := PointedCone.hull ℝ M)
    (by simp only [id_eq, Subtype.range_coe]) {x : M | x.1 ∈ G}
  rw [scrollCone]; convert h using 2; ext x; simp only [Set.mem_image, Subtype.exists, id_eq]
  exact ⟨fun hx ↦ ⟨x, hG hx, hx, rfl⟩, fun ⟨_, _, hx, hEq⟩ ↦ hEq ▸ hx⟩
private theorem isRegularCone_scrollMaxCone {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ)
    (ε : Fin 2) (j : Fin n) : IsRegularCone (intCastVec (d := n)) (scrollCone hn a ε {j}ᶜ) := by
  have hcone_eq : scrollCone hn a ε {j}ᶜ =
      PointedCone.hull ℝ (intCastVec '' ((scrollMaxBasis hn a ε j) '' Set.univ)) := by
    rw [scrollCone, Set.image_univ, range_scrollMaxBasis, Set.image_insert_eq, Set.image_image]; rfl
  rw [hcone_eq]; exact isRegularCone_hull_image_basis (isIntegralLattice_intCastVec n)
    (scrollMaxBasis hn a ε j) Set.univ
private theorem mem_scrollFiberCone_iff {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ)
    {S : Set (Fin n)} {y : Fin n → ℝ} :
    y ∈ scrollFiberCone hn a S ↔ ∃ c : Fin n → ℝ, (∀ i ∉ S, c i = 0) ∧ (∀ i, 0 ≤ c i) ∧
      ∑ i : Fin n, c i • intCastVec (scrollGenerator hn a (Sum.inr i)) = y := by
  rw [scrollFiberCone, PointedCone.mem_hull_image_iff_linearCombination]
  let g : Fin n → ℝ → (Fin n → ℝ) := fun i r ↦ r • intCastVec (scrollGenerator hn a (Sum.inr i))
  refine ⟨fun ⟨c, hcS, hc0, hcy⟩ ↦ ⟨c, (Finsupp.mem_supported' ℝ c).1 hcS, hc0, ?_⟩,
    fun ⟨c, hcS, hc0, hcy⟩ ↦ ⟨Finsupp.equivFunOnFinite.symm c,
      (Finsupp.mem_supported' ℝ _).2 hcS, hc0, ?_⟩⟩
  · rw [← hcy, Finsupp.linearCombination_apply]; exact (c.sum_fintype g fun _ ↦ zero_smul ℝ _).symm
  · rw [← hcy, Finsupp.linearCombination_apply]
    exact (Finsupp.equivFunOnFinite.symm c).sum_fintype g fun _ ↦ zero_smul ℝ _
private theorem sum_smul_scrollFiber_eq_zero_iff {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ)
    (c : Fin n → ℝ) : (∑ i : Fin n, c i • intCastVec (scrollGenerator hn a (Sum.inr i))) = 0 ↔
      ∃ t : ℝ, ∀ i, c i = t := by
  let z0 : Fin n := ⟨0, by omega⟩
  refine ⟨fun h ↦ ⟨c z0, fun i ↦ ?_⟩, fun ⟨t, ht⟩ ↦ ?_⟩
  · by_cases hi0 : i = ⟨0, by omega⟩; · subst hi0; rfl
    have hk := congrFun h i
    rw [Finset.sum_apply, Pi.zero_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ z0),
      Finset.sum_eq_single i] at hk
    · simp [hi0, z0] at hk; linarith
    · intro l hl hli; simp [hi0, show l ≠ ⟨0, by omega⟩ from Finset.ne_of_mem_erase hl, Ne.symm hli]
    · intro hnot; exact absurd (Finset.mem_erase.2 ⟨hi0, Finset.mem_univ i⟩) hnot
  · simp_rw [ht, ← Finset.smul_sum, ← map_sum, sum_scrollGenerator_inr, map_zero, smul_zero]
private theorem mem_scrollCone_iff {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ)
    {ε : Fin 2} {S : Set (Fin n)} {x : Fin n → ℝ} : x ∈ scrollCone hn a ε S ↔
      ∃ (t : ℝ) (c : Fin n → ℝ), 0 ≤ t ∧ (∀ i ∉ S, c i = 0) ∧ (∀ i, 0 ≤ c i) ∧
        t • intCastVec (scrollGenerator hn a (Sum.inl ε)) +
          ∑ i : Fin n, c i • intCastVec (scrollGenerator hn a (Sum.inr i)) = x := by
  rw [scrollCone]; change x ∈ Submodule.span _ _ ↔ _; rw [Submodule.mem_span_insert]
  refine ⟨fun ⟨t, z, hz, hxz⟩ ↦ ?_, fun ⟨t, c, ht, hcS, hc0, hxz⟩ ↦ ?_⟩
  · obtain ⟨c, hcS, hc0, hcz⟩ := (mem_scrollFiberCone_iff hn a).1 hz
    exact ⟨(t : ℝ), c, t.2, hcS, hc0, by rw [hxz, hcz]; rfl⟩
  · exact ⟨⟨t, ht⟩, _, (mem_scrollFiberCone_iff hn a).2 ⟨c, hcS, hc0, rfl⟩, hxz.symm⟩
private theorem scrollFiberCone_inf {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ)
    {S T : Set (Fin n)} (hS : S ≠ Set.univ) (hT : T ≠ Set.univ) :
    scrollFiberCone hn a S ⊓ scrollFiberCone hn a T = scrollFiberCone hn a (S ∩ T) := by
  refine le_antisymm (fun x ⟨hxS, hxT⟩ ↦ ?_)
    (le_inf (Submodule.span_mono (Set.image_mono Set.inter_subset_left))
      (Submodule.span_mono (Set.image_mono Set.inter_subset_right)))
  obtain ⟨c, hcS, hc0, hc⟩ := (mem_scrollFiberCone_iff hn a).1 hxS
  obtain ⟨d, hdT, hd0, hd⟩ := (mem_scrollFiberCone_iff hn a).1 hxT
  obtain ⟨t, ht⟩ := (sum_smul_scrollFiber_eq_zero_iff hn a (fun i ↦ c i - d i)).1 (by
    simp only [sub_smul, Finset.sum_sub_distrib, hc, hd, sub_self])
  obtain ⟨k, hk⟩ := (Set.ne_univ_iff_exists_notMem S).1 hS
  obtain ⟨l, hl⟩ := (Set.ne_univ_iff_exists_notMem T).1 hT
  have hk' : -d k = t := by simpa [hcS k hk] using ht k
  have hl' : c l = t := by simpa [hdT l hl] using ht l
  have ht0 : t = 0 := le_antisymm (by linarith [hd0 k]) (by linarith [hc0 l])
  refine (mem_scrollFiberCone_iff hn a).2 ⟨c, fun i hi ↦ ?_, hc0, hc⟩
  rcases not_and_or.1 hi with hiS | hiT; · exact hcS i hiS
  have := ht i; linarith [hdT i hiT]
private theorem scrollCone_inf_eq {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ)
    (ε₁ ε₂ : Fin 2) (j₁ j₂ : Fin n) : scrollCone hn a ε₁ {j₁}ᶜ ⊓ scrollCone hn a ε₂ {j₂}ᶜ =
      if ε₁ = ε₂ then scrollCone hn a ε₁ ({j₁}ᶜ ∩ {j₂}ᶜ)
      else scrollFiberCone hn a ({j₁}ᶜ ∩ {j₂}ᶜ) := by
  have hfib0 (c : Fin n → ℝ) :
      (∑ i : Fin n, c i • intCastVec (scrollGenerator hn a (Sum.inr i))) ⟨0, by omega⟩ = 0 := by
    simp [Finset.sum_apply]
  by_cases hε : ε₁ = ε₂
  · subst hε; simp only [↓reduceIte]
    refine le_antisymm (fun x ⟨hx1, hx2⟩ ↦ ?_) (le_inf
      (Submodule.span_mono (Set.insert_subset_insert (Set.image_mono Set.inter_subset_left)))
      (Submodule.span_mono (Set.insert_subset_insert (Set.image_mono Set.inter_subset_right))))
    obtain ⟨t₁, c₁, ht₁, hc₁, hc₁0, heq1⟩ := (mem_scrollCone_iff hn a).1 hx1
    obtain ⟨t₂, c₂, ht₂, hc₂, hc₂0, heq2⟩ := (mem_scrollCone_iff hn a).1 hx2
    have hx0_1 := congrFun heq1 ⟨0, by omega⟩; have hx0_2 := congrFun heq2 ⟨0, by omega⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hfib0, add_zero] at hx0_1 hx0_2
    have ht12 : t₁ = t₂ := by fin_cases ε₁ <;> simp at hx0_1 hx0_2 <;> linarith
    subst ht12
    have hmem_inf : (∑ i, c₁ i • intCastVec (scrollGenerator hn a (Sum.inr i))) ∈
        scrollFiberCone hn a {j₁}ᶜ ⊓ scrollFiberCone hn a {j₂}ᶜ :=
      ⟨(mem_scrollFiberCone_iff hn a).2 ⟨c₁, hc₁, hc₁0, rfl⟩,
        (mem_scrollFiberCone_iff hn a).2 ⟨c₂, hc₂, hc₂0,
          (add_left_cancel (heq1.trans heq2.symm)).symm⟩⟩
    rw [scrollFiberCone_inf hn a (by simp) (by simp)] at hmem_inf
    obtain ⟨c, hc, hc0, hceq⟩ := (mem_scrollFiberCone_iff hn a).1 hmem_inf
    exact (mem_scrollCone_iff hn a).2 ⟨t₁, c, ht₁, hc, hc0, by rw [hceq]; exact heq1⟩
  · simp only [hε, ↓reduceIte]
    refine le_antisymm (fun x ⟨hx1, hx2⟩ ↦ ?_) (le_inf
      (Submodule.span_mono ((Set.image_mono Set.inter_subset_left).trans (Set.subset_insert _ _)))
      (Submodule.span_mono ((Set.image_mono Set.inter_subset_right).trans (Set.subset_insert _ _))))
    obtain ⟨t₁, c₁, ht₁, hc₁, hc₁0, heq1⟩ := (mem_scrollCone_iff hn a).1 hx1
    obtain ⟨t₂, c₂, ht₂, hc₂, hc₂0, heq2⟩ := (mem_scrollCone_iff hn a).1 hx2
    have hx0_1 := congrFun heq1 ⟨0, by omega⟩; have hx0_2 := congrFun heq2 ⟨0, by omega⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hfib0, add_zero] at hx0_1 hx0_2
    have ht1_0 : t₁ = 0 := by
      fin_cases ε₁ <;> fin_cases ε₂ <;> simp at hε hx0_1 hx0_2 ⊢ <;> linarith
    have ht2_0 : t₂ = 0 := by
      fin_cases ε₁ <;> fin_cases ε₂ <;> simp at hε hx0_1 hx0_2 ⊢ <;> linarith
    rw [ht1_0, zero_smul, zero_add] at heq1; rw [ht2_0, zero_smul, zero_add] at heq2
    rw [← scrollFiberCone_inf hn a (by simp) (by simp)]
    exact ⟨(mem_scrollFiberCone_iff hn a).2 ⟨c₁, hc₁, hc₁0, heq1⟩,
      (mem_scrollFiberCone_iff hn a).2 ⟨c₂, hc₂, hc₂0, heq2⟩⟩
/-- The complete regular fan of the rational scroll `𝔽(a_1, ..., a_n)` on `Fin n → ℤ` (`2 ≤ n`). -/
noncomputable def rationalScrollFan {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ) :
    Fan (intCastVec (d := n)) :=
  Fan.ofCones (isIntegralLattice_intCastVec n)
    (Set.range fun p : Fin 2 × Fin n ↦ scrollCone hn a p.1 {p.2}ᶜ) (Set.finite_range _)
    (by rintro _ ⟨⟨ε, j⟩, rfl⟩; exact (isRegularCone_scrollMaxCone hn a ε j).toIsToricCone)
    (by
      rintro _ _ ⟨⟨ε₁, j₁⟩, rfl⟩ ⟨⟨ε₂, j₂⟩, rfl⟩; rw [scrollCone_inf_eq]; split_ifs
      · exact isFaceOf_scrollMaxCone_of_subset hn a ε₁ j₁
          (Set.insert_subset_insert (Set.image_mono Set.inter_subset_left))
      · exact isFaceOf_scrollMaxCone_of_subset hn a ε₁ j₁
          ((Set.image_mono Set.inter_subset_left).trans (Set.subset_insert _ _)))
private theorem mem_rationalScrollFan_cones {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ)
    {τ : PointedCone ℝ (Fin n → ℝ)} : τ ∈ (rationalScrollFan hn a).cones ↔
      ∃ (ε : Fin 2) (j : Fin n), τ.IsFaceOf (scrollCone hn a ε {j}ᶜ) := by
  rw [rationalScrollFan, Fan.mem_ofCones_cones]
  exact ⟨fun ⟨_, ⟨⟨ε, j⟩, rfl⟩, h⟩ ↦ ⟨ε, j, h⟩, fun ⟨ε, j, h⟩ ↦ ⟨_, ⟨⟨ε, j⟩, rfl⟩, h⟩⟩
/-- `rationalScrollFan hn a` is complete. -/
theorem isComplete_rationalScrollFan {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ) :
    (rationalScrollFan hn a).IsComplete := by
  rw [Fan.isComplete_iff]; intro x
  let z0 : Fin n := ⟨0, by omega⟩; have : Nonempty (Fin n) := ⟨z0⟩
  let ε : Fin 2 := if 0 ≤ x z0 then 0 else 1
  let t : ℝ := if 0 ≤ x z0 then x z0 else -x z0
  let y : Fin n → ℝ := x - t • intCastVec (scrollGenerator hn a (Sum.inl ε))
  have hy0 : y z0 = 0 := by by_cases hx0 : 0 ≤ x z0 <;> simp [y, t, ε, hx0, z0]
  let f : Fin n → ℝ := fun i ↦ if i = z0 then 0 else y i
  obtain ⟨j, hj⟩ := Finite.exists_min f
  refine ⟨scrollCone hn a ε {j}ᶜ,
    (mem_rationalScrollFan_cones hn a).2 ⟨ε, j, PointedCone.IsFaceOf.refl _⟩,
    (mem_scrollCone_iff hn a).2 ⟨t, fun i ↦ f i - f j, by dsimp [t]; split_ifs <;> linarith,
      fun i hi ↦ by rw [Set.mem_compl_iff, not_not, Set.mem_singleton_iff] at hi; subst hi; simp,
      fun i ↦ sub_nonneg.2 (hj i), ?_⟩⟩
  have hfib : (∑ i, (f i - f j) • intCastVec (scrollGenerator hn a (Sum.inr i))) = y := by
    ext l; rw [Finset.sum_apply]; by_cases hl0 : l = ⟨0, by omega⟩
    · subst hl0; simpa [z0] using hy0.symm
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0), Finset.sum_eq_single l]
      · simp [hl0, f, z0]
      · intro i hi hil; simp [hl0, show i ≠ ⟨0, by omega⟩ from Finset.ne_of_mem_erase hi, hil.symm]
      · intro hnot; exact absurd (Finset.mem_erase.2 ⟨hl0, Finset.mem_univ l⟩) hnot
  rw [hfib]; simp [y]
/-- `rationalScrollFan hn a` is regular (smooth). -/
theorem isRegular_rationalScrollFan {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ) :
    (rationalScrollFan hn a).IsRegular := by
  rw [rationalScrollFan, Fan.isRegular_ofCones_iff]
  rintro _ ⟨⟨ε, j⟩, rfl⟩; exact isRegularCone_scrollMaxCone hn a ε j
/-- `rationalScrollFan hn a` is simplicial. -/
theorem isSimplicial_rationalScrollFan {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ) :
    (rationalScrollFan hn a).IsSimplicial := (isRegular_rationalScrollFan hn a).isSimplicial
private lemma cyclicNext_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : cyclicNext i ≠ i := fun h ↦ by
  have hv := congrArg Fin.val h; simp only [cyclicNext_val] at hv
  by_cases hi1 : i.1 + 1 < n
  · rw [Nat.mod_eq_of_lt hi1] at hv; omega
  · rw [show i.1 + 1 = n by omega, Nat.mod_self] at hv; omega
private noncomputable def rationalScrollRay {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ)
    (r : ScrollRayIdx n) : (rationalScrollFan hn a).Ray :=
  ⟨⟨PointedCone.hull ℝ {intCastVec (scrollGenerator hn a r)}, by
    rw [mem_rationalScrollFan_cones]; cases r with
    | inl ε => exact ⟨ε, ⟨0, by omega⟩, isFaceOf_scrollMaxCone_of_subset hn a ε ⟨0, by omega⟩
        (Set.singleton_subset_iff.2 (Set.mem_insert _ _))⟩
    | inr i => exact ⟨0, cyclicNext i, isFaceOf_scrollMaxCone_of_subset hn a 0 (cyclicNext i)
        (Set.singleton_subset_iff.2 (Set.mem_insert_of_mem _
          ⟨i, (cyclicNext_ne_self hn i).symm, rfl⟩))⟩⟩,
    PointedCone.finrank_span_coe_hull_singleton fun h0 ↦
      (isPrimitive_scrollGenerator hn a r).ne_zero
        ((isIntegralLattice_intCastVec n).injective (by simpa using h0))⟩
private theorem rayGenerator_rationalScrollRay {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ)
    (r : ScrollRayIdx n) :
    (rationalScrollFan hn a).rayGenerator (rationalScrollRay hn a r) = scrollGenerator hn a r := by
  rw [Fan.rayGenerator_def]; symm
  refine (isPrimitiveGenerator_iff.2 ⟨?_, isPrimitive_scrollGenerator hn a r⟩).eq_primitiveGenerator
    (rationalScrollFan hn a).lattice
    ((rationalScrollFan hn a).isToricCone (rationalScrollRay hn a r).toCone.2)
  change intCastVec (scrollGenerator hn a r) ∈ ((rationalScrollRay hn a r).toToricRay
    (rationalScrollFan hn a) (rationalScrollRay hn a r).toCone le_rfl).toPointedCone
  rw [Fan.Ray.toPointedCone_toToricRay]; exact PointedCone.subset_hull (Set.mem_singleton _)
/-- Canonical bijection `Fin 2 ⊕ Fin n ≃ (rationalScrollFan hn a).Ray`. -/
noncomputable def rationalScrollRayEquiv {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ) :
    ScrollRayIdx n ≃ (rationalScrollFan hn a).Ray :=
  Equiv.ofBijective (rationalScrollRay hn a)
    ⟨fun r₁ r₂ hr ↦ scrollGenerator_injective hn a (by
        simpa only [rayGenerator_rationalScrollRay] using
          congrArg (rationalScrollFan hn a).rayGenerator hr), fun ρ ↦ by
      obtain ⟨ε, j, hface⟩ := (mem_rationalScrollFan_cones hn a).1 ρ.toCone.2
      have hface_eq := hface.eq_hull_inter_of_eq_hull rfl
      set G := insert (intCastVec (scrollGenerator hn a (Sum.inl ε)))
        ((intCastVec ∘ scrollGenerator hn a ∘ Sum.inr) '' ({j}ᶜ : Set (Fin n))) ∩
          (ρ.toCone.1 : Set _)
      have hGne : G.Nonempty := by
        by_contra he; rw [Set.not_nonempty_iff_eq_empty] at he
        exact (Fan.Ray.toCone_ne_bot _ ρ (by rw [hface_eq, he]; exact Submodule.span_empty)).elim
      obtain ⟨v, hvG⟩ := hGne
      have hv_ne : v ≠ 0 := by
        rcases hvG.1 with rfl | ⟨i, _, rfl⟩ <;> exact fun h0 ↦
          (isPrimitive_scrollGenerator hn a _).ne_zero
            ((isIntegralLattice_intCastVec n).injective (by simpa using h0))
      have hcone_eq := (ρ.toToricRay (rationalScrollFan hn a) ρ.toCone le_rfl).eq_hull_singleton
        (by rw [Fan.Ray.toPointedCone_toToricRay]
            exact ((rationalScrollFan hn a).isToricCone ρ.toCone.2).salient)
        (show v ∈ (ρ.toToricRay (rationalScrollFan hn a) ρ.toCone le_rfl).toPointedCone by
          rw [Fan.Ray.toPointedCone_toToricRay]; exact hvG.2) hv_ne
      rw [Fan.Ray.toPointedCone_toToricRay] at hcone_eq
      rcases hvG.1 with rfl | ⟨i, _, rfl⟩
      · exact ⟨Sum.inl ε, Subtype.ext (Subtype.ext hcone_eq.symm)⟩
      · exact ⟨Sum.inr i, Subtype.ext (Subtype.ext hcone_eq.symm)⟩⟩
/-- Cone underlying `rationalScrollRayEquiv hn a r`. -/
@[simp, grind =] theorem toCone_rationalScrollRayEquiv {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ)
    (r : ScrollRayIdx n) : (rationalScrollRayEquiv hn a r).toCone.1 =
      PointedCone.hull ℝ {intCastVec (scrollGenerator hn a r)} := by rfl
/-- Primitive ray generator of `rationalScrollRayEquiv hn a r`. -/
@[simp, grind =] theorem rayGenerator_rationalScrollRayEquiv {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ)
    (r : ScrollRayIdx n) :
    (rationalScrollFan hn a).rayGenerator (rationalScrollRayEquiv hn a r) =
      scrollGenerator hn a r := rayGenerator_rationalScrollRay hn a r

/-! ### 3. Class-Group Isomorphism `ℤ × ℤ`, Bigrading Nonnegativity, and Irrelevant Locus -/

private noncomputable def rationalScrollClassHom {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ) :
    ((rationalScrollFan hn a).Ray →₀ ℤ) →+ ℤ × ℤ where
  toFun D :=
    (D (rationalScrollRayEquiv hn a (Sum.inl 0)) + D (rationalScrollRayEquiv hn a (Sum.inl 1)) -
        ∑ i : Fin n, a i * D (rationalScrollRayEquiv hn a (Sum.inr i)),
      ∑ i : Fin n, D (rationalScrollRayEquiv hn a (Sum.inr i)))
  map_zero' := by simp
  map_add' _ _ := by
    ext
    · simp only [Finsupp.coe_add, Pi.add_apply, Prod.fst_add, mul_add, Finset.sum_add_distrib]; ring
    · simp [Finset.sum_add_distrib]
/-- Class-group isomorphism `Cl(𝔽(a_1, ..., a_n)) ≃+ ℤ × ℤ` sending `[D_{1,ε}] ↦ (1, 0)` and
`[D_{2,i}] ↦ (-a_i, 1)`. -/
noncomputable def rationalScrollClassGroupEquiv {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ) :
    (rationalScrollFan hn a).ToricClassGroup ≃+ ℤ × ℤ :=
  AddEquiv.ofBijective
    ((rationalScrollFan hn a).liftToricClassGroup (rationalScrollClassHom hn a) fun m ↦ by
      simp only [rationalScrollClassHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        Fan.principalDivisorHom_apply, rayGenerator_rationalScrollRayEquiv]
      ext
      · dsimp only [Prod.fst_zero]
        have ht (i : Fin n) : a i * m (scrollGenerator hn a (Sum.inr i)) =
            -(m ((-a i) • scrollGenerator hn a (Sum.inr i))) := by rw [map_zsmul]; ring
        simp_rw [ht]; rw [Finset.sum_neg_distrib, sub_neg_eq_add, ← map_sum, ← map_add, ← map_add,
          sum_scrollGenerator_rel1, map_zero]
      · dsimp; rw [← map_sum, sum_scrollGenerator_inr, map_zero])
    ⟨by
      rw [injective_iff_map_eq_zero]; intro c hc
      obtain ⟨D, rfl⟩ := (rationalScrollFan hn a).toToricClassGroup_surjective c
      rw [Fan.liftToricClassGroup_toToricClassGroup] at hc
      let e := rationalScrollRayEquiv hn a; let z0 : Fin n := ⟨0, by omega⟩
      have h1 : D (e (Sum.inl 0)) + D (e (Sum.inl 1)) - ∑ i, a i * D (e (Sum.inr i)) = 0 :=
        congrArg Prod.fst hc
      have h2 : ∑ i, D (e (Sum.inr i)) = 0 := congrArg Prod.snd hc
      let m : (Fin n → ℤ) →+ ℤ :=
        { toFun := fun v ↦ D (e (Sum.inl 0)) * v z0 +
            ∑ k ∈ Finset.univ.erase z0, D (e (Sum.inr k)) * v k
          map_zero' := by simp
          map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]; ring }
      rw [Fan.toToricClassGroup_eq_zero_iff]; refine ⟨m, Finsupp.ext fun ρ ↦ ?_⟩
      obtain ⟨r, rfl⟩ := e.surjective ρ
      rw [Fan.principalDivisorHom_apply, show (rationalScrollFan hn a).rayGenerator (e r) =
        scrollGenerator hn a r from rayGenerator_rationalScrollRayEquiv hn a r]
      dsimp only [m, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      have h2' : ∑ k ∈ Finset.univ.erase z0, D (e (Sum.inr k)) = -D (e (Sum.inr z0)) := by
        linarith [Finset.add_sum_erase Finset.univ (fun i ↦ D (e (Sum.inr i))) (Finset.mem_univ z0)]
      cases r with
      | inl ε =>
        fin_cases ε
        · change D (e (Sum.inl 0)) * scrollGenerator hn a (Sum.inl 0) z0 +
            ∑ k ∈ Finset.univ.erase z0, D (e (Sum.inr k)) * scrollGenerator hn a (Sum.inl 0) k =
            D (e (Sum.inl 0))
          rw [Finset.sum_eq_zero fun k hk ↦ by
            simp [z0, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk)], add_zero]; simp [z0]
        · change D (e (Sum.inl 0)) * scrollGenerator hn a (Sum.inl 1) z0 +
            ∑ k ∈ Finset.univ.erase z0, D (e (Sum.inr k)) * scrollGenerator hn a (Sum.inl 1) k =
            D (e (Sum.inl 1))
          have hsum : (∑ k ∈ Finset.univ.erase z0, D (e (Sum.inr k)) *
              scrollGenerator hn a (Sum.inl 1) k) = ∑ i, a i * D (e (Sum.inr i)) := by
            rw [Finset.sum_congr rfl fun k hk ↦ show D (e (Sum.inr k)) *
                scrollGenerator hn a (Sum.inl 1) k =
                a k * D (e (Sum.inr k)) - a z0 * D (e (Sum.inr k)) by
                simp only [scrollGenerator_inl_one,
                  show k ≠ ⟨0, by omega⟩ from Finset.ne_of_mem_erase hk, ↓reduceIte]; ring,
              Finset.sum_sub_distrib, ← Finset.mul_sum, h2', mul_neg, sub_neg_eq_add,
              add_comm _ (a z0 * _)]
            exact Finset.add_sum_erase Finset.univ (fun i ↦ a i * D (e (Sum.inr i)))
              (Finset.mem_univ z0)
          rw [hsum]; simp only [scrollGenerator_inl_one, z0, ↓reduceIte]; linarith
      | inr i =>
        simp only [z0, scrollGenerator_inr_apply, ↓reduceIte, mul_zero, zero_add]
        by_cases hi0 : i = ⟨0, by omega⟩
        · subst hi0
          rw [Finset.sum_congr rfl fun k hk ↦ show D (e (Sum.inr k)) *
              (if k = ⟨0, by omega⟩ then 0 else -1) = -D (e (Sum.inr k)) by
              simp [show k ≠ ⟨0, by omega⟩ from Finset.ne_of_mem_erase hk],
            Finset.sum_neg_distrib]; exact neg_eq_iff_eq_neg.2 h2'
        · rw [Finset.sum_eq_single i]
          · simp [hi0]
          · intro k hk hki; simp [show k ≠ ⟨0, by omega⟩ from Finset.ne_of_mem_erase hk, hi0, hki]
          · intro hnot; exact absurd (Finset.mem_erase.2 ⟨hi0, Finset.mem_univ i⟩) hnot,
    fun ⟨α, β⟩ ↦ by
      let e := rationalScrollRayEquiv hn a; let z0 : Fin n := ⟨0, by omega⟩
      let D := Finsupp.single (e (Sum.inl 0)) (α + β * a z0) + Finsupp.single (e (Sum.inr z0)) β
      refine ⟨(rationalScrollFan hn a).toToricClassGroup D, ?_⟩
      rw [Fan.liftToricClassGroup_toToricClassGroup]
      dsimp only [rationalScrollClassHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      have hDi (i : Fin n) (hiz : i ≠ z0) : D (e (Sum.inr i)) = 0 := by
        simp [D, e.injective.eq_iff, hiz.symm]
      rw [Finset.sum_eq_single z0 (fun i _ hiz ↦ by rw [hDi i hiz, mul_zero])
          (fun h ↦ absurd (Finset.mem_univ z0) h),
        Finset.sum_eq_single z0 (fun i _ hiz ↦ hDi i hiz) (fun h ↦ absurd (Finset.mem_univ z0) h)]
      change (D (e (Sum.inl 0)) + D (e (Sum.inl 1)) - a z0 * D (e (Sum.inr z0)),
        D (e (Sum.inr z0))) = (α, β)
      simp only [D, Finsupp.add_apply, Finsupp.single_apply, e.injective.eq_iff]
      have h01 : (Sum.inl 0 : ScrollRayIdx n) ≠ Sum.inl 1 := by simp
      have h0z : (Sum.inl 0 : ScrollRayIdx n) ≠ Sum.inr z0 := by simp
      have h1z : (Sum.inr z0 : ScrollRayIdx n) ≠ Sum.inl 1 := by simp
      simp only [↓reduceIte, h01, h0z, h0z.symm, h1z]; ext <;> dsimp <;> ring⟩
/-- Action of `rationalScrollClassGroupEquiv hn a` on a Weil divisor class `[D]`. -/
@[simp, grind =] theorem rationalScrollClassGroupEquiv_toToricClassGroup {n : ℕ} (hn : 2 ≤ n)
    (a : Fin n → ℤ) (D : (rationalScrollFan hn a).Ray →₀ ℤ) :
    rationalScrollClassGroupEquiv hn a ((rationalScrollFan hn a).toToricClassGroup D) =
      (D (rationalScrollRayEquiv hn a (Sum.inl 0)) + D (rationalScrollRayEquiv hn a (Sum.inl 1)) -
          ∑ i : Fin n, a i * D (rationalScrollRayEquiv hn a (Sum.inr i)),
        ∑ i : Fin n, D (rationalScrollRayEquiv hn a (Sum.inr i))) := by
  change (rationalScrollFan hn a).liftToricClassGroup (rationalScrollClassHom hn a) _
    ((rationalScrollFan hn a).toToricClassGroup D) = _
  rw [Fan.liftToricClassGroup_toToricClassGroup]; rfl
/-- Each base-section Cox variable `z_{1,ε}` has bidegree `(1, 0)` in `ℤ × ℤ`. -/
@[grind =] theorem rationalScrollClassGroupEquiv_coxRayWeight_inl {n : ℕ} (hn : 2 ≤ n)
    (a : Fin n → ℤ) (ε : Fin 2) : rationalScrollClassGroupEquiv hn a
      ((rationalScrollFan hn a).coxRayWeight (rationalScrollRayEquiv hn a (Sum.inl ε))) =
      (1, 0) := by
  rw [Fan.coxRayWeight_apply, rationalScrollClassGroupEquiv_toToricClassGroup]
  have hinr (i : Fin n) : (rationalScrollFan hn a).primeDivisor
      (rationalScrollRayEquiv hn a (Sum.inl ε)) (rationalScrollRayEquiv hn a (Sum.inr i)) = 0 :=
    Fan.primeDivisor_apply_of_ne _ ((rationalScrollRayEquiv hn a).injective.ne (by simp))
  simp only [hinr, mul_zero, Finset.sum_const_zero, sub_zero]
  have h01 : rationalScrollRayEquiv hn a (Sum.inl 0) ≠ rationalScrollRayEquiv hn a (Sum.inl 1) :=
    (rationalScrollRayEquiv hn a).injective.ne (by simp)
  fin_cases ε
  · simp [Fan.primeDivisor_apply_of_ne _ h01.symm]
  · simp [Fan.primeDivisor_apply_of_ne _ h01]
/-- Each fiber Cox variable `z_{2,i}` has bidegree `(-a i, 1)` in `ℤ × ℤ`. -/
@[grind =] theorem rationalScrollClassGroupEquiv_coxRayWeight_inr {n : ℕ} (hn : 2 ≤ n)
    (a : Fin n → ℤ) (i : Fin n) : rationalScrollClassGroupEquiv hn a
      ((rationalScrollFan hn a).coxRayWeight (rationalScrollRayEquiv hn a (Sum.inr i))) =
      (-a i, 1) := by
  rw [Fan.coxRayWeight_apply, rationalScrollClassGroupEquiv_toToricClassGroup]
  have hinl (ε : Fin 2) : rationalScrollRayEquiv hn a (Sum.inl ε) ≠
      rationalScrollRayEquiv hn a (Sum.inr i) :=
    (rationalScrollRayEquiv hn a).injective.ne (by simp)
  simp only [Fan.primeDivisor_apply_of_ne _ (hinl _), add_zero, zero_sub]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
  · simp
  · intro l _ hli; exact Fan.primeDivisor_apply_of_ne _
      ((rationalScrollRayEquiv hn a).injective.ne (by simp [hli]))
  · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro l _ hli
    rw [Fan.primeDivisor_apply_of_ne _ ((rationalScrollRayEquiv hn a).injective.ne (by simp [hli])),
      mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi
/-- Bidegree of a monomial exponent `b : (rationalScrollFan hn a).Ray →₀ ℕ` in `ℤ × ℤ`. -/
@[grind =] theorem rationalScrollClassGroupEquiv_coxDegreeHom {n : ℕ} (hn : 2 ≤ n)
    (a : Fin n → ℤ) (b : (rationalScrollFan hn a).Ray →₀ ℕ) :
    rationalScrollClassGroupEquiv hn a ((rationalScrollFan hn a).coxDegreeHom b) =
      ((b (rationalScrollRayEquiv hn a (Sum.inl 0)) : ℤ) +
          (b (rationalScrollRayEquiv hn a (Sum.inl 1)) : ℤ) -
          ∑ i : Fin n, a i * (b (rationalScrollRayEquiv hn a (Sum.inr i)) : ℤ),
        ∑ i : Fin n, (b (rationalScrollRayEquiv hn a (Sum.inr i)) : ℤ)) := by
  rw [Fan.coxDegreeHom_apply, rationalScrollClassGroupEquiv_toToricClassGroup]; simp
/-- Nonzero `α`-homogeneous Cox polynomials have `0 ≤ (rationalScrollClassGroupEquiv hn a α).2`. -/
theorem rationalScroll_snd_degree_nonneg {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ)
    {R : Type*} [CommSemiring R] {α : (rationalScrollFan hn a).ToricClassGroup}
    {P : (rationalScrollFan hn a).CoxRing R}
    (hP : P ∈ (rationalScrollFan hn a).coxHomogeneousSubmodule R α) (hP0 : P ≠ 0) :
    0 ≤ (rationalScrollClassGroupEquiv hn a α).2 := by
  obtain ⟨b, hb⟩ := MvPolynomial.support_nonempty.2 hP0
  rw [← (rationalScrollFan hn a).mem_coxHomogeneousSubmodule_iff.1 hP b hb,
    rationalScrollClassGroupEquiv_coxDegreeHom]
  dsimp only; exact Finset.sum_nonneg fun _ _ ↦ (Nat.cast_nonneg _ : (0 : ℤ) ≤ _)
/-- When `∀ i, a i ≤ 0`, nonzero `α`-homogeneous Cox polynomials also have
`0 ≤ (rationalScrollClassGroupEquiv hn a α).1`. -/
theorem rationalScroll_fst_degree_nonneg_of_nonpos {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℤ}
    (ha : ∀ i, a i ≤ 0) {R : Type*} [CommSemiring R]
    {α : (rationalScrollFan hn a).ToricClassGroup} {P : (rationalScrollFan hn a).CoxRing R}
    (hP : P ∈ (rationalScrollFan hn a).coxHomogeneousSubmodule R α) (hP0 : P ≠ 0) :
    0 ≤ (rationalScrollClassGroupEquiv hn a α).1 := by
  obtain ⟨b, hb⟩ := MvPolynomial.support_nonempty.2 hP0
  rw [← (rationalScrollFan hn a).mem_coxHomogeneousSubmodule_iff.1 hP b hb,
    rationalScrollClassGroupEquiv_coxDegreeHom]; dsimp only
  have hsum : ∑ i : Fin n, a i * (b (rationalScrollRayEquiv hn a (Sum.inr i)) : ℤ) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦
      mul_nonpos_of_nonpos_of_nonneg (ha i) (Nat.cast_nonneg _ : (0 : ℤ) ≤ _)
  have h0 := (Nat.cast_nonneg (b (rationalScrollRayEquiv hn a (Sum.inl 0))) : (0 : ℤ) ≤ _)
  have h1 := (Nat.cast_nonneg (b (rationalScrollRayEquiv hn a (Sum.inl 1))) : (0 : ℤ) ≤ _)
  linarith
private theorem toCone_rationalScrollRayEquiv_le_scrollMaxCone_iff {n : ℕ} (hn : 2 ≤ n)
    (a : Fin n → ℤ) (ε : Fin 2) (j : Fin n) (r : ScrollRayIdx n) :
    (rationalScrollRayEquiv hn a r).toCone.1 ≤ scrollCone hn a ε {j}ᶜ ↔
      r = Sum.inl ε ∨ ∃ i : Fin n, i ≠ j ∧ r = Sum.inr i := by
  rw [toCone_rationalScrollRayEquiv, Submodule.span_le, Set.singleton_subset_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨t, c, ht, hcj, hc0, heq⟩ := (mem_scrollCone_iff hn a).1 h
    have hfib0 : (∑ i : Fin n, c i • intCastVec (scrollGenerator hn a (Sum.inr i)))
        ⟨0, by omega⟩ = 0 := by simp [Finset.sum_apply]
    have heq0 := congrFun heq ⟨0, by omega⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hfib0, add_zero] at heq0
    cases r with
    | inl δ =>
      refine Or.inl (congrArg Sum.inl ?_)
      fin_cases δ <;> fin_cases ε <;> simp at heq0 ⊢ <;> linarith
    | inr i₀ =>
      refine Or.inr ⟨i₀, fun hij ↦ ?_, rfl⟩; subst hij
      simp only [intCastVec_apply, scrollGenerator_inr_apply, ↓reduceIte, Int.cast_zero] at heq0
      have ht0 : t = 0 := by fin_cases ε <;> simp at heq0 <;> linarith
      rw [ht0, zero_smul, zero_add] at heq
      obtain ⟨s, hs⟩ := (sum_smul_scrollFiber_eq_zero_iff hn a
        (fun i ↦ c i - if i = i₀ then 1 else 0)).1 (by
        simp [sub_smul, Finset.sum_sub_distrib, ite_smul, heq])
      have hsj : s = -1 := by
        have := hs i₀; have hci0 := hcj i₀ (by simp); simp [hci0] at this; linarith
      have hsk := hs (cyclicNext i₀)
      simp [cyclicNext_ne_self hn i₀] at hsk; linarith [hc0 (cyclicNext i₀)]
  · rintro (rfl | ⟨i, hij, rfl⟩)
    · exact PointedCone.subset_hull (Set.mem_insert _ _)
    · exact PointedCone.subset_hull (Set.mem_insert_of_mem _ ⟨i, hij, rfl⟩)
/-- A point `z` lies in the Cox irrelevant locus of `rationalScrollFan hn a` iff either both base
coordinates `z_{1,0}, z_{1,1}` vanish or all `n` fiber coordinates `z_{2,i}` vanish. -/
theorem mem_coxIrrelevantLocus_rationalScrollFan_iff {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ)
    {K : Type*} [CommSemiring K] [NoZeroDivisors K] [Nontrivial K]
    {z : (rationalScrollFan hn a).Ray → K} :
    z ∈ (rationalScrollFan hn a).coxIrrelevantLocus K ↔
      (∀ ε : Fin 2, z (rationalScrollRayEquiv hn a (Sum.inl ε)) = 0) ∨
        (∀ i : Fin n, z (rationalScrollRayEquiv hn a (Sum.inr i)) = 0) := by
  rw [(rationalScrollFan hn a).mem_coxIrrelevantLocus_iff_forall_cone_exists_ray]
  refine ⟨fun hz ↦ ?_, fun hor σ ↦ ?_⟩
  · by_contra! hnot; obtain ⟨⟨ε₁, hε₁⟩, ⟨j, hj⟩⟩ := hnot
    let ε : Fin 2 := if ε₁ = 0 then 1 else 0
    obtain ⟨ρ, hρnot, hzρ⟩ := hz ⟨scrollCone hn a ε {j}ᶜ,
      (mem_rationalScrollFan_cones hn a).2 ⟨ε, j, PointedCone.IsFaceOf.refl _⟩⟩
    obtain ⟨r, rfl⟩ := (rationalScrollRayEquiv hn a).surjective ρ
    have hnot_mem := mt (toCone_rationalScrollRayEquiv_le_scrollMaxCone_iff hn a ε j r).2 hρnot
    cases r with
    | inl δ =>
      have hδε : δ ≠ ε := fun hEq ↦ hnot_mem (Or.inl (congrArg Sum.inl hEq))
      have hδε₁ : δ = ε₁ := by fin_cases ε₁ <;> fin_cases δ <;> simp [ε] at hδε ⊢
      exact hε₁ (hδε₁ ▸ hzρ)
    | inr i => exact hj ((by_contra fun hij ↦ hnot_mem (Or.inr ⟨i, hij, rfl⟩)) ▸ hzρ)
  · obtain ⟨ε, j, hface⟩ := (mem_rationalScrollFan_cones hn a).1 σ.2
    rcases hor with hbase | hfib
    · let δ : Fin 2 := if ε = 0 then 1 else 0
      have hδε : δ ≠ ε := by fin_cases ε <;> decide
      refine ⟨rationalScrollRayEquiv hn a (Sum.inl δ), fun hle ↦ ?_, hbase δ⟩
      rcases (toCone_rationalScrollRayEquiv_le_scrollMaxCone_iff hn a ε j (Sum.inl δ)).1
          ((Subtype.coe_le_coe.2 hle).trans hface.le) with hEq | ⟨_, _, hEq⟩
      · exact hδε (Sum.inl.inj hEq)
      · nomatch hEq
    · refine ⟨rationalScrollRayEquiv hn a (Sum.inr j), fun hle ↦ ?_, hfib j⟩
      rcases (toCone_rationalScrollRayEquiv_le_scrollMaxCone_iff hn a ε j (Sum.inr j)).1
          ((Subtype.coe_le_coe.2 hle).trans hface.le) with hEq | ⟨i, hij, hEq⟩
      · nomatch hEq
      · exact hij (Sum.inr.inj hEq).symm

/-! ### 4. Radial Relations, Derivations, and Euler Weights -/

/-- First integral ray relation `(1, 1, -a_1, ..., -a_n)` on `rationalScrollFan hn a`. -/
noncomputable def rationalScrollRadialRelation1 {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ) :
    (rationalScrollFan hn a).Ray → ℤ :=
  fun ρ ↦ match (rationalScrollRayEquiv hn a).symm ρ with | Sum.inl _ => 1 | Sum.inr i => -a i
/-- Second integral ray relation `(0, 0, 1, ..., 1)` on `rationalScrollFan hn a`. -/
noncomputable def rationalScrollRadialRelation2 {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ) :
    (rationalScrollFan hn a).Ray → ℤ :=
  fun ρ ↦ match (rationalScrollRayEquiv hn a).symm ρ with | Sum.inl _ => 0 | Sum.inr _ => 1
/-- Evaluation of `rationalScrollRadialRelation1` on `rationalScrollRayEquiv hn a r`. -/
@[simp, grind =] theorem rationalScrollRadialRelation1_apply_ray {n : ℕ} (hn : 2 ≤ n)
    (a : Fin n → ℤ) (r : ScrollRayIdx n) :
    rationalScrollRadialRelation1 hn a (rationalScrollRayEquiv hn a r) =
      match r with | Sum.inl _ => 1 | Sum.inr i => -a i := by
  unfold rationalScrollRadialRelation1; rw [Equiv.symm_apply_apply]; cases r <;> rfl
/-- Evaluation of `rationalScrollRadialRelation2` on `rationalScrollRayEquiv hn a r`. -/
@[simp, grind =] theorem rationalScrollRadialRelation2_apply_ray {n : ℕ} (hn : 2 ≤ n)
    (a : Fin n → ℤ) (r : ScrollRayIdx n) :
    rationalScrollRadialRelation2 hn a (rationalScrollRayEquiv hn a r) =
      match r with | Sum.inl _ => 0 | Sum.inr _ => 1 := by
  unfold rationalScrollRadialRelation2; rw [Equiv.symm_apply_apply]; cases r <;> rfl
/-- `rationalScrollRadialRelation1 hn a` is an integral ray relation. -/
theorem isRayRelation_rationalScrollRadialRelation1 {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ) :
    (rationalScrollFan hn a).IsRayRelation ℤ (rationalScrollRadialRelation1 hn a) := by
  rw [Fan.isRayRelation_int_iff]; dsimp only; let _ := Fintype.ofFinite (rationalScrollFan hn a).Ray
  rw [← Equiv.sum_comp (rationalScrollRayEquiv hn a), Fintype.sum_sum_type, Fin.sum_univ_two]
  simpa [add_assoc] using sum_scrollGenerator_rel1 hn a
/-- `rationalScrollRadialRelation2 hn a` is an integral ray relation. -/
theorem isRayRelation_rationalScrollRadialRelation2 {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ) :
    (rationalScrollFan hn a).IsRayRelation ℤ (rationalScrollRadialRelation2 hn a) := by
  rw [Fan.isRayRelation_int_iff]; dsimp only; let _ := Fintype.ofFinite (rationalScrollFan hn a).Ray
  rw [← Equiv.sum_comp (rationalScrollRayEquiv hn a), Fintype.sum_sum_type, Fin.sum_univ_two]
  simp [sum_scrollGenerator_inr]
/-- Action of the first radial derivation `R_1` on `X ρ_r`. -/
theorem radialDerivation_rationalScroll1_X {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ)
    (R : Type*) [CommRing R] (r : ScrollRayIdx n) :
    (rationalScrollFan hn a).radialDerivation (fun ρ ↦ (rationalScrollRadialRelation1 hn a ρ : R))
      (MvPolynomial.X (rationalScrollRayEquiv hn a r)) =
      (match r with | Sum.inl _ => (1 : R) | Sum.inr i => (-a i : R)) •
        MvPolynomial.X (rationalScrollRayEquiv hn a r) := by cases r <;> simp
/-- Action of the second radial derivation `R_2` on `X ρ_r`. -/
theorem radialDerivation_rationalScroll2_X {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ)
    (R : Type*) [CommRing R] (r : ScrollRayIdx n) :
    (rationalScrollFan hn a).radialDerivation (fun ρ ↦ (rationalScrollRadialRelation2 hn a ρ : R))
      (MvPolynomial.X (rationalScrollRayEquiv hn a r)) =
      (match r with | Sum.inl _ => (0 : R) | Sum.inr _ => (1 : R)) •
        MvPolynomial.X (rationalScrollRayEquiv hn a r) := by cases r <;> simp
/-- First Euler weight equals `(rationalScrollClassGroupEquiv hn a α).1`. -/
@[simp, grind =] theorem eulerWeight_rationalScrollRadialRelation1 {n : ℕ} (hn : 2 ≤ n)
    (a : Fin n → ℤ) (α : (rationalScrollFan hn a).ToricClassGroup) :
    (rationalScrollFan hn a).eulerWeight (rationalScrollRadialRelation1 hn a)
      (isRayRelation_rationalScrollRadialRelation1 hn a) α =
      (rationalScrollClassGroupEquiv hn a α).1 := by
  obtain ⟨D, rfl⟩ := (rationalScrollFan hn a).toToricClassGroup_surjective α
  let _ := Fintype.ofFinite (rationalScrollFan hn a).Ray
  rw [Fan.eulerWeight_toToricClassGroup,
    D.sum_fintype _ (fun ρ ↦ zero_smul ℤ (rationalScrollRadialRelation1 hn a ρ)),
    ← Equiv.sum_comp (rationalScrollRayEquiv hn a), Fintype.sum_sum_type, Fin.sum_univ_two,
    rationalScrollClassGroupEquiv_toToricClassGroup]
  simp only [rationalScrollRadialRelation1_apply_ray, zsmul_eq_mul, mul_one, mul_neg,
    Finset.sum_neg_distrib, sub_eq_add_neg]
  congr 1; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
/-- Second Euler weight equals `(rationalScrollClassGroupEquiv hn a α).2`. -/
@[simp, grind =] theorem eulerWeight_rationalScrollRadialRelation2 {n : ℕ} (hn : 2 ≤ n)
    (a : Fin n → ℤ) (α : (rationalScrollFan hn a).ToricClassGroup) :
    (rationalScrollFan hn a).eulerWeight (rationalScrollRadialRelation2 hn a)
      (isRayRelation_rationalScrollRadialRelation2 hn a) α =
      (rationalScrollClassGroupEquiv hn a α).2 := by
  obtain ⟨D, rfl⟩ := (rationalScrollFan hn a).toToricClassGroup_surjective α
  let _ := Fintype.ofFinite (rationalScrollFan hn a).Ray
  rw [Fan.eulerWeight_toToricClassGroup,
    D.sum_fintype _ (fun ρ ↦ zero_smul ℤ (rationalScrollRadialRelation2 hn a ρ)),
    ← Equiv.sum_comp (rationalScrollRayEquiv hn a), Fintype.sum_sum_type, Fin.sum_univ_two,
    rationalScrollClassGroupEquiv_toToricClassGroup]; simp

end RationalScroll

end Papers.arxiv_1904_12229
