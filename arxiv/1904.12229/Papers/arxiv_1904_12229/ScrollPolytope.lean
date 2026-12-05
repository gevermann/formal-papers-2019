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

public import PaperLib.Geometry.Toric.NormalFan
public import Papers.arxiv_1904_12229.RationalScroll

import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Normed.Module.FiniteDimension

/-!
# Rational Normal Scroll Polytopes, Delzant Property, and Normal Fan Identification

This module formalizes the `n`-dimensional rational scroll polytope `P_{a₀,…,a_{n-1}} ⊂ (ℝⁿ)*`
from Section 2.4, Example 3 (lines 476–480 and 488–490) of `arXiv:1904.12229v2` (`2 ≤ n`,
`1 ≤ a₀`, `Monotone a`):
- Facet presentation `scrollPolytopeSupport`, `2 * n` distinct integral vertices `scrollVertex`,
  and convex-hull identification `convexHull_scrollVertices_eq_facetPolyhedron`.
- Boundedness, smooth vertices, and the Delzant property `isDelzant_scrollPolytope`.
- Exact equality of the Delzant normal fan and `rationalScrollFan`
  (`scrollPolytopeNormalFan_eq_rationalScrollFan`).

Projectivity (`exists_isStrictlyUpperConvex_rationalScrollFan`), the 2D scroll polygon `P_{a,b}`,
its `a + b + 2` lattice-point count, and the Hirzebruch isomorphism `𝔽(a, b) ≅ ℋ_{b - a}` live in
`Papers.arxiv_1904_12229.ScrollSurface`, while the projective embedding lives in
`Papers.arxiv_1904_12229.ScrollEmbedding`.

## Main declarations
- `Papers.arxiv_1904_12229.scrollDual`, `Papers.arxiv_1904_12229.scrollPolytopeSupport`,
  `Papers.arxiv_1904_12229.scrollVertex`, `Papers.arxiv_1904_12229.scrollVertices`,
  `Papers.arxiv_1904_12229.scrollVertex_injective`,
  `Papers.arxiv_1904_12229.ncard_scrollVertices`,
  `Papers.arxiv_1904_12229.apply_scrollGenerator`,
  `Papers.arxiv_1904_12229.mem_facetPolyhedron_scroll_iff`,
  `Papers.arxiv_1904_12229.convexHull_scrollVertices_eq_facetPolyhedron`.
- `Papers.arxiv_1904_12229.isDelzant_scrollPolytope`,
  `Papers.arxiv_1904_12229.scrollPolytopeNormalFan_eq_rationalScrollFan`.

## Formalization Notes
Compiled source `main.tex` (`arXiv:1904.12229v2`), Section 2.4,
Example 3 (lines 476–480 and 488–490). Lines 481–486 write `ℙ^{a+b+2}`, `ℙ^{a+1}`, `ℙ^{b+1}`,
and `$P_{a,b}$ is the Zariski closure`; see `Papers.arxiv_1904_12229.ScrollEmbedding` and
`Papers.arxiv_1904_12229.Errata`.
-/

public section

namespace Papers.arxiv_1904_12229

open TauCeti TauCeti.Toric

section ScrollPolytopeND

/-! ### 1. Dual Embedding, Facet Presentation, Vertices, and Convex Hull -/

/-- Embed `y : Fin n → ℝ` into `(ℝⁿ)*` as `v ↦ ∑ k, y k * v k`. -/
noncomputable def scrollDual {n : ℕ} (y : Fin n → ℝ) : StrongDual ℝ (Fin n → ℝ) :=
  ∑ k : Fin n, y k • ContinuousLinearMap.proj k

@[simp] theorem scrollDual_apply {n : ℕ} (y v : Fin n → ℝ) :
    scrollDual y v = ∑ k : Fin n, y k * v k := by
  simp [scrollDual, smul_apply, smul_eq_mul]

/-- Evaluating `scrollDual y` on standard basis vector `e_k` yields `y k`. -/
theorem scrollDual_apply_single {n : ℕ} (y : Fin n → ℝ) (k : Fin n) :
    scrollDual y (Pi.single k 1) = y k := by
  simp [Pi.single_apply]

private lemma eq_scrollDual {n : ℕ} (x : StrongDual ℝ (Fin n → ℝ)) :
    x = scrollDual fun k ↦ x (Pi.single k 1) := by
  ext v
  have hv : v = ∑ k : Fin n, v k • Pi.single k (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul, scrollDual_apply]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private lemma intCastVec_eq_sum {n : ℕ} (v : Fin n → ℤ) :
    (Int.castAddHom ℝ).compLeft (Fin n) v =
      ∑ k : Fin n, (v k : ℝ) • Pi.single k (1 : ℝ) := by
  ext j; simp [Finset.sum_apply, Pi.single_apply]

/-- Support constants `(0, -a₀, -1, 0, …, 0)` cutting out the `n`-dimensional rational scroll
polytope `P_{a₀,…,a_{n-1}}`. -/
def scrollPolytopeSupport {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ) : ScrollRayIdx n → ℝ
  | Sum.inl 0 => 0
  | Sum.inl 1 => -(a ⟨0, by omega⟩ : ℝ)
  | Sum.inr i => if i = ⟨0, by omega⟩ then -1 else 0

/-- First base support constant `c_{1,0} = 0`. -/
theorem scrollPolytopeSupport_inl_zero {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ) :
    scrollPolytopeSupport hn a (Sum.inl 0) = 0 := by rfl

/-- Second base support constant `c_{1,1} = -a₀`. -/
theorem scrollPolytopeSupport_inl_one {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ) :
    scrollPolytopeSupport hn a (Sum.inl 1) = -(a ⟨0, by omega⟩ : ℝ) := by rfl

/-- Fiber support constant `c_{2,i} = -1` for `i = 0` and `0` otherwise. -/
theorem scrollPolytopeSupport_inr {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ) (i : Fin n) :
    scrollPolytopeSupport hn a (Sum.inr i) = if i = ⟨0, by omega⟩ then -1 else 0 := by rfl

/-- The `2n` integral vertices `0`, `a₀ e₀`, `e_j`, `a_j e₀ + e_j` (`j ≠ 0`) of `P_{a₀,…,a_{n-1}}`
inside `(ℝⁿ)*`. -/
noncomputable def scrollVertex {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ)
    (ε : Fin 2) (j : Fin n) : StrongDual ℝ (Fin n → ℝ) :=
  scrollDual fun k ↦
    if k = ⟨0, by omega⟩ then (if ε = 0 then 0 else (a j : ℝ))
    else if k = j then 1 else 0

/-- Unfolding equation for `scrollVertex`. -/
theorem scrollVertex_def {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ) (ε : Fin 2) (j : Fin n) :
    scrollVertex hn a ε j = scrollDual fun k ↦
      if k = ⟨0, by omega⟩ then (if ε = 0 then 0 else (a j : ℝ))
      else if k = j then 1 else 0 := by rfl

/-- Coordinate-sum evaluation of `scrollVertex` on any vector `v : Fin n → ℝ`. -/
theorem scrollVertex_apply {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ) (ε : Fin 2) (j : Fin n)
    (v : Fin n → ℝ) :
    scrollVertex hn a ε j v = ∑ k : Fin n,
      (if k = ⟨0, by omega⟩ then (if ε = 0 then 0 else (a j : ℝ))
        else if k = j then 1 else 0) * v k := by
  rw [scrollVertex_def, scrollDual_apply]

/-- The set of `2n` vertices of `P_{a₀,…,a_{n-1}}`. -/
noncomputable def scrollVertices {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ) :
    Set (StrongDual ℝ (Fin n → ℝ)) :=
  Set.range fun p : Fin 2 × Fin n ↦ scrollVertex hn a p.1 p.2

/-- Unfolding equation for `scrollVertices`. -/
theorem scrollVertices_def {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ) :
    scrollVertices hn a = Set.range fun p : Fin 2 × Fin n ↦ scrollVertex hn a p.1 p.2 := by
  rfl

@[simp] theorem scrollVertex_apply_single {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ)
    (ε : Fin 2) (j k : Fin n) :
    scrollVertex hn a ε j (Pi.single k 1) =
      if k = ⟨0, by omega⟩ then (if ε = 0 then 0 else (a j : ℝ))
      else if k = j then 1 else 0 := by
  rw [scrollVertex, scrollDual_apply_single]

/-- When `∀ j, a j ≠ 0`, all `2n` vertices `scrollVertex hn a ε j` are pairwise distinct. -/
theorem scrollVertex_injective {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℤ}
    (ha_ne : ∀ j : Fin n, a j ≠ 0) :
    Function.Injective (fun p : Fin 2 × Fin n ↦ scrollVertex hn a p.1 p.2) := by
  rintro ⟨ε₁, j₁⟩ ⟨ε₂, j₂⟩ h
  let z0 : Fin n := ⟨0, by omega⟩
  have hj : j₁ = j₂ := by
    by_cases h1 : j₁ = z0 <;> by_cases h2 : j₂ = z0
    · exact h1.trans h2.symm
    · have hk := congrArg (fun f : StrongDual ℝ (Fin n → ℝ) ↦ f (Pi.single j₂ 1)) h
      simp only [scrollVertex_apply_single, h2, ↓reduceIte, z0, h1] at hk
      norm_num at hk
    · have hk := congrArg (fun f : StrongDual ℝ (Fin n → ℝ) ↦ f (Pi.single j₁ 1)) h
      simp only [scrollVertex_apply_single, h1, ↓reduceIte, z0, h2] at hk
      norm_num at hk
    · have hk := congrArg (fun f : StrongDual ℝ (Fin n → ℝ) ↦ f (Pi.single j₁ 1)) h
      simp only [scrollVertex_apply_single, h1, ↓reduceIte, z0] at hk
      by_contra hne; simp [hne] at hk
  subst hj
  have h0 := congrArg (fun f : StrongDual ℝ (Fin n → ℝ) ↦ f (Pi.single z0 1)) h
  fin_cases ε₁ <;> fin_cases ε₂
  · rfl
  · simp only [scrollVertex_apply_single, z0, ↓reduceIte] at h0
    exact absurd (by exact_mod_cast h0.symm : a j₁ = 0) (ha_ne j₁)
  · simp only [scrollVertex_apply_single, z0, ↓reduceIte] at h0
    exact absurd (by exact_mod_cast h0 : a j₁ = 0) (ha_ne j₁)
  · rfl

/-- Exact `2n` vertex cardinality when `∀ j, a j ≠ 0`. -/
theorem ncard_scrollVertices {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℤ}
    (ha_ne : ∀ j : Fin n, a j ≠ 0) :
    (scrollVertices hn a).ncard = 2 * n := by
  rw [scrollVertices, Set.ncard_range_of_injective (scrollVertex_injective hn ha_ne),
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private lemma scrollGenerator_inr_apply' {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ)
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

/-- Pairing of `x ∈ (ℝⁿ)*` with each primitive ray generator of `rationalScrollFan`. -/
theorem apply_scrollGenerator {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ)
    (x : StrongDual ℝ (Fin n → ℝ)) (r : ScrollRayIdx n) :
    x ((Int.castAddHom ℝ).compLeft (Fin n) (scrollGenerator hn a r)) =
      match r with
      | Sum.inl 0 => x (Pi.single ⟨0, by omega⟩ 1)
      | Sum.inl 1 => -x (Pi.single ⟨0, by omega⟩ 1) +
          ∑ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
            ((a k : ℝ) - a ⟨0, by omega⟩) * x (Pi.single k 1)
      | Sum.inr i =>
        if i = ⟨0, by omega⟩ then
          -∑ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), x (Pi.single k 1)
        else x (Pi.single i 1) := by
  let z0 : Fin n := ⟨0, by omega⟩
  rw [intCastVec_eq_sum, map_sum]
  simp_rw [map_smul, smul_eq_mul]
  cases r with
  | inl ε =>
    fin_cases ε
    · rw [Finset.sum_eq_single z0]
      · simp [z0]
      · intro k _ hk; simp [z0, Pi.single_eq_of_ne hk]
      · intro hnot; exact absurd (Finset.mem_univ z0) hnot
    · change ∑ k, (scrollGenerator hn a (Sum.inl 1) k : ℝ) * x (Pi.single k 1) = _
      rw [← Finset.add_sum_erase (s := Finset.univ)
        (f := fun k ↦ (scrollGenerator hn a (Sum.inl 1) k : ℝ) * x (Pi.single k 1))
        (a := z0) (Finset.mem_univ z0)]
      have hz0 : ((scrollGenerator hn a (Sum.inl 1) z0 : ℤ) : ℝ) * x (Pi.single z0 1) =
          -x (Pi.single z0 1) := by simp [z0]
      rw [hz0]; congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkz : k ≠ z0 := Finset.ne_of_mem_erase hk
      simp [z0, hkz]
  | inr i =>
    by_cases hi : i = z0
    · subst hi
      rw [← Finset.add_sum_erase (s := Finset.univ)
        (f := fun k ↦ (scrollGenerator hn a (Sum.inr z0) k : ℝ) * x (Pi.single k 1))
        (a := z0) (Finset.mem_univ z0)]
      have h0 : ((scrollGenerator hn a (Sum.inr z0) z0 : ℤ) : ℝ) * x (Pi.single z0 1) = 0 := by
        simp [scrollGenerator_inr_apply', z0]
      have hcon : ∑ k ∈ Finset.univ.erase z0,
          (scrollGenerator hn a (Sum.inr z0) k : ℝ) * x (Pi.single k 1) =
          ∑ k ∈ Finset.univ.erase z0, -x (Pi.single k 1) :=
        Finset.sum_congr rfl fun k hk ↦ by
          simp [scrollGenerator_inr_apply', z0, Finset.ne_of_mem_erase hk]
      rw [h0, zero_add, hcon, Finset.sum_neg_distrib]
      dsimp only; rw [ite_eq_left rfl]
    · dsimp only; rw [ite_eq_right hi]
      rw [Finset.sum_eq_single i]
      · simp [scrollGenerator_inr_apply', z0, hi]
      · intro k _ hki
        by_cases hkz : k = z0 <;> simp [scrollGenerator_inr_apply', z0, hi, hkz, hki]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot

/-- Coordinate inequalities describing the `n`-dimensional rational scroll polytope
`P_{a₀,…,a_{n-1}}`. -/
theorem mem_facetPolyhedron_scroll_iff {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ)
    {x : StrongDual ℝ (Fin n → ℝ)} :
    x ∈ facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin n))
        (scrollGenerator hn a) (scrollPolytopeSupport hn a) ↔
      0 ≤ x (Pi.single ⟨0, by omega⟩ 1) ∧
      x (Pi.single ⟨0, by omega⟩ 1) ≤ (a ⟨0, by omega⟩ : ℝ) +
        ∑ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
          ((a k : ℝ) - a ⟨0, by omega⟩) * x (Pi.single k 1) ∧
      (∀ i : Fin n, i ≠ ⟨0, by omega⟩ → 0 ≤ x (Pi.single i 1)) ∧
      ∑ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), x (Pi.single k 1) ≤ 1 := by
  let z0 : Fin n := ⟨0, by omega⟩
  simp only [mem_facetPolyhedron, apply_scrollGenerator]
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1, hi, hsum⟩ r ↦ ?_⟩
  · have h0 := h (Sum.inl 0); have h1 := h (Sum.inl 1); have hz := h (Sum.inr z0)
    simp only [scrollPolytopeSupport, z0, ↓reduceIte] at h0 h1 hz
    refine ⟨h0, by linarith, fun i hi ↦ ?_, by linarith⟩
    simpa [scrollPolytopeSupport, hi, z0] using h (Sum.inr i)
  · cases r with
    | inl ε =>
      fin_cases ε
      · exact h0
      · simp only [scrollPolytopeSupport]; linarith
    | inr i =>
      by_cases hiz : i = z0
      · subst hiz; simp only [scrollPolytopeSupport, z0, ↓reduceIte]; linarith
      · simp only [scrollPolytopeSupport, hiz, z0, ↓reduceIte]; exact hi i hiz

private lemma scroll_weighted_a_eq {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ)
    (x : StrongDual ℝ (Fin n → ℝ)) :
    let z0 : Fin n := ⟨0, by omega⟩
    let S : ℝ := ∑ k ∈ Finset.univ.erase z0, x (Pi.single k 1)
    (1 - S) * (a z0 : ℝ) + ∑ k ∈ Finset.univ.erase z0, x (Pi.single k 1) * (a k : ℝ) =
      (a z0 : ℝ) + ∑ k ∈ Finset.univ.erase z0, ((a k : ℝ) - a z0) * x (Pi.single k 1) := by
  intro z0 S
  have hsub : ∑ k ∈ Finset.univ.erase z0, ((a k : ℝ) - a z0) * x (Pi.single k 1) =
      ∑ k ∈ Finset.univ.erase z0, x (Pi.single k 1) * (a k : ℝ) - (a z0 : ℝ) * S := by
    calc ∑ k ∈ Finset.univ.erase z0, ((a k : ℝ) - a z0) * x (Pi.single k 1)
        = ∑ k ∈ Finset.univ.erase z0,
            (x (Pi.single k 1) * (a k : ℝ) - (a z0 : ℝ) * x (Pi.single k 1)) :=
          Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k ∈ Finset.univ.erase z0, x (Pi.single k 1) * (a k : ℝ) -
            ∑ k ∈ Finset.univ.erase z0, (a z0 : ℝ) * x (Pi.single k 1) :=
          Finset.sum_sub_distrib _ _
      _ = ∑ k ∈ Finset.univ.erase z0, x (Pi.single k 1) * (a k : ℝ) - (a z0 : ℝ) * S := by
          rw [← Finset.mul_sum]
  rw [hsub]; ring

/-- Convex-hull identification for `P_{a₀,…,a_{n-1}}` when `1 ≤ a₀` and `Monotone a`. -/
theorem convexHull_scrollVertices_eq_facetPolyhedron {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℤ}
    (ha_pos : 1 ≤ a ⟨0, by omega⟩) (ha_mono : Monotone a) :
    convexHull ℝ (scrollVertices hn a) =
      facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin n))
        (scrollGenerator hn a) (scrollPolytopeSupport hn a) := by
  let z0 : Fin n := ⟨0, by omega⟩
  have ha_ge1 (j : Fin n) : (1 : ℝ) ≤ (a j : ℝ) := by
    exact_mod_cast le_trans ha_pos (ha_mono (Nat.zero_le _ : z0 ≤ j))
  refine le_antisymm (convexHull_min (fun _ hv ↦ ?_) convex_facetPolyhedron) fun x hx ↦ ?_
  · rcases hv with ⟨⟨ε, j⟩, rfl⟩
    rw [mem_facetPolyhedron_scroll_iff]
    by_cases hj : j = z0
    · subst hj
      have hzero : ∀ k ∈ Finset.univ.erase z0, scrollVertex hn a ε z0 (Pi.single k 1) = 0 :=
        fun k hk ↦ by simp [Finset.ne_of_mem_erase hk, z0]
      rw [Finset.sum_eq_zero hzero, Finset.sum_eq_zero (fun k hk ↦ by rw [hzero k hk, mul_zero])]
      have ha0 : (0 : ℝ) ≤ a z0 := le_trans (by norm_num) (ha_ge1 z0)
      refine ⟨?_, ?_, fun i hi ↦ ?_, by norm_num⟩
      · fin_cases ε <;> simp [z0, ha0]
      · fin_cases ε <;> simp [z0, ha0]
      · simp [scrollVertex_apply_single, z0, hi]
    · have hsum1 : ∑ k ∈ Finset.univ.erase z0, scrollVertex hn a ε j (Pi.single k 1) = 1 := by
        rw [Finset.sum_eq_single j]
        · simp [hj, z0]
        · intro k hk hkj; simp [Finset.ne_of_mem_erase hk, hkj, z0]
        · intro hnot; exact absurd (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩) hnot
      have hsum_a : ∑ k ∈ Finset.univ.erase z0,
          ((a k : ℝ) - a z0) * scrollVertex hn a ε j (Pi.single k 1) = (a j : ℝ) - a z0 := by
        rw [Finset.sum_eq_single j]
        · simp [hj, z0]
        · intro k hk hkj; simp [Finset.ne_of_mem_erase hk, hkj, z0]
        · intro hnot; exact absurd (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩) hnot
      rw [hsum1, hsum_a]
      have haj : (0 : ℝ) ≤ a j := le_trans (by norm_num) (ha_ge1 j)
      refine ⟨?_, ?_, fun i hi ↦ ?_, le_rfl⟩
      · fin_cases ε <;> simp [haj]
      · fin_cases ε <;> simp [z0, haj]
      · simp only [scrollVertex_apply_single, hi, ↓reduceIte]
        split_ifs <;> positivity
  · obtain ⟨hx0, hx1, hxi, hxsum⟩ := (mem_facetPolyhedron_scroll_iff hn a).1 hx
    let S : ℝ := ∑ k ∈ Finset.univ.erase z0, x (Pi.single k 1)
    let w : Fin n → ℝ := fun j ↦ if j = z0 then 1 - S else x (Pi.single j 1)
    have hw0 (j : Fin n) : 0 ≤ w j := by
      dsimp [w]; split_ifs with hj
      · exact sub_nonneg.2 hxsum
      · exact hxi j hj
    have hwsum : ∑ j : Fin n, w j = 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
      have hrest : ∑ j ∈ Finset.univ.erase z0, w j = S :=
        Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj)
      rw [hrest]; simp [w, S]
    let M : ℝ := ∑ j : Fin n, w j * (a j : ℝ)
    have hM_eq : M = (a z0 : ℝ) +
        ∑ k ∈ Finset.univ.erase z0, ((a k : ℝ) - a z0) * x (Pi.single k 1) := by
      dsimp [M]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
      have hrest : ∑ j ∈ Finset.univ.erase z0, w j * (a j : ℝ) =
          ∑ k ∈ Finset.univ.erase z0, x (Pi.single k 1) * (a k : ℝ) :=
        Finset.sum_congr rfl fun k hk ↦ by simp [w, Finset.ne_of_mem_erase hk]
      dsimp only [w]
      rw [hrest, ite_eq_left rfl]
      exact scroll_weighted_a_eq hn a x
    have hM_pos : 0 < M := by
      have h1 : (1 : ℝ) ≤ M := by
        calc (1 : ℝ) = ∑ j : Fin n, w j * 1 := by simp [hwsum]
          _ ≤ M := Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ha_ge1 j) (hw0 j)
      linarith
    have hxt : x (Pi.single z0 1) ≤ M := hM_eq ▸ hx1
    let t : ℝ := x (Pi.single z0 1) / M
    have ht0 : 0 ≤ t := div_nonneg hx0 hM_pos.le
    have ht1 : t ≤ 1 := (div_le_one hM_pos).2 hxt
    let c : Fin 2 × Fin n → ℝ := fun (ε, j) ↦ if ε = 0 then (1 - t) * w j else t * w j
    have hc0 : ∀ p ∈ (Finset.univ : Finset (Fin 2 × Fin n)), 0 ≤ c p := by
      rintro ⟨ε, j⟩ _
      fin_cases ε
      · exact mul_nonneg (sub_nonneg.2 ht1) (hw0 j)
      · exact mul_nonneg ht0 (hw0 j)
    have hcsum : ∑ p : Fin 2 × Fin n, c p = 1 := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      simp only [c, ↓reduceIte, one_ne_zero]
      rw [← Finset.mul_sum, ← Finset.mul_sum, hwsum]; ring
    have hx_eq : Finset.univ.centerMass c (fun p : Fin 2 × Fin n ↦ scrollVertex hn a p.1 p.2) =
        x := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hcsum, eq_scrollDual x]
      ext v
      have hsv (p : Fin 2 × Fin n) :
          c p * scrollVertex hn a p.1 p.2 v =
            ∑ k : Fin n, (c p * scrollVertex hn a p.1 p.2 (Pi.single k 1)) * v k := by
        conv_lhs => rw [scrollVertex, scrollDual_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [scrollVertex_apply_single]; ring
      rw [sum_apply, scrollDual_apply]
      simp_rw [smul_apply, smul_eq_mul, Fintype.sum_prod_type, Fin.sum_univ_two, hsv]
      rw [Finset.sum_comm]; conv_lhs => arg 2; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul]
      congr 1
      by_cases hk : k = z0
      · subst hk
        dsimp only [c]
        simp only [scrollVertex_apply_single, z0, ↓reduceIte, mul_zero,
          Finset.sum_const_zero, zero_add]
        have hm : ∑ j : Fin n, t * w j * (a j : ℝ) = t * M := by
          dsimp only [M]; simp_rw [mul_assoc, ← Finset.mul_sum]
        calc ∑ j : Fin n, t * w j * (a j : ℝ) = t * M := hm
          _ = x (Pi.single z0 1) := div_mul_cancel₀ _ hM_pos.ne'
      · have hc0j (j : Fin n) : c (0, j) = (1 - t) * w j := rfl
        have hc1j (j : Fin n) : c (1, j) = t * w j := rfl
        simp only [hc0j, hc1j, scrollVertex_apply_single, hk, z0, ↓reduceIte]
        have h1 : ∑ j : Fin n, (1 - t) * w j * (if k = j then (1 : ℝ) else 0) =
            (1 - t) * w k := by
          rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm])
            (fun hn ↦ absurd (Finset.mem_univ k) hn)]
          simp
        have h2 : ∑ j : Fin n, t * w j * (if k = j then (1 : ℝ) else 0) = t * w k := by
          rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm])
            (fun hn ↦ absurd (Finset.mem_univ k) hn)]
          simp
        rw [h1, h2]
        have hwk : w k = x (Pi.single k 1) := by simp [w, hk]
        rw [hwk]; ring
    rw [← hx_eq]
    refine Finset.centerMass_mem_convexHull _ hc0 (by linarith) fun p _ ↦ ⟨p, rfl⟩

/-! ### 2. Boundedness, Smoothness, Delzant Property, and Normal Fan Identification -/

private theorem isBounded_facetPolyhedron_scroll {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ)
    (ha_pos : 1 ≤ a ⟨0, by omega⟩) (ha_mono : Monotone a) :
    Bornology.IsBounded (facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin n))
      (scrollGenerator hn a) (scrollPolytopeSupport hn a)) := by
  let z0 : Fin n := ⟨0, by omega⟩
  let M : ℝ := (a ⟨n - 1, by omega⟩ : ℝ) + 1
  refine (Pi.basisFun ℝ (Fin n)).isBounded_of_norm_apply_le (M := M) fun x hx ↦ ?_
  obtain ⟨hx0, hx1, hxi, hxsum⟩ := (mem_facetPolyhedron_scroll_iff hn a).1 hx
  intro k
  rw [Pi.basisFun_apply, Real.norm_eq_abs]
  by_cases hk : k = z0
  · subst hk
    rw [abs_of_nonneg hx0]
    have hterm (j : Fin n) (hj : j ∈ Finset.univ.erase z0) :
        ((a j : ℝ) - a z0) * x (Pi.single j 1) ≤
          ((a ⟨n - 1, by omega⟩ : ℝ) - a z0) * x (Pi.single j 1) := by
      refine mul_le_mul_of_nonneg_right ?_ (hxi j (Finset.ne_of_mem_erase hj))
      have hle : a j ≤ a ⟨n - 1, by omega⟩ := ha_mono (Nat.le_pred_of_lt j.2)
      exact_mod_cast sub_le_sub_right hle (a z0)
    have hsum_le : ∑ j ∈ Finset.univ.erase z0, ((a j : ℝ) - a z0) * x (Pi.single j 1) ≤
        ((a ⟨n - 1, by omega⟩ : ℝ) - a z0) *
          ∑ j ∈ Finset.univ.erase z0, x (Pi.single j 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    have hdiff_nn : 0 ≤ (a ⟨n - 1, by omega⟩ : ℝ) - a z0 := by
      have : a z0 ≤ a ⟨n - 1, by omega⟩ := ha_mono (Nat.zero_le _ : z0 ≤ _)
      exact_mod_cast sub_nonneg.2 this
    have hmul : ((a ⟨n - 1, by omega⟩ : ℝ) - a z0) *
        ∑ j ∈ Finset.univ.erase z0, x (Pi.single j 1) ≤
        (a ⟨n - 1, by omega⟩ : ℝ) - a z0 := by
      calc _ ≤ ((a ⟨n - 1, by omega⟩ : ℝ) - a z0) * 1 := mul_le_mul_of_nonneg_left hxsum hdiff_nn
        _ = _ := mul_one _
    linarith
  · rw [abs_of_nonneg (hxi k hk)]
    have hle : x (Pi.single k 1) ≤ ∑ j ∈ Finset.univ.erase z0, x (Pi.single j 1) :=
      Finset.single_le_sum (fun j hj ↦ hxi j (Finset.ne_of_mem_erase hj))
        (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩)
    have hlast : (1 : ℝ) ≤ a ⟨n - 1, by omega⟩ := by
      exact_mod_cast le_trans ha_pos (ha_mono (Nat.zero_le _ : z0 ≤ _))
    linarith

private theorem exists_activeSet_scroll_subset {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℤ}
    (ha_pos : 1 ≤ a ⟨0, by omega⟩) (ha_mono : Monotone a) {x : StrongDual ℝ (Fin n → ℝ)}
    (hx : x ∈ facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin n))
      (scrollGenerator hn a) (scrollPolytopeSupport hn a)) :
    ∃ (ε : Fin 2) (j : Fin n),
      activeSet (facetPairing ((Int.castAddHom ℝ).compLeft (Fin n)) (scrollGenerator hn a))
        (scrollPolytopeSupport hn a) x ⊆
        insert (Sum.inl ε) (Sum.inr '' ({j}ᶜ : Set (Fin n))) := by
  let z0 : Fin n := ⟨0, by omega⟩
  obtain ⟨hx0, hx1, hxi, hxsum⟩ := (mem_facetPolyhedron_scroll_iff hn a).1 hx
  have ha0 : (1 : ℝ) ≤ a z0 := by exact_mod_cast ha_pos
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.univ.erase z0, ((a k : ℝ) - a z0) * x (Pi.single k 1) :=
    Finset.sum_nonneg fun k hk ↦ by
      have hk_nn : 0 ≤ (a k : ℝ) - a z0 :=
        by exact_mod_cast sub_nonneg.2 (ha_mono (Nat.zero_le _ : z0 ≤ k))
      exact mul_nonneg hk_nn (hxi k (Finset.ne_of_mem_erase hk))
  have hnot_both_inl : ¬ (Sum.inl 0 ∈ activeSet (facetPairing ((Int.castAddHom ℝ).compLeft (Fin n))
      (scrollGenerator hn a)) (scrollPolytopeSupport hn a) x ∧
      Sum.inl 1 ∈ activeSet (facetPairing ((Int.castAddHom ℝ).compLeft (Fin n))
      (scrollGenerator hn a)) (scrollPolytopeSupport hn a) x) := by
    rintro ⟨h0, h1⟩
    rw [mem_activeSet, facetPairing_apply, apply_scrollGenerator] at h0 h1
    change x (Pi.single z0 1) = 0 at h0
    change -x (Pi.single z0 1) + ∑ k ∈ Finset.univ.erase z0,
      ((a k : ℝ) - a z0) * x (Pi.single k 1) = -(a z0 : ℝ) at h1
    linarith
  have hnot_all_inr : ¬ ∀ i : Fin n,
      Sum.inr i ∈ activeSet (facetPairing ((Int.castAddHom ℝ).compLeft (Fin n))
        (scrollGenerator hn a)) (scrollPolytopeSupport hn a) x := by
    intro hall
    have hz := hall z0
    rw [mem_activeSet, facetPairing_apply, apply_scrollGenerator] at hz
    simp only [scrollPolytopeSupport, z0, ↓reduceIte, neg_inj] at hz
    have hrest : ∀ k ∈ Finset.univ.erase z0, x (Pi.single k 1) = 0 := fun k hk ↦ by
      have hkz := Finset.ne_of_mem_erase hk
      have hka := hall k
      rw [mem_activeSet, facetPairing_apply, apply_scrollGenerator] at hka
      simpa [scrollPolytopeSupport, hkz, z0] using hka
    rw [Finset.sum_eq_zero hrest] at hz
    norm_num at hz
  obtain ⟨ε, hε⟩ : ∃ ε : Fin 2, Sum.inl ε ∈ activeSet (facetPairing
      ((Int.castAddHom ℝ).compLeft (Fin n)) (scrollGenerator hn a)) (scrollPolytopeSupport hn a) x →
      False := by
    by_cases h0 : Sum.inl 0 ∈ activeSet (facetPairing ((Int.castAddHom ℝ).compLeft (Fin n))
        (scrollGenerator hn a)) (scrollPolytopeSupport hn a) x
    · exact ⟨1, fun h1 ↦ hnot_both_inl ⟨h0, h1⟩⟩
    · exact ⟨0, h0⟩
  obtain ⟨j, hj⟩ := not_forall.1 hnot_all_inr
  let ε' : Fin 2 := if ε = 0 then 1 else 0
  refine ⟨ε', j, fun r hr ↦ ?_⟩
  cases r with
  | inl δ =>
    left; congr 1
    have hδ : δ ≠ ε := fun he ↦ hε (he ▸ hr)
    fin_cases ε <;> fin_cases δ <;> simp_all [ε']
  | inr i =>
    right; refine ⟨i, fun hij ↦ hj (hij ▸ hr), rfl⟩

private theorem span_int_scrollMax_eq_top {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ)
    (ε : Fin 2) (j : Fin n) :
    Submodule.span ℤ (scrollGenerator hn a ''
      insert (Sum.inl ε) (Sum.inr '' ({j}ᶜ : Set (Fin n)))) = ⊤ := by
  rw [eq_top_iff]; intro v _
  let z0 : Fin n := ⟨0, by omega⟩
  let c0 : ℤ := if ε = 0 then v z0 else -v z0
  let y : Fin n → ℤ := v - c0 • scrollGenerator hn a (Sum.inl ε)
  have hy0 : y z0 = 0 := by
    fin_cases ε <;> simp [y, c0, z0]
  have hy_eq : ∑ i : Fin n, (y i - y j) • scrollGenerator hn a (Sum.inr i) = y := by
    ext s; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hs : s = z0
    · subst hs
      have hz0 (i : Fin n) : scrollGenerator hn a (Sum.inr i) z0 = 0 := by
        simp [scrollGenerator_inr_apply', z0]
      simp [hz0, hy0]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0), Finset.sum_eq_single s]
      · simp [scrollGenerator_inr_apply', hs, z0, hy0]
      · intro i hi his
        have hiz : i ≠ z0 := Finset.ne_of_mem_erase hi
        simp [scrollGenerator_inr_apply', hs, z0, hiz, his.symm]
      · intro hnot; exact absurd (Finset.mem_erase.2 ⟨hs, Finset.mem_univ s⟩) hnot
  have hv : v = c0 • scrollGenerator hn a (Sum.inl ε) +
      ∑ i : Fin n, (y i - y j) • scrollGenerator hn a (Sum.inr i) := by
    rw [hy_eq]; simp [y]
  rw [hv]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨Sum.inl ε, Set.mem_insert _ _, rfl⟩)) (Submodule.sum_mem _ fun i _ ↦ ?_)
  by_cases hij : i = j
  · subst hij; simp
  · exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨Sum.inr i, Set.mem_insert_of_mem _ ⟨i, hij, rfl⟩, rfl⟩)

/-- **Delzant property of `P_{a₀,…,a_{n-1}}`**: for `2 ≤ n`, `1 ≤ a₀`, and `Monotone a`, the
`n`-dimensional rational scroll polytope is Delzant. -/
theorem isDelzant_scrollPolytope {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℤ}
    (ha_pos : 1 ≤ a ⟨0, by omega⟩) (ha_mono : Monotone a) :
    IsDelzant ((Int.castAddHom ℝ).compLeft (Fin n)) (scrollGenerator hn a)
      (scrollPolytopeSupport hn a) := by
  let z0 : Fin n := ⟨0, by omega⟩
  refine ⟨isBounded_facetPolyhedron_scroll hn a ha_pos ha_mono, fun x hx ↦ ?_, fun r ↦ ?_⟩
  · obtain ⟨ε, j, hsub⟩ :=
      exists_activeSet_scroll_subset hn ha_pos ha_mono (extremePoints_subset hx)
    let G := insert (Sum.inl ε) (Sum.inr '' ({j}ᶜ : Set (Fin n)))
    have hG_top : Submodule.span ℤ (scrollGenerator hn a '' G) = ⊤ :=
      span_int_scrollMax_eq_top hn a ε j
    have hact_eq : activeSet (facetPairing ((Int.castAddHom ℝ).compLeft (Fin n))
        (scrollGenerator hn a)) (scrollPolytopeSupport hn a) x = G := by
      refine hsub.antisymm ?_
      by_contra hnot
      rw [Set.not_subset] at hnot
      obtain ⟨r₀, hr₀G, hr₀act⟩ := hnot
      have hact_sub : activeSet (facetPairing ((Int.castAddHom ℝ).compLeft (Fin n))
          (scrollGenerator hn a)) (scrollPolytopeSupport hn a) x ⊆ G \ {r₀} :=
        fun r hr ↦ ⟨hsub hr, fun hreq ↦ hr₀act (hreq ▸ hr)⟩
      have hcard_lt : (activeSet (facetPairing ((Int.castAddHom ℝ).compLeft (Fin n))
          (scrollGenerator hn a)) (scrollPolytopeSupport hn a) x).ncard < n := by
        let Gfin : Finset (ScrollRayIdx n) :=
          insert (Sum.inl ε) ((Finset.univ.erase j).image Sum.inr)
        have hGfin_eq : (Gfin : Set (ScrollRayIdx n)) = G := by
          ext r; simp only [Gfin, G, Finset.coe_insert, Finset.coe_image, Finset.coe_erase,
            Finset.coe_univ, Set.mem_insert_iff, Set.mem_image, Set.mem_sdiff, Set.mem_univ,
            Set.mem_singleton_iff, true_and, Set.mem_compl_iff]
        have hGfin_card : Gfin.card = n := by
          rw [Finset.card_insert_of_notMem (by simp),
            Finset.card_image_of_injective _ Sum.inr_injective,
            Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
          omega
        have hr₀fin : r₀ ∈ Gfin := by rw [← Finset.mem_coe, hGfin_eq]; exact hr₀G
        have hsub_fin : activeSet (facetPairing ((Int.castAddHom ℝ).compLeft (Fin n))
            (scrollGenerator hn a)) (scrollPolytopeSupport hn a) x ⊆
            ((Gfin.erase r₀ : Finset (ScrollRayIdx n)) : Set (ScrollRayIdx n)) := by
          intro r hr; rw [Finset.mem_coe, Finset.mem_erase]
          exact ⟨(hact_sub hr).2, by rw [← Finset.mem_coe, hGfin_eq]; exact (hact_sub hr).1⟩
        calc (activeSet _ _ x).ncard ≤ ((Gfin.erase r₀ : Finset (ScrollRayIdx n)) : Set _).ncard :=
            Set.ncard_le_ncard hsub_fin (Set.toFinite _)
          _ = (Gfin.erase r₀).card := Set.ncard_coe_finset _
          _ = n - 1 := by rw [Finset.card_erase_of_mem hr₀fin, hGfin_card]
          _ < n := by omega
      have hspan_top : Submodule.span ℝ ((fun r ↦ (Int.castAddHom ℝ).compLeft (Fin n)
          (scrollGenerator hn a r)) '' activeSet (facetPairing
          ((Int.castAddHom ℝ).compLeft (Fin n)) (scrollGenerator hn a))
          (scrollPolytopeSupport hn a) x) = ⊤ :=
        (mem_extremePoints_facetPolyhedron_iff_span_eq_top.1 hx).2
      have hfin_lt : Module.finrank ℝ (Submodule.span ℝ ((fun r ↦
          (Int.castAddHom ℝ).compLeft (Fin n) (scrollGenerator hn a r)) ''
          activeSet (facetPairing ((Int.castAddHom ℝ).compLeft (Fin n))
          (scrollGenerator hn a)) (scrollPolytopeSupport hn a) x)) ≤ n - 1 := by
        have hfin_set : Set.Finite (activeSet (facetPairing ((Int.castAddHom ℝ).compLeft (Fin n))
            (scrollGenerator hn a)) (scrollPolytopeSupport hn a) x) := Set.toFinite _
        calc Module.finrank ℝ _ ≤ ((fun r ↦ (Int.castAddHom ℝ).compLeft (Fin n)
              (scrollGenerator hn a r)) '' activeSet _ _ x).ncard :=
              finrank_span_le_ncard _ (hfin_set.image _)
          _ ≤ (activeSet _ _ x).ncard := Set.ncard_image_le hfin_set
          _ ≤ n - 1 := by omega
      rw [hspan_top, finrank_top, Module.finrank_fin_fun] at hfin_lt
      omega
    rw [isSmoothVertex_iff_span_eq_top, hact_eq, hG_top, Module.finrank_fin_fun]
    refine ⟨rfl, ?_⟩
    let Gfin : Finset (ScrollRayIdx n) :=
      insert (Sum.inl ε) ((Finset.univ.erase j).image Sum.inr)
    have hGfin_eq : (Gfin : Set (ScrollRayIdx n)) = G := by
      ext r; simp only [Gfin, G, Finset.coe_insert, Finset.coe_image, Finset.coe_erase,
        Finset.coe_univ, Set.mem_insert_iff, Set.mem_image, Set.mem_sdiff, Set.mem_univ,
        Set.mem_singleton_iff, true_and, Set.mem_compl_iff]
    rw [← hGfin_eq, Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ Sum.inr_injective,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    omega
  · have hpos_diff (k : Fin n) : 0 ≤ (a k : ℝ) - a z0 := by
      exact_mod_cast sub_nonneg.2 (ha_mono (Nat.zero_le _ : z0 ≤ k))
    have ha0_pos : (0 : ℝ) < a z0 := by exact_mod_cast ha_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    cases r with
    | inl ε =>
      fin_cases ε
      · let x := scrollDual fun k ↦ if k = z0 then 0 else (1 : ℝ) / ((n : ℝ) + 1)
        have hx_coord (k : Fin n) :
            x (Pi.single k 1) = if k = z0 then 0 else (1 : ℝ) / ((n : ℝ) + 1) := by
          dsimp only [x]; rw [scrollDual_apply_single]
        have hsum_x : ∑ k ∈ Finset.univ.erase z0, x (Pi.single k 1) =
            ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
          have hcon : ∑ k ∈ Finset.univ.erase z0, x (Pi.single k 1) =
              ∑ _k ∈ Finset.univ.erase z0, (1 : ℝ) / ((n : ℝ) + 1) :=
            Finset.sum_congr rfl fun k hk ↦ by
              rw [hx_coord, ite_eq_right (Finset.ne_of_mem_erase hk)]
          rw [hcon, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z0),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hn2 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
          rw [hn2]; ring
        have hsum_ax : 0 ≤ ∑ k ∈ Finset.univ.erase z0,
            ((a k : ℝ) - a z0) * x (Pi.single k 1) :=
          Finset.sum_nonneg fun k hk ↦ mul_nonneg (hpos_diff k) (by
            rw [hx_coord, ite_eq_right (Finset.ne_of_mem_erase hk)]
            positivity)
        refine ⟨x, (mem_facetPolyhedron_scroll_iff hn a).2 ⟨?_, ?_, fun i hi ↦ ?_, ?_⟩,
          Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun s hs ↦ ?_⟩⟩
        · rw [hx_coord, ite_eq_left rfl]
        · rw [hx_coord, ite_eq_left rfl]; linarith
        · rw [hx_coord, ite_eq_right hi]; positivity
        · rw [hsum_x, div_le_one hn_pos]; linarith
        · rw [mem_activeSet, facetPairing_apply, apply_scrollGenerator]
          simp [hx_coord, z0, scrollPolytopeSupport]
        · rw [mem_activeSet, facetPairing_apply, apply_scrollGenerator] at hs
          cases s with
          | inl δ =>
            fin_cases δ
            · rfl
            · exfalso; simp only [scrollPolytopeSupport] at hs
              change -x (Pi.single z0 1) + ∑ k ∈ Finset.univ.erase z0,
                ((a k : ℝ) - a z0) * x (Pi.single k 1) = -(a z0 : ℝ) at hs
              rw [hx_coord, ite_eq_left rfl] at hs; linarith
          | inr i =>
            exfalso; by_cases hi : i = z0
            · subst hi; simp only [scrollPolytopeSupport, z0, ↓reduceIte] at hs
              change -∑ k ∈ Finset.univ.erase z0, x (Pi.single k 1) = -1 at hs
              rw [hsum_x, neg_inj, div_eq_one_iff_eq hn_pos.ne'] at hs; linarith
            · simp [hx_coord, hi, z0, scrollPolytopeSupport] at hs
              linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) from by positivity]
      · let y : Fin n → ℝ := fun k ↦ if k = z0 then 0 else (1 : ℝ) / ((n : ℝ) + 1)
        let topVal : ℝ := (a z0 : ℝ) +
          ∑ k ∈ Finset.univ.erase z0, ((a k : ℝ) - a z0) * y k
        let x := scrollDual fun k ↦ if k = z0 then topVal else y k
        have hx_coord (k : Fin n) : x (Pi.single k 1) = if k = z0 then topVal else y k := by
          dsimp only [x]; rw [scrollDual_apply_single]
        have hy_sum : ∑ k ∈ Finset.univ.erase z0, x (Pi.single k 1) =
            ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
          have hcon : ∑ k ∈ Finset.univ.erase z0, x (Pi.single k 1) =
              ∑ _k ∈ Finset.univ.erase z0, (1 : ℝ) / ((n : ℝ) + 1) :=
            Finset.sum_congr rfl fun k hk ↦ by
              simp [hx_coord, y, Finset.ne_of_mem_erase hk]
          rw [hcon, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z0),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hn2 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
          rw [hn2]; ring
        have hyk (k : Fin n) (hk : k ≠ z0) : y k = (1 : ℝ) / ((n : ℝ) + 1) := ite_eq_right hk
        have hsum_nn : 0 ≤ ∑ k ∈ Finset.univ.erase z0, ((a k : ℝ) - a z0) * y k :=
          Finset.sum_nonneg fun k hk ↦ mul_nonneg (hpos_diff k)
            (by rw [hyk k (Finset.ne_of_mem_erase hk)]; positivity)
        have htop_ge : (a z0 : ℝ) ≤ topVal := by
          dsimp [topVal]; linarith [hsum_nn]
        have hx_top : x (Pi.single z0 1) = (a z0 : ℝ) +
            ∑ k ∈ Finset.univ.erase z0, ((a k : ℝ) - a z0) * x (Pi.single k 1) := by
          simp only [hx_coord, ↓reduceIte, topVal]
          congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
          simp [Finset.ne_of_mem_erase hk]
        refine ⟨x, (mem_facetPolyhedron_scroll_iff hn a).2 ⟨?_, ?_, fun i hi ↦ ?_, ?_⟩,
          Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun s hs ↦ ?_⟩⟩
        · rw [hx_coord, ite_eq_left rfl]; linarith
        · exact hx_top.le
        · rw [hx_coord, ite_eq_right hi]; simp only [y]; rw [ite_eq_right hi]; positivity
        · rw [hy_sum, div_le_one hn_pos]; linarith
        · rw [mem_activeSet, facetPairing_apply, apply_scrollGenerator]
          simp only [scrollPolytopeSupport]
          change -x (Pi.single z0 1) + _ = -(a z0 : ℝ)
          linarith [hx_top]
        · rw [mem_activeSet, facetPairing_apply, apply_scrollGenerator] at hs
          cases s with
          | inl δ =>
            fin_cases δ
            · exfalso; simp only [scrollPolytopeSupport] at hs
              change x (Pi.single z0 1) = 0 at hs
              rw [hx_coord, ite_eq_left rfl] at hs; linarith [htop_ge]
            · rfl
          | inr i =>
            exfalso; by_cases hi : i = z0
            · subst hi; simp only [scrollPolytopeSupport, z0, ↓reduceIte] at hs
              change -∑ k ∈ Finset.univ.erase z0, x (Pi.single k 1) = -1 at hs
              rw [hy_sum, neg_inj, div_eq_one_iff_eq hn_pos.ne'] at hs; linarith
            · simp [hx_coord, y, hi, z0, scrollPolytopeSupport] at hs
              linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) from by positivity]
    | inr i =>
      by_cases hi : i = z0
      · subst hi
        have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by
          have : (2 : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        let x := scrollDual fun k ↦ if k = z0 then (a z0 : ℝ) / 2 else (1 : ℝ) / ((n : ℝ) - 1)
        have hx_coord (k : Fin n) :
            x (Pi.single k 1) = if k = z0 then (a z0 : ℝ) / 2 else (1 : ℝ) / ((n : ℝ) - 1) := by
          dsimp only [x]; rw [scrollDual_apply_single]
        have hx_sum : ∑ k ∈ Finset.univ.erase z0, x (Pi.single k 1) = 1 := by
          have hcon : ∑ k ∈ Finset.univ.erase z0, x (Pi.single k 1) =
              ∑ _k ∈ Finset.univ.erase z0, (1 : ℝ) / ((n : ℝ) - 1) :=
            Finset.sum_congr rfl fun k hk ↦ by simp [hx_coord, Finset.ne_of_mem_erase hk]
          rw [hcon, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z0),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hn2 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
          rw [hn2, mul_div_cancel₀ _ hnm1.ne']
        have hsum_ax : 0 ≤ ∑ k ∈ Finset.univ.erase z0,
            ((a k : ℝ) - a z0) * x (Pi.single k 1) :=
          Finset.sum_nonneg fun k hk ↦ mul_nonneg (hpos_diff k) (by
            rw [hx_coord, ite_eq_right (Finset.ne_of_mem_erase hk)]; positivity)
        refine ⟨x, (mem_facetPolyhedron_scroll_iff hn a).2 ⟨?_, ?_, fun j hj ↦ ?_, ?_⟩,
          Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun s hs ↦ ?_⟩⟩
        · rw [hx_coord, ite_eq_left rfl]; linarith
        · rw [hx_coord, ite_eq_left rfl]; linarith
        · rw [hx_coord, ite_eq_right hj]; positivity
        · exact hx_sum.le
        · rw [mem_activeSet, facetPairing_apply, apply_scrollGenerator]
          simp [z0, scrollPolytopeSupport, hx_sum]
        · rw [mem_activeSet, facetPairing_apply, apply_scrollGenerator] at hs
          cases s with
          | inl δ =>
            exfalso; fin_cases δ
            · simp only [scrollPolytopeSupport] at hs
              change x (Pi.single z0 1) = 0 at hs
              rw [hx_coord, ite_eq_left rfl] at hs; linarith
            · simp only [scrollPolytopeSupport] at hs
              change -x (Pi.single z0 1) + ∑ k ∈ Finset.univ.erase z0,
                ((a k : ℝ) - a z0) * x (Pi.single k 1) = -(a z0 : ℝ) at hs
              rw [hx_coord, ite_eq_left rfl] at hs; linarith
          | inr j =>
            by_cases hj : j = z0
            · exact congrArg Sum.inr hj
            · exfalso; simp [hx_coord, hj, z0, scrollPolytopeSupport] at hs
              linarith [show (0 : ℝ) < 1 / ((n : ℝ) - 1) from by positivity]
      · let x := scrollDual fun k ↦
          if k = z0 then (a z0 : ℝ) / 2 else if k = i then 0 else (1 : ℝ) / ((n : ℝ) + 1)
        have hx_coord (k : Fin n) : x (Pi.single k 1) =
            if k = z0 then (a z0 : ℝ) / 2 else if k = i then 0 else (1 : ℝ) / ((n : ℝ) + 1) := by
          dsimp only [x]; rw [scrollDual_apply_single]
        have hterm_le (k : Fin n) (hk : k ∈ Finset.univ.erase z0) :
            x (Pi.single k 1) ≤ (1 : ℝ) / ((n : ℝ) + 1) := by
          rw [hx_coord, ite_eq_right (Finset.ne_of_mem_erase hk)]
          split_ifs <;> [positivity; exact le_rfl]
        have hx_sum : ∑ k ∈ Finset.univ.erase z0, x (Pi.single k 1) < 1 := by
          calc ∑ k ∈ Finset.univ.erase z0, x (Pi.single k 1)
              ≤ ∑ _k ∈ Finset.univ.erase z0, (1 : ℝ) / ((n : ℝ) + 1) :=
                Finset.sum_le_sum hterm_le
            _ = ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z0),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              have hn2 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
                rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
              rw [hn2]; ring
            _ < 1 := by rw [div_lt_one hn_pos]; linarith
        have hsum_ax : 0 ≤ ∑ k ∈ Finset.univ.erase z0,
            ((a k : ℝ) - a z0) * x (Pi.single k 1) :=
          Finset.sum_nonneg fun k hk ↦ mul_nonneg (hpos_diff k) (by
            rw [hx_coord, ite_eq_right (Finset.ne_of_mem_erase hk)]
            split_ifs <;> positivity)
        refine ⟨x, (mem_facetPolyhedron_scroll_iff hn a).2 ⟨?_, ?_, fun j hj ↦ ?_, ?_⟩,
          Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun s hs ↦ ?_⟩⟩
        · rw [hx_coord, ite_eq_left rfl]; linarith
        · rw [hx_coord, ite_eq_left rfl]; linarith
        · rw [hx_coord, ite_eq_right hj]; split_ifs <;> positivity
        · exact hx_sum.le
        · rw [mem_activeSet, facetPairing_apply, apply_scrollGenerator]
          simp [hx_coord, hi, z0, scrollPolytopeSupport]
        · rw [mem_activeSet, facetPairing_apply, apply_scrollGenerator] at hs
          cases s with
          | inl δ =>
            exfalso; fin_cases δ
            · simp only [scrollPolytopeSupport] at hs
              change x (Pi.single z0 1) = 0 at hs
              rw [hx_coord, ite_eq_left rfl] at hs; linarith
            · simp only [scrollPolytopeSupport] at hs
              change -x (Pi.single z0 1) + ∑ k ∈ Finset.univ.erase z0,
                ((a k : ℝ) - a z0) * x (Pi.single k 1) = -(a z0 : ℝ) at hs
              rw [hx_coord, ite_eq_left rfl] at hs; linarith
          | inr j =>
            by_cases hj : j = z0
            · exfalso; subst hj
              simp only [scrollPolytopeSupport, z0, ↓reduceIte] at hs
              change -∑ k ∈ Finset.univ.erase z0, x (Pi.single k 1) = -1 at hs
              linarith
            · by_cases hji : j = i
              · exact congrArg Sum.inr hji
              · exfalso
                simp [hx_coord, hj, hji, z0, scrollPolytopeSupport] at hs
                linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) from by positivity]

private lemma activeSet_scrollVertex {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℤ}
    (ha_pos : 1 ≤ a ⟨0, by omega⟩) (ha_mono : Monotone a) (ε : Fin 2) (j : Fin n) :
    activeSet (facetPairing ((Int.castAddHom ℝ).compLeft (Fin n)) (scrollGenerator hn a))
      (scrollPolytopeSupport hn a) (scrollVertex hn a ε j) =
      insert (Sum.inl ε) (Sum.inr '' ({j}ᶜ : Set (Fin n))) := by
  let z0 : Fin n := ⟨0, by omega⟩
  have haj_pos : (0 : ℝ) < a j := by
    exact_mod_cast lt_of_lt_of_le (by omega : (0 : ℤ) < 1)
      (ha_pos.trans (ha_mono (Nat.zero_le _ : z0 ≤ j)))
  have hsum_ax (ε' : Fin 2) : ∑ k ∈ Finset.univ.erase z0,
      ((a k : ℝ) - a z0) * scrollVertex hn a ε' j (Pi.single k 1) = (a j : ℝ) - a z0 := by
    by_cases hj : j = z0
    · subst hj; rw [Finset.sum_eq_zero]
      · simp
      · intro k hk; simp [Finset.ne_of_mem_erase hk, z0]
    · rw [Finset.sum_eq_single j]
      · simp [hj, z0]
      · intro k hk hkj; simp [Finset.ne_of_mem_erase hk, hkj, z0]
      · intro hnot; exact absurd (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩) hnot
  ext r
  simp only [mem_activeSet, facetPairing_apply, apply_scrollGenerator, Set.mem_insert_iff,
    Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
  cases r with
  | inl δ =>
    simp only [reduceCtorEq, and_false, exists_false, or_false, Sum.inl.injEq]
    fin_cases ε <;> fin_cases δ <;> simp only [scrollPolytopeSupport]
    · simp only [scrollVertex_apply_single, ↓reduceIte]
      simp
    · change -scrollVertex hn a 0 j (Pi.single z0 1) + ∑ k ∈ Finset.univ.erase z0,
          ((a k : ℝ) - a z0) * scrollVertex hn a 0 j (Pi.single k 1) = -(a z0 : ℝ) ↔
          (1 : Fin 2) = 0
      rw [hsum_ax 0, scrollVertex_apply_single]
      simp only [z0, ↓reduceIte, neg_zero, zero_add, one_ne_zero, iff_false]
      linarith
    · change scrollVertex hn a 1 j (Pi.single z0 1) = 0 ↔ (0 : Fin 2) = 1
      rw [scrollVertex_apply_single]
      simp only [z0, ↓reduceIte, one_ne_zero, zero_ne_one, iff_false]
      linarith
    · change -scrollVertex hn a 1 j (Pi.single z0 1) + ∑ k ∈ Finset.univ.erase z0,
          ((a k : ℝ) - a z0) * scrollVertex hn a 1 j (Pi.single k 1) = -(a z0 : ℝ) ↔ True
      rw [hsum_ax 1, scrollVertex_apply_single]
      simp only [z0, ↓reduceIte, one_ne_zero, iff_true]
      ring
  | inr i =>
    simp only [reduceCtorEq, false_or, Sum.inr.injEq, exists_eq_right]
    by_cases hi : i = z0
    · subst hi; simp only [z0, ↓reduceIte, scrollPolytopeSupport]
      by_cases hj : j = z0
      · subst hj; rw [Finset.sum_eq_zero (fun k hk ↦ by simp [Finset.ne_of_mem_erase hk, z0])]
        norm_num [z0]
      · rw [Finset.sum_eq_single j (fun k hk hkj ↦ by simp [Finset.ne_of_mem_erase hk, hkj, z0])
          (fun hn ↦ absurd (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩) hn)]
        simp [hj, z0, Ne.symm hj]
    · simp only [hi, ↓reduceIte, scrollVertex_apply_single, z0, scrollPolytopeSupport]
      by_cases hij : i = j <;> simp [hij]

private lemma intCastVec_eq {n : ℕ} (v : Fin n → ℤ) :
    intCastVec v = (Int.castAddHom ℝ).compLeft (Fin n) v := by
  rw [intCastVec_def]

/-- **Normal fan identification**: for `2 ≤ n`, `1 ≤ a₀`, and `Monotone a`, the Delzant normal fan
of `P_{a₀,…,a_{n-1}}` is equal to `rationalScrollFan hn a`. -/
theorem scrollPolytopeNormalFan_eq_rationalScrollFan {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℤ}
    (ha_pos : 1 ≤ a ⟨0, by omega⟩) (ha_mono : Monotone a) :
    (isDelzant_scrollPolytope hn ha_pos ha_mono).normalFan (isIntegralLattice_intCast n) =
      rationalScrollFan hn a := by
  classical
  let hΔ := isDelzant_scrollPolytope hn ha_pos ha_mono
  let Ψ := hΔ.normalFan (isIntegralLattice_intCast n)
  let Φ := rationalScrollFan hn a
  let e := rationalScrollRayEquiv hn a
  have hmem_v (ε : Fin 2) (j : Fin n) :
      scrollVertex hn a ε j ∈ facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin n))
        (scrollGenerator hn a) (scrollPolytopeSupport hn a) :=
    convexHull_scrollVertices_eq_facetPolyhedron hn ha_pos ha_mono ▸
      subset_convexHull ℝ (scrollVertices hn a) ⟨(ε, j), rfl⟩
  have hsmooth_v (ε : Fin 2) (j : Fin n) :
      IsSmoothVertex ((Int.castAddHom ℝ).compLeft (Fin n)) (scrollGenerator hn a)
        (scrollPolytopeSupport hn a) (scrollVertex hn a ε j) := by
    rw [isSmoothVertex_iff_span_eq_top, activeSet_scrollVertex hn ha_pos ha_mono ε j,
      span_int_scrollMax_eq_top hn a ε j, Module.finrank_fin_fun]
    refine ⟨rfl, ?_⟩
    let Gfin : Finset (ScrollRayIdx n) :=
      insert (Sum.inl ε) ((Finset.univ.erase j).image Sum.inr)
    have hGfin_eq : (Gfin : Set (ScrollRayIdx n)) =
        insert (Sum.inl ε) (Sum.inr '' ({j}ᶜ : Set (Fin n))) := by
      ext r; simp only [Gfin, Finset.coe_insert, Finset.coe_image, Finset.coe_erase,
        Finset.coe_univ, Set.mem_insert_iff, Set.mem_image, Set.mem_sdiff, Set.mem_univ,
        Set.mem_singleton_iff, true_and, Set.mem_compl_iff]
    rw [← hGfin_eq, Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ Sum.inr_injective,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    omega
  refine Fan.ext (Set.Subset.antisymm ?_ ?_)
  · intro σ hσ
    obtain ⟨x, hx, rfl⟩ := (hΔ.mem_normalFan_cones (isIntegralLattice_intCast n)).1 hσ
    set S := activeSet (facetPairing ((Int.castAddHom ℝ).compLeft (Fin n)) (scrollGenerator hn a))
      (scrollPolytopeSupport hn a) x
    obtain ⟨ε, j, hsub⟩ := exists_activeSet_scroll_subset hn ha_pos ha_mono hx
    let ε' : Fin 2 := if ε = 0 then 1 else 0
    let z : Φ.Ray → ℂ := fun ρ ↦ if e.symm ρ ∈ S then 0 else 1
    have hzs : z ∉ Φ.coxIrrelevantLocus ℂ := by
      rw [mem_coxIrrelevantLocus_rationalScrollFan_iff, not_or]
      refine ⟨fun hall ↦ ?_, fun hall ↦ ?_⟩
      · have hmem : Sum.inl ε' ∈ S := by
          have hz0 := hall ε'
          dsimp [z] at hz0; rw [Equiv.symm_apply_apply] at hz0
          by_contra hnmem; simp [hnmem] at hz0
        rcases hsub hmem with hEq | ⟨_, _, hEq⟩
        · have hne : ε' ≠ ε := by fin_cases ε <;> decide
          exact hne (Sum.inl.inj hEq)
        · nomatch hEq
      · have hmem : Sum.inr j ∈ S := by
          have hzj := hall j
          dsimp [z] at hzj; rw [Equiv.symm_apply_apply] at hzj
          by_contra hnmem; simp [hnmem] at hzj
        rcases hsub hmem with hEq | ⟨i, hij, hEq⟩
        · nomatch hEq
        · exact hij (Sum.inr.inj hEq)
    rw [← Φ.mem_coxRegularOpen_iff, ← Φ.iUnion_coxChartOpen_eq_coxRegularOpen ℂ,
      Set.mem_iUnion] at hzs
    obtain ⟨τ, hzτ⟩ := hzs
    let T : Set (ScrollRayIdx n) := {r | (e r).toCone ≤ τ}
    have hST : S ⊆ T := fun r hr ↦ by
      by_contra hnot
      have hne := (Φ.mem_coxChartOpen_iff_forall_ne_zero τ).1 hzτ (e r) hnot
      simp [z, e, hr] at hne
    have hτ_hull : τ.1 = PointedCone.hull ℝ
        (Set.range fun r : T ↦ (Int.castAddHom ℝ).compLeft (Fin n) (scrollGenerator hn a r.1)) := by
      have hhull := Φ.hull_rayGenerator_eq_cone τ
      change PointedCone.hull ℝ _ = τ.1 at hhull; rw [← hhull]; congr 1; ext v
      simp only [Set.mem_image, Function.comp_apply, Set.mem_range, T, Set.mem_ofPred_eq]
      refine ⟨fun ⟨ρ, hρ, hρv⟩ ↦ ⟨⟨e.symm ρ, by dsimp [Φ, e] at hρ ⊢; simpa using hρ⟩, ?_⟩,
        fun ⟨r, hrv⟩ ↦ ⟨e r.1, r.2, ?_⟩⟩
      · rw [← hρv, intCastVec_eq]
        exact congrArg ((Int.castAddHom ℝ).compLeft (Fin n))
          (by rw [← rayGenerator_rationalScrollRayEquiv hn a (e.symm ρ), e.apply_symm_apply ρ])
      · rw [← hrv, intCastVec_eq]
        exact congrArg ((Int.castAddHom ℝ).compLeft (Fin n))
          (rayGenerator_rationalScrollRayEquiv hn a r.1)
    obtain ⟨hτ_toric, hli_ray⟩ := (isSimplicialCone_iff_linearIndependent_primitiveGenerator
      Φ.lattice).1 ((Φ.isSimplicial_iff.1 (isSimplicial_rationalScrollFan hn a)) τ.1 τ.2)
    let embT : T → ToricRay τ.1 := fun r ↦ Φ.rayEquiv τ ⟨e r.1, r.2⟩
    have hemb_inj : Function.Injective embT := fun r₁ r₂ h ↦ Subtype.ext <| e.injective <|
      congrArg Subtype.val ((Φ.rayEquiv τ).injective h)
    have hli_T : LinearIndependent ℝ (fun r : T ↦
        (Int.castAddHom ℝ).compLeft (Fin n) (scrollGenerator hn a r.1)) := by
      have hfun : (fun r : T ↦ (Int.castAddHom ℝ).compLeft (Fin n) (scrollGenerator hn a r.1)) =
          (fun r : ToricRay τ.1 ↦
            intCastVec (primitiveGenerator Φ.lattice hτ_toric r)) ∘ embT := funext fun r ↦ by
        rw [Function.comp_apply, show hτ_toric = Φ.isToricCone τ.2 from rfl,
          Φ.primitiveGenerator_rayEquiv τ ⟨e r.1, r.2⟩, intCastVec_eq]
        exact congrArg ((Int.castAddHom ℝ).compLeft (Fin n))
          (rayGenerator_rationalScrollRayEquiv hn a r.1).symm
      rw [hfun]
      exact hli_ray.comp embT hemb_inj
    have hface : (activeNormalCone ((Int.castAddHom ℝ).compLeft (Fin n))
        (scrollGenerator hn a) (scrollPolytopeSupport hn a) x).IsFaceOf τ.1 := by
      rw [activeNormalCone_def, facetNormalCone_def]
      have himg_eq : (((Int.castAddHom ℝ).compLeft (Fin n)) ∘ scrollGenerator hn a) '' S =
          (fun r : T ↦ (Int.castAddHom ℝ).compLeft (Fin n) (scrollGenerator hn a r.1)) ''
            {r : T | r.1 ∈ S} := by
        ext v; simp only [Set.mem_image, Function.comp_apply, Set.mem_ofPred_eq, Subtype.exists]
        exact ⟨fun ⟨r, hrS, hrv⟩ ↦ ⟨r, hST hrS, hrS, hrv⟩, fun ⟨r, _, hrS, hrv⟩ ↦ ⟨r, hrS, hrv⟩⟩
      rw [himg_eq]
      exact PointedCone.isFaceOf_hull_image hli_T hτ_hull {r : T | r.1 ∈ S}
    exact Φ.mem_of_isFaceOf τ.2 hface
  · intro σ hσ
    let S : Set (ScrollRayIdx n) := {r | (e r).toCone ≤ ⟨σ, hσ⟩}
    let z : Φ.Ray → ℂ := fun ρ ↦ if e.symm ρ ∈ S then 0 else 1
    have hz_mem : z ∈ Φ.coxChartOpen ℂ ⟨σ, hσ⟩ :=
      (Φ.mem_coxChartOpen_iff_forall_ne_zero ⟨σ, hσ⟩).2 fun ρ hρ ↦ by
        have hnot : e.symm ρ ∉ S := fun hm ↦ hρ (by dsimp [S, e, Φ] at hm ⊢; simpa using hm)
        simp [z, hnot]
    have hz_irr : z ∉ Φ.coxIrrelevantLocus ℂ := by
      rw [← Φ.mem_coxRegularOpen_iff, ← Φ.iUnion_coxChartOpen_eq_coxRegularOpen ℂ,
        Set.mem_iUnion]
      exact ⟨⟨σ, hσ⟩, hz_mem⟩
    rw [mem_coxIrrelevantLocus_rationalScrollFan_iff, not_or] at hz_irr
    push Not at hz_irr
    obtain ⟨⟨ε', hε'⟩, ⟨j, hj⟩⟩ := hz_irr
    have hε'_not : Sum.inl ε' ∉ S := fun hm ↦ by simp [z, e, hm] at hε'
    have hj_not : Sum.inr j ∉ S := fun hm ↦ by simp [z, e, hm] at hj
    let ε : Fin 2 := if ε' = 0 then 1 else 0
    have hS_sub : S ⊆ insert (Sum.inl ε) (Sum.inr '' ({j}ᶜ : Set (Fin n))) := fun r hr ↦ by
      cases r with
      | inl δ =>
        left; congr 1
        have hδ : δ ≠ ε' := fun he ↦ hε'_not (he ▸ hr)
        fin_cases ε' <;> fin_cases δ <;> simp_all [ε]
      | inr i => exact Or.inr ⟨i, fun hij ↦ hj_not (hij ▸ hr), rfl⟩
    have hσ_hull : σ = facetNormalCone ((Int.castAddHom ℝ).compLeft (Fin n))
        (scrollGenerator hn a) S := by
      have hhull := Φ.hull_rayGenerator_eq_cone ⟨σ, hσ⟩
      change PointedCone.hull ℝ _ = σ at hhull
      rw [facetNormalCone_def, ← hhull]; congr 1; ext v
      simp only [Set.mem_image, Function.comp_apply, S, Set.mem_ofPred_eq]
      refine ⟨fun ⟨ρ, hρ, hρv⟩ ↦ ⟨e.symm ρ, by dsimp [Φ, e] at hρ ⊢; simpa using hρ, ?_⟩,
        fun ⟨r, hr, hrv⟩ ↦ ⟨e r, hr, ?_⟩⟩
      · rw [← hρv, intCastVec_eq]
        exact congrArg ((Int.castAddHom ℝ).compLeft (Fin n))
          (by rw [← rayGenerator_rationalScrollRayEquiv hn a (e.symm ρ), e.apply_symm_apply ρ])
      · rw [← hrv, intCastVec_eq]
        exact congrArg ((Int.castAddHom ℝ).compLeft (Fin n))
          (rayGenerator_rationalScrollRayEquiv hn a r)
    let M : Set (ScrollRayIdx n) := insert (Sum.inl ε) (Sum.inr '' ({j}ᶜ : Set (Fin n)))
    have hface : (facetNormalCone ((Int.castAddHom ℝ).compLeft (Fin n))
        (scrollGenerator hn a) S).IsFaceOf
        (activeNormalCone ((Int.castAddHom ℝ).compLeft (Fin n))
          (scrollGenerator hn a) (scrollPolytopeSupport hn a) (scrollVertex hn a ε j)) := by
      have hact_eq := activeSet_scrollVertex hn ha_pos ha_mono ε j
      have hsmooth := hsmooth_v ε j
      obtain ⟨b, hb⟩ := isSmoothVertex_def.1 hsmooth
      have hli := (isIntegralLattice_intCast n).linearIndependent_basis b
      have hli_M : LinearIndependent ℝ (fun r : M ↦
          (Int.castAddHom ℝ).compLeft (Fin n) (scrollGenerator hn a r.1)) := by
        let eM : M ≃ activeSet (facetPairing ((Int.castAddHom ℝ).compLeft (Fin n))
            (scrollGenerator hn a)) (scrollPolytopeSupport hn a) (scrollVertex hn a ε j) :=
          ⟨fun r ↦ ⟨r.1, by rw [hact_eq]; exact r.2⟩,
            fun r ↦ ⟨r.1, by dsimp only [M]; rw [← hact_eq]; exact r.2⟩,
            fun _ ↦ rfl, fun _ ↦ rfl⟩
        have hfun : (fun r : M ↦ (Int.castAddHom ℝ).compLeft (Fin n) (scrollGenerator hn a r.1)) =
            (fun k ↦ (Int.castAddHom ℝ).compLeft (Fin n) (b k)) ∘ eM := funext fun r ↦ by
          rw [Function.comp_apply, hb (eM r)]
          rfl
        rw [hfun]
        exact hli.comp eM eM.injective
      have hM_hull : activeNormalCone ((Int.castAddHom ℝ).compLeft (Fin n))
          (scrollGenerator hn a) (scrollPolytopeSupport hn a) (scrollVertex hn a ε j) =
          PointedCone.hull ℝ (Set.range fun r : M ↦
            (Int.castAddHom ℝ).compLeft (Fin n) (scrollGenerator hn a r.1)) := by
        rw [activeNormalCone_def, facetNormalCone_def, hact_eq]
        congr 1; ext v
        simp only [Set.mem_image, Function.comp_apply, Set.mem_range, Subtype.exists]
        exact ⟨fun ⟨r, hr, hrv⟩ ↦ ⟨r, hr, hrv⟩, fun ⟨r, hr, hrv⟩ ↦ ⟨r, hr, hrv⟩⟩
      have himg_eq : (((Int.castAddHom ℝ).compLeft (Fin n)) ∘ scrollGenerator hn a) '' S =
          (fun r : M ↦ (Int.castAddHom ℝ).compLeft (Fin n) (scrollGenerator hn a r.1)) ''
            {r : M | r.1 ∈ S} := by
        ext v; simp only [Set.mem_image, Function.comp_apply, Set.mem_ofPred_eq, Subtype.exists]
        exact ⟨fun ⟨r, hrS, hrv⟩ ↦ ⟨r, hS_sub hrS, hrS, hrv⟩, fun ⟨r, _, hrS, hrv⟩ ↦ ⟨r, hrS, hrv⟩⟩
      rw [facetNormalCone_def, himg_eq]
      exact PointedCone.isFaceOf_hull_image hli_M hM_hull {r : M | r.1 ∈ S}
    have hv_cone : activeNormalCone ((Int.castAddHom ℝ).compLeft (Fin n))
        (scrollGenerator hn a) (scrollPolytopeSupport hn a) (scrollVertex hn a ε j) ∈ Ψ.cones :=
      (hΔ.mem_normalFan_cones (isIntegralLattice_intCast n)).2
        ⟨scrollVertex hn a ε j, hmem_v ε j, rfl⟩
    rw [hσ_hull]
    exact Ψ.mem_of_isFaceOf hv_cone hface

end ScrollPolytopeND

end Papers.arxiv_1904_12229
