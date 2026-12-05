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

public import PaperLib.AlgebraicGeometry.ProjectiveEmbeddings.RationalNormalCurve
public import PaperLib.AlgebraicGeometry.ProjectiveEmbeddings.SecantVariety
public import PaperLib.LinearAlgebra.Projectivization.ZeroLocus
public import Papers.arxiv_1904_12229.ScrollSurface
public import TauCeti.LinearAlgebra.ExtendByZero

import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FinCases

/-!
# Projective Embedding of the 2D Rational Normal Scroll `𝔽(a, b) ⊂ ℙ^{a+b+1}`

This module formalizes the projective embedding part of Section 2.4 (Example 3, lines 476–505;
specifically lines 481–487) of `arXiv:1904.12229v2` (`1 ≤ a ≤ b`):
- The coordinate bijection `scrollCoordEquiv` and lattice-point equivalence
  `scrollLatticePointEquiv` between `Fin (a + b + 2)` and `P_{a,b} ∩ ℤ²`.
- The torus map `scrollTorusMap : ℂˣ × ℂˣ → ℙ ℂ (Fin (a + b + 2) → ℂ)` (`φ`) and extended chart
  map `scrollChartMap : ℂ × ℙ ℂ (Fin 2 → ℂ) → ℙ ℂ (Fin (a + b + 2) → ℂ)` (`φ̃`), both proved
  injective (`scrollTorusMap_injective`, `scrollChartMap_injective`).
- Restriction of `s ↦ φ̃(s, [1 : 0])` and `s ↦ φ̃(s, [0 : 1])` to the rational normal curves
  `𝒞_a ⊂ ℙ^a ⊂ ℙ^{a+b+1}` and `𝒞_b ⊂ ℙ^b ⊂ ℙ^{a+b+1}` (both pointwise and on projective Zariski
  closures).
- Exact identification of the projective Zariski closures of `range φ` and `range φ̃` with the
  `2 × (a + b)` determinantal quadric zero locus `zeroLocus (scrollMinorQuadric a b)` and proof that
  its projective dimension is `2` (`projDim_zeroLocus_scrollMinorQuadric`).

## Formalization Notes
Compiled source `main.tex` (`arXiv:1904.12229v2`), Section 2.4
(Example 3, lines 481–487). Lines 481, 484, and 486 write `ℙ^{a+b+2}`, `ℙ^{a+1}`, and `ℙ^{b+1}`
for `ℙ^{a+b+1}`, `ℙ^a`, and `ℙ^b`, and line 483 writes `"P_{a,b} is the Zariski closure of the
image"`; see `Papers.arxiv_1904_12229.Errata`.
-/

public section

namespace Papers.arxiv_1904_12229

open MvPolynomial
open scoped LinearAlgebra.Projectivization
open TauCeti TauCeti.Toric

section ScrollEmbedding

/-! ### 1. Coordinate Bijection and Lattice-Point Correspondence -/

/-- Canonical bijection between `Fin (a + 1) ⊕ Fin (b + 1)` and `Fin (a + b + 2)`. -/
def scrollCoordEquiv (a b : ℕ) : Fin (a + 1) ⊕ Fin (b + 1) ≃ Fin (a + b + 2) :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- Unfolding equation for `scrollCoordEquiv`. -/
theorem scrollCoordEquiv_def (a b : ℕ) :
    scrollCoordEquiv a b = finSumFinEquiv.trans (finCongr (by omega)) := by rfl

/-- Explicit bijection between `Fin (a + b + 2)` and the `a + b + 2` lattice points of
`scrollPolygon2D a b`, sending `inl i ↦ (i, 0)` and `inr j ↦ (j, 1)`. -/
noncomputable def scrollLatticePointEquiv (a b : ℕ) :
    Fin (a + b + 2) ≃
      {m : Fin 2 → ℤ // scrollDual (fun k ↦ (m k : ℝ)) ∈ scrollPolygon2D a b} := by
  have hmem_iff := mem_scrollPolygon2D_iff (a := a) (b := b)
  refine (scrollCoordEquiv a b).symm.trans
    { toFun := fun
        | Sum.inl i =>
          ⟨![(i.1 : ℤ), 0], (hmem_iff _).2 (Or.inl ⟨rfl, by simp, by
            simp only [Matrix.cons_val_zero]; omega⟩)⟩
        | Sum.inr j =>
          ⟨![(j.1 : ℤ), 1], (hmem_iff _).2 (Or.inr ⟨rfl, by simp, by
            simp only [Matrix.cons_val_zero]; omega⟩)⟩
      invFun := fun m ↦
        if hm : m.1 1 = 0 then
          Sum.inl ⟨(m.1 0).toNat, by
            rcases (hmem_iff m.1).1 m.2 with ⟨_, _, ha0⟩ | ⟨h1, _, _⟩
            · omega
            · exfalso; omega⟩
        else
          Sum.inr ⟨(m.1 0).toNat, by
            rcases (hmem_iff m.1).1 m.2 with ⟨h0, _, _⟩ | ⟨_, _, hb0⟩
            · exact absurd h0 hm
            · omega⟩
      left_inv := fun s ↦ by
        cases s with
        | inl i => simp
        | inr j => simp
      right_inv := fun m ↦ by
        rcases (hmem_iff m.1).1 m.2 with ⟨h1, h0, _⟩ | ⟨h1, h0, _⟩
        · simp only [h1, ↓reduceDIte]
          ext k; fin_cases k <;> [simpa using Int.toNat_of_nonneg h0; exact h1.symm]
        · have hne : m.1 1 ≠ 0 := by omega
          simp only [hne, ↓reduceDIte]
          ext k; fin_cases k <;> [simpa using Int.toNat_of_nonneg h0; exact h1.symm] }

/-! ### 2. Torus Parameterization `φ` and Chart Map `φ̃` -/

/-- Homogeneous coordinate vector `(1, s, …, s^a, t, st, …, s^b t)` of `φ(s, t)`. -/
def scrollTorusVec (a b : ℕ) (s t : ℂˣ) : Fin (a + b + 2) → ℂ :=
  Sum.elim (fun i : Fin (a + 1) ↦ (s : ℂ) ^ i.1)
    (fun j : Fin (b + 1) ↦ (s : ℂ) ^ j.1 * (t : ℂ)) ∘ (scrollCoordEquiv a b).symm

/-- Non-vanishing of `scrollTorusVec a b s t` (first coordinate is `1 ≠ 0`). -/
theorem scrollTorusVec_ne_zero (a b : ℕ) (s t : ℂˣ) : scrollTorusVec a b s t ≠ 0 := by
  intro h
  have h0 := congrFun h (scrollCoordEquiv a b (Sum.inl 0))
  simp [scrollTorusVec] at h0

@[simp] theorem scrollTorusVec_apply_inl (a b : ℕ) (s t : ℂˣ) (i : Fin (a + 1)) :
    scrollTorusVec a b s t (scrollCoordEquiv a b (Sum.inl i)) = (s : ℂ) ^ i.1 := by
  simp [scrollTorusVec]

@[simp] theorem scrollTorusVec_apply_inr (a b : ℕ) (s t : ℂˣ) (j : Fin (b + 1)) :
    scrollTorusVec a b s t (scrollCoordEquiv a b (Sum.inr j)) = (s : ℂ) ^ j.1 * (t : ℂ) := by
  simp [scrollTorusVec]

/-- The torus map `φ : ℂˣ × ℂˣ → ℙ^{a+b+1}` from Section 2.4, Example 3 (lines 481–482). -/
noncomputable def scrollTorusMap (a b : ℕ) : ℂˣ × ℂˣ → ℙ ℂ (Fin (a + b + 2) → ℂ) :=
  fun p ↦ Projectivization.mk ℂ (scrollTorusVec a b p.1 p.2) (scrollTorusVec_ne_zero a b p.1 p.2)

/-- Unfolding equation for `scrollTorusMap`. -/
theorem scrollTorusMap_def (a b : ℕ) (p : ℂˣ × ℂˣ) :
    scrollTorusMap a b p =
      Projectivization.mk ℂ (scrollTorusVec a b p.1 p.2) (scrollTorusVec_ne_zero a b p.1 p.2) := by
  rfl

/-- Homogeneous coordinate vector `(t₁, s t₁, …, s^a t₁, t₂, s t₂, …, s^b t₂)` for `φ̃`. -/
def scrollChartVec (a b : ℕ) (s : ℂ) (v : Fin 2 → ℂ) : Fin (a + b + 2) → ℂ :=
  Sum.elim (fun i : Fin (a + 1) ↦ s ^ i.1 * v 0)
    (fun j : Fin (b + 1) ↦ s ^ j.1 * v 1) ∘ (scrollCoordEquiv a b).symm

@[simp] theorem scrollChartVec_apply_inl (a b : ℕ) (s : ℂ) (v : Fin 2 → ℂ) (i : Fin (a + 1)) :
    scrollChartVec a b s v (scrollCoordEquiv a b (Sum.inl i)) = s ^ i.1 * v 0 := by
  simp [scrollChartVec]

@[simp] theorem scrollChartVec_apply_inr (a b : ℕ) (s : ℂ) (v : Fin 2 → ℂ) (j : Fin (b + 1)) :
    scrollChartVec a b s v (scrollCoordEquiv a b (Sum.inr j)) = s ^ j.1 * v 1 := by
  simp [scrollChartVec]

theorem scrollChartVec_smul (a b : ℕ) (s c : ℂ) (v : Fin 2 → ℂ) :
    scrollChartVec a b s (c • v) = c • scrollChartVec a b s v := by
  ext k
  obtain ⟨r | r, rfl⟩ := (scrollCoordEquiv a b).surjective k <;>
    simp [scrollChartVec, mul_left_comm]

theorem scrollChartVec_ne_zero (a b : ℕ) (s : ℂ) {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    scrollChartVec a b s v ≠ 0 := by
  intro h
  apply hv; ext k; fin_cases k
  · simpa using congrFun h (scrollCoordEquiv a b (Sum.inl 0))
  · simpa using congrFun h (scrollCoordEquiv a b (Sum.inr 0))

/-- The extended chart map `φ̃ : ℂ × ℙ¹ → ℙ^{a+b+1}` from Section 2.4, Example 3 (lines 484–485). -/
noncomputable def scrollChartMap (a b : ℕ) :
    ℂ × ℙ ℂ (Fin 2 → ℂ) → ℙ ℂ (Fin (a + b + 2) → ℂ) :=
  fun p ↦ Projectivization.lift
    (fun v ↦ Projectivization.mk ℂ (scrollChartVec a b p.1 v.1)
      (scrollChartVec_ne_zero a b p.1 v.2))
    (by
      rintro ⟨-, _⟩ ⟨w, hw⟩ c rfl
      exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
        ⟨c, (scrollChartVec_smul a b p.1 c w).symm⟩)
    p.2

private lemma vec_one_ne_zero (s : ℂ) : (![1, s] : Fin 2 → ℂ) ≠ 0 :=
  fun h ↦ one_ne_zero (α := ℂ) (by simpa using congrFun h 0)

private lemma vec_zero_one_ne_zero : (![0, 1] : Fin 2 → ℂ) ≠ 0 :=
  fun h ↦ one_ne_zero (α := ℂ) (by simpa using congrFun h 1)

@[simp] theorem scrollChartMap_mk (a b : ℕ) (s : ℂ) (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    scrollChartMap a b (s, Projectivization.mk ℂ v hv) =
      Projectivization.mk ℂ (scrollChartVec a b s v) (scrollChartVec_ne_zero a b s hv) := by
  rfl

/-- Compatibility `φ(s, t) = φ̃(s, [1 : t])` on `ℂˣ × ℂˣ`. -/
theorem scrollChartMap_one_eq_scrollTorusMap (a b : ℕ) (s t : ℂˣ) :
    scrollChartMap a b ((s : ℂ),
        Projectivization.mk ℂ ![1, (t : ℂ)] (fun h ↦ by simpa using congrFun h 0)) =
      scrollTorusMap a b (s, t) := by
  rw [scrollChartMap_mk, scrollTorusMap_def]
  congr 1; ext k
  obtain ⟨i | j, rfl⟩ := (scrollCoordEquiv a b).surjective k <;> simp

/-- Injectivity of `φ : ℂˣ × ℂˣ → ℙ^{a+b+1}` whenever `1 ≤ a ∨ 1 ≤ b`. -/
theorem scrollTorusMap_injective {a b : ℕ} (hab : 1 ≤ a ∨ 1 ≤ b) :
    Function.Injective (scrollTorusMap a b) := by
  rintro ⟨s₁, t₁⟩ ⟨s₂, t₂⟩ h
  rw [scrollTorusMap_def, scrollTorusMap_def, Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨c, hc⟩ := h
  have hc1 : c = 1 := by
    have h0 := congrFun hc (scrollCoordEquiv a b (Sum.inl 0))
    simpa using h0
  subst hc1
  have ht : t₁ = t₂ := Units.ext <| by
    have h0 := congrFun hc (scrollCoordEquiv a b (Sum.inr 0))
    simpa using h0.symm
  have hs : s₁ = s₂ := Units.ext <| by
    rcases hab with ha | hb
    · have h1 := congrFun hc (scrollCoordEquiv a b (Sum.inl ⟨1, by omega⟩))
      simpa using h1.symm
    · have h1 := congrFun hc (scrollCoordEquiv a b (Sum.inr ⟨1, by omega⟩))
      simp only [Pi.smul_apply, smul_eq_mul, one_mul, scrollTorusVec_apply_inr, pow_one, ht] at h1
      exact mul_right_cancel₀ t₂.ne_zero h1.symm
  exact Prod.ext hs ht

/-- Injectivity of `φ̃ : ℂ × ℙ¹ → ℙ^{a+b+1}` for `1 ≤ a` and `1 ≤ b`. -/
theorem scrollChartMap_injective {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Function.Injective (scrollChartMap a b) := by
  rintro ⟨s₁, p₁⟩ ⟨s₂, p₂⟩ h
  induction p₁ using Projectivization.ind with | h v₁ hv₁ =>
  induction p₂ using Projectivization.ind with | h v₂ hv₂ =>
  rw [scrollChartMap_mk, scrollChartMap_mk, Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨c, hc⟩ := h
  have hc0 : c ≠ 0 := fun h0 ↦
    scrollChartVec_ne_zero a b s₁ hv₁ (by rw [← hc, h0, zero_smul])
  have hl0 : c * v₂ 0 = v₁ 0 := by
    simpa using congrFun hc (scrollCoordEquiv a b (Sum.inl 0))
  have hr0 : c * v₂ 1 = v₁ 1 := by
    simpa using congrFun hc (scrollCoordEquiv a b (Sum.inr 0))
  have hp : Projectivization.mk ℂ v₁ hv₁ = Projectivization.mk ℂ v₂ hv₂ :=
    (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
      ⟨c, funext fun k ↦ by fin_cases k <;> simp [hl0, hr0]⟩
  have hs : s₁ = s₂ := by
    by_cases hv10 : v₁ 0 = 0
    · have hv11 : v₁ 1 ≠ 0 := fun h11 ↦ hv₁ (funext fun k ↦ by fin_cases k <;> assumption)
      have hv21 : v₂ 1 ≠ 0 := fun h21 ↦ hv11 (by rw [← hr0, h21, mul_zero])
      have hr1 := congrFun hc (scrollCoordEquiv a b (Sum.inr ⟨1, by omega⟩))
      simp only [Pi.smul_apply, smul_eq_mul, scrollChartVec_apply_inr, pow_one] at hr1
      have hmul : s₂ * v₁ 1 = s₁ * v₁ 1 := by
        calc s₂ * v₁ 1 = s₂ * (c * v₂ 1) := by rw [hr0]
          _ = c * (s₂ * v₂ 1) := by ring
          _ = s₁ * v₁ 1 := hr1
      exact (mul_right_cancel₀ hv11 hmul).symm
    · have hl1 := congrFun hc (scrollCoordEquiv a b (Sum.inl ⟨1, by omega⟩))
      simp only [Pi.smul_apply, smul_eq_mul, scrollChartVec_apply_inl, pow_one] at hl1
      have hmul : s₂ * v₁ 0 = s₁ * v₁ 0 := by
        calc s₂ * v₁ 0 = s₂ * (c * v₂ 0) := by rw [hl0]
          _ = c * (s₂ * v₂ 0) := by ring
          _ = s₁ * v₁ 0 := hl1
      exact (mul_right_cancel₀ hv10 hmul).symm
  exact Prod.ext hs hp

/-! ### 3. Boundary Sections as Rational Normal Curves `𝒞_a ⊂ ℙ^a` and `𝒞_b ⊂ ℙ^b` -/

/-- Linear coordinate embedding `ℂ^{a+1} →ₗ[ℂ] ℂ^{a+b+2}` onto the first `a + 1` coordinates. -/
noncomputable def scrollLeftEmbed (a b : ℕ) : (Fin (a + 1) → ℂ) →ₗ[ℂ] (Fin (a + b + 2) → ℂ) :=
  Function.ExtendByZero.linearMap ℂ ℂ (fun i : Fin (a + 1) ↦ scrollCoordEquiv a b (Sum.inl i))

/-- Linear coordinate embedding `ℂ^{b+1} →ₗ[ℂ] ℂ^{a+b+2}` onto the last `b + 1` coordinates. -/
noncomputable def scrollRightEmbed (a b : ℕ) : (Fin (b + 1) → ℂ) →ₗ[ℂ] (Fin (a + b + 2) → ℂ) :=
  Function.ExtendByZero.linearMap ℂ ℂ (fun j : Fin (b + 1) ↦ scrollCoordEquiv a b (Sum.inr j))

theorem scrollLeftEmbed_injective (a b : ℕ) : Function.Injective (scrollLeftEmbed a b) := by
  intro u v h; ext i
  have hi : Function.Injective (fun i : Fin (a + 1) ↦ scrollCoordEquiv a b (Sum.inl i)) :=
    (scrollCoordEquiv a b).injective.comp Sum.inl_injective
  have h1 := congrFun h (scrollCoordEquiv a b (Sum.inl i))
  simpa only [scrollLeftEmbed, Function.ExtendByZero.linearMap_apply_of_injective ℂ hi] using h1

theorem scrollRightEmbed_injective (a b : ℕ) : Function.Injective (scrollRightEmbed a b) := by
  intro u v h; ext j
  have hj : Function.Injective (fun j : Fin (b + 1) ↦ scrollCoordEquiv a b (Sum.inr j)) :=
    (scrollCoordEquiv a b).injective.comp Sum.inr_injective
  have h1 := congrFun h (scrollCoordEquiv a b (Sum.inr j))
  simpa only [scrollRightEmbed, Function.ExtendByZero.linearMap_apply_of_injective ℂ hj] using h1

/-- `s ↦ φ̃(s, [1 : 0])` equals the rational normal curve `𝒞_a` embedded in `ℙ^{a+b+1}`
(Section 2.4, Example 3, line 486). -/
theorem scrollChartMap_one_zero_eq_rationalNormalCurve (a b : ℕ) (s : ℂ) :
    scrollChartMap a b (s, Projectivization.mk ℂ ![1, 0] (fun h ↦ by simpa using congrFun h 0)) =
      Projectivization.map (scrollLeftEmbed a b) (scrollLeftEmbed_injective a b)
        (Projectivization.rationalNormalCurve ℂ a
          (Projectivization.mk ℂ ![1, s] (fun h ↦ by simpa using congrFun h 0))) := by
  rw [scrollChartMap_mk, Projectivization.rationalNormalCurve_mk, Projectivization.map_mk]
  congr 1; ext k
  have hi : Function.Injective (fun i : Fin (a + 1) ↦ scrollCoordEquiv a b (Sum.inl i)) :=
    (scrollCoordEquiv a b).injective.comp Sum.inl_injective
  obtain ⟨i | j, rfl⟩ := (scrollCoordEquiv a b).surjective k
  · simp [scrollLeftEmbed, Function.ExtendByZero.linearMap_apply_of_injective ℂ hi]
  · have hnot : scrollCoordEquiv a b (Sum.inr j) ∉
        Set.range (fun i : Fin (a + 1) ↦ scrollCoordEquiv a b (Sum.inl i)) := by
      rintro ⟨i, hi_eq⟩
      exact Sum.inl_ne_inr ((scrollCoordEquiv a b).injective hi_eq)
    simp [scrollLeftEmbed, Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hnot]

/-- `s ↦ φ̃(s, [0 : 1])` equals the rational normal curve `𝒞_b` embedded in `ℙ^{a+b+1}`
(Section 2.4, Example 3, line 486). -/
theorem scrollChartMap_zero_one_eq_rationalNormalCurve (a b : ℕ) (s : ℂ) :
    scrollChartMap a b (s, Projectivization.mk ℂ ![0, 1] (fun h ↦ by simpa using congrFun h 1)) =
      Projectivization.map (scrollRightEmbed a b) (scrollRightEmbed_injective a b)
        (Projectivization.rationalNormalCurve ℂ b
          (Projectivization.mk ℂ ![1, s] (fun h ↦ by simpa using congrFun h 0))) := by
  rw [scrollChartMap_mk, Projectivization.rationalNormalCurve_mk, Projectivization.map_mk]
  congr 1; ext k
  have hj : Function.Injective (fun j : Fin (b + 1) ↦ scrollCoordEquiv a b (Sum.inr j)) :=
    (scrollCoordEquiv a b).injective.comp Sum.inr_injective
  obtain ⟨i | j, rfl⟩ := (scrollCoordEquiv a b).surjective k
  · have hnot : scrollCoordEquiv a b (Sum.inl i) ∉
        Set.range (fun j : Fin (b + 1) ↦ scrollCoordEquiv a b (Sum.inr j)) := by
      rintro ⟨j, hj_eq⟩
      exact Sum.inr_ne_inl ((scrollCoordEquiv a b).injective hj_eq)
    simp [scrollRightEmbed, Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hnot]
  · simp [scrollRightEmbed, Function.ExtendByZero.linearMap_apply_of_injective ℂ hj]

private lemma affineCone_image_map_eq {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (hf : Function.Injective f) (X : Set (ℙ K V)) :
    Projectivization.affineCone (Projectivization.map f hf '' X) =
      f '' Projectivization.affineCone X := by
  ext w; constructor
  · intro hw_mem
    rw [Projectivization.mem_affineCone_iff] at hw_mem
    rcases hw_mem with rfl | ⟨hw, p, hp, hmap⟩
    · exact ⟨0, Projectivization.zero_mem_affineCone X, map_zero f⟩
    · have hfr_ne : f p.rep ≠ 0 := fun h0 ↦ p.rep_ne_zero (hf (h0.trans (map_zero f).symm))
      have hmk : Projectivization.mk K (f p.rep) hfr_ne = Projectivization.mk K w hw := by
        rw [← Projectivization.map_mk f hf p.rep p.rep_ne_zero, p.mk_rep, hmap]
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).1 hmk
      have hc0 : c ≠ 0 := fun h0 ↦ hfr_ne (by rw [← hc, h0, zero_smul])
      refine ⟨c⁻¹ • p.rep, Projectivization.smul_mem_affineCone c⁻¹
        (Projectivization.rep_mem_affineCone_iff.2 hp), ?_⟩
      rw [map_smul, ← hc, inv_smul_smul₀ hc0]
  · rintro ⟨v, hv_mem, rfl⟩
    rw [Projectivization.mem_affineCone_iff] at hv_mem
    rcases hv_mem with rfl | ⟨hv, hxv⟩
    · simp
    · refine (Projectivization.mem_affineCone_iff_mk_mem
          (fun h0 ↦ hv (hf (h0.trans (map_zero f).symm)))).2
        ⟨Projectivization.mk K v hv, hxv, by rw [Projectivization.map_mk]⟩

private lemma affineCone_zeroLocus_eq_zariskiZeroLocus {K κ ι : Type*} [Field K]
    (p : ι → MvPolynomial κ K) {d : ι → ℕ} (hp : ∀ i, (p i).IsHomogeneous (d i))
    (hd : ∀ i, 1 ≤ d i) :
    Projectivization.affineCone (Projectivization.zeroLocus p) =
      MvPolynomial.zeroLocus K (Ideal.span (Set.range p)) := by
  ext v; constructor
  · intro hv_mem
    rw [Projectivization.mem_affineCone_iff] at hv_mem
    rcases hv_mem with rfl | ⟨hv, hv_mem⟩
    · simp only [MvPolynomial.mem_zeroLocus_iff]
      intro f hf
      exact (Ideal.span_le (I := RingHom.ker (aeval (0 : κ → K)).toRingHom)).2
        (Set.range_subset_iff.2 fun i ↦ by
          rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            aeval_eq_eval]
          simpa [zero_pow (by have := hd i; omega : d i ≠ 0)] using
            MvPolynomial.IsHomogeneous.eval_smul (hp i) (0 : K) (0 : κ → K)) hf
    · simp only [MvPolynomial.mem_zeroLocus_iff]
      intro f hf
      exact (Ideal.span_le (I := RingHom.ker (aeval v).toRingHom)).2
        (Set.range_subset_iff.2 fun i ↦ by
          rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            aeval_eq_eval]
          exact (Projectivization.mk_mem_zeroLocus_iff hp v hv).1 hv_mem i) hf
  · intro hv
    by_cases hv0 : v = 0
    · subst hv0; exact Projectivization.zero_mem_affineCone _
    · refine (Projectivization.mem_affineCone_iff_mk_mem hv0).2
        ((Projectivization.mk_mem_zeroLocus_iff hp v hv0).2 fun i ↦ ?_)
      have hi := MvPolynomial.mem_zeroLocus_iff.1 hv (p i) (Ideal.subset_span ⟨i, rfl⟩)
      rwa [aeval_eq_eval] at hi

private lemma eval_zero_mem_zariskiClosure_of_unit {ι : Type*}
    (P : ι → MvPolynomial Unit ℂ) {S : Set (ι → ℂ)}
    (hS : ∀ u : ℂ, u ≠ 0 → (fun i ↦ eval (fun _ : Unit ↦ u) (P i)) ∈ S) :
    (fun i ↦ eval (fun _ : Unit ↦ (0 : ℂ)) (P i)) ∈ MvPolynomial.zariskiClosure ℂ S := by
  have hpi : MvPolynomial.zariskiClosure ℂ {v : Unit → ℂ | v () ≠ 0} = Set.univ := by
    have heq : {v : Unit → ℂ | v () ≠ 0} =
        Set.univ.pi fun _ : Unit ↦ (Set.univ \ ({0} : Set ℂ)) := by
      ext v
      exact ⟨fun h _ _ ↦ ⟨Set.mem_univ _, h⟩, fun h ↦ (h () (Set.mem_univ ())).2⟩
    rw [heq]
    exact MvPolynomial.zariskiClosure_pi_eq_univ fun _ ↦
      (Set.infinite_univ_iff.2 inferInstance).sdiff (Set.finite_singleton 0)
  have h0 : (0 : Unit → ℂ) ∈ MvPolynomial.zariskiClosure ℂ {v : Unit → ℂ | v () ≠ 0} := by
    rw [hpi]; trivial
  have himg := MvPolynomial.image_zariskiClosure_subset_zariskiClosure_image P
    {v : Unit → ℂ | v () ≠ 0} ⟨0, h0, rfl⟩
  have hsub : (fun x : Unit → ℂ ↦ fun i : ι ↦ aeval x (P i)) '' {v : Unit → ℂ | v () ≠ 0} ⊆ S := by
    rintro _ ⟨v, hv, rfl⟩
    have hv' : (fun i ↦ eval (fun _ : Unit ↦ v ()) (P i)) ∈ S := hS (v ()) hv
    simpa [aeval_eq_eval] using hv'
  exact ((MvPolynomial.zariskiClosure ℂ).monotone hsub) (by simpa [aeval_eq_eval] using himg)

private lemma projZariskiClosure_scrollCurve_aux {d N : ℕ} (hd : 1 ≤ d)
    (e : Fin (d + 1) → Fin N) (he : Function.Injective e)
    (emb : (Fin (d + 1) → ℂ) →ₗ[ℂ] (Fin N → ℂ)) (hemb : Function.Injective emb)
    (h_eq : emb = Function.ExtendByZero.linearMap ℂ ℂ e) :
    Projectivization.projZariskiClosure
        (Set.range fun s : ℂ ↦ Projectivization.map emb hemb
          (Projectivization.rationalNormalCurve ℂ d
            (Projectivization.mk ℂ ![1, s] (vec_one_ne_zero s)))) =
      Projectivization.map emb hemb '' Set.range (Projectivization.rationalNormalCurve ℂ d) := by
  subst h_eq
  apply Projectivization.affineCone_injective
  rw [Projectivization.affineCone_projZariskiClosure,
    affineCone_image_map_eq (Function.ExtendByZero.linearMap ℂ ℂ e) hemb
      (Set.range (Projectivization.rationalNormalCurve ℂ d)),
    Projectivization.range_rationalNormalCurve_eq_zeroLocus_hankelQuadric ℂ hd]
  have hclosed : MvPolynomial.zariskiClosure ℂ
      (Function.ExtendByZero.linearMap ℂ ℂ e '' Projectivization.affineCone
        (Projectivization.zeroLocus
          (fun p : Fin d × Fin d ↦ MvPolynomial.hankelQuadric ℂ d p.1 p.2))) =
      Function.ExtendByZero.linearMap ℂ ℂ e '' Projectivization.affineCone
        (Projectivization.zeroLocus
          (fun p : Fin d × Fin d ↦ MvPolynomial.hankelQuadric ℂ d p.1 p.2)) := by
    rw [MvPolynomial.zariskiClosure_image_extendByZero he]
    congr 1
    rw [affineCone_zeroLocus_eq_zariskiZeroLocus
        (fun p : Fin d × Fin d ↦ MvPolynomial.hankelQuadric ℂ d p.1 p.2)
        (fun p ↦ MvPolynomial.isHomogeneous_hankelQuadric ℂ d p.1 p.2)
        (fun _ ↦ by omega),
      MvPolynomial.zariskiClosure_zeroLocus]
  refine le_antisymm ?_ ?_
  · rw [← hclosed, ← affineCone_image_map_eq (Function.ExtendByZero.linearMap ℂ ℂ e) hemb
      (Projectivization.zeroLocus
        (fun p : Fin d × Fin d ↦ MvPolynomial.hankelQuadric ℂ d p.1 p.2))]
    refine (MvPolynomial.zariskiClosure ℂ).monotone (Projectivization.affineCone_mono ?_)
    rw [← Projectivization.range_rationalNormalCurve_eq_zeroLocus_hankelQuadric ℂ hd]
    rintro _ ⟨s, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, rfl⟩
  · rw [← Projectivization.range_rationalNormalCurve_eq_zeroLocus_hankelQuadric ℂ hd]
    rintro _ ⟨v, hv_mem, rfl⟩
    rw [Projectivization.mem_affineCone_iff] at hv_mem
    rcases hv_mem with rfl | ⟨hv, hp⟩
    · rw [map_zero]
      exact (MvPolynomial.zariskiClosure ℂ).le_closure _ (Projectivization.zero_mem_affineCone _)
    · have hcone : ∀ q ∈ Set.range (Projectivization.rationalNormalCurve ℂ d),
          q ∈ Projectivization.projZariskiClosure
            (Set.range fun s : ℂ ↦ Projectivization.rationalNormalCurve ℂ d
              (Projectivization.mk ℂ ![1, s] (vec_one_ne_zero s))) := by
        rintro _ ⟨u, rfl⟩
        induction u using Projectivization.ind with | h w hw =>
        by_cases hw0 : w 0 = 0
        · have hw1 : w 1 ≠ 0 := fun h1 ↦ hw (funext fun k ↦ by fin_cases k <;> assumption)
          have hmk : Projectivization.mk ℂ w hw =
              Projectivization.mk ℂ ![0, 1] vec_zero_one_ne_zero :=
            (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
              ⟨w 1, funext fun k ↦ by fin_cases k <;> simp [hw0]⟩
          rw [hmk, Projectivization.rationalNormalCurve_mk_zero_one]
          refine (Projectivization.mk_mem_projZariskiClosure_iff _).2 ?_
          let P : Fin (d + 1) → MvPolynomial Unit ℂ := fun j ↦ MvPolynomial.X () ^ (d - j.1)
          have hP : (fun j ↦ eval (fun _ : Unit ↦ (0 : ℂ)) (P j)) = Pi.single (Fin.last d) 1 := by
            ext j; rcases eq_or_lt_of_le (Fin.le_last j) with rfl | hj
            · simp [P]
            · have hjlt : j.1 < d := by simpa [Fin.lt_def] using hj
              simp [P, zero_pow (Nat.sub_ne_zero_of_lt hjlt), Pi.single_eq_of_ne hj.ne]
          rw [← hP]
          refine eval_zero_mem_zariskiClosure_of_unit P fun u hu ↦ ?_
          refine (Projectivization.mem_affineCone_iff_mk_mem (fun h ↦ by
            have := congrFun h (Fin.last d); simp [P] at this)).2 ⟨u⁻¹, ?_⟩
          dsimp only
          rw [Projectivization.rationalNormalCurve_mk_one, Projectivization.mk_eq_mk_iff']
          refine ⟨(u⁻¹) ^ d, funext fun j ↦ ?_⟩
          simp only [P, eval_pow, eval_X, Pi.smul_apply, smul_eq_mul, TauCeti.vandermondeVec_apply]
          rw [inv_pow, inv_pow,
            show u ^ d = u ^ (d - j.1) * u ^ j.1 by
              rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ j.2)],
            mul_inv_rev, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hu), mul_one]
        · have hmk : Projectivization.mk ℂ w hw =
              Projectivization.mk ℂ ![1, w 1 / w 0] (vec_one_ne_zero (w 1 / w 0)) :=
            (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
              ⟨w 0, funext fun k ↦ by fin_cases k <;> [simp; simp [mul_div_cancel₀ _ hw0]]⟩
          rw [hmk]
          exact Projectivization.subset_projZariskiClosure _ ⟨w 1 / w 0, rfl⟩
      have hv_mem : v ∈ Projectivization.affineCone
          (Projectivization.projZariskiClosure (Set.range fun s : ℂ ↦
            Projectivization.rationalNormalCurve ℂ d
              (Projectivization.mk ℂ ![1, s] (vec_one_ne_zero s)))) :=
        (Projectivization.mem_affineCone_iff_mk_mem hv).2 (hcone _ hp)
      rw [Projectivization.affineCone_projZariskiClosure] at hv_mem
      have himg := MvPolynomial.image_zariskiClosure_subset_zariskiClosure_image_linearMap
        (Function.ExtendByZero.linearMap ℂ ℂ e)
        (Projectivization.affineCone (Set.range fun s : ℂ ↦ Projectivization.rationalNormalCurve ℂ d
          (Projectivization.mk ℂ ![1, s] (vec_one_ne_zero s))))
        ⟨v, hv_mem, rfl⟩
      refine (MvPolynomial.zariskiClosure ℂ).monotone ?_ himg
      rintro _ ⟨z, hz, rfl⟩
      have himg_set : (Set.range fun s : ℂ ↦ Projectivization.map
            (Function.ExtendByZero.linearMap ℂ ℂ e) hemb
            (Projectivization.rationalNormalCurve ℂ d
              (Projectivization.mk ℂ ![1, s] (vec_one_ne_zero s)))) =
          Projectivization.map (Function.ExtendByZero.linearMap ℂ ℂ e) hemb ''
            Set.range (fun s : ℂ ↦ Projectivization.rationalNormalCurve ℂ d
              (Projectivization.mk ℂ ![1, s] (vec_one_ne_zero s))) := by
        ext; simp
      rw [himg_set, affineCone_image_map_eq (Function.ExtendByZero.linearMap ℂ ℂ e) hemb]
      exact ⟨z, hz, rfl⟩

/-- Projective Zariski closure of `s ↦ φ̃(s, [1 : 0])` equals the embedded rational normal curve
`𝒞_a ⊂ ℙ^a ⊂ ℙ^{a+b+1}` (`1 ≤ a`). -/
theorem projZariskiClosure_scrollChartMap_one_zero {a b : ℕ} (ha : 1 ≤ a) :
    Projectivization.projZariskiClosure
        (Set.range fun s : ℂ ↦ scrollChartMap a b (s,
          Projectivization.mk ℂ ![1, 0] (fun h ↦ by simpa using congrFun h 0))) =
      Projectivization.map (scrollLeftEmbed a b) (scrollLeftEmbed_injective a b) ''
        Set.range (Projectivization.rationalNormalCurve ℂ a) := by
  have he : Function.Injective (fun i : Fin (a + 1) ↦ scrollCoordEquiv a b (Sum.inl i)) :=
    (scrollCoordEquiv a b).injective.comp Sum.inl_injective
  have h1 := projZariskiClosure_scrollCurve_aux (d := a) (N := a + b + 2) ha
    (fun i ↦ scrollCoordEquiv a b (Sum.inl i)) he
    (scrollLeftEmbed a b) (scrollLeftEmbed_injective a b) rfl
  have hset : (Set.range fun s : ℂ ↦ scrollChartMap a b (s,
        Projectivization.mk ℂ ![1, 0] (vec_one_ne_zero 0))) =
      Set.range fun s : ℂ ↦ Projectivization.map (scrollLeftEmbed a b)
        (scrollLeftEmbed_injective a b) (Projectivization.rationalNormalCurve ℂ a
          (Projectivization.mk ℂ ![1, s] (vec_one_ne_zero s))) := by
    ext x; simp only [Set.mem_range]
    exact exists_congr fun s ↦ by rw [scrollChartMap_one_zero_eq_rationalNormalCurve]
  rw [hset]
  exact h1

/-- Projective Zariski closure of `s ↦ φ̃(s, [0 : 1])` equals the embedded rational normal curve
`𝒞_b ⊂ ℙ^b ⊂ ℙ^{a+b+1}` (`1 ≤ b`). -/
theorem projZariskiClosure_scrollChartMap_zero_one {a b : ℕ} (hb : 1 ≤ b) :
    Projectivization.projZariskiClosure
        (Set.range fun s : ℂ ↦ scrollChartMap a b (s,
          Projectivization.mk ℂ ![0, 1] (fun h ↦ by simpa using congrFun h 1))) =
      Projectivization.map (scrollRightEmbed a b) (scrollRightEmbed_injective a b) ''
        Set.range (Projectivization.rationalNormalCurve ℂ b) := by
  have he : Function.Injective (fun j : Fin (b + 1) ↦ scrollCoordEquiv a b (Sum.inr j)) :=
    (scrollCoordEquiv a b).injective.comp Sum.inr_injective
  have h1 := projZariskiClosure_scrollCurve_aux (d := b) (N := a + b + 2) hb
    (fun j ↦ scrollCoordEquiv a b (Sum.inr j)) he
    (scrollRightEmbed a b) (scrollRightEmbed_injective a b) rfl
  have hset : (Set.range fun s : ℂ ↦ scrollChartMap a b (s,
        Projectivization.mk ℂ ![0, 1] vec_zero_one_ne_zero)) =
      Set.range fun s : ℂ ↦ Projectivization.map (scrollRightEmbed a b)
        (scrollRightEmbed_injective a b) (Projectivization.rationalNormalCurve ℂ b
          (Projectivization.mk ℂ ![1, s] (vec_one_ne_zero s))) := by
    ext x; simp only [Set.mem_range]
    exact exists_congr fun s ↦ by rw [scrollChartMap_zero_one_eq_rationalNormalCurve]
  rw [hset]
  exact h1

/-! ### 4. Determinantal Quadrics, Zariski Closure, and Projective Dimension `2` -/

/-- Top-row coordinate index in the `2 × (a + b)` Hankel block matrix defining the scroll. -/
def scrollTopIdx (a b : ℕ) : Fin a ⊕ Fin b → Fin (a + b + 2)
  | Sum.inl i => scrollCoordEquiv a b (Sum.inl i.castSucc)
  | Sum.inr j => scrollCoordEquiv a b (Sum.inr j.castSucc)

/-- Bottom-row coordinate index in the `2 × (a + b)` Hankel block matrix defining the scroll. -/
def scrollBotIdx (a b : ℕ) : Fin a ⊕ Fin b → Fin (a + b + 2)
  | Sum.inl i => scrollCoordEquiv a b (Sum.inl i.succ)
  | Sum.inr j => scrollCoordEquiv a b (Sum.inr j.succ)

/-- The `2 × 2` determinantal quadrics cutting out the rational normal scroll
`S_{a,b} ⊂ ℙ^{a+b+1}`. -/
noncomputable def scrollMinorQuadric (a b : ℕ) (p q : Fin a ⊕ Fin b) :
    MvPolynomial (Fin (a + b + 2)) ℂ :=
  X (scrollTopIdx a b p) * X (scrollBotIdx a b q) -
    X (scrollBotIdx a b p) * X (scrollTopIdx a b q)

theorem isHomogeneous_scrollMinorQuadric (a b : ℕ) (p q : Fin a ⊕ Fin b) :
    (scrollMinorQuadric a b p q).IsHomogeneous 2 :=
  ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _)).sub
    ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _))

private lemma scrollChartMap_mem_zeroLocus_scrollMinorQuadric (a b : ℕ)
    (u : ℂ × ℙ ℂ (Fin 2 → ℂ)) :
    scrollChartMap a b u ∈ Projectivization.zeroLocus (fun pq : (Fin a ⊕ Fin b) × (Fin a ⊕ Fin b) ↦
      scrollMinorQuadric a b pq.1 pq.2) := by
  rcases u with ⟨s, v⟩
  induction v using Projectivization.ind with | h w hw =>
  rw [scrollChartMap_mk]
  simp only [Projectivization.mem_zeroLocus_iff, Projectivization.submodule_mk,
    Submodule.mem_span_singleton]
  rintro ⟨p, q⟩ z ⟨c, rfl⟩
  have hrow (r : Fin a ⊕ Fin b) :
      eval (c • scrollChartVec a b s w) (X (scrollBotIdx a b r)) =
        s * eval (c • scrollChartVec a b s w) (X (scrollTopIdx a b r)) := by
    rcases r with i | j <;> simp [scrollTopIdx, scrollBotIdx, pow_succ] <;> ring
  simp only [scrollMinorQuadric, map_sub, map_mul]
  rw [hrow p, hrow q]
  ring

/-- Exact Zariski closure of `range φ` and `range φ̃` equals the determinantal zero locus
`zeroLocus (scrollMinorQuadric a b)` (`1 ≤ a, 1 ≤ b`) (Section 2.4, Example 3, line 483). -/
theorem projZariskiClosure_scrollTorusMap_eq_zeroLocus {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Projectivization.projZariskiClosure (Set.range (scrollTorusMap a b)) =
      Projectivization.zeroLocus (fun pq : (Fin a ⊕ Fin b) × (Fin a ⊕ Fin b) ↦
        scrollMinorQuadric a b pq.1 pq.2) := by
  let Q := fun pq : (Fin a ⊕ Fin b) × (Fin a ⊕ Fin b) ↦ scrollMinorQuadric a b pq.1 pq.2
  have hQ_hom : ∀ pq, (Q pq).IsHomogeneous 2 := fun pq ↦
    isHomogeneous_scrollMinorQuadric a b pq.1 pq.2
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [← Projectivization.rep_mem_affineCone_iff]
    have hx' : x.rep ∈ Projectivization.affineCone
        (Projectivization.projZariskiClosure (Set.range (scrollTorusMap a b))) :=
      Projectivization.rep_mem_affineCone_iff.2 hx
    rw [Projectivization.affineCone_projZariskiClosure] at hx'
    rw [affineCone_zeroLocus_eq_zariskiZeroLocus Q hQ_hom (fun _ ↦ by omega),
      ← MvPolynomial.zariskiClosure_zeroLocus (K := ℂ) (Ideal.span (Set.range Q))]
    have hsub_cone : Projectivization.affineCone (Set.range (scrollTorusMap a b)) ⊆
        MvPolynomial.zeroLocus ℂ (Ideal.span (Set.range Q)) := by
      rw [← affineCone_zeroLocus_eq_zariskiZeroLocus Q hQ_hom (fun _ ↦ by omega)]
      refine Projectivization.affineCone_mono ?_
      rintro _ ⟨⟨s, t⟩, rfl⟩
      rw [← scrollChartMap_one_eq_scrollTorusMap]
      exact scrollChartMap_mem_zeroLocus_scrollMinorQuadric a b _
    exact (MvPolynomial.zariskiClosure ℂ).monotone hsub_cone hx'
  · intro x hx
    by_cases hx0 : x.rep (scrollCoordEquiv a b (Sum.inl 0)) = 0 ∧
        x.rep (scrollCoordEquiv a b (Sum.inr 0)) = 0
    · let y := x.rep
      have hmin (p q : Fin a ⊕ Fin b) :
          y (scrollTopIdx a b p) * y (scrollBotIdx a b q) =
            y (scrollBotIdx a b p) * y (scrollTopIdx a b q) := by
        have hv := (Projectivization.mem_zeroLocus_iff_eval_rep hQ_hom x).1 hx (p, q)
        simpa [Q, scrollMinorQuadric, sub_eq_zero, y] using hv
      have hleft_zero : ∀ k : ℕ, (hk : k < a) →
          y (scrollCoordEquiv a b (Sum.inl ⟨k, by omega⟩)) = 0 := by
        intro k
        induction k with
        | zero => intro _; exact hx0.1
        | succ m ihm =>
          intro hm
          have h1 := hmin (Sum.inl ⟨m, by omega⟩) (Sum.inl ⟨m + 1, hm⟩)
          simp only [scrollTopIdx, scrollBotIdx, Fin.castSucc_mk, Fin.succ_mk] at h1
          have hm0 : y (scrollCoordEquiv a b (Sum.inl ⟨m, by omega⟩)) = 0 := ihm (by omega)
          rw [hm0, zero_mul, eq_comm, mul_self_eq_zero] at h1
          exact h1
      have hright_zero : ∀ k : ℕ, (hk : k < b) →
          y (scrollCoordEquiv a b (Sum.inr ⟨k, by omega⟩)) = 0 := by
        intro k
        induction k with
        | zero => intro _; exact hx0.2
        | succ m ihm =>
          intro hm
          have h1 := hmin (Sum.inr ⟨m, by omega⟩) (Sum.inr ⟨m + 1, hm⟩)
          simp only [scrollTopIdx, scrollBotIdx, Fin.castSucc_mk, Fin.succ_mk] at h1
          have hm0 : y (scrollCoordEquiv a b (Sum.inr ⟨m, by omega⟩)) = 0 := ihm (by omega)
          rw [hm0, zero_mul, eq_comm, mul_self_eq_zero] at h1
          exact h1
      let P₂ : Fin (a + b + 2) → MvPolynomial (Fin 3) ℂ :=
        Sum.elim (fun i : Fin (a + 1) ↦ X 0 * X 2 ^ (a - i.1))
          (fun j : Fin (b + 1) ↦ X 1 * X 2 ^ (b - j.1)) ∘ (scrollCoordEquiv a b).symm
      let z₀ : Fin 3 → ℂ := ![y (scrollCoordEquiv a b (Sum.inl (Fin.last a))),
        y (scrollCoordEquiv a b (Sum.inr (Fin.last b))), 0]
      have hz₀_eq : (fun k ↦ eval z₀ (P₂ k)) = y := by
        ext k
        obtain ⟨i | j, rfl⟩ := (scrollCoordEquiv a b).surjective k
        · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.2) with hilt | hieq
          · have hiz := hleft_zero i.1 hilt
            simp [P₂, z₀, zero_pow (Nat.sub_ne_zero_of_lt hilt), hiz]
          · have hi_last : i = Fin.last a := Fin.ext hieq
            subst hi_last; simp [P₂, z₀]
        · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j.2) with hjlt | hjeq
          · have hjz := hright_zero j.1 hjlt
            simp [P₂, z₀, zero_pow (Nat.sub_ne_zero_of_lt hjlt), hjz]
          · have hj_last : j = Fin.last b := Fin.ext hjeq
            subst hj_last; simp [P₂, z₀]
      have hpi : MvPolynomial.zariskiClosure ℂ {v : Fin 3 → ℂ | ∀ k, v k ≠ 0} = Set.univ := by
        have heq : {v : Fin 3 → ℂ | ∀ k, v k ≠ 0} =
            Set.univ.pi fun _ : Fin 3 ↦ (Set.univ \ ({0} : Set ℂ)) := by
          ext v; simp
        rw [heq]
        exact MvPolynomial.zariskiClosure_pi_eq_univ fun _ ↦
          (Set.infinite_univ_iff.2 inferInstance).sdiff (Set.finite_singleton 0)
      have hz₀_cl : z₀ ∈ MvPolynomial.zariskiClosure ℂ {v : Fin 3 → ℂ | ∀ k, v k ≠ 0} := by
        rw [hpi]; trivial
      have himg := MvPolynomial.image_zariskiClosure_subset_zariskiClosure_image P₂
        {v : Fin 3 → ℂ | ∀ k, v k ≠ 0} ⟨z₀, hz₀_cl, rfl⟩
      have hsub : (fun v : Fin 3 → ℂ ↦ fun k ↦ aeval v (P₂ k)) ''
          {v : Fin 3 → ℂ | ∀ k, v k ≠ 0} ⊆
          Projectivization.affineCone (Set.range (scrollTorusMap a b)) := by
        rintro _ ⟨v, hv, rfl⟩
        let ε : ℂˣ := Units.mk0 (v 0) (hv 0)
        let η : ℂˣ := Units.mk0 (v 1) (hv 1)
        let u : ℂˣ := Units.mk0 (v 2) (hv 2)
        have hvec : (fun k ↦ aeval v (P₂ k)) =
            (v 0 * v 2 ^ a) • scrollTorusVec a b u⁻¹ ((η * u ^ b) / (ε * u ^ a)) := by
          ext k
          obtain ⟨i | j, rfl⟩ := (scrollCoordEquiv a b).surjective k
          · simp only [P₂, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl,
              aeval_eq_eval, eval_mul, eval_X, eval_pow, Pi.smul_apply, smul_eq_mul,
              scrollTorusVec_apply_inl, Units.val_inv_eq_inv_val, u, Units.val_mk0]
            calc v 0 * v 2 ^ (a - i.1)
                = (v 0 * v 2 ^ a) * (v 2 ^ i.1)⁻¹ := by
                    rw [mul_assoc, ← pow_sub₀ (v 2) (hv 2) (Nat.le_of_lt_succ i.2)]
              _ = (v 0 * v 2 ^ a) * (v 2)⁻¹ ^ i.1 := by rw [inv_pow]
          · simp only [P₂, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr,
              aeval_eq_eval, eval_mul, eval_X, eval_pow, Pi.smul_apply, smul_eq_mul,
              scrollTorusVec_apply_inr, Units.val_div_eq_div_val, Units.val_mul,
              Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, ε, η, u, Units.val_mk0]
            have hc_ne : v 0 * v 2 ^ a ≠ 0 := mul_ne_zero (hv 0) (pow_ne_zero _ (hv 2))
            calc v 1 * v 2 ^ (b - j.1)
                = (v 1 * v 2 ^ b) * (v 2 ^ j.1)⁻¹ := by
                    rw [mul_assoc, ← pow_sub₀ (v 2) (hv 2) (Nat.le_of_lt_succ j.2)]
              _ = (v 0 * v 2 ^ a) *
                    ((v 2)⁻¹ ^ j.1 * ((v 1 * v 2 ^ b) / (v 0 * v 2 ^ a))) := by
                    rw [inv_pow]; field_simp [hc_ne, hv 0, hv 2]
        change (fun k ↦ aeval v (P₂ k)) ∈ _
        rw [hvec]
        exact Projectivization.smul_mem_affineCone _
          ((Projectivization.mem_affineCone_iff_mk_mem (scrollTorusVec_ne_zero _ _ _ _)).2
            ⟨⟨u⁻¹, (η * u ^ b) / (ε * u ^ a)⟩, rfl⟩)
      rw [← Projectivization.mk_rep x]
      refine (Projectivization.mk_mem_projZariskiClosure_iff x.rep_ne_zero).2 ?_
      change y ∈ MvPolynomial.zariskiClosure ℂ
        (Projectivization.affineCone (Set.range (scrollTorusMap a b)))
      rw [← hz₀_eq]
      exact (MvPolynomial.zariskiClosure ℂ).monotone hsub (by simpa [aeval_eq_eval] using himg)
    · push Not at hx0
      let y := x.rep
      have hmin (p q : Fin a ⊕ Fin b) :
          y (scrollTopIdx a b p) * y (scrollBotIdx a b q) =
            y (scrollBotIdx a b p) * y (scrollTopIdx a b q) := by
        have hv := (Projectivization.mem_zeroLocus_iff_eval_rep hQ_hom x).1 hx (p, q)
        simpa [Q, scrollMinorQuadric, sub_eq_zero, y] using hv
      let P₁ : Fin (a + b + 2) → MvPolynomial (Fin 3) ℂ :=
        Sum.elim (fun i : Fin (a + 1) ↦ X 0 * X 2 ^ i.1)
          (fun j : Fin (b + 1) ↦ X 1 * X 2 ^ j.1) ∘ (scrollCoordEquiv a b).symm
      have hP₁_mem (z : Fin 3 → ℂ) (hz_eq : (fun k ↦ eval z (P₁ k)) = y) :
          x ∈ Projectivization.projZariskiClosure (Set.range (scrollTorusMap a b)) := by
        have hpi : MvPolynomial.zariskiClosure ℂ {v : Fin 3 → ℂ | ∀ k, v k ≠ 0} = Set.univ := by
          have heq : {v : Fin 3 → ℂ | ∀ k, v k ≠ 0} =
              Set.univ.pi fun _ : Fin 3 ↦ (Set.univ \ ({0} : Set ℂ)) := by
            ext v; simp
          rw [heq]
          exact MvPolynomial.zariskiClosure_pi_eq_univ fun _ ↦
            (Set.infinite_univ_iff.2 inferInstance).sdiff (Set.finite_singleton 0)
        have hz_cl : z ∈ MvPolynomial.zariskiClosure ℂ {v : Fin 3 → ℂ | ∀ k, v k ≠ 0} := by
          rw [hpi]; trivial
        have himg := MvPolynomial.image_zariskiClosure_subset_zariskiClosure_image P₁
          {v : Fin 3 → ℂ | ∀ k, v k ≠ 0} ⟨z, hz_cl, rfl⟩
        have hsub : (fun v : Fin 3 → ℂ ↦ fun k ↦ aeval v (P₁ k)) ''
            {v : Fin 3 → ℂ | ∀ k, v k ≠ 0} ⊆
            Projectivization.affineCone (Set.range (scrollTorusMap a b)) := by
          rintro _ ⟨v, hv, rfl⟩
          let c : ℂˣ := Units.mk0 (v 0) (hv 0)
          let η : ℂˣ := Units.mk0 (v 1) (hv 1)
          let s : ℂˣ := Units.mk0 (v 2) (hv 2)
          have hvec : (fun k ↦ aeval v (P₁ k)) = (v 0) • scrollTorusVec a b s (η / c) := by
            ext k
            obtain ⟨i | j, rfl⟩ := (scrollCoordEquiv a b).surjective k
            · simp [P₁, s, c]
            · simp only [P₁, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr,
                aeval_eq_eval, eval_mul, eval_X, eval_pow, Pi.smul_apply, smul_eq_mul,
                scrollTorusVec_apply_inr, Units.val_div_eq_div_val, s, η, c, Units.val_mk0]
              field_simp [hv 0]
          change (fun k ↦ aeval v (P₁ k)) ∈ _
          rw [hvec]
          exact Projectivization.smul_mem_affineCone _
            ((Projectivization.mem_affineCone_iff_mk_mem (scrollTorusVec_ne_zero _ _ _ _)).2
              ⟨⟨s, η / c⟩, rfl⟩)
        rw [← Projectivization.mk_rep x]
        refine (Projectivization.mk_mem_projZariskiClosure_iff x.rep_ne_zero).2 ?_
        change y ∈ MvPolynomial.zariskiClosure ℂ
          (Projectivization.affineCone (Set.range (scrollTorusMap a b)))
        rw [← hz_eq]
        exact (MvPolynomial.zariskiClosure ℂ).monotone hsub (by simpa [aeval_eq_eval] using himg)
      by_cases hy0 : y (scrollCoordEquiv a b (Sum.inl 0)) = 0
      · have hyr0 : y (scrollCoordEquiv a b (Sum.inr 0)) ≠ 0 := hx0 hy0
        let s : ℂ := y (scrollCoordEquiv a b (Sum.inr ⟨1, by omega⟩)) /
          y (scrollCoordEquiv a b (Sum.inr 0))
        refine hP₁_mem ![0, y (scrollCoordEquiv a b (Sum.inr 0)), s] (funext fun k ↦ ?_)
        obtain ⟨i | j, rfl⟩ := (scrollCoordEquiv a b).surjective k
        · suffices hzero : y (scrollCoordEquiv a b (Sum.inl i)) = 0 by
            simp [P₁, hzero]
          rcases i with ⟨m, hm⟩
          induction m with
          | zero => exact hy0
          | succ m ihm =>
            have h1 := hmin (Sum.inl ⟨m, by omega⟩) (Sum.inr ⟨0, hb⟩)
            simp only [scrollTopIdx, scrollBotIdx, Fin.castSucc_mk, Fin.succ_mk] at h1
            have hm0 := ihm (by omega)
            rw [hm0, zero_mul, eq_comm, mul_eq_zero] at h1
            rcases h1 with h_eq | h_r0
            · exact h_eq
            · exact absurd h_r0 hyr0
        · suffices hpow : y (scrollCoordEquiv a b (Sum.inr j)) =
              y (scrollCoordEquiv a b (Sum.inr 0)) * s ^ j.1 by
            simp [P₁, hpow]
          rcases j with ⟨m, hm⟩
          induction m with
          | zero => simp
          | succ m ihm =>
            have h1 := hmin (Sum.inr ⟨m, by omega⟩) (Sum.inr ⟨0, hb⟩)
            simp only [scrollTopIdx, scrollBotIdx, Fin.castSucc_mk, Fin.succ_mk] at h1
            have hm0 := ihm (by omega)
            have hmul : y (scrollCoordEquiv a b (Sum.inr 0)) *
                y (scrollCoordEquiv a b (Sum.inr ⟨m + 1, hm⟩)) =
                y (scrollCoordEquiv a b (Sum.inr 0)) *
                  (y (scrollCoordEquiv a b (Sum.inr 0)) * s ^ (m + 1)) := by
              calc y (scrollCoordEquiv a b (Sum.inr 0)) *
                    y (scrollCoordEquiv a b (Sum.inr ⟨m + 1, hm⟩))
                  = y (scrollCoordEquiv a b (Sum.inr ⟨m, by omega⟩)) *
                      y (scrollCoordEquiv a b (Sum.inr ⟨1, by omega⟩)) := by
                      rw [mul_comm]; simpa only [Fin.zero_eta, zero_add] using h1.symm
                _ = (y (scrollCoordEquiv a b (Sum.inr 0)) * s ^ m) *
                      (y (scrollCoordEquiv a b (Sum.inr 0)) * s) := by
                      rw [hm0]; dsimp [s]; rw [mul_div_cancel₀ _ hyr0]
                _ = y (scrollCoordEquiv a b (Sum.inr 0)) *
                      (y (scrollCoordEquiv a b (Sum.inr 0)) * s ^ (m + 1)) := by
                      rw [pow_succ]; ring
            exact mul_left_cancel₀ hyr0 hmul
      · let s : ℂ := y (scrollCoordEquiv a b (Sum.inl ⟨1, by omega⟩)) /
          y (scrollCoordEquiv a b (Sum.inl 0))
        refine hP₁_mem ![y (scrollCoordEquiv a b (Sum.inl 0)),
            y (scrollCoordEquiv a b (Sum.inr 0)), s] (funext fun k ↦ ?_)
        obtain ⟨i | j, rfl⟩ := (scrollCoordEquiv a b).surjective k
        · suffices hpow : y (scrollCoordEquiv a b (Sum.inl i)) =
              y (scrollCoordEquiv a b (Sum.inl 0)) * s ^ i.1 by
            simp [P₁, hpow]
          rcases i with ⟨m, hm⟩
          induction m with
          | zero => simp
          | succ m ihm =>
            have h1 := hmin (Sum.inl ⟨m, by omega⟩) (Sum.inl ⟨0, ha⟩)
            simp only [scrollTopIdx, scrollBotIdx, Fin.castSucc_mk, Fin.succ_mk] at h1
            have hm0 := ihm (by omega)
            have hmul : y (scrollCoordEquiv a b (Sum.inl 0)) *
                y (scrollCoordEquiv a b (Sum.inl ⟨m + 1, hm⟩)) =
                y (scrollCoordEquiv a b (Sum.inl 0)) *
                  (y (scrollCoordEquiv a b (Sum.inl 0)) * s ^ (m + 1)) := by
              calc y (scrollCoordEquiv a b (Sum.inl 0)) *
                    y (scrollCoordEquiv a b (Sum.inl ⟨m + 1, hm⟩))
                  = y (scrollCoordEquiv a b (Sum.inl ⟨m, by omega⟩)) *
                      y (scrollCoordEquiv a b (Sum.inl ⟨1, by omega⟩)) := by
                      rw [mul_comm]; simpa only [Fin.zero_eta, zero_add] using h1.symm
                _ = (y (scrollCoordEquiv a b (Sum.inl 0)) * s ^ m) *
                      (y (scrollCoordEquiv a b (Sum.inl 0)) * s) := by
                      rw [hm0]; dsimp [s]; rw [mul_div_cancel₀ _ hy0]
                _ = y (scrollCoordEquiv a b (Sum.inl 0)) *
                      (y (scrollCoordEquiv a b (Sum.inl 0)) * s ^ (m + 1)) := by
                      rw [pow_succ]; ring
            exact mul_left_cancel₀ hy0 hmul
        · suffices hpow : y (scrollCoordEquiv a b (Sum.inr j)) =
              y (scrollCoordEquiv a b (Sum.inr 0)) * s ^ j.1 by
            simp [P₁, hpow]
          rcases j with ⟨m, hm⟩
          induction m with
          | zero => simp
          | succ m ihm =>
            have h1 := hmin (Sum.inr ⟨m, by omega⟩) (Sum.inl ⟨0, ha⟩)
            simp only [scrollTopIdx, scrollBotIdx, Fin.castSucc_mk, Fin.succ_mk] at h1
            have hm0 := ihm (by omega)
            have hmul : y (scrollCoordEquiv a b (Sum.inl 0)) *
                y (scrollCoordEquiv a b (Sum.inr ⟨m + 1, hm⟩)) =
                y (scrollCoordEquiv a b (Sum.inl 0)) *
                  (y (scrollCoordEquiv a b (Sum.inr 0)) * s ^ (m + 1)) := by
              calc y (scrollCoordEquiv a b (Sum.inl 0)) *
                    y (scrollCoordEquiv a b (Sum.inr ⟨m + 1, hm⟩))
                  = y (scrollCoordEquiv a b (Sum.inr ⟨m, by omega⟩)) *
                      y (scrollCoordEquiv a b (Sum.inl ⟨1, by omega⟩)) := by
                      rw [mul_comm]; simpa only [Fin.zero_eta, zero_add] using h1.symm
                _ = (y (scrollCoordEquiv a b (Sum.inr 0)) * s ^ m) *
                      (y (scrollCoordEquiv a b (Sum.inl 0)) * s) := by
                      rw [hm0]; dsimp [s]; rw [mul_div_cancel₀ _ hy0]
                _ = y (scrollCoordEquiv a b (Sum.inl 0)) *
                      (y (scrollCoordEquiv a b (Sum.inr 0)) * s ^ (m + 1)) := by
                      rw [pow_succ]; ring
            exact mul_left_cancel₀ hy0 hmul

/-- Projective Zariski closure of `range φ̃` also equals `zeroLocus (scrollMinorQuadric a b)`. -/
theorem projZariskiClosure_scrollChartMap_eq_zeroLocus {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Projectivization.projZariskiClosure (Set.range (scrollChartMap a b)) =
      Projectivization.zeroLocus (fun pq : (Fin a ⊕ Fin b) × (Fin a ⊕ Fin b) ↦
        scrollMinorQuadric a b pq.1 pq.2) := by
  let Q := fun pq : (Fin a ⊕ Fin b) × (Fin a ⊕ Fin b) ↦ scrollMinorQuadric a b pq.1 pq.2
  have hQ_hom : ∀ pq, (Q pq).IsHomogeneous 2 := fun pq ↦
    isHomogeneous_scrollMinorQuadric a b pq.1 pq.2
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [← Projectivization.rep_mem_affineCone_iff]
    have hx' : x.rep ∈ Projectivization.affineCone
        (Projectivization.projZariskiClosure (Set.range (scrollChartMap a b))) :=
      Projectivization.rep_mem_affineCone_iff.2 hx
    rw [Projectivization.affineCone_projZariskiClosure] at hx'
    rw [affineCone_zeroLocus_eq_zariskiZeroLocus Q hQ_hom (fun _ ↦ by omega),
      ← MvPolynomial.zariskiClosure_zeroLocus (K := ℂ) (Ideal.span (Set.range Q))]
    have hsub_cone : Projectivization.affineCone (Set.range (scrollChartMap a b)) ⊆
        MvPolynomial.zeroLocus ℂ (Ideal.span (Set.range Q)) := by
      rw [← affineCone_zeroLocus_eq_zariskiZeroLocus Q hQ_hom (fun _ ↦ by omega)]
      refine Projectivization.affineCone_mono ?_
      rintro _ ⟨u, rfl⟩
      exact scrollChartMap_mem_zeroLocus_scrollMinorQuadric a b u
    exact (MvPolynomial.zariskiClosure ℂ).monotone hsub_cone hx'
  · rw [← projZariskiClosure_scrollTorusMap_eq_zeroLocus ha hb]
    apply Projectivization.projZariskiClosure_mono
    rintro _ ⟨⟨s, t⟩, rfl⟩
    rw [← scrollChartMap_one_eq_scrollTorusMap]
    exact ⟨_, rfl⟩

/-- The rational normal scroll `zeroLocus (scrollMinorQuadric a b) ⊂ ℙ^{a+b+1}` has projective
dimension `2` (`1 ≤ a, 1 ≤ b`). -/
theorem projDim_zeroLocus_scrollMinorQuadric {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Projectivization.projDim ℂ
        (Projectivization.zeroLocus (fun pq : (Fin a ⊕ Fin b) × (Fin a ⊕ Fin b) ↦
          scrollMinorQuadric a b pq.1 pq.2)) = 2 := by
  let P₁ : Fin (a + b + 2) → MvPolynomial (Fin 3) ℂ :=
    Sum.elim (fun i : Fin (a + 1) ↦ X 0 * X 2 ^ i.1)
      (fun j : Fin (b + 1) ↦ X 1 * X 2 ^ j.1) ∘ (scrollCoordEquiv a b).symm
  have hvan : MvPolynomial.vanishingIdeal ℂ
      (Projectivization.affineCone (Set.range (scrollTorusMap a b))) =
      MvPolynomial.vanishingIdeal ℂ (MvPolynomial.polyImage P₁) := by
    have hsub1 : Projectivization.affineCone (Set.range (scrollTorusMap a b)) ⊆
        MvPolynomial.polyImage P₁ := by
      intro w hw
      rw [Projectivization.mem_affineCone_iff] at hw
      rw [MvPolynomial.mem_polyImage_iff]
      rcases hw with rfl | ⟨hw, ⟨s, t⟩, hmk⟩
      · refine ⟨0, funext fun k ↦ ?_⟩
        obtain ⟨i | j, rfl⟩ := (scrollCoordEquiv a b).surjective k <;> simp [P₁]
      · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 hmk.symm
        refine ⟨![c, c * (t : ℂ), (s : ℂ)], funext fun k ↦ ?_⟩
        obtain ⟨i | j, rfl⟩ := (scrollCoordEquiv a b).surjective k
        · have hi := congrFun hc (scrollCoordEquiv a b (Sum.inl i))
          simpa [P₁, scrollTorusVec_apply_inl] using hi
        · have hj := congrFun hc (scrollCoordEquiv a b (Sum.inr j))
          rw [Pi.smul_apply, smul_eq_mul, scrollTorusVec_apply_inr] at hj
          calc eval ![c, c * (t : ℂ), (s : ℂ)] (P₁ (scrollCoordEquiv a b (Sum.inr j)))
              = c * (s : ℂ) ^ j.1 * (t : ℂ) := by simp [P₁]; ring
            _ = w (scrollCoordEquiv a b (Sum.inr j)) := by rw [mul_assoc, hj]
    have hsub2 : MvPolynomial.polyImage P₁ ⊆
        MvPolynomial.zariskiClosure ℂ
          (Projectivization.affineCone (Set.range (scrollTorusMap a b))) := by
      intro _ hw
      obtain ⟨z, rfl⟩ := MvPolynomial.mem_polyImage_iff.1 hw
      have hpi : MvPolynomial.zariskiClosure ℂ {v : Fin 3 → ℂ | ∀ k, v k ≠ 0} = Set.univ := by
        have heq : {v : Fin 3 → ℂ | ∀ k, v k ≠ 0} =
            Set.univ.pi fun _ : Fin 3 ↦ (Set.univ \ ({0} : Set ℂ)) := by
          ext v; simp
        rw [heq]
        exact MvPolynomial.zariskiClosure_pi_eq_univ fun _ ↦
          (Set.infinite_univ_iff.2 inferInstance).sdiff (Set.finite_singleton 0)
      have hz_cl : z ∈ MvPolynomial.zariskiClosure ℂ {v : Fin 3 → ℂ | ∀ k, v k ≠ 0} := by
        rw [hpi]; trivial
      have himg := MvPolynomial.image_zariskiClosure_subset_zariskiClosure_image P₁
        {v : Fin 3 → ℂ | ∀ k, v k ≠ 0} ⟨z, hz_cl, rfl⟩
      have hsub' : (fun v : Fin 3 → ℂ ↦ fun k ↦ aeval v (P₁ k)) ''
          {v : Fin 3 → ℂ | ∀ k, v k ≠ 0} ⊆
          Projectivization.affineCone (Set.range (scrollTorusMap a b)) := by
        rintro _ ⟨v, hv, rfl⟩
        let c : ℂˣ := Units.mk0 (v 0) (hv 0)
        let η : ℂˣ := Units.mk0 (v 1) (hv 1)
        let s : ℂˣ := Units.mk0 (v 2) (hv 2)
        have hvec : (fun k ↦ aeval v (P₁ k)) = (v 0) • scrollTorusVec a b s (η / c) := by
          ext k
          obtain ⟨i | j, rfl⟩ := (scrollCoordEquiv a b).surjective k
          · simp [P₁, s, c]
          · simp only [P₁, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr,
              aeval_eq_eval, eval_mul, eval_X, eval_pow, Pi.smul_apply, smul_eq_mul,
              scrollTorusVec_apply_inr, Units.val_div_eq_div_val, s, η, c, Units.val_mk0]
            field_simp [hv 0]
        change (fun k ↦ aeval v (P₁ k)) ∈ _
        rw [hvec]
        exact Projectivization.smul_mem_affineCone _
          ((Projectivization.mem_affineCone_iff_mk_mem (scrollTorusVec_ne_zero _ _ _ _)).2
            ⟨⟨s, η / c⟩, rfl⟩)
      exact (MvPolynomial.zariskiClosure ℂ).monotone hsub' (by simpa [aeval_eq_eval] using himg)
    refine le_antisymm ?_ (MvPolynomial.vanishingIdeal_anti_mono hsub1)
    rw [← MvPolynomial.vanishingIdeal_zariskiClosure]
    exact MvPolynomial.vanishingIdeal_anti_mono hsub2
  have hmax : MvPolynomial.maxJacobianRank P₁ = 3 := by
    refine le_antisymm (by simpa using MvPolynomial.maxJacobianRank_le_card_right P₁) ?_
    let x₀ : Fin 3 → ℂ := ![1, 0, 0]
    let rows : Fin 3 → Fin (a + b + 2) :=
      ![scrollCoordEquiv a b (Sum.inl 0), scrollCoordEquiv a b (Sum.inr 0),
        scrollCoordEquiv a b (Sum.inl ⟨1, by omega⟩)]
    have hsubm : (TauCeti.jacobiMatrixAt P₁ x₀).submatrix rows id =
        (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp [TauCeti.jacobiMatrixAt_apply, rows, P₁, x₀, pderiv_X]
    have hli : LinearIndependent ℂ
        (fun r : Fin 3 ↦ (TauCeti.jacobiMatrixAt P₁ x₀).row (rows r)) := by
      change LinearIndependent ℂ ((TauCeti.jacobiMatrixAt P₁ x₀).submatrix rows id).row
      rw [hsubm]
      exact Matrix.linearIndependent_row_iff.2 (Matrix.nonsingular_iff_det_ne_zero.2
        (by rw [Matrix.det_one]; exact one_ne_zero))
    refine le_trans ?_ (MvPolynomial.rank_jacobiMatrixAt_le_maxJacobianRank P₁ x₀)
    have hcard : 3 = Module.finrank ℂ (Submodule.span ℂ
        (Set.range fun r : Fin 3 ↦ (TauCeti.jacobiMatrixAt P₁ x₀).row (rows r))) := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    rw [Matrix.rank_eq_finrank_span_row]
    exact le_of_eq_of_le hcard
      (Submodule.finrank_mono (Submodule.span_mono fun _ ⟨r, hr⟩ ↦ ⟨rows r, hr⟩))
  have hne : (Projectivization.zeroLocus (fun pq : (Fin a ⊕ Fin b) × (Fin a ⊕ Fin b) ↦
      scrollMinorQuadric a b pq.1 pq.2)).Nonempty := by
    rw [← projZariskiClosure_scrollTorusMap_eq_zeroLocus ha hb]
    exact ⟨scrollTorusMap a b (1, 1), Projectivization.subset_projZariskiClosure _ ⟨(1, 1), rfl⟩⟩
  have hdim_eq : Projectivization.affineConeDim ℂ
      (Projectivization.zeroLocus (fun pq : (Fin a ⊕ Fin b) × (Fin a ⊕ Fin b) ↦
        scrollMinorQuadric a b pq.1 pq.2)) = 3 := by
    have h1 := Projectivization.ringKrullDim_quotient_vanishingIdeal_affineCone
      (Projectivization.zeroLocus (fun pq : (Fin a ⊕ Fin b) × (Fin a ⊕ Fin b) ↦
        scrollMinorQuadric a b pq.1 pq.2))
    rw [← projZariskiClosure_scrollTorusMap_eq_zeroLocus ha hb,
      Projectivization.vanishingIdeal_affineCone_projZariskiClosure, hvan,
      MvPolynomial.ringKrullDim_quotient_vanishingIdeal_polyImage_eq_maxJacobianRank P₁, hmax] at h1
    rw [← projZariskiClosure_scrollTorusMap_eq_zeroLocus ha hb]
    exact_mod_cast h1.symm
  have hadd := Projectivization.projDim_add_one_eq_affineConeDim hne
  omega

end ScrollEmbedding

end Papers.arxiv_1904_12229
