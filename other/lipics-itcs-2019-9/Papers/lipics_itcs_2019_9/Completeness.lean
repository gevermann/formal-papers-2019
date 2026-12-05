module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boaz Barak, Pravesh K. Kothari, and David
   Steurer, "Small-Set Expansion in Shortcode Graph and the 2-to-2 Conjecture",
   lipics-itcs-2019-9, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2019.9. Original paper copyright
   (c) the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2019_9.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Completeness of the Grassmann and Shortcode Consistency Tests

Formalizes the completeness results from §1.2, §1.3, and §1.6 of Barak, Kothari, and Steurer
(LIPIcs ITCS 2019):

- **Fact 1 (`grassmann_completeness`)**: every global linear labeling `F_f` passes the Grassmann
  consistency test with probability `1` whenever `1 ≤ ℓ < n`.
- **Fact 3 (`shortcode_completeness`)**: every row-wise affine linear labeling `F_f` passes the
  degree-2 Shortcode consistency test (Test 2) with probability `1`.
- **Lemma 12 (`degree3_shortcode_completeness_exact`, `degree3_shortcode_completeness`)**:
  for `y ∈ 𝔽₂^m` and `z ∈ 𝔽₂^n`, the linear tensor labeling `F_{y, z}` passes the unique degree-3
  Shortcode consistency test (Test 4) with probability exactly `3 / 4` when `y ≠ 0`, `z ≠ 0`, and
  `a` is sampled uniformly from `𝔽₂^ℓ \ {0}` (`1 ≤ ℓ`), and with probability at least `3 / 4` for
  all `y, z` under uniform `(T, a, b, c)`.
-/

public section

namespace Papers.lipics_itcs_2019_9

open scoped Matrix

/-! ### 0. Binary Linear Algebra Helper -/

/-- Every element of `ZMod 2` is either `0` or `1`. -/
theorem zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- For any nonzero vector `v : Fin k → ZMod 2`, exactly half of the vectors `x : Fin k → ZMod 2`
satisfy `x ⬝ᵥ v = 0`. -/
theorem two_mul_card_dotProduct_eq_zero {k : ℕ} {v : Fin k → ZMod 2} (hv : v ≠ 0) :
    2 * Nat.card {x : Fin k → ZMod 2 // x ⬝ᵥ v = 0} = Nat.card (Fin k → ZMod 2) := by
  classical
  have hex : ∃ i₀ : Fin k, v i₀ = 1 := by
    by_contra h
    push Not at h
    apply hv
    ext i
    rcases zmod_two_eq_zero_or_one (v i) with hi | hi
    · exact hi
    · exact absurd hi (h i)
  obtain ⟨i₀, hi₀⟩ := hex
  let e₀ : Fin k → ZMod 2 := Pi.single i₀ (1 : ZMod 2)
  have hflip : ∀ x : Fin k → ZMod 2, (x + e₀) ⬝ᵥ v = x ⬝ᵥ v + 1 := by
    intro x
    rw [add_dotProduct]
    have he : e₀ ⬝ᵥ v = 1 := by
      simp [e₀, single_dotProduct, hi₀]
    rw [he]
  have hinv : ∀ x : Fin k → ZMod 2, (x + e₀) + e₀ = x := by
    intro x
    ext i
    have h2 : e₀ i + e₀ i = 0 := by
      rcases zmod_two_eq_zero_or_one (e₀ i) with h | h <;> rw [h] <;> decide
    calc
      x i + e₀ i + e₀ i = x i + (e₀ i + e₀ i) := add_assoc _ _ _
      _ = x i + 0 := by rw [h2]
      _ = x i := add_zero _
  let eFlip : {x : Fin k → ZMod 2 // x ⬝ᵥ v = 0} ≃ {x : Fin k → ZMod 2 // x ⬝ᵥ v = 1} :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x + e₀, by rw [hflip, hx, zero_add]⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨x + e₀, by rw [hflip, hx]; decide⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (hinv x)
      right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (hinv x) }
  let eSum : {x : Fin k → ZMod 2 // x ⬝ᵥ v = 0} ⊕ {x : Fin k → ZMod 2 // x ⬝ᵥ v = 1} ≃
      (Fin k → ZMod 2) :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun x ↦ if h : x ⬝ᵥ v = 0 then Sum.inl ⟨x, h⟩
        else Sum.inr ⟨x, (zmod_two_eq_zero_or_one (x ⬝ᵥ v)).resolve_left h⟩
      left_inv := fun s ↦ by
        rcases s with ⟨x, hx⟩ | ⟨x, hx⟩
        · simp [hx]
        · have hne : x ⬝ᵥ v ≠ 0 := by rw [hx]; decide
          simp [hne]
      right_inv := fun x ↦ by
        by_cases h : x ⬝ᵥ v = 0 <;> simp [h] }
  rw [← Nat.card_congr eSum, Nat.card_sum, ← Nat.card_congr eFlip, two_mul]

/-- For any nonzero vector `v : Fin k → ZMod 2`, exactly half of the vectors `x : Fin k → ZMod 2`
satisfy `x ⬝ᵥ v = 1`. -/
theorem two_mul_card_dotProduct_eq_one {k : ℕ} {v : Fin k → ZMod 2} (hv : v ≠ 0) :
    2 * Nat.card {x : Fin k → ZMod 2 // x ⬝ᵥ v = 1} = Nat.card (Fin k → ZMod 2) := by
  classical
  have hsum :
      Nat.card {x : Fin k → ZMod 2 // x ⬝ᵥ v = 0} +
      Nat.card {x : Fin k → ZMod 2 // x ⬝ᵥ v = 1} = Nat.card (Fin k → ZMod 2) := by
    let eSum : {x : Fin k → ZMod 2 // x ⬝ᵥ v = 0} ⊕ {x : Fin k → ZMod 2 // x ⬝ᵥ v = 1} ≃
        (Fin k → ZMod 2) :=
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun x ↦ if h : x ⬝ᵥ v = 0 then Sum.inl ⟨x, h⟩
          else Sum.inr ⟨x, (zmod_two_eq_zero_or_one (x ⬝ᵥ v)).resolve_left h⟩
        left_inv := fun s ↦ by
          rcases s with ⟨x, hx⟩ | ⟨x, hx⟩
          · simp [hx]
          · have hne : x ⬝ᵥ v ≠ 0 := by rw [hx]; decide
            simp [hne]
        right_inv := fun x ↦ by
          by_cases h : x ⬝ᵥ v = 0 <;> simp [h] }
    rw [← Nat.card_sum, Nat.card_congr eSum]
  have h0 := two_mul_card_dotProduct_eq_zero hv
  omega

/-! ### 1. Fact 1: Completeness of the Grassmann Consistency Test (§1.2) -/

/-- Any global linear labeling `F_f` agrees on the intersection of every pair of subspaces. -/
theorem grassmannAgree_linearLabeling (ℓ : ℕ) {n : ℕ}
    (f : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) (V V' : GrassmannVertex ℓ n) :
    grassmannAgree (grassmannLinearLabeling ℓ f) V V' :=
  (grassmannAgree_iff _ _ _).mpr fun _ _ _ ↦ by simp

/-- When `1 ≤ ℓ < n`, the Grassmann graph `𝒢(ℓ, n)` has at least one directed edge. -/
theorem nonempty_directedEdge_grassmannGraph {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ < n) :
    Nonempty (DirectedEdge (grassmannGraph ℓ n)) := by
  classical
  have hle : ℓ ≤ n := Nat.le_of_lt hℓn
  let i₀ : Fin ℓ := ⟨0, by omega⟩
  let j₀ : Fin (n - ℓ) := ⟨0, by omega⟩
  let M₀ : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2) := 0
  let M₁ : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2) :=
    Matrix.vecMulVec (Pi.single i₀ 1) (Pi.single j₀ 1)
  let V₀ : GrassmannVertex ℓ n := shortcodeToGrassmann hle (LinearEquiv.refl _ _) M₀
  let V₁ : GrassmannVertex ℓ n := shortcodeToGrassmann hle (LinearEquiv.refl _ _) M₁
  refine ⟨⟨(V₀, V₁), ?_⟩⟩
  rw [grassmannGraph_adj]
  have hmap0 : V₀.1 = LinearMap.range (graphEmbed hle M₀) := by
    simp [V₀, shortcodeToGrassmann_val]
  have hmap1 : V₁.1 = LinearMap.range (graphEmbed hle M₁) := by
    simp [V₁, shortcodeToGrassmann_val]
  rw [hmap0, hmap1]
  let kerI₀ : Submodule (ZMod 2) (Fin ℓ → ZMod 2) :=
    LinearMap.ker (LinearMap.proj i₀ : (Fin ℓ → ZMod 2) →ₗ[ZMod 2] ZMod 2)
  have hinf : LinearMap.range (graphEmbed hle M₀) ⊓ LinearMap.range (graphEmbed hle M₁) =
      kerI₀.map (graphEmbed hle M₀) := by
    ext v
    simp only [Submodule.mem_inf, LinearMap.mem_range, Submodule.mem_map, LinearMap.mem_ker,
      LinearMap.proj_apply, kerI₀]
    constructor
    · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
      have hxy : x = y := by
        have h := congrArg (firstProj hle) hy
        simpa using h.symm
      subst hxy
      have hlast : x ᵥ* M₁ = x ᵥ* M₀ := by
        have h := congrArg (lastProj hle) hy
        simpa using h
      have hx0 : x i₀ = 0 := by
        have hj := congrFun hlast j₀
        simp only [M₀, M₁, Matrix.vecMul_zero, Pi.zero_apply, Matrix.vecMul_vecMulVec,
          dotProduct_single, mul_one, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul] at hj
        exact hj
      exact ⟨x, hx0, rfl⟩
    · rintro ⟨x, hx0, rfl⟩
      refine ⟨⟨x, rfl⟩, ⟨x, ?_⟩⟩
      simp only [graphEmbed_apply]
      congr 1
      ext j
      simp [M₀, M₁, Matrix.vecMul_vecMulVec, hx0]
  rw [hinf]
  have hinj := graphEmbed_injective hle M₀
  have hfin_map : Module.finrank (ZMod 2) (kerI₀.map (graphEmbed hle M₀)) =
      Module.finrank (ZMod 2) kerI₀ :=
    (Submodule.equivMapOfInjective (graphEmbed hle M₀) hinj kerI₀).finrank_eq.symm
  have hker : Module.finrank (ZMod 2) kerI₀ + 1 = ℓ := by
    have hsurj : Function.Surjective (LinearMap.proj i₀ : (Fin ℓ → ZMod 2) →ₗ[ZMod 2] ZMod 2) := by
      intro c
      exact ⟨Pi.single i₀ c, by simp⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (LinearMap.proj i₀ : (Fin ℓ → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    dsimp only [kerI₀]
    omega
  rw [hfin_map]
  exact hker

/-- **Fact 1 (Completeness of the Grassmann Consistency Test)**: for `1 ≤ ℓ < n`, every global
linear labeling `F_f` passes the Grassmann consistency test with probability `1`. -/
theorem grassmann_completeness {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ < n)
    (f : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    grassmannTestProb (grassmannLinearLabeling ℓ f) = 1 := by
  classical
  have hcard :
      Nat.card {e : DirectedEdge (grassmannGraph ℓ n) //
        grassmannAgree (grassmannLinearLabeling ℓ f) e.1.1 e.1.2} =
      Nat.card (DirectedEdge (grassmannGraph ℓ n)) := by
    let e : {x : DirectedEdge (grassmannGraph ℓ n) //
        grassmannAgree (grassmannLinearLabeling ℓ f) x.1.1 x.1.2} ≃
        DirectedEdge (grassmannGraph ℓ n) :=
      { toFun := Subtype.val
        invFun := fun x ↦ ⟨x, grassmannAgree_linearLabeling ℓ f x.1.1 x.1.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact Nat.card_congr e
  have hfin : Finite (DirectedEdge (grassmannGraph ℓ n)) := by
    have : Finite (Submodule (ZMod 2) (Fin n → ZMod 2)) :=
      Finite.of_injective SetLike.coe SetLike.coe_injective
    exact Subtype.finite
  have hpos : (0 : ℝ) < (Nat.card (DirectedEdge (grassmannGraph ℓ n)) : ℝ) := by
    exact_mod_cast Nat.card_pos_iff.mpr ⟨nonempty_directedEdge_grassmannGraph hℓ hℓn, hfin⟩
  rw [grassmannTestProb_eq, hcard, div_self (ne_of_gt hpos)]

/-! ### 2. Fact 3: Completeness of the Degree-2 Shortcode Consistency Test (§1.3) -/

/-- Any row-wise affine linear labeling `F_f(M)_i = M_i ⬝ᵥ z + c` satisfies the 2-to-2 Shortcode
consistency test on every triple `(M, a, b)`. -/
theorem shortcode2to2Accepts_rowEval (ℓ : ℕ) {n : ℕ} (z : Fin n → ZMod 2) (c : ZMod 2)
    (M : Matrix (Fin ℓ) (Fin n) (ZMod 2)) (a : Fin ℓ → ZMod 2) (b : Fin n → ZMod 2) :
    shortcode2to2Accepts (shortcodeRowEval ℓ z c) M a b := by
  have heval : shortcodeRowEval ℓ z c (M + Matrix.vecMulVec a b) =
      shortcodeRowEval ℓ z c M + (b ⬝ᵥ z) • a := by
    ext i
    simp only [shortcodeRowEval_apply, Matrix.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      dotProduct, Matrix.vecMulVec_apply]
    have hsum :
        (∑ j : Fin n, (M i j + a i * b j) * z j) =
        (∑ j : Fin n, M i j * z j) + a i * ∑ j : Fin n, b j * z j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum]
    ring
  rw [shortcode2to2Accepts_iff, heval]
  rcases zmod_two_eq_zero_or_one (b ⬝ᵥ z) with h0 | h1
  · left
    simp [h0]
  · right
    simp [h1]

/-- **Fact 3 (Completeness of the Degree-2 Shortcode Consistency Test)**: for every affine linear
function `f(x) = x ⬝ᵥ z + c`, the row-evaluation map `F_f` passes Test 2 with probability `1`. -/
theorem shortcode_completeness (ℓ : ℕ) {n : ℕ} (z : Fin n → ZMod 2) (c : ZMod 2) :
    shortcode2to2TestProb (shortcodeRowEval ℓ z c) = 1 := by
  classical
  have hcard :
      Nat.card {t : Matrix (Fin ℓ) (Fin n) (ZMod 2) × (Fin ℓ → ZMod 2) × (Fin n → ZMod 2) //
        shortcode2to2Accepts (shortcodeRowEval ℓ z c) t.1 t.2.1 t.2.2} =
      Nat.card (Matrix (Fin ℓ) (Fin n) (ZMod 2) × (Fin ℓ → ZMod 2) × (Fin n → ZMod 2)) := by
    let e : {t : Matrix (Fin ℓ) (Fin n) (ZMod 2) × (Fin ℓ → ZMod 2) × (Fin n → ZMod 2) //
        shortcode2to2Accepts (shortcodeRowEval ℓ z c) t.1 t.2.1 t.2.2} ≃
        (Matrix (Fin ℓ) (Fin n) (ZMod 2) × (Fin ℓ → ZMod 2) × (Fin n → ZMod 2)) :=
      { toFun := Subtype.val
        invFun := fun t ↦ ⟨t, shortcode2to2Accepts_rowEval ℓ z c t.1 t.2.1 t.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact Nat.card_congr e
  have hpos :
      (0 : ℝ) < (Nat.card
        (Matrix (Fin ℓ) (Fin n) (ZMod 2) × (Fin ℓ → ZMod 2) × (Fin n → ZMod 2)) : ℝ) := by
    exact_mod_cast Nat.card_pos_iff.mpr ⟨⟨(0, 0, 0)⟩, inferInstance⟩
  rw [shortcode2to2TestProb_eq, hcard, div_self (ne_of_gt hpos)]

/-! ### 3. Lemma 12: Completeness of the Unique Degree-3 Shortcode Consistency Test (§1.6) -/

/-- Action of `degree3LinearLabeling ℓ y z` on a rank-1 tensor perturbation `T + a ⊗ b ⊗ c`. -/
theorem degree3LinearLabeling_add_rankOne (ℓ : ℕ) {m n : ℕ}
    (y : Fin m → ZMod 2) (z : Fin n → ZMod 2) (T : Tensor3 ℓ m n)
    (a : Fin ℓ → ZMod 2) (b : Fin m → ZMod 2) (c : Fin n → ZMod 2) :
    degree3LinearLabeling ℓ y z (T + rankOneTensor3 a b c) =
      degree3LinearLabeling ℓ y z T + ((b ⬝ᵥ y) * (c ⬝ᵥ z)) • a := by
  ext i
  simp only [degree3LinearLabeling_apply, Pi.add_apply, rankOneTensor3_apply, Pi.smul_apply,
    smul_eq_mul, dotProduct]
  have h1 :
      (∑ j : Fin m, ∑ k : Fin n, (T i j k + a i * b j * c k) * y j * z k) =
      (∑ j : Fin m, ∑ k : Fin n, T i j k * y j * z k) +
      (∑ j : Fin m, ∑ k : Fin n, a i * (b j * y j) * (c k * z k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [h1]
  congr 1
  have h2 :
      (∑ j : Fin m, ∑ k : Fin n, a i * (b j * y j) * (c k * z k)) =
      a i * ((∑ j : Fin m, b j * y j) * (∑ k : Fin n, c k * z k)) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [h2, mul_comm]

/-- For nonzero `y` and `z`, exactly `3 / 4` of pairs `(b, c) ∈ 𝔽₂^m × 𝔽₂^n` satisfy
`(b ⬝ᵥ y) * (c ⬝ᵥ z) = 0`. -/
theorem four_mul_card_mul_dotProduct_eq_zero {m n : ℕ}
    {y : Fin m → ZMod 2} {z : Fin n → ZMod 2} (hy : y ≠ 0) (hz : z ≠ 0) :
    4 * Nat.card {p : (Fin m → ZMod 2) × (Fin n → ZMod 2) // (p.1 ⬝ᵥ y) * (p.2 ⬝ᵥ z) = 0} =
      3 * Nat.card ((Fin m → ZMod 2) × (Fin n → ZMod 2)) := by
  classical
  have hsplit :
      Nat.card {p : (Fin m → ZMod 2) × (Fin n → ZMod 2) // (p.1 ⬝ᵥ y) * (p.2 ⬝ᵥ z) = 0} +
      Nat.card {p : (Fin m → ZMod 2) × (Fin n → ZMod 2) // (p.1 ⬝ᵥ y) * (p.2 ⬝ᵥ z) = 1} =
      Nat.card ((Fin m → ZMod 2) × (Fin n → ZMod 2)) := by
    let eSum : {p : (Fin m → ZMod 2) × (Fin n → ZMod 2) // (p.1 ⬝ᵥ y) * (p.2 ⬝ᵥ z) = 0} ⊕
        {p : (Fin m → ZMod 2) × (Fin n → ZMod 2) // (p.1 ⬝ᵥ y) * (p.2 ⬝ᵥ z) = 1} ≃
        ((Fin m → ZMod 2) × (Fin n → ZMod 2)) :=
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun p ↦ if h : (p.1 ⬝ᵥ y) * (p.2 ⬝ᵥ z) = 0 then Sum.inl ⟨p, h⟩
          else Sum.inr ⟨p, (zmod_two_eq_zero_or_one _).resolve_left h⟩
        left_inv := fun s ↦ by
          rcases s with ⟨p, hp⟩ | ⟨p, hp⟩
          · simp [hp]
          · have hne : (p.1 ⬝ᵥ y) * (p.2 ⬝ᵥ z) ≠ 0 := by rw [hp]; decide
            simp [hne]
        right_inv := fun p ↦ by
          by_cases h : (p.1 ⬝ᵥ y) * (p.2 ⬝ᵥ z) = 0 <;> simp [h] }
    rw [← Nat.card_sum, Nat.card_congr eSum]
  have hone :
      Nat.card {p : (Fin m → ZMod 2) × (Fin n → ZMod 2) // (p.1 ⬝ᵥ y) * (p.2 ⬝ᵥ z) = 1} =
      Nat.card {b : Fin m → ZMod 2 // b ⬝ᵥ y = 1} *
        Nat.card {c : Fin n → ZMod 2 // c ⬝ᵥ z = 1} := by
    let eOne : {p : (Fin m → ZMod 2) × (Fin n → ZMod 2) // (p.1 ⬝ᵥ y) * (p.2 ⬝ᵥ z) = 1} ≃
        {b : Fin m → ZMod 2 // b ⬝ᵥ y = 1} × {c : Fin n → ZMod 2 // c ⬝ᵥ z = 1} :=
      { toFun := fun ⟨⟨b, c⟩, h⟩ ↦
          ⟨⟨b, by
              rcases zmod_two_eq_zero_or_one (b ⬝ᵥ y) with h0 | h1
              · rw [h0, zero_mul] at h; exact absurd h (by decide)
              · exact h1⟩,
           ⟨c, by
              rcases zmod_two_eq_zero_or_one (c ⬝ᵥ z) with h0 | h1
              · rw [h0, mul_zero] at h; exact absurd h (by decide)
              · exact h1⟩⟩
        invFun := fun ⟨⟨b, hb⟩, ⟨c, hc⟩⟩ ↦ ⟨(b, c), by rw [hb, hc, mul_one]⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eOne, Nat.card_prod]
  have hy1 := two_mul_card_dotProduct_eq_one hy
  have hz1 := two_mul_card_dotProduct_eq_one hz
  have hprod :
      4 * Nat.card {p : (Fin m → ZMod 2) × (Fin n → ZMod 2) // (p.1 ⬝ᵥ y) * (p.2 ⬝ᵥ z) = 1} =
      Nat.card ((Fin m → ZMod 2) × (Fin n → ZMod 2)) := by
    rw [hone, Nat.card_prod]
    calc
      4 * (Nat.card {b : Fin m → ZMod 2 // b ⬝ᵥ y = 1} *
          Nat.card {c : Fin n → ZMod 2 // c ⬝ᵥ z = 1}) =
          (2 * Nat.card {b : Fin m → ZMod 2 // b ⬝ᵥ y = 1}) *
          (2 * Nat.card {c : Fin n → ZMod 2 // c ⬝ᵥ z = 1}) := by ring
      _ = Nat.card (Fin m → ZMod 2) * Nat.card (Fin n → ZMod 2) := by rw [hy1, hz1]
  omega

/-- **Lemma 12 (Exact Completeness of Test 4 for nonzero `a`, `y`, `z`)**: for `1 ≤ ℓ` and nonzero
`y ∈ 𝔽₂^m`, `z ∈ 𝔽₂^n`, the linear tensor labeling `F_{y, z}` passes the unique degree-3 Shortcode
consistency test (with uniform nonzero `a ∈ 𝔽₂^ℓ \ {0}`) with probability exactly `3 / 4`. -/
theorem degree3_shortcode_completeness_exact {ℓ m n : ℕ} (hℓ : 1 ≤ ℓ)
    {y : Fin m → ZMod 2} {z : Fin n → ZMod 2} (hy : y ≠ 0) (hz : z ≠ 0) :
    degree3UniqueTestProbNonzeroA (degree3LinearLabeling ℓ y z) = 3 / 4 := by
  classical
  have hiff : ∀ (T : Tensor3 ℓ m n) (a : {a : Fin ℓ → ZMod 2 // a ≠ 0})
      (b : Fin m → ZMod 2) (c : Fin n → ZMod 2),
      degree3LinearLabeling ℓ y z (T + rankOneTensor3 a.1 b c) = degree3LinearLabeling ℓ y z T ↔
        (b ⬝ᵥ y) * (c ⬝ᵥ z) = 0 := by
    intro T a b c
    rw [degree3LinearLabeling_add_rankOne, add_eq_left, smul_eq_zero]
    exact ⟨fun h ↦ h.resolve_right a.2, fun h ↦ Or.inl h⟩
  let ePass : {t : Tensor3 ℓ m n × {a : Fin ℓ → ZMod 2 // a ≠ 0} ×
        (Fin m → ZMod 2) × (Fin n → ZMod 2) //
      degree3LinearLabeling ℓ y z (t.1 + rankOneTensor3 t.2.1.1 t.2.2.1 t.2.2.2) =
        degree3LinearLabeling ℓ y z t.1} ≃
      (Tensor3 ℓ m n × {a : Fin ℓ → ZMod 2 // a ≠ 0}) ×
        {p : (Fin m → ZMod 2) × (Fin n → ZMod 2) // (p.1 ⬝ᵥ y) * (p.2 ⬝ᵥ z) = 0} :=
    { toFun := fun ⟨⟨T, a, b, c⟩, h⟩ ↦ ⟨(T, a), ⟨(b, c), (hiff T a b c).mp h⟩⟩
      invFun := fun ⟨⟨T, a⟩, ⟨⟨b, c⟩, h⟩⟩ ↦ ⟨(T, a, b, c), (hiff T a b c).mpr h⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hneA : Nonempty {a : Fin ℓ → ZMod 2 // a ≠ 0} := by
    refine ⟨⟨Pi.single ⟨0, by omega⟩ 1, ?_⟩⟩
    intro h
    have := congrFun h ⟨0, by omega⟩
    simp at this
  have hden_pos :
      (0 : ℝ) < (Nat.card (Tensor3 ℓ m n × {a : Fin ℓ → ZMod 2 // a ≠ 0} ×
        (Fin m → ZMod 2) × (Fin n → ZMod 2)) : ℝ) := by
    obtain ⟨a₀⟩ := hneA
    exact_mod_cast Nat.card_pos_iff.mpr ⟨⟨(0, a₀, 0, 0)⟩, inferInstance⟩
  have hnum :
      4 * Nat.card {t : Tensor3 ℓ m n × {a : Fin ℓ → ZMod 2 // a ≠ 0} ×
          (Fin m → ZMod 2) × (Fin n → ZMod 2) //
        degree3LinearLabeling ℓ y z (t.1 + rankOneTensor3 t.2.1.1 t.2.2.1 t.2.2.2) =
          degree3LinearLabeling ℓ y z t.1} =
      3 * Nat.card (Tensor3 ℓ m n × {a : Fin ℓ → ZMod 2 // a ≠ 0} ×
        (Fin m → ZMod 2) × (Fin n → ZMod 2)) := by
    rw [Nat.card_congr ePass, Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_prod,
      Nat.card_prod]
    have h4 := four_mul_card_mul_dotProduct_eq_zero hy hz
    rw [Nat.card_prod] at h4
    calc
      4 * (Nat.card (Tensor3 ℓ m n) * Nat.card {a : Fin ℓ → ZMod 2 // a ≠ 0} *
          Nat.card {p : (Fin m → ZMod 2) × (Fin n → ZMod 2) // (p.1 ⬝ᵥ y) * (p.2 ⬝ᵥ z) = 0}) =
          (Nat.card (Tensor3 ℓ m n) * Nat.card {a : Fin ℓ → ZMod 2 // a ≠ 0}) *
          (4 * Nat.card {p : (Fin m → ZMod 2) × (Fin n → ZMod 2) //
            (p.1 ⬝ᵥ y) * (p.2 ⬝ᵥ z) = 0}) := by ring
      _ = (Nat.card (Tensor3 ℓ m n) * Nat.card {a : Fin ℓ → ZMod 2 // a ≠ 0}) *
          (3 * (Nat.card (Fin m → ZMod 2) * Nat.card (Fin n → ZMod 2))) := by rw [h4]
      _ = 3 * (Nat.card (Tensor3 ℓ m n) * (Nat.card {a : Fin ℓ → ZMod 2 // a ≠ 0} *
          (Nat.card (Fin m → ZMod 2) * Nat.card (Fin n → ZMod 2)))) := by ring
  rw [degree3UniqueTestProbNonzeroA_eq, div_eq_iff (ne_of_gt hden_pos)]
  have hcast :
      (4 : ℝ) * (Nat.card {t : Tensor3 ℓ m n × {a : Fin ℓ → ZMod 2 // a ≠ 0} ×
          (Fin m → ZMod 2) × (Fin n → ZMod 2) //
        degree3LinearLabeling ℓ y z (t.1 + rankOneTensor3 t.2.1.1 t.2.2.1 t.2.2.2) =
          degree3LinearLabeling ℓ y z t.1} : ℝ) =
      (3 : ℝ) * (Nat.card (Tensor3 ℓ m n × {a : Fin ℓ → ZMod 2 // a ≠ 0} ×
        (Fin m → ZMod 2) × (Fin n → ZMod 2)) : ℝ) := by
    exact_mod_cast hnum
  linarith

/-- **Lemma 12 (Completeness of Test 4 for uniform `(T, a, b, c)`)**: for arbitrary `y ∈ 𝔽₂^m` and
`z ∈ 𝔽₂^n`, the linear tensor labeling `F_{y, z}` passes Test 4 with probability at least `3 / 4`.
-/
theorem degree3_shortcode_completeness (ℓ : ℕ) {m n : ℕ}
    (y : Fin m → ZMod 2) (z : Fin n → ZMod 2) :
    degree3UniqueTestProb (degree3LinearLabeling ℓ y z) ≥ 3 / 4 := by
  classical
  have hden_pos :
      (0 : ℝ) < (Nat.card (Tensor3 ℓ m n × (Fin ℓ → ZMod 2) ×
        (Fin m → ZMod 2) × (Fin n → ZMod 2)) : ℝ) := by
    exact_mod_cast Nat.card_pos_iff.mpr ⟨⟨(0, 0, 0, 0)⟩, inferInstance⟩
  by_cases h0 : y = 0 ∨ z = 0
  · have hall : ∀ t : Tensor3 ℓ m n × (Fin ℓ → ZMod 2) × (Fin m → ZMod 2) × (Fin n → ZMod 2),
        degree3LinearLabeling ℓ y z (t.1 + rankOneTensor3 t.2.1 t.2.2.1 t.2.2.2) =
          degree3LinearLabeling ℓ y z t.1 := by
      rintro ⟨T, a, b, c⟩
      rw [degree3LinearLabeling_add_rankOne]
      rcases h0 with rfl | rfl <;> simp
    have hcard :
        Nat.card {t : Tensor3 ℓ m n × (Fin ℓ → ZMod 2) × (Fin m → ZMod 2) × (Fin n → ZMod 2) //
          degree3LinearLabeling ℓ y z (t.1 + rankOneTensor3 t.2.1 t.2.2.1 t.2.2.2) =
            degree3LinearLabeling ℓ y z t.1} =
        Nat.card (Tensor3 ℓ m n × (Fin ℓ → ZMod 2) × (Fin m → ZMod 2) × (Fin n → ZMod 2)) := by
      let e : {t : Tensor3 ℓ m n × (Fin ℓ → ZMod 2) × (Fin m → ZMod 2) × (Fin n → ZMod 2) //
          degree3LinearLabeling ℓ y z (t.1 + rankOneTensor3 t.2.1 t.2.2.1 t.2.2.2) =
            degree3LinearLabeling ℓ y z t.1} ≃
          (Tensor3 ℓ m n × (Fin ℓ → ZMod 2) × (Fin m → ZMod 2) × (Fin n → ZMod 2)) :=
        { toFun := Subtype.val
          invFun := fun t ↦ ⟨t, hall t⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact Nat.card_congr e
    rw [degree3UniqueTestProb_eq, hcard, div_self (ne_of_gt hden_pos)]
    norm_num
  · push Not at h0
    obtain ⟨hy, hz⟩ := h0
    let subInj :
        (Tensor3 ℓ m n × (Fin ℓ → ZMod 2)) ×
          {p : (Fin m → ZMod 2) × (Fin n → ZMod 2) // (p.1 ⬝ᵥ y) * (p.2 ⬝ᵥ z) = 0} →
        {t : Tensor3 ℓ m n × (Fin ℓ → ZMod 2) × (Fin m → ZMod 2) × (Fin n → ZMod 2) //
          degree3LinearLabeling ℓ y z (t.1 + rankOneTensor3 t.2.1 t.2.2.1 t.2.2.2) =
            degree3LinearLabeling ℓ y z t.1} :=
      fun ⟨⟨T, a⟩, ⟨⟨b, c⟩, h⟩⟩ ↦
        ⟨(T, a, b, c), by rw [degree3LinearLabeling_add_rankOne, h, zero_smul, add_zero]⟩
    have hinj : Function.Injective subInj := by
      rintro ⟨⟨T₁, a₁⟩, ⟨⟨b₁, c₁⟩, _⟩⟩ ⟨⟨T₂, a₂⟩, ⟨⟨b₂, c₂⟩, _⟩⟩ h
      simp only [subInj, Subtype.mk.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      rfl
    have hle :
        Nat.card ((Tensor3 ℓ m n × (Fin ℓ → ZMod 2)) ×
          {p : (Fin m → ZMod 2) × (Fin n → ZMod 2) // (p.1 ⬝ᵥ y) * (p.2 ⬝ᵥ z) = 0}) ≤
        Nat.card {t : Tensor3 ℓ m n × (Fin ℓ → ZMod 2) × (Fin m → ZMod 2) × (Fin n → ZMod 2) //
          degree3LinearLabeling ℓ y z (t.1 + rankOneTensor3 t.2.1 t.2.2.1 t.2.2.2) =
            degree3LinearLabeling ℓ y z t.1} :=
      Nat.card_le_card_of_injective subInj hinj
    have h4 := four_mul_card_mul_dotProduct_eq_zero hy hz
    rw [Nat.card_prod] at h4
    have hnat :
        3 * Nat.card (Tensor3 ℓ m n × (Fin ℓ → ZMod 2) × (Fin m → ZMod 2) × (Fin n → ZMod 2)) ≤
        4 * Nat.card {t : Tensor3 ℓ m n × (Fin ℓ → ZMod 2) × (Fin m → ZMod 2) × (Fin n → ZMod 2) //
          degree3LinearLabeling ℓ y z (t.1 + rankOneTensor3 t.2.1 t.2.2.1 t.2.2.2) =
            degree3LinearLabeling ℓ y z t.1} := by
      have hmul :
          3 * Nat.card (Tensor3 ℓ m n × (Fin ℓ → ZMod 2) × (Fin m → ZMod 2) × (Fin n → ZMod 2)) =
          4 * Nat.card ((Tensor3 ℓ m n × (Fin ℓ → ZMod 2)) ×
            {p : (Fin m → ZMod 2) × (Fin n → ZMod 2) // (p.1 ⬝ᵥ y) * (p.2 ⬝ᵥ z) = 0}) := by
        rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_prod]
        calc
          3 * (Nat.card (Tensor3 ℓ m n) * (Nat.card (Fin ℓ → ZMod 2) *
              (Nat.card (Fin m → ZMod 2) * Nat.card (Fin n → ZMod 2)))) =
              (Nat.card (Tensor3 ℓ m n) * Nat.card (Fin ℓ → ZMod 2)) *
              (3 * (Nat.card (Fin m → ZMod 2) * Nat.card (Fin n → ZMod 2))) := by ring
          _ = (Nat.card (Tensor3 ℓ m n) * Nat.card (Fin ℓ → ZMod 2)) *
              (4 * Nat.card {p : (Fin m → ZMod 2) × (Fin n → ZMod 2) //
                (p.1 ⬝ᵥ y) * (p.2 ⬝ᵥ z) = 0}) := by rw [← h4]
          _ = 4 * (Nat.card (Tensor3 ℓ m n) * Nat.card (Fin ℓ → ZMod 2) *
              Nat.card {p : (Fin m → ZMod 2) × (Fin n → ZMod 2) //
                (p.1 ⬝ᵥ y) * (p.2 ⬝ᵥ z) = 0}) := by ring
      omega
    rw [ge_iff_le, degree3UniqueTestProb_eq, le_div_iff₀ hden_pos]
    have hcast :
        (3 : ℝ) * (Nat.card (Tensor3 ℓ m n × (Fin ℓ → ZMod 2) ×
          (Fin m → ZMod 2) × (Fin n → ZMod 2)) : ℝ) ≤
        (4 : ℝ) * (Nat.card {t : Tensor3 ℓ m n × (Fin ℓ → ZMod 2) ×
            (Fin m → ZMod 2) × (Fin n → ZMod 2) //
          degree3LinearLabeling ℓ y z (t.1 + rankOneTensor3 t.2.1 t.2.2.1 t.2.2.2) =
            degree3LinearLabeling ℓ y z t.1} : ℝ) := by
      exact_mod_cast hnat
    linarith

end Papers.lipics_itcs_2019_9

end
