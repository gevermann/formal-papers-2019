module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oswin Aichholzer, Matias Korman, Yoshio
   Okamoto, Irene Parada, Daniel Perz, André van Renssen, Birgit Vogtenhuber, "Graphs with large
   total angular resolution", arXiv:1908.06504, https://arxiv.org/abs/1908.06504. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1908_06504.HardnessForwardBuckets

/-!
# Edge Classification Along `{0°, +60°, -60°}` for `tarGraphCore`

Defines the symmetric geometric edge specifications `HorizSpec`, `L1Spec`, `L2Spec` along the
three triangular-grid line directions and proves that every directed edge of `tarGraphCore φ`
satisfies one of them (Section 3 and Appendix E of `arXiv:1908.06504`).

## Main definitions

- `HorizSpec`, `L1Spec`, `L2Spec`: symmetric geometric specifications for `0°`, `+60°`, and `-60°`
  edges.

## Main results

- `horizSpec_symm`, `l1Spec_symm`, `l2Spec_symm`: endpoint symmetry.
- `same_pair_of_same_H`, `same_pair_of_same_L1`, `same_pair_of_same_L2`: same-interval uniqueness.
- `dirEdge_classify`: complete geometric classification of all edges of `tarGraphCore φ`.
-/

public section

namespace Papers.arxiv_1908_06504

open Function
open Cslib.Complexity Cslib.Logic.PL

section ForwardEdgeClassification

/-! ### Symmetric geometric edge specifications along `{0°, +60°, -60°}` -/

/-- Symmetric geometric specification of a horizontal (`0°`, constant `fvY`) edge in the forward
triangular-grid embedding of `tarGraphCore φ`. -/
@[expose] def HorizSpec (φ : CNF ℕ) (σ : ℕ → Bool) (u v : FwdVert) : Prop :=
  fvY φ σ u = fvY φ σ v ∧
  let l1u := (fvCoord φ σ u).1
  let l1v := (fvCoord φ σ v).1
  (∃ q : ℕ, ∃ c : ℤ,
    fvYBucket φ σ u = .frame ∧ fvY φ σ u = (q : ℝ) / 2 ∧
    min l1u l1v = (c : ℝ) ∧ max l1u l1v = (c : ℝ) + 1 ∧
    c + 1 ≤ (frameSpan φ.vars.length φ.length : ℤ) ∧
    ∀ j, j < φ.length → q = 2 * j + 2 →
      c + 1 ≤ (frameSpan φ.vars.length φ.length : ℤ) - (j : ℤ)) ∨
  (∃ j k : ℕ,
    j < φ.length ∧ k < 3 ∧ pathRole φ σ j k = 0 ∧
    fvYBucket φ σ u = .frame ∧ fvY φ σ u = (j : ℝ) + 1 ∧
    min l1u l1v = (frameSpan φ.vars.length φ.length : ℝ) - (j : ℝ) ∧
    max l1u l1v = (frameSpan φ.vars.length φ.length : ℝ) - (j : ℝ) +
      pathT φ.vars.length φ.length j k) ∨
  (∃ i a : ℕ,
    i < φ.vars.length ∧ fvYBucket φ σ u = .var i ∧
    min l1u l1v = (i : ℝ) + 1 - ((a : ℝ) + 1) * varScale φ.length i ∧
    max l1u l1v = (i : ℝ) + 1 - (a : ℝ) * varScale φ.length i ∧
    ∀ j, j < φ.length → fvY φ σ u = 1 / 2 + ((j : ℝ) + 2) * varScale φ.length i →
      j + 1 ≤ a) ∨
  (∃ i j k : ℕ,
    i < φ.vars.length ∧ j < φ.length ∧ k < 3 ∧ pathRole φ σ j k = 0 ∧ pathVar φ j k = i ∧
    fvYBucket φ σ u = .var i ∧ fvY φ σ u = 1 / 2 + ((j : ℝ) + 2) * varScale φ.length i ∧
    min l1u l1v = (i : ℝ) + 1 - ((j : ℝ) + 1) * varScale φ.length i ∧
    max l1u l1v = (fvCoord φ σ (.pathM2 j k)).1) ∨
  (∃ b : YBucket,
    fvYBucket φ σ u = b ∧ fvYBucket φ σ v = b ∧
    ∀ w : FwdVert, w.Valid φ → fvYBucket φ σ w = b → w = u ∨ w = v)

/-- Symmetric geometric specification of a `+60°` (constant `L₁`) edge in the forward
triangular-grid embedding of `tarGraphCore φ`. -/
@[expose] def L1Spec (φ : CNF ℕ) (σ : ℕ → Bool) (u v : FwdVert) : Prop :=
  (fvCoord φ σ u).1 = (fvCoord φ σ v).1 ∧
  let yu := fvY φ σ u
  let yv := fvY φ σ v
  (∃ c : ℤ, ∃ q : ℕ,
    fvL1Bucket φ σ u = .int c ∧ min yu yv = (q : ℝ) / 2 ∧ max yu yv = ((q : ℝ) + 1) / 2 ∧
    (q = 0 ∨
     (q = 2 * φ.length + 1 ∧ c ≤ (φ.vars.length : ℤ) + 1) ∨
     (1 ≤ q ∧ q + 1 ≤ 2 * φ.length + 1 ∧
      (frameSpan φ.vars.length φ.length : ℤ) - φ.length ≤ c ∧
      ∀ j, j < φ.length → c = (frameSpan φ.vars.length φ.length : ℤ) - j →
        q + 1 ≤ 2 * j + 2))) ∨
  (∃ i : ℕ, ∃ st : Bool,
    i < φ.vars.length ∧ fvL1Bucket φ σ u = .int ((i : ℤ) + 1) ∧
    (if st then
      min yu yv = 1 / 2 + varScale φ.length i / 2 ∧ max yu yv = 1 / 2 + varScale φ.length i
     else
      min yu yv = 1 / 2 ∧ max yu yv = 1 / 2 + varScale φ.length i / 2)) ∨
  (∃ i : ℕ,
    i < φ.vars.length ∧ fvL1Bucket φ σ u = .int ((i : ℤ) + 1 - φ.length) ∧
    min yu yv = ((φ.length : ℝ) + 1 + ((φ.length + 3 : ℕ) : ℝ) * varScale φ.length i) / 2 ∧
    max yu yv = (φ.length : ℝ) + 1 / 2) ∨
  (∃ j k : ℕ,
    j < φ.length ∧ k < 3 ∧ pathRole φ σ j k = 1 ∧
    fvL1Bucket φ σ u = .int ((frameSpan φ.vars.length φ.length : ℤ) - j) ∧
    min yu yv = (j : ℝ) + 1 ∧ max yu yv = (j : ℝ) + 1 + pathT φ.vars.length φ.length j k / 2) ∨
  (∃ i a b : ℕ,
    i < φ.vars.length ∧ 1 ≤ a ∧ a ≤ φ.length + 3 ∧ a ≤ b + 2 ∧ b + 1 ≤ a + 2 ∧
    b + 1 ≤ φ.length + 3 ∧ fvL1Bucket φ σ u = .var i a ∧
    min yu yv = 1 / 2 + ((a : ℝ) + (b : ℝ)) * varScale φ.length i / 2 ∧
    max yu yv = 1 / 2 + ((a : ℝ) + (b : ℝ) + 1) * varScale φ.length i / 2) ∨
  (∃ i : ℕ,
    i < φ.vars.length ∧ fvL1Bucket φ σ u = .var i (φ.length + 3) ∧
    min yu yv = 1 / 2 + ((φ.length + 3 : ℕ) : ℝ) * varScale φ.length i ∧
    max yu yv = ((φ.length : ℝ) + 1 + ((φ.length + 3 : ℕ) : ℝ) * varScale φ.length i) / 2) ∨
  (∃ i j k : ℕ,
    i < φ.vars.length ∧ j < φ.length ∧ k < 3 ∧ pathRole φ σ j k = 1 ∧
    pathRight φ σ j k = true ∧ pathVar φ j k = i ∧ fvL1Bucket φ σ u = .var i (j + 1) ∧
    min yu yv = 1 / 2 + ((j : ℝ) + 2) * varScale φ.length i ∧
    max yu yv = (j : ℝ) + 1 + pathT φ.vars.length φ.length j k / 2) ∨
  (∃ i j k : ℕ,
    i < φ.vars.length ∧ j < φ.length ∧ k < 3 ∧ pathRole φ σ j k = 2 ∧
    pathRight φ σ j k = false ∧ pathVar φ j k = i ∧ fvL1Bucket φ σ u = .var i (j + 3) ∧
    min yu yv = (j : ℝ) + 1 - pathT φ.vars.length φ.length j k / 2 ∧
    max yu yv = 1 / 2 + ((j : ℝ) + 2) * varScale φ.length i)

/-- Symmetric geometric specification of a `-60°` (constant `L₂`) edge in the forward
triangular-grid embedding of `tarGraphCore φ`. -/
@[expose] def L2Spec (φ : CNF ℕ) (σ : ℕ → Bool) (u v : FwdVert) : Prop :=
  (fvCoord φ σ u).2 = (fvCoord φ σ v).2 ∧
  let yu := fvY φ σ u
  let yv := fvY φ σ v
  (∃ c : ℤ, ∃ q : ℕ,
    fvL2Bucket φ σ u = .int c ∧ min yu yv = (q : ℝ) / 2 ∧ max yu yv = ((q : ℝ) + 1) / 2 ∧
    ((q = 0 ∧ c ≤ (frameSpan φ.vars.length φ.length : ℤ)) ∨
     q = 2 * φ.length + 1 ∨
     (1 ≤ q ∧ q + 1 ≤ 2 * φ.length + 1 ∧
      (frameSpan φ.vars.length φ.length : ℤ) + 1 ≤ c ∧
      ∀ j, j < φ.length → c = (frameSpan φ.vars.length φ.length : ℤ) + 2 + j →
        2 * j + 2 ≤ q))) ∨
  (∃ i : ℕ, ∃ st : Bool,
    i < φ.vars.length ∧ fvL2Bucket φ σ u = .int ((i : ℤ) + 2) ∧
    (if st then
      min yu yv = 1 / 2 + varScale φ.length i / 2 ∧ max yu yv = 1 / 2 + varScale φ.length i
     else
      min yu yv = 1 / 2 ∧ max yu yv = 1 / 2 + varScale φ.length i / 2)) ∨
  (∃ i : ℕ,
    i < φ.vars.length ∧ fvL2Bucket φ σ u = .int ((i : ℤ) + 2 + φ.length) ∧
    min yu yv = ((φ.length : ℝ) + 1 + ((φ.length + 3 : ℕ) : ℝ) * varScale φ.length i) / 2 ∧
    max yu yv = (φ.length : ℝ) + 1 / 2) ∨
  (∃ j k : ℕ,
    j < φ.length ∧ k < 3 ∧ pathRole φ σ j k = 2 ∧
    fvL2Bucket φ σ u = .int ((frameSpan φ.vars.length φ.length : ℤ) + 2 + j) ∧
    min yu yv = (j : ℝ) + 1 - pathT φ.vars.length φ.length j k / 2 ∧
    max yu yv = (j : ℝ) + 1) ∨
  (∃ i a b : ℕ,
    i < φ.vars.length ∧ 1 ≤ b ∧ b ≤ φ.length + 3 ∧ b ≤ a + 2 ∧ a + 1 ≤ b + 2 ∧
    a + 1 ≤ φ.length + 3 ∧ fvL2Bucket φ σ u = .var i b ∧
    min yu yv = 1 / 2 + ((a : ℝ) + (b : ℝ)) * varScale φ.length i / 2 ∧
    max yu yv = 1 / 2 + ((a : ℝ) + (b : ℝ) + 1) * varScale φ.length i / 2) ∨
  (∃ i : ℕ,
    i < φ.vars.length ∧ fvL2Bucket φ σ u = .var i (φ.length + 3) ∧
    min yu yv = 1 / 2 + ((φ.length + 3 : ℕ) : ℝ) * varScale φ.length i ∧
    max yu yv = ((φ.length : ℝ) + 1 + ((φ.length + 3 : ℕ) : ℝ) * varScale φ.length i) / 2) ∨
  (∃ i j k : ℕ,
    i < φ.vars.length ∧ j < φ.length ∧ k < 3 ∧ pathRole φ σ j k = 1 ∧
    pathRight φ σ j k = false ∧ pathVar φ j k = i ∧ fvL2Bucket φ σ u = .var i (j + 1) ∧
    min yu yv = 1 / 2 + ((j : ℝ) + 2) * varScale φ.length i ∧
    max yu yv = (j : ℝ) + 1 + pathT φ.vars.length φ.length j k / 2) ∨
  (∃ i j k : ℕ,
    i < φ.vars.length ∧ j < φ.length ∧ k < 3 ∧ pathRole φ σ j k = 2 ∧
    pathRight φ σ j k = true ∧ pathVar φ j k = i ∧ fvL2Bucket φ σ u = .var i (j + 3) ∧
    min yu yv = (j : ℝ) + 1 - pathT φ.vars.length φ.length j k / 2 ∧
    max yu yv = 1 / 2 + ((j : ℝ) + 2) * varScale φ.length i) ∨
  (∃ j k : ℕ,
    j < φ.length ∧ k < 3 ∧ pathRole φ σ j k = 0 ∧
    fvL2Bucket φ σ u = .star j k ∧ fvL2Bucket φ σ v = .star j k ∧
    ∀ w : FwdVert, w.Valid φ → fvL2Bucket φ σ w = .star j k → w = u ∨ w = v)

theorem horizSpec_symm {φ : CNF ℕ} {σ : ℕ → Bool}
    (hvalid : φ.IsExactThreeDistinct) (hne : φ ≠ [])
    {u v : FwdVert} (hu : u.Valid φ) (hv : v.Valid φ)
    (h : HorizSpec φ σ u v) : HorizSpec φ σ v u := by
  obtain ⟨hy, hbody⟩ := h
  have hbeq : fvYBucket φ σ u = fvYBucket φ σ v := fvYBucket_eq_of_fvY_eq hvalid hne hu hv hy
  refine ⟨hy.symm, ?_⟩
  simp only [min_comm (fvCoord φ σ v).1, max_comm (fvCoord φ σ v).1, ← hy, ← hbeq]
  rcases hbody with h1 | h2 | h3 | h4 | ⟨b, hb1, hb2, htwo⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨b, hb1, hb1, fun w hw hbw ↦ (htwo w hw hbw).symm⟩)))

theorem l1Spec_symm {φ : CNF ℕ} {σ : ℕ → Bool}
    (hvalid : φ.IsExactThreeDistinct) (hne : φ ≠ [])
    {u v : FwdVert} (hu : u.Valid φ) (hv : v.Valid φ)
    (h : L1Spec φ σ u v) : L1Spec φ σ v u := by
  obtain ⟨hl1, hbody⟩ := h
  have hne_o : fvL1Bucket φ σ u ≠ .other := by
    rcases hbody with ⟨_, _, hb, _⟩ | ⟨_, _, _, hb, _⟩ | ⟨_, _, hb, _⟩ | ⟨_, _, _, _, _, hb, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, hb, _⟩ | ⟨_, _, hb, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hb, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, hb, _⟩ <;> simp [hb]
  have hbeq : fvL1Bucket φ σ u = fvL1Bucket φ σ v :=
    fvL1Bucket_eq_of_fvL1_eq hvalid hne hu hv hl1 hne_o
  refine ⟨hl1.symm, ?_⟩
  simp only [min_comm (fvY φ σ v), max_comm (fvY φ σ v), ← hbeq]
  exact hbody

theorem l2Spec_symm {φ : CNF ℕ} {σ : ℕ → Bool}
    (hvalid : φ.IsExactThreeDistinct) (hne : φ ≠ [])
    {u v : FwdVert} (hu : u.Valid φ) (hv : v.Valid φ)
    (h : L2Spec φ σ u v) : L2Spec φ σ v u := by
  obtain ⟨hl2, hbody⟩ := h
  have hne_o : fvL2Bucket φ σ u ≠ .other := by
    rcases hbody with ⟨_, _, hb, _⟩ | ⟨_, _, _, hb, _⟩ | ⟨_, _, hb, _⟩ | ⟨_, _, _, _, _, hb, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, hb, _⟩ | ⟨_, _, hb, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hb, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, hb, _⟩ | ⟨_, _, _, _, _, hb, _⟩ <;> simp [hb]
  have hbeq : fvL2Bucket φ σ u = fvL2Bucket φ σ v :=
    fvL2Bucket_eq_of_fvL2_eq hvalid hne hu hv hl2 hne_o
  refine ⟨hl2.symm, ?_⟩
  simp only [min_comm (fvY φ σ v), max_comm (fvY φ σ v), ← hbeq]
  rcases hbody with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | ⟨j, k, hj, hk, hr, hb1, hb2, htwo⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨j, k, hj, hk, hr, hb1, hb1, fun w hw hbw ↦ (htwo w hw hbw).symm⟩)))))))

/-! ### Same-interval uniqueness helpers -/

theorem same_pair_of_same_H {φ : CNF ℕ} {σ : ℕ → Bool}
    (hvalid : φ.IsExactThreeDistinct) (hne : φ ≠ [])
    {u₁ v₁ u₂ v₂ : FwdVert} (hu1 : u₁.Valid φ) (hv1 : v₁.Valid φ)
    (hu2 : u₂.Valid φ) (hv2 : v₂.Valid φ)
    (hy1 : fvY φ σ u₁ = fvY φ σ v₁) (hy2 : fvY φ σ u₂ = fvY φ σ v₂)
    (hy12 : fvY φ σ u₁ = fvY φ σ u₂)
    (hmin : min (fvCoord φ σ u₁).1 (fvCoord φ σ v₁).1 =
      min (fvCoord φ σ u₂).1 (fvCoord φ σ v₂).1)
    (hmax : max (fvCoord φ σ u₁).1 (fvCoord φ σ v₁).1 =
      max (fvCoord φ σ u₂).1 (fvCoord φ σ v₂).1) :
    (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  have heq_of : ∀ {a b : FwdVert}, a.Valid φ → b.Valid φ →
      fvY φ σ a = fvY φ σ b → (fvCoord φ σ a).1 = (fvCoord φ σ b).1 → a = b := by
    intro a b ha hb hy hl1
    apply fvCoord_injective hvalid hne ha hb
    refine Prod.ext hl1 ?_; rw [fvY_eq_half_sub, fvY_eq_half_sub] at hy; linarith
  rcases le_total (fvCoord φ σ u₁).1 (fvCoord φ σ v₁).1 with h1 | h1 <;>
  rcases le_total (fvCoord φ σ u₂).1 (fvCoord φ σ v₂).1 with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2] at hmin; rw [max_eq_right h1, max_eq_right h2] at hmax
    exact Or.inl ⟨heq_of hu1 hu2 hy12 hmin, heq_of hv1 hv2 (by linarith) hmax⟩
  · rw [min_eq_left h1, min_eq_right h2] at hmin; rw [max_eq_right h1, max_eq_left h2] at hmax
    exact Or.inr ⟨heq_of hu1 hv2 (by linarith) hmin, heq_of hv1 hu2 (by linarith) hmax⟩
  · rw [min_eq_right h1, min_eq_left h2] at hmin; rw [max_eq_left h1, max_eq_right h2] at hmax
    exact Or.inr ⟨heq_of hu1 hv2 (by linarith) hmax, heq_of hv1 hu2 (by linarith) hmin⟩
  · rw [min_eq_right h1, min_eq_right h2] at hmin; rw [max_eq_left h1, max_eq_left h2] at hmax
    exact Or.inl ⟨heq_of hu1 hu2 hy12 hmax, heq_of hv1 hv2 (by linarith) hmin⟩

theorem same_pair_of_same_L1 {φ : CNF ℕ} {σ : ℕ → Bool}
    (hvalid : φ.IsExactThreeDistinct) (hne : φ ≠ [])
    {u₁ v₁ u₂ v₂ : FwdVert} (hu1 : u₁.Valid φ) (hv1 : v₁.Valid φ)
    (hu2 : u₂.Valid φ) (hv2 : v₂.Valid φ)
    (hl1 : (fvCoord φ σ u₁).1 = (fvCoord φ σ v₁).1)
    (hl2 : (fvCoord φ σ u₂).1 = (fvCoord φ σ v₂).1)
    (hl12 : (fvCoord φ σ u₁).1 = (fvCoord φ σ u₂).1)
    (hmin : min (fvY φ σ u₁) (fvY φ σ v₁) = min (fvY φ σ u₂) (fvY φ σ v₂))
    (hmax : max (fvY φ σ u₁) (fvY φ σ v₁) = max (fvY φ σ u₂) (fvY φ σ v₂)) :
    (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  have heq_of : ∀ {a b : FwdVert}, a.Valid φ → b.Valid φ →
      (fvCoord φ σ a).1 = (fvCoord φ σ b).1 → fvY φ σ a = fvY φ σ b → a = b := by
    intro a b ha hb hl hy
    apply fvCoord_injective hvalid hne ha hb
    refine Prod.ext hl ?_; rw [fvY_eq_half_sub, fvY_eq_half_sub] at hy; linarith
  rcases le_total (fvY φ σ u₁) (fvY φ σ v₁) with h1 | h1 <;>
  rcases le_total (fvY φ σ u₂) (fvY φ σ v₂) with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2] at hmin; rw [max_eq_right h1, max_eq_right h2] at hmax
    exact Or.inl ⟨heq_of hu1 hu2 hl12 hmin, heq_of hv1 hv2 (by linarith) hmax⟩
  · rw [min_eq_left h1, min_eq_right h2] at hmin; rw [max_eq_right h1, max_eq_left h2] at hmax
    exact Or.inr ⟨heq_of hu1 hv2 (by linarith) hmin, heq_of hv1 hu2 (by linarith) hmax⟩
  · rw [min_eq_right h1, min_eq_left h2] at hmin; rw [max_eq_left h1, max_eq_right h2] at hmax
    exact Or.inr ⟨heq_of hu1 hv2 (by linarith) hmax, heq_of hv1 hu2 (by linarith) hmin⟩
  · rw [min_eq_right h1, min_eq_right h2] at hmin; rw [max_eq_left h1, max_eq_left h2] at hmax
    exact Or.inl ⟨heq_of hu1 hu2 hl12 hmax, heq_of hv1 hv2 (by linarith) hmin⟩

theorem same_pair_of_same_L2 {φ : CNF ℕ} {σ : ℕ → Bool}
    (hvalid : φ.IsExactThreeDistinct) (hne : φ ≠ [])
    {u₁ v₁ u₂ v₂ : FwdVert} (hu1 : u₁.Valid φ) (hv1 : v₁.Valid φ)
    (hu2 : u₂.Valid φ) (hv2 : v₂.Valid φ)
    (hl1 : (fvCoord φ σ u₁).2 = (fvCoord φ σ v₁).2)
    (hl2 : (fvCoord φ σ u₂).2 = (fvCoord φ σ v₂).2)
    (hl12 : (fvCoord φ σ u₁).2 = (fvCoord φ σ u₂).2)
    (hmin : min (fvY φ σ u₁) (fvY φ σ v₁) = min (fvY φ σ u₂) (fvY φ σ v₂))
    (hmax : max (fvY φ σ u₁) (fvY φ σ v₁) = max (fvY φ σ u₂) (fvY φ σ v₂)) :
    (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  have heq_of : ∀ {a b : FwdVert}, a.Valid φ → b.Valid φ →
      (fvCoord φ σ a).2 = (fvCoord φ σ b).2 → fvY φ σ a = fvY φ σ b → a = b := by
    intro a b ha hb hl hy
    apply fvCoord_injective hvalid hne ha hb
    refine Prod.ext ?_ hl; rw [fvY_eq_half_sub, fvY_eq_half_sub] at hy; linarith
  rcases le_total (fvY φ σ u₁) (fvY φ σ v₁) with h1 | h1 <;>
  rcases le_total (fvY φ σ u₂) (fvY φ σ v₂) with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2] at hmin; rw [max_eq_right h1, max_eq_right h2] at hmax
    exact Or.inl ⟨heq_of hu1 hu2 hl12 hmin, heq_of hv1 hv2 (by linarith) hmax⟩
  · rw [min_eq_left h1, min_eq_right h2] at hmin; rw [max_eq_right h1, max_eq_left h2] at hmax
    exact Or.inr ⟨heq_of hu1 hv2 (by linarith) hmin, heq_of hv1 hu2 (by linarith) hmax⟩
  · rw [min_eq_right h1, min_eq_left h2] at hmin; rw [max_eq_left h1, max_eq_right h2] at hmax
    exact Or.inr ⟨heq_of hu1 hv2 (by linarith) hmax, heq_of hv1 hu2 (by linarith) hmin⟩
  · rw [min_eq_right h1, min_eq_right h2] at hmin; rw [max_eq_left h1, max_eq_left h2] at hmax
    exact Or.inl ⟨heq_of hu1 hu2 hl12 hmax, heq_of hv1 hv2 (by linarith) hmin⟩

/-! ### Variable-gadget unified edge classifier -/

private theorem fvL1Bucket_of_fvVarAB {φ : CNF ℕ} {σ : ℕ → Bool}
    (hvalid : φ.IsExactThreeDistinct) (hne : φ ≠ [])
    {i a₁ b₁ : ℕ} (hi : i < φ.vars.length) {u : FwdVert} (hu : u.Valid φ)
    (h1 : fvVarAB φ σ i u = some (a₁, b₁)) :
    fvL1Bucket φ σ u = if a₁ = 0 then .int ((i : ℤ) + 1) else .var i a₁ := by
  have hc1 := fvCoord_of_fvVarAB h1
  have hb1 := fvVarAB_bounds hu h1
  have hs := varScale_pos φ.length i
  have hbu := fvL1_in_bucket (σ := σ) hvalid hne hu
  have h1_eq : (fvCoord φ σ u).1 = (i : ℝ) + 1 - (a₁ : ℝ) * varScale φ.length i := by rw [hc1]
  split_ifs with ha0
  · subst ha0
    have heq1 : (fvCoord φ σ u).1 = (fvCoord φ σ (.botHi (i + 1))).1 := by rw [h1_eq]; simp
    have hbh : (FwdVert.botHi (i + 1)).Valid φ := by
      rw [FwdVert.valid_botHi_iff, frameSpan_eq_add]; omega
    have hsep := fvL1Bucket_eq_of_fvL1_eq hvalid hne hbh hu heq1.symm (by simp)
    simpa using hsep.symm
  · have ha1 : 1 ≤ a₁ := by omega
    have ha2 : a₁ ≤ φ.length + 3 := hb1.1
    have hsb := varScale_mul_bound φ.length i
    have ha1_r : (1 : ℝ) ≤ (a₁ : ℝ) := by exact_mod_cast ha1
    have ha2_r : (a₁ : ℝ) ≤ ((φ.length + 3 : ℕ) : ℝ) := by exact_mod_cast ha2
    have hK_r : (frameSpan φ.vars.length φ.length : ℝ) =
        (φ.vars.length : ℝ) + (φ.length : ℝ) + 2 := by rw [frameSpan_eq_add]; push_cast; ring
    have hi_r : (i : ℝ) + 1 ≤ (φ.vars.length : ℝ) := by exact_mod_cast hi
    have hpos_as : 0 < (a₁ : ℝ) * varScale φ.length i := mul_pos (by linarith only [ha1_r]) hs
    have hle_as : (a₁ : ℝ) * varScale φ.length i ≤
        ((φ.length + 3 : ℕ) : ℝ) * varScale φ.length i :=
      mul_le_mul_of_nonneg_right ha2_r hs.le
    cases hb' : fvL1Bucket φ σ u with
    | int c =>
        rw [hb'] at hbu; rcases hbu with ⟨_, _, hc'⟩
        have h1i : (i : ℤ) < c := by
          exact_mod_cast (show (i : ℝ) < (c : ℝ) by linarith only [h1_eq, hc', hsb, hle_as])
        have h2i : c < (i : ℤ) + 1 := by
          exact_mod_cast (show (c : ℝ) < ((i : ℤ) + 1 : ℤ) by
            push_cast; linarith only [h1_eq, hc', hpos_as])
        omega
    | var i' a' =>
        rw [hb'] at hbu; rcases hbu with ⟨hi', ha'1, ha'2, h'⟩
        have hsb' := varScale_mul_bound φ.length i'
        have hs' := varScale_pos φ.length i'
        have ha'1_r : (1 : ℝ) ≤ (a' : ℝ) := by exact_mod_cast ha'1
        have ha'2_r : (a' : ℝ) ≤ ((φ.length + 3 : ℕ) : ℝ) := by exact_mod_cast ha'2
        have hpos_a's : 0 < (a' : ℝ) * varScale φ.length i' :=
          mul_pos (by linarith only [ha'1_r]) hs'
        have hle_a's : (a' : ℝ) * varScale φ.length i' ≤
            ((φ.length + 3 : ℕ) : ℝ) * varScale φ.length i' :=
          mul_le_mul_of_nonneg_right ha'2_r hs'.le
        have hi_eq : i' = i := by
          have h12 : i' < i + 1 := by
            exact_mod_cast (show (i' : ℝ) < (i : ℝ) + 1 by
              linarith only [h1_eq, h', hsb', hle_a's, hpos_as])
          have h21 : i < i' + 1 := by
            exact_mod_cast (show (i : ℝ) < (i' : ℝ) + 1 by
              linarith only [h1_eq, h', hsb, hle_as, hpos_a's])
          omega
        subst hi_eq
        have ha_eq : a' = a₁ := by
          exact_mod_cast mul_right_cancel₀ hs.ne'
            (by linarith only [h1_eq, h'] :
              (a' : ℝ) * varScale φ.length i' = (a₁ : ℝ) * varScale φ.length i')
        rw [ha_eq]
    | other =>
        rw [hb'] at hbu
        rcases hbu with hlt | hgt
        · linarith only [h1_eq, hsb, hle_as, hlt, Nat.cast_nonneg (α := ℝ) i,
            Nat.cast_nonneg (α := ℝ) φ.length]
        · linarith only [h1_eq, hpos_as, hi_r, hK_r, hgt, Nat.cast_nonneg (α := ℝ) φ.length]

private theorem fvL2Bucket_of_fvVarAB {φ : CNF ℕ} {σ : ℕ → Bool}
    (hvalid : φ.IsExactThreeDistinct) (hne : φ ≠ [])
    {i a₁ b₁ : ℕ} (hi : i < φ.vars.length) {u : FwdVert} (hu : u.Valid φ)
    (h1 : fvVarAB φ σ i u = some (a₁, b₁)) :
    fvL2Bucket φ σ u = if b₁ = 0 then .int ((i : ℤ) + 2) else .var i b₁ := by
  have hc1 := fvCoord_of_fvVarAB h1
  have hb1 := fvVarAB_bounds hu h1
  have hs := varScale_pos φ.length i
  have hbu := fvL2_in_bucket (σ := σ) hvalid hne hu
  have h2_eq : (fvCoord φ σ u).2 = (i : ℝ) + 2 + (b₁ : ℝ) * varScale φ.length i := by rw [hc1]
  split_ifs with hb0
  · subst hb0
    have heq2 : (fvCoord φ σ u).2 = (fvCoord φ σ (.botHi (i + 1))).2 := by
      rw [h2_eq]; simp; ring
    have hbh : (FwdVert.botHi (i + 1)).Valid φ := by
      rw [FwdVert.valid_botHi_iff, frameSpan_eq_add]; omega
    have hsep := fvL2Bucket_eq_of_fvL2_eq hvalid hne hbh hu heq2.symm (by simp)
    rw [← hsep, fvL2Bucket_botHi]; congr 1
  · have hb1' : 1 ≤ b₁ := by omega
    have hb2' : b₁ ≤ φ.length + 3 := hb1.2.1
    have hsb := varScale_mul_bound φ.length i
    have hb1_r : (1 : ℝ) ≤ (b₁ : ℝ) := by exact_mod_cast hb1'
    have hb2_r : (b₁ : ℝ) ≤ ((φ.length + 3 : ℕ) : ℝ) := by exact_mod_cast hb2'
    have hK_r : (frameSpan φ.vars.length φ.length : ℝ) =
        (φ.vars.length : ℝ) + (φ.length : ℝ) + 2 := by rw [frameSpan_eq_add]; push_cast; ring
    have hi_r : (i : ℝ) + 1 ≤ (φ.vars.length : ℝ) := by exact_mod_cast hi
    have hM_ge := macroUnit_ge φ.vars.length φ.length
    have hpos_bs : 0 < (b₁ : ℝ) * varScale φ.length i := mul_pos (by linarith only [hb1_r]) hs
    have hle_bs : (b₁ : ℝ) * varScale φ.length i ≤
        ((φ.length + 3 : ℕ) : ℝ) * varScale φ.length i :=
      mul_le_mul_of_nonneg_right hb2_r hs.le
    cases hb' : fvL2Bucket φ σ u with
    | int c =>
        rw [hb'] at hbu; rcases hbu with ⟨_, _, hc'⟩
        have h1i : (i : ℤ) + 2 < c := by
          exact_mod_cast (show ((i : ℤ) + 2 : ℤ) < (c : ℝ) by
            push_cast; linarith only [h2_eq, hc', hpos_bs])
        have h2i : c < (i : ℤ) + 3 := by
          exact_mod_cast (show (c : ℝ) < ((i : ℤ) + 3 : ℤ) by
            push_cast; linarith only [h2_eq, hc', hsb, hle_bs])
        omega
    | var i' b' =>
        rw [hb'] at hbu; rcases hbu with ⟨hi', hb'1, hb'2, h'⟩
        have hsb' := varScale_mul_bound φ.length i'
        have hs' := varScale_pos φ.length i'
        have hb'1_r : (1 : ℝ) ≤ (b' : ℝ) := by exact_mod_cast hb'1
        have hb'2_r : (b' : ℝ) ≤ ((φ.length + 3 : ℕ) : ℝ) := by exact_mod_cast hb'2
        have hpos_b's : 0 < (b' : ℝ) * varScale φ.length i' :=
          mul_pos (by linarith only [hb'1_r]) hs'
        have hle_b's : (b' : ℝ) * varScale φ.length i' ≤
            ((φ.length + 3 : ℕ) : ℝ) * varScale φ.length i' :=
          mul_le_mul_of_nonneg_right hb'2_r hs'.le
        have hi_eq : i' = i := by
          have h12 : i' < i + 1 := by
            exact_mod_cast (show (i' : ℝ) < (i : ℝ) + 1 by
              linarith only [h2_eq, h', hsb, hle_bs, hpos_b's])
          have h21 : i < i' + 1 := by
            exact_mod_cast (show (i : ℝ) < (i' : ℝ) + 1 by
              linarith only [h2_eq, h', hsb', hle_b's, hpos_bs])
          omega
        subst hi_eq
        have hb_eq : b' = b₁ := by
          exact_mod_cast mul_right_cancel₀ hs.ne'
            (by linarith only [h2_eq, h'] :
              (b' : ℝ) * varScale φ.length i' = (b₁ : ℝ) * varScale φ.length i')
        rw [hb_eq]
    | star j k =>
        rw [hb'] at hbu; rcases hbu with ⟨_, _, _, h'⟩
        rw [pathT_eq_mul] at h'
        have hidx : (1 : ℝ) ≤ ((3 * j + k + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ 3 * j + k + 1)
        have hMpos : 0 ≤ macroUnit φ.vars.length φ.length := by
          linarith only [hM_ge, Nat.cast_nonneg (α := ℝ) (frameSpan φ.vars.length φ.length),
            Nat.cast_nonneg (α := ℝ) φ.length]
        have htge : macroUnit φ.vars.length φ.length ≤
            ((3 * j + k + 1 : ℕ) : ℝ) * macroUnit φ.vars.length φ.length :=
          le_mul_of_one_le_left hMpos hidx
        linarith only [h2_eq, h', hsb, hle_bs, hi_r, hK_r, hM_ge, htge,
          Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) φ.length]
    | other =>
        rw [hb'] at hbu; rcases hbu with ⟨hltgt, _⟩
        rcases hltgt with hlt | hgt
        · linarith only [h2_eq, hpos_bs, hlt, Nat.cast_nonneg (α := ℝ) i]
        · linarith only [h2_eq, hsb, hle_bs, hi_r, hK_r, hgt,
            Nat.cast_nonneg (α := ℝ) φ.length]

private theorem fvVarAB_ne_zero_zero {φ : CNF ℕ} {σ : ℕ → Bool} {i : ℕ} {w : FwdVert}
    (h : fvVarAB φ σ i w = some (0, 0)) : False := by
  cases w with
  | varL i' h' | varR i' h' | varPos i' h' | varNeg i' h' =>
      by_cases hi : i' = i; swap; · simp [hi] at h
      subst hi; simp only [fvVarAB_varL, fvVarAB_varR, fvVarAB_varPos, fvVarAB_varNeg,
        ↓reduceIte] at h
      cases hval : varVal φ σ i' <;> simp [hval] at h
  | varMid i' h' | varApex i' =>
      by_cases hi : i' = i; swap; · simp [hi] at h
      subst hi; simp at h
  | _ => simp at h

private theorem edge_of_fvVarAB {φ : CNF ℕ} {σ : ℕ → Bool}
    (hvalid : φ.IsExactThreeDistinct) (hne : φ ≠ [])
    {i a₁ b₁ a₂ b₂ : ℕ} (hi : i < φ.vars.length) {u v : FwdVert}
    (hu : u.Valid φ) (hv : v.Valid φ)
    (h1 : fvVarAB φ σ i u = some (a₁, b₁)) (h2 : fvVarAB φ σ i v = some (a₂, b₂))
    (hstep :
      (a₁ + b₁ = a₂ + b₂ ∧ (a₁ + 1 = a₂ ∨ a₂ + 1 = a₁)) ∨
      (a₁ = a₂ ∧ (b₁ + 1 = b₂ ∨ b₂ + 1 = b₁)) ∨
      (b₁ = b₂ ∧ (a₁ + 1 = a₂ ∨ a₂ + 1 = a₁))) :
    HorizSpec φ σ u v ∨ L1Spec φ σ u v ∨ L2Spec φ σ u v := by
  have hc1 := fvCoord_of_fvVarAB h1
  have hc2 := fvCoord_of_fvVarAB h2
  have hb1 := fvVarAB_bounds hu h1
  have hb2 := fvVarAB_bounds hv h2
  have hs := varScale_pos φ.length i
  have hy1 : fvY φ σ u = 1 / 2 + ((a₁ : ℝ) + (b₁ : ℝ)) * varScale φ.length i / 2 := by
    rw [fvY_eq_half_sub, hc1]; ring
  have hy2 : fvY φ σ v = 1 / 2 + ((a₂ : ℝ) + (b₂ : ℝ)) * varScale φ.length i / 2 := by
    rw [fvY_eq_half_sub, hc2]; ring
  have hYbu : fvYBucket φ σ u = .var i := by
    cases u with
    | varL i' h' | varR i' h' | varMid i' h' | varPos i' h' | varNeg i' h' | varApex i' =>
        by_cases hi' : i' = i
        · subst hi'; rfl
        · simp [hi'] at h1
    | _ => simp at h1
  have hL1bu := fvL1Bucket_of_fvVarAB hvalid hne hi hu h1
  have hL2bu := fvL2Bucket_of_fvVarAB hvalid hne hi hu h1
  rcases hstep with ⟨hsum, ha⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩
  · left
    have hy_eq : fvY φ σ u = fvY φ σ v := by
      rw [hy1, hy2]
      have : (a₁ : ℝ) + (b₁ : ℝ) = (a₂ : ℝ) + (b₂ : ℝ) := by exact_mod_cast hsum
      rw [this]
    refine ⟨hy_eq, Or.inr (Or.inr (Or.inl ⟨i, min a₁ a₂, hi, hYbu, ?_, ?_, ?_⟩))⟩
    · rcases ha with rfl | rfl
      · rw [hc1, hc2, min_eq_right (by push_cast; nlinarith only [hs]), Nat.min_eq_left (by omega)]
        push_cast; ring
      · rw [hc1, hc2, min_eq_left (by push_cast; nlinarith only [hs]), Nat.min_eq_right (by omega)]
        push_cast; ring
    · rcases ha with rfl | rfl
      · rw [hc1, hc2, max_eq_left (by push_cast; nlinarith only [hs]), Nat.min_eq_left (by omega)]
      · rw [hc1, hc2, max_eq_right (by push_cast; nlinarith only [hs]), Nat.min_eq_right (by omega)]
    · intro j _ hyj
      rw [hy1] at hyj
      have hmul : ((a₁ : ℝ) + (b₁ : ℝ)) * varScale φ.length i =
          (2 * (j : ℝ) + 4) * varScale φ.length i := by linarith
      have hab : a₁ + b₁ = 2 * j + 4 := by
        exact_mod_cast (by push_cast; linarith only [mul_right_cancel₀ hs.ne' hmul] :
          ((a₁ + b₁ : ℕ) : ℝ) = ((2 * j + 4 : ℕ) : ℝ))
      omega
  · right; left; subst ha
    refine ⟨by rw [hc1, hc2], ?_⟩
    by_cases ha0 : a₁ = 0
    · subst ha0
      have hb01 : min b₁ b₂ = 1 := by
        have hpos1 : 1 ≤ b₁ := by
          by_contra h0; exact fvVarAB_ne_zero_zero ((show b₁ = 0 by omega) ▸ h1)
        have hpos2 : 1 ≤ b₂ := by
          by_contra h0; exact fvVarAB_ne_zero_zero ((show b₂ = 0 by omega) ▸ h2)
        omega
      refine Or.inr (Or.inl ⟨i, true, hi, by simpa using hL1bu, ?_, ?_⟩)
      · rcases hb with rfl | rfl
        · rw [hy1, hy2, min_eq_left (by push_cast; nlinarith only [hs])]
          have : b₁ = 1 := by omega
          subst this; push_cast; ring
        · rw [hy1, hy2, min_eq_right (by push_cast; nlinarith only [hs])]
          have : b₂ = 1 := by omega
          subst this; push_cast; ring
      · rcases hb with rfl | rfl
        · rw [hy1, hy2, max_eq_right (by push_cast; nlinarith only [hs])]
          have : b₁ = 1 := by omega
          subst this; push_cast; ring
        · rw [hy1, hy2, max_eq_left (by push_cast; nlinarith only [hs])]
          have : b₂ = 1 := by omega
          subst this; push_cast; ring
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i, a₁, min b₁ b₂, hi, by omega, hb1.1, by omega, by omega, by omega,
         by simpa [ha0] using hL1bu, ?_, ?_⟩))))
      · rcases hb with rfl | rfl
        · rw [hy1, hy2, min_eq_left (by push_cast; nlinarith only [hs]),
            Nat.min_eq_left (by omega)]
        · rw [hy1, hy2, min_eq_right (by push_cast; nlinarith only [hs]),
            Nat.min_eq_right (by omega)]
      · rcases hb with rfl | rfl
        · rw [hy1, hy2, max_eq_right (by push_cast; nlinarith only [hs]),
            Nat.min_eq_left (by omega)]
          push_cast; ring
        · rw [hy1, hy2, max_eq_left (by push_cast; nlinarith only [hs]),
            Nat.min_eq_right (by omega)]
          push_cast; ring
  · right; right; subst hb
    refine ⟨by rw [hc1, hc2], ?_⟩
    by_cases hb0 : b₁ = 0
    · subst hb0
      have ha01 : min a₁ a₂ = 1 := by
        have hpos1 : 1 ≤ a₁ := by
          by_contra h0; exact fvVarAB_ne_zero_zero ((show a₁ = 0 by omega) ▸ h1)
        have hpos2 : 1 ≤ a₂ := by
          by_contra h0; exact fvVarAB_ne_zero_zero ((show a₂ = 0 by omega) ▸ h2)
        omega
      refine Or.inr (Or.inl ⟨i, true, hi, by simpa using hL2bu, ?_, ?_⟩)
      · rcases ha with rfl | rfl
        · rw [hy1, hy2, min_eq_left (by push_cast; nlinarith only [hs])]
          have : a₁ = 1 := by omega
          subst this; push_cast; ring
        · rw [hy1, hy2, min_eq_right (by push_cast; nlinarith only [hs])]
          have : a₂ = 1 := by omega
          subst this; push_cast; ring
      · rcases ha with rfl | rfl
        · rw [hy1, hy2, max_eq_right (by push_cast; nlinarith only [hs])]
          have : a₁ = 1 := by omega
          subst this; push_cast; ring
        · rw [hy1, hy2, max_eq_left (by push_cast; nlinarith only [hs])]
          have : a₂ = 1 := by omega
          subst this; push_cast; ring
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i, min a₁ a₂, b₁, hi, by omega, hb1.2.1, by omega, by omega, by omega,
         by simpa [hb0] using hL2bu, ?_, ?_⟩))))
      · rcases ha with rfl | rfl
        · rw [hy1, hy2, min_eq_left (by push_cast; nlinarith only [hs]),
            Nat.min_eq_left (by omega)]
        · rw [hy1, hy2, min_eq_right (by push_cast; nlinarith only [hs]),
            Nat.min_eq_right (by omega)]
      · rcases ha with rfl | rfl
        · rw [hy1, hy2, max_eq_right (by push_cast; nlinarith only [hs]),
            Nat.min_eq_left (by omega)]
          push_cast; ring
        · rw [hy1, hy2, max_eq_left (by push_cast; nlinarith only [hs]),
            Nat.min_eq_right (by omega)]
          push_cast; ring

/-! ### Complete edge classification of `tarGraphCore φ` -/

theorem dirEdge_classify {φ : CNF ℕ} {σ : ℕ → Bool}
    (hvalid : φ.IsExactThreeDistinct) (hne : φ ≠ []) (hsat : φ.eval σ = true)
    {fu fv : FwdVert} (hfu : fu.Valid φ) (hfv : fv.Valid φ)
    (he : (fvToNat fu, fvToNat fv) ∈ (tarGraphCore φ).edges) :
    HorizSpec φ σ fu fv ∨ L1Spec φ σ fu fv ∨ L2Spec φ σ fu fv := by
  have hm_pos : 0 < φ.length := List.length_pos_of_ne_nil hne
  have hm1 : (1 : ℝ) ≤ (φ.length : ℝ) := by exact_mod_cast hm_pos
  have hK_eq : frameSpan φ.vars.length φ.length = φ.vars.length + φ.length + 2 := rfl
  have hK_r : (frameSpan φ.vars.length φ.length : ℝ) =
      (φ.vars.length : ℝ) + (φ.length : ℝ) + 2 := by rw [frameSpan_eq_add]; push_cast; ring
  have hM_ge := macroUnit_ge φ.vars.length φ.length
  have hpair : ∀ {a b : FwdVert}, (fvToNat fu, fvToNat fv) = (fvToNat a, fvToNat b) →
      fu = a ∧ fv = b := fun h ↦ by
    simp only [Prod.mk.injEq] at h
    exact ⟨fvToNat_injective h.1, fvToNat_injective h.2⟩
  rw [tarGraphCore_edges_eq, List.mem_append, List.mem_append,
    mem_tarFrameEdges_iff, mem_tarVarEdges_iff, mem_tarPathEdges_iff] at he
  rcases he with (((⟨r, hr, h⟩ | h | ⟨j, hj, h⟩) | ⟨i, hi, h⟩) | ⟨d, hd, h⟩)
  · -- Bottom and top strips (`r < K`)
    rcases h with h | h | h | h | h | h | h | h | h
    · obtain ⟨rfl, rfl⟩ := hpair (a := .botLo r) (b := .botLo (r + 1)) h
      left; refine ⟨by simp [fvY_eq_half_sub], Or.inl ⟨0, r, rfl, by simp [fvY_eq_half_sub],
        ?_, ?_, by omega, fun j _ hq ↦ by omega⟩⟩
      · simp only [fvCoord_botLo, Nat.cast_add, Nat.cast_one]; exact min_eq_left (by linarith)
      · simp only [fvCoord_botLo, Nat.cast_add, Nat.cast_one]; exact max_eq_right (by linarith)
    · obtain ⟨rfl, rfl⟩ := hpair (a := .botHi r) (b := .botHi (r + 1)) h
      left; refine ⟨by simp [fvY_eq_half_sub], Or.inl ⟨1, r, rfl, by simp [fvY_eq_half_sub],
        ?_, ?_, by omega, fun j _ hq ↦ by omega⟩⟩
      · simp only [fvCoord_botHi, Nat.cast_add, Nat.cast_one]; exact min_eq_left (by linarith)
      · simp only [fvCoord_botHi, Nat.cast_add, Nat.cast_one]; exact max_eq_right (by linarith)
    · obtain ⟨rfl, rfl⟩ := hpair (a := .botLo r) (b := .botHi r) h
      right; left; refine ⟨by simp, Or.inl ⟨r, 0, rfl, ?_, ?_, Or.inl rfl⟩⟩
      · simp only [fvY_eq_half_sub, fvCoord_botLo, fvCoord_botHi, Nat.cast_zero, zero_div]; norm_num
      · simp only [fvY_eq_half_sub, fvCoord_botLo, fvCoord_botHi, Nat.cast_zero]; norm_num
    · obtain ⟨rfl, rfl⟩ := hpair (a := .botHi r) (b := .botLo (r + 1)) h
      right; right; refine ⟨by simp, Or.inl ⟨(r : ℤ) + 1, 0, rfl, ?_, ?_,
        Or.inl ⟨rfl, by omega⟩⟩⟩
      · simp only [fvY_eq_half_sub, fvCoord_botHi, fvCoord_botLo, Nat.cast_zero, zero_div]; norm_num
      · simp only [fvY_eq_half_sub, fvCoord_botHi, fvCoord_botLo, Nat.cast_zero]; norm_num
    · obtain ⟨rfl, rfl⟩ := hpair (a := .topLo r) (b := .topLo (r + 1)) h
      left; refine ⟨by simp only [fvY_eq_half_sub, fvCoord_topLo]; ring,
        Or.inl ⟨2 * φ.length + 1, (r : ℤ) - φ.length, rfl,
          by simp only [fvY_eq_half_sub, fvCoord_topLo]; push_cast; ring, ?_, ?_, by omega,
          fun j _ hq ↦ by omega⟩⟩
      · simp only [fvCoord_topLo, Nat.cast_add, Nat.cast_one, Int.cast_sub, Int.cast_natCast]
        rw [min_eq_left (by linarith)]
      · simp only [fvCoord_topLo, Nat.cast_add, Nat.cast_one, Int.cast_sub, Int.cast_natCast]
        rw [max_eq_right (by linarith)]; ring
    · obtain ⟨rfl, rfl⟩ := hpair (a := .topHi r) (b := .topHi (r + 1)) h
      left; refine ⟨by simp only [fvY_eq_half_sub, fvCoord_topHi]; ring,
        Or.inl ⟨2 * φ.length + 2, (r : ℤ) - 1 - φ.length, rfl,
          by simp only [fvY_eq_half_sub, fvCoord_topHi]; push_cast; ring, ?_, ?_, by omega,
          fun j hj hq ↦ by omega⟩⟩
      · simp only [fvCoord_topHi, Nat.cast_add, Nat.cast_one, Int.cast_sub, Int.cast_natCast]
        rw [min_eq_left (by linarith)]; push_cast; ring
      · simp only [fvCoord_topHi, Nat.cast_add, Nat.cast_one, Int.cast_sub, Int.cast_natCast]
        rw [max_eq_right (by linarith)]; ring
    · obtain ⟨rfl, rfl⟩ := hpair (a := .topLo r) (b := .topHi (r + 1)) h
      right; left
      refine ⟨by simp only [fvCoord_topLo, fvCoord_topHi, Nat.cast_add, Nat.cast_one]; ring,
        Or.inl ⟨(r : ℤ) - φ.length, 2 * φ.length + 1, rfl, ?_, ?_,
          Or.inr (Or.inl ⟨rfl, by omega⟩)⟩⟩
      · simp only [fvY_eq_half_sub, fvCoord_topLo, fvCoord_topHi]
        rw [min_eq_left (by linarith)]; push_cast; ring
      · simp only [fvY_eq_half_sub, fvCoord_topLo, fvCoord_topHi]
        rw [max_eq_right (by linarith)]; push_cast; ring
    · obtain ⟨rfl, rfl⟩ := hpair (a := .topHi (r + 1)) (b := .topLo (r + 1)) h
      right; right
      refine ⟨by simp only [fvCoord_topHi, fvCoord_topLo],
        Or.inl ⟨((r + 1 : ℕ) : ℤ) + 1 + φ.length, 2 * φ.length + 1,
          rfl, ?_, ?_, Or.inr (Or.inl rfl)⟩⟩
      · simp only [fvY_eq_half_sub, fvCoord_topHi, fvCoord_topLo]
        rw [min_eq_right (by linarith)]; push_cast; ring
      · simp only [fvY_eq_half_sub, fvCoord_topHi, fvCoord_topLo]
        rw [max_eq_left (by linarith)]; push_cast; ring
    · obtain ⟨rfl, rfl⟩ := hpair (a := .topHi r) (b := .topLo r) h
      right; right
      refine ⟨by simp only [fvCoord_topHi, fvCoord_topLo],
        Or.inl ⟨(r : ℤ) + 1 + φ.length, 2 * φ.length + 1, rfl, ?_, ?_, Or.inr (Or.inl rfl)⟩⟩
      · simp only [fvY_eq_half_sub, fvCoord_topHi, fvCoord_topLo]
        rw [min_eq_right (by linarith)]; push_cast; ring
      · simp only [fvY_eq_half_sub, fvCoord_topHi, fvCoord_topLo]
        rw [max_eq_left (by linarith)]; push_cast; ring
  · -- Rightmost bottom edge `(botLo K, botHi K)`
    obtain ⟨rfl, rfl⟩ := hpair (a := .botLo (frameSpan φ.vars.length φ.length))
      (b := .botHi (frameSpan φ.vars.length φ.length)) h
    right; left; refine ⟨by simp, Or.inl ⟨frameSpan φ.vars.length φ.length, 0, rfl,
      by simp only [fvY_eq_half_sub, fvCoord_botLo, fvCoord_botHi]; norm_num,
      by simp only [fvY_eq_half_sub, fvCoord_botLo, fvCoord_botHi]; norm_num, Or.inl rfl⟩⟩
  · -- Clause stack edges (`j < m`)
    have hcL0 := fvCoord_clRungLFV φ σ (j := j) hj.le
    have hcR0 := fvCoord_clRungRFV φ σ (j := j) hj.le
    have hcL1 := fvCoord_clRungLFV φ σ (j := j + 1) (by omega)
    have hcR1 := fvCoord_clRungRFV φ σ (j := j + 1) (by omega)
    have hyL0 : fvY φ σ (clRungLFV φ.vars.length φ.length j) = (j : ℝ) + 1 / 2 := by
      rw [fvY_eq_half_sub, hcL0]; ring
    have hyR0 : fvY φ σ (clRungRFV φ.vars.length φ.length j) = (j : ℝ) + 1 / 2 := by
      rw [fvY_eq_half_sub, hcR0]; ring
    have hyL1 : fvY φ σ (clRungLFV φ.vars.length φ.length (j + 1)) = (j : ℝ) + 3 / 2 := by
      rw [fvY_eq_half_sub, hcL1]; push_cast; ring
    have hyR1 : fvY φ σ (clRungRFV φ.vars.length φ.length (j + 1)) = (j : ℝ) + 3 / 2 := by
      rw [fvY_eq_half_sub, hcR1]; push_cast; ring
    have hYbL : ∀ j', fvYBucket φ σ (clRungLFV φ.vars.length φ.length j') = .frame := fun j' ↦ by
      rw [clRungLFV_eq_ite]; split_ifs <;> rfl
    have hL1R0 : fvL1Bucket φ σ (clRungRFV φ.vars.length φ.length j) =
        .int ((frameSpan φ.vars.length φ.length : ℤ) - j) := by
      rw [clRungRFV_eq_ite]; split_ifs with h0 hm
      · subst h0; simp
      · omega
      · rfl
    rcases h with h | h | h | h | h | h | h | h | h
    · rw [← clRungLFV_fvToNat] at h
      obtain ⟨rfl, rfl⟩ := hpair (a := .clCenter j) (b := clRungLFV φ.vars.length φ.length j) h
      right; left
      refine ⟨by rw [hcL0]; rfl, Or.inl ⟨(frameSpan φ.vars.length φ.length : ℤ) - 1 - j, 2 * j + 1,
        rfl, ?_, ?_, Or.inr (Or.inr ⟨by omega, by omega, by omega, fun j' _ hc ↦ by omega⟩)⟩⟩
      · rw [hyL0, fvY_eq_half_sub, fvCoord_clCenter]; rw [min_eq_right (by linarith)]
        push_cast; ring
      · rw [hyL0, fvY_eq_half_sub, fvCoord_clCenter]; rw [max_eq_left (by linarith)]
        push_cast; ring
    · rw [← clRungRFV_fvToNat] at h
      obtain ⟨rfl, rfl⟩ := hpair (a := .clCenter j) (b := clRungRFV φ.vars.length φ.length j) h
      right; right
      refine ⟨by rw [hcR0]; rfl, Or.inl ⟨(frameSpan φ.vars.length φ.length : ℤ) + 1 + j, 2 * j + 1,
        rfl, ?_, ?_, Or.inr (Or.inr ⟨by omega, by omega, by omega, fun j' _ hc ↦ by omega⟩)⟩⟩
      · rw [hyR0, fvY_eq_half_sub, fvCoord_clCenter]; rw [min_eq_right (by linarith)]
        push_cast; ring
      · rw [hyR0, fvY_eq_half_sub, fvCoord_clCenter]; rw [max_eq_left (by linarith)]
        push_cast; ring
    · obtain ⟨rfl, rfl⟩ := hpair (a := .clCenter j) (b := .clVert j) h
      left
      refine ⟨by simp only [fvY_eq_half_sub, fvCoord_clCenter, fvCoord_clVert]; ring,
        Or.inl ⟨2 * j + 2, (frameSpan φ.vars.length φ.length : ℤ) - 1 - j, rfl,
          by simp only [fvY_eq_half_sub, fvCoord_clCenter]; push_cast; ring, ?_, ?_, by omega,
          fun j' _ hq ↦ by omega⟩⟩
      · simp only [fvCoord_clCenter, fvCoord_clVert]; rw [min_eq_left (by linarith)]
        push_cast; ring
      · simp only [fvCoord_clCenter, fvCoord_clVert]; rw [max_eq_right (by linarith)]
        push_cast; ring
    · rw [← clRungRFV_fvToNat] at h
      obtain ⟨rfl, rfl⟩ := hpair (a := .clCenter j)
        (b := clRungRFV φ.vars.length φ.length (j + 1)) h
      right; left
      refine ⟨by rw [hcR1]; simp only [fvCoord_clCenter, Nat.cast_add, Nat.cast_one]; ring,
        Or.inl ⟨(frameSpan φ.vars.length φ.length : ℤ) - 1 - j, 2 * j + 2, rfl, ?_, ?_,
          Or.inr (Or.inr ⟨by omega, by omega, by omega, fun j' _ hc ↦ by omega⟩)⟩⟩
      · rw [hyR1, fvY_eq_half_sub, fvCoord_clCenter]; rw [min_eq_left (by linarith)]
        push_cast; ring
      · rw [hyR1, fvY_eq_half_sub, fvCoord_clCenter]; rw [max_eq_right (by linarith)]
        push_cast; ring
    · rw [← clRungLFV_fvToNat] at h
      obtain ⟨rfl, rfl⟩ := hpair (a := .clCenter j)
        (b := clRungLFV φ.vars.length φ.length (j + 1)) h
      right; right
      refine ⟨by rw [hcL1]; simp only [fvCoord_clCenter, Nat.cast_add, Nat.cast_one]; ring,
        Or.inl ⟨(frameSpan φ.vars.length φ.length : ℤ) + 1 + j, 2 * j + 2, rfl, ?_, ?_,
          Or.inr (Or.inr ⟨by omega, by omega, by omega, fun j' _ hc ↦ by omega⟩)⟩⟩
      · rw [hyL1, fvY_eq_half_sub, fvCoord_clCenter]; rw [min_eq_left (by linarith)]
        push_cast; ring
      · rw [hyL1, fvY_eq_half_sub, fvCoord_clCenter]; rw [max_eq_right (by linarith)]
        push_cast; ring
    · rw [← clRungLFV_fvToNat, ← clRungRFV_fvToNat] at h
      obtain ⟨rfl, rfl⟩ := hpair (a := clRungLFV φ.vars.length φ.length j)
        (b := clRungRFV φ.vars.length φ.length j) h
      left
      refine ⟨by rw [hyL0, hyR0],
        Or.inl ⟨2 * j + 1, (frameSpan φ.vars.length φ.length : ℤ) - 1 - j, hYbL j,
          by rw [hyL0]; push_cast; ring, ?_, ?_, by omega, fun j' _ hq ↦ by omega⟩⟩
      · rw [hcL0, hcR0]; rw [min_eq_left (by linarith)]; push_cast; ring
      · rw [hcL0, hcR0]; rw [max_eq_right (by linarith)]; push_cast; ring
    · rw [← clRungRFV_fvToNat] at h
      obtain ⟨rfl, rfl⟩ := hpair (a := clRungRFV φ.vars.length φ.length j) (b := .clVert j) h
      right; left
      refine ⟨by rw [hcR0]; rfl,
        Or.inl ⟨(frameSpan φ.vars.length φ.length : ℤ) - j, 2 * j + 1, hL1R0, ?_, ?_,
          Or.inr (Or.inr ⟨by omega, by omega, by omega, fun j' _ hc ↦ by omega⟩)⟩⟩
      · rw [hyR0, fvY_eq_half_sub, fvCoord_clVert]; rw [min_eq_left (by linarith)]
        push_cast; ring
      · rw [hyR0, fvY_eq_half_sub, fvCoord_clVert]; rw [max_eq_right (by linarith)]
        push_cast; ring
    · rw [← clRungRFV_fvToNat] at h
      obtain ⟨rfl, rfl⟩ := hpair (a := .clVert j)
        (b := clRungRFV φ.vars.length φ.length (j + 1)) h
      right; right
      refine ⟨by rw [hcR1]; simp only [fvCoord_clVert, Nat.cast_add, Nat.cast_one]; ring,
        Or.inl ⟨(frameSpan φ.vars.length φ.length : ℤ) + 2 + j, 2 * j + 2, rfl, ?_, ?_,
          Or.inr (Or.inr ⟨by omega, by omega, by omega, fun j' _ hc ↦ by omega⟩)⟩⟩
      · rw [hyR1, fvY_eq_half_sub, fvCoord_clVert]; rw [min_eq_left (by linarith)]
        push_cast; ring
      · rw [hyR1, fvY_eq_half_sub, fvCoord_clVert]; rw [max_eq_right (by linarith)]
        push_cast; ring
    · rw [← clRungRFV_fvToNat, ← clRungLFV_fvToNat] at h
      obtain ⟨rfl, rfl⟩ := hpair (a := clRungRFV φ.vars.length φ.length (j + 1))
        (b := clRungLFV φ.vars.length φ.length (j + 1)) h
      left
      refine ⟨by rw [hyR1, hyL1],
        Or.inl ⟨2 * j + 3, (frameSpan φ.vars.length φ.length : ℤ) - 2 - j,
          by rw [clRungRFV_eq_ite]; split_ifs <;> rfl,
          by rw [hyR1]; push_cast; ring, ?_, ?_, by omega, fun j' _ hq ↦ by omega⟩⟩
      · rw [hcR1, hcL1]; rw [min_eq_right (by linarith)]; push_cast; ring
      · rw [hcR1, hcL1]; rw [max_eq_left (by linarith)]; push_cast; ring
  · -- Variable gadget & connector edges (`i < n`)
    have hs := varScale_pos φ.length i
    have hsb := varScale_mul_bound φ.length i
    rcases h with (h | h | h | h | h | h | h | h | h | h) | ⟨k, hk, h⟩
    · obtain ⟨rfl, rfl⟩ := hpair (a := .botHi (i + 1)) (b := .varL i 0) h
      cases hval : varVal φ σ i
      · right; left
        refine ⟨by simp [hval], Or.inr (Or.inl ⟨i, false, hi, by simp, ?_⟩)⟩
        simp only [Bool.false_eq_true, ↓reduceIte, fvY_eq_half_sub, fvCoord_botHi, fvCoord_varL,
          hval, Nat.cast_zero]
        exact ⟨by rw [min_eq_left (by push_cast; linarith)]; ring,
          by rw [max_eq_right (by push_cast; linarith)]; ring⟩
      · right; right
        refine ⟨by simp [hval]; ring, Or.inr (Or.inl ⟨i, false, hi, by simp; omega, ?_⟩)⟩
        simp only [Bool.false_eq_true, ↓reduceIte, fvY_eq_half_sub, fvCoord_botHi, fvCoord_varL,
          hval, Nat.cast_zero]
        exact ⟨by rw [min_eq_left (by push_cast; linarith)]; ring,
          by rw [max_eq_right (by push_cast; linarith)]; ring⟩
    · obtain ⟨rfl, rfl⟩ := hpair (a := .botHi (i + 1)) (b := .varR i 0) h
      cases hval : varVal φ σ i
      · right; right
        refine ⟨by simp [hval]; ring, Or.inr (Or.inl ⟨i, false, hi, by simp; omega, ?_⟩)⟩
        simp only [Bool.false_eq_true, ↓reduceIte, fvY_eq_half_sub, fvCoord_botHi, fvCoord_varR,
          hval, Nat.cast_zero]
        exact ⟨by rw [min_eq_left (by push_cast; linarith)]; ring,
          by rw [max_eq_right (by push_cast; linarith)]; ring⟩
      · right; left
        refine ⟨by simp [hval], Or.inr (Or.inl ⟨i, false, hi, by simp, ?_⟩)⟩
        simp only [Bool.false_eq_true, ↓reduceIte, fvY_eq_half_sub, fvCoord_botHi, fvCoord_varR,
          hval, Nat.cast_zero]
        exact ⟨by rw [min_eq_left (by push_cast; linarith)]; ring,
          by rw [max_eq_right (by push_cast; linarith)]; ring⟩
    · obtain ⟨rfl, rfl⟩ := hpair (a := .varL i 0) (b := .varR i 0) h
      cases hval : varVal φ σ i <;>
        exact edge_of_fvVarAB hvalid hne hi hfu hfv
          (by simp only [fvVarAB_varL, ↓reduceIte, hval, Bool.false_eq_true]; rfl)
          (by simp only [fvVarAB_varR, ↓reduceIte, hval, Bool.false_eq_true]; rfl)
          (Or.inl ⟨by omega, by omega⟩)
    · obtain ⟨rfl, rfl⟩ := hpair (a := .varApex i) (b := .varL i (φ.length + 2)) h
      cases hval : varVal φ σ i
      · exact edge_of_fvVarAB hvalid hne hi hfu hfv
          (by simp only [fvVarAB_varApex, ↓reduceIte]; rfl)
          (by simp only [fvVarAB_varL, ↓reduceIte, hval, Bool.false_eq_true]; rfl)
          (Or.inr (Or.inr ⟨by omega, by omega⟩))
      · exact edge_of_fvVarAB hvalid hne hi hfu hfv
          (by simp only [fvVarAB_varApex, ↓reduceIte]; rfl)
          (by simp only [fvVarAB_varL, ↓reduceIte, hval]; rfl)
          (Or.inr (Or.inl ⟨by omega, by omega⟩))
    · obtain ⟨rfl, rfl⟩ := hpair (a := .varApex i) (b := .varR i (φ.length + 2)) h
      cases hval : varVal φ σ i
      · exact edge_of_fvVarAB hvalid hne hi hfu hfv
          (by simp only [fvVarAB_varApex, ↓reduceIte]; rfl)
          (by simp only [fvVarAB_varR, ↓reduceIte, hval, Bool.false_eq_true]; rfl)
          (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · exact edge_of_fvVarAB hvalid hne hi hfu hfv
          (by simp only [fvVarAB_varApex, ↓reduceIte]; rfl)
          (by simp only [fvVarAB_varR, ↓reduceIte, hval]; rfl)
          (Or.inr (Or.inr ⟨by omega, by omega⟩))
    · obtain ⟨rfl, rfl⟩ := hpair (a := .topLo (i + 1)) (b := .connL i) h
      right; left
      refine ⟨by simp only [fvCoord_topLo, fvCoord_connL, Nat.cast_add, Nat.cast_one],
        Or.inr (Or.inr (Or.inl ⟨i, hi, by simp, ?_, ?_⟩))⟩
      · simp only [fvY_eq_half_sub, fvCoord_topLo, fvCoord_connL]
        rw [min_eq_right (by nlinarith)]; ring
      · simp only [fvY_eq_half_sub, fvCoord_topLo, fvCoord_connL]
        rw [max_eq_left (by nlinarith)]; ring
    · obtain ⟨rfl, rfl⟩ := hpair (a := .topLo (i + 1)) (b := .connR i) h
      right; right
      refine ⟨by simp only [fvCoord_topLo, fvCoord_connR, Nat.cast_add, Nat.cast_one]; ring,
        Or.inr (Or.inr (Or.inl ⟨i, hi, by simp; omega, ?_, ?_⟩))⟩
      · simp only [fvY_eq_half_sub, fvCoord_topLo, fvCoord_connR]
        rw [min_eq_right (by nlinarith)]; ring
      · simp only [fvY_eq_half_sub, fvCoord_topLo, fvCoord_connR]
        rw [max_eq_left (by nlinarith)]; ring
    · obtain ⟨rfl, rfl⟩ := hpair (a := .connL i) (b := .connR i) h
      left
      refine ⟨by simp only [fvY_eq_half_sub, fvCoord_connL, fvCoord_connR]; ring,
        Or.inr (Or.inr (Or.inr (Or.inr ⟨.conn i, rfl, rfl, fun w _ hbw ↦ fvY_conn_vert hbw⟩)))⟩
    · obtain ⟨rfl, rfl⟩ := hpair (a := .varApex i) (b := .connL i) h
      right; right
      refine ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl, ?_, ?_⟩)))))⟩
      · simp only [fvY_eq_half_sub, fvCoord_varApex, fvCoord_connL]
        rw [min_eq_left (by nlinarith)]; ring
      · simp only [fvY_eq_half_sub, fvCoord_varApex, fvCoord_connL]
        rw [max_eq_right (by nlinarith)]; ring
    · obtain ⟨rfl, rfl⟩ := hpair (a := .varApex i) (b := .connR i) h
      right; left
      refine ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl, ?_, ?_⟩)))))⟩
      · simp only [fvY_eq_half_sub, fvCoord_varApex, fvCoord_connR]
        rw [min_eq_left (by nlinarith)]; ring
      · simp only [fvY_eq_half_sub, fvCoord_varApex, fvCoord_connR]
        rw [max_eq_right (by nlinarith)]; ring
    · -- All 12 hexagon edges at level `k < m + 2`, unified via `edge_of_fvVarAB`!
      rcases h with h | h | h | h | h | h | h | h | h | h | h | h
      · obtain ⟨rfl, rfl⟩ := hpair (a := .varMid i k) (b := .varL i k) h
        cases hval : varVal φ σ i <;>
          exact edge_of_fvVarAB hvalid hne hi hfu hfv
            (by simp only [fvVarAB_varMid, ↓reduceIte]; rfl)
            (by simp only [fvVarAB_varL, ↓reduceIte, hval, Bool.false_eq_true]; rfl) (by omega)
      · obtain ⟨rfl, rfl⟩ := hpair (a := .varMid i k) (b := .varR i k) h
        cases hval : varVal φ σ i <;>
          exact edge_of_fvVarAB hvalid hne hi hfu hfv
            (by simp only [fvVarAB_varMid, ↓reduceIte]; rfl)
            (by simp only [fvVarAB_varR, ↓reduceIte, hval, Bool.false_eq_true]; rfl) (by omega)
      · obtain ⟨rfl, rfl⟩ := hpair (a := .varMid i k) (b := .varPos i k) h
        cases hval : varVal φ σ i <;>
          exact edge_of_fvVarAB hvalid hne hi hfu hfv
            (by simp only [fvVarAB_varMid, ↓reduceIte]; rfl)
            (by simp only [fvVarAB_varPos, ↓reduceIte, hval, Bool.false_eq_true]; rfl) (by omega)
      · obtain ⟨rfl, rfl⟩ := hpair (a := .varMid i k) (b := .varR i (k + 1)) h
        cases hval : varVal φ σ i <;>
          exact edge_of_fvVarAB hvalid hne hi hfu hfv
            (by simp only [fvVarAB_varMid, ↓reduceIte]; rfl)
            (by simp only [fvVarAB_varR, ↓reduceIte, hval, Bool.false_eq_true]; rfl) (by omega)
      · obtain ⟨rfl, rfl⟩ := hpair (a := .varMid i k) (b := .varL i (k + 1)) h
        cases hval : varVal φ σ i <;>
          exact edge_of_fvVarAB hvalid hne hi hfu hfv
            (by simp only [fvVarAB_varMid, ↓reduceIte]; rfl)
            (by simp only [fvVarAB_varL, ↓reduceIte, hval, Bool.false_eq_true]; rfl) (by omega)
      · obtain ⟨rfl, rfl⟩ := hpair (a := .varMid i k) (b := .varNeg i k) h
        cases hval : varVal φ σ i <;>
          exact edge_of_fvVarAB hvalid hne hi hfu hfv
            (by simp only [fvVarAB_varMid, ↓reduceIte]; rfl)
            (by simp only [fvVarAB_varNeg, ↓reduceIte, hval, Bool.false_eq_true]; rfl) (by omega)
      · obtain ⟨rfl, rfl⟩ := hpair (a := .varL i k) (b := .varR i k) h
        cases hval : varVal φ σ i <;>
          exact edge_of_fvVarAB hvalid hne hi hfu hfv
            (by simp only [fvVarAB_varL, ↓reduceIte, hval, Bool.false_eq_true]; rfl)
            (by simp only [fvVarAB_varR, ↓reduceIte, hval, Bool.false_eq_true]; rfl) (by omega)
      · obtain ⟨rfl, rfl⟩ := hpair (a := .varR i k) (b := .varPos i k) h
        cases hval : varVal φ σ i <;>
          exact edge_of_fvVarAB hvalid hne hi hfu hfv
            (by simp only [fvVarAB_varR, ↓reduceIte, hval, Bool.false_eq_true]; rfl)
            (by simp only [fvVarAB_varPos, ↓reduceIte, hval, Bool.false_eq_true]; rfl) (by omega)
      · obtain ⟨rfl, rfl⟩ := hpair (a := .varPos i k) (b := .varR i (k + 1)) h
        cases hval : varVal φ σ i <;>
          exact edge_of_fvVarAB hvalid hne hi hfu hfv
            (by simp only [fvVarAB_varPos, ↓reduceIte, hval, Bool.false_eq_true]; rfl)
            (by simp only [fvVarAB_varR, ↓reduceIte, hval, Bool.false_eq_true]; rfl) (by omega)
      · obtain ⟨rfl, rfl⟩ := hpair (a := .varR i (k + 1)) (b := .varL i (k + 1)) h
        cases hval : varVal φ σ i <;>
          exact edge_of_fvVarAB hvalid hne hi hfu hfv
            (by simp only [fvVarAB_varR, ↓reduceIte, hval, Bool.false_eq_true]; rfl)
            (by simp only [fvVarAB_varL, ↓reduceIte, hval, Bool.false_eq_true]; rfl) (by omega)
      · obtain ⟨rfl, rfl⟩ := hpair (a := .varL i (k + 1)) (b := .varNeg i k) h
        cases hval : varVal φ σ i <;>
          exact edge_of_fvVarAB hvalid hne hi hfu hfv
            (by simp only [fvVarAB_varL, ↓reduceIte, hval, Bool.false_eq_true]; rfl)
            (by simp only [fvVarAB_varNeg, ↓reduceIte, hval, Bool.false_eq_true]; rfl) (by omega)
      · obtain ⟨rfl, rfl⟩ := hpair (a := .varNeg i k) (b := .varL i k) h
        cases hval : varVal φ σ i <;>
          exact edge_of_fvVarAB hvalid hne hi hfu hfv
            (by simp only [fvVarAB_varNeg, ↓reduceIte, hval, Bool.false_eq_true]; rfl)
            (by simp only [fvVarAB_varL, ↓reduceIte, hval, Bool.false_eq_true]; rfl) (by omega)
  · -- Clause-literal 3-edge paths
    rcases d with ⟨⟨j, k⟩, ⟨i, pol⟩⟩
    obtain ⟨hj, hk_len, hi_eq, hpol_eq⟩ := mem_clauseLitLinks.mp hd
    have hlen3 : φ[j].length = 3 := (hvalid _ (List.getElem_mem hj)).1
    have hk : k < 3 := by omega
    have hget : (φ.getD j []).getD k (0, false) = φ[j][k]'hk_len := by
      simp [List.getD_eq_getElem?_getD, hj, hk_len]
    have hpi : pathVar φ j k = i := by rw [pathVar_eq_idxOf, hget]; exact hi_eq.symm
    have hpp : pathPol φ j k = pol := by rw [pathPol_eq_snd, hget]; exact hpol_eq.symm
    have hi : i < φ.vars.length := hpi ▸ pathVar_lt hvalid hj hk
    have hi_r : (i : ℝ) + 1 ≤ (φ.vars.length : ℝ) := by exact_mod_cast hi
    have hj_r : (j : ℝ) < (φ.length : ℝ) := by exact_mod_cast hj
    have hidx : (1 : ℝ) ≤ ((3 * j + k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ 3 * j + k + 1)
    have ht_pos : 0 < pathT φ.vars.length φ.length j k := by rw [pathT_eq_mul]; nlinarith
    have hs := varScale_pos φ.length i
    have hsb := varScale_mul_bound φ.length i
    rcases h with h | h | h
    · obtain ⟨rfl, rfl⟩ := hpair (a := .clVert j) (b := .pathM1 j k) h
      rcases pathRole_cases φ σ j k with hr0 | hr1 | hr2
      · left
        refine ⟨by simp only [fvY_eq_half_sub, fvCoord_clVert, fvCoord_pathM1_role0 hr0]; ring,
          Or.inr (Or.inl ⟨j, k, hj, hk, hr0, rfl,
            by simp only [fvY_eq_half_sub, fvCoord_clVert]; ring, ?_, ?_⟩)⟩
        · simp only [fvCoord_clVert, fvCoord_pathM1_role0 hr0]; rw [min_eq_left (by linarith)]
        · simp only [fvCoord_clVert, fvCoord_pathM1_role0 hr0]; rw [max_eq_right (by linarith)]
      · right; left
        refine ⟨by simp [hr1],
          Or.inr (Or.inr (Or.inr (Or.inl ⟨j, k, hj, hk, hr1, rfl, ?_, ?_⟩)))⟩
        · simp only [fvY_eq_half_sub, fvCoord_clVert, fvCoord_pathM1_role1 hr1]
          rw [min_eq_left (by linarith)]; ring
        · simp only [fvY_eq_half_sub, fvCoord_clVert, fvCoord_pathM1_role1 hr1]
          rw [max_eq_right (by linarith)]; ring
      · right; right
        refine ⟨by simp [hr2],
          Or.inr (Or.inr (Or.inr (Or.inl ⟨j, k, hj, hk, hr2, rfl, ?_, ?_⟩)))⟩
        · simp only [fvY_eq_half_sub, fvCoord_clVert, fvCoord_pathM1_role2 hr2]
          rw [min_eq_right (by linarith)]; ring
        · simp only [fvY_eq_half_sub, fvCoord_clVert, fvCoord_pathM1_role2 hr2]
          rw [max_eq_left (by linarith)]; ring
    · obtain ⟨rfl, rfl⟩ := hpair (a := .pathM1 j k) (b := .pathM2 j k) h
      rcases pathRole_cases φ σ j k with hr0 | hr1 | hr2
      · right; right
        refine ⟨by simp [hr0], Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr ⟨j, k, hj, hk, hr0, fvL2Bucket_pathM1_role0 hr0, fvL2Bucket_pathM2_role0 hr0,
            fun w _ hbw ↦ fvL2_star_vert hbw⟩)))))))⟩
      · left
        refine ⟨by simp only [fvY_eq_half_sub, fvCoord_pathM1_role1 hr1,
            fvCoord_pathM2_role1 hr1]; split_ifs <;> ring,
          Or.inr (Or.inr (Or.inr (Or.inr ⟨.up j k, fvYBucket_pathM1_role1 hr1,
            fvYBucket_pathM2_role1 hr1, fun w _ hbw ↦ fvY_up_vert hbw⟩)))⟩
      · left
        refine ⟨by simp only [fvY_eq_half_sub, fvCoord_pathM1_role2 hr2,
            fvCoord_pathM2_role2 hr2]; split_ifs <;> ring,
          Or.inr (Or.inr (Or.inr (Or.inr ⟨.down j k, fvYBucket_pathM1_role2 hr2,
            fvYBucket_pathM2_role2 hr2, fun w _ hbw ↦ fvY_down_vert hbw⟩)))⟩
    · rw [← litVertFV_fvToNat] at h
      obtain ⟨rfl, rfl⟩ := hpair (a := .pathM2 j k) (b := litVertFV i j pol) h
      have hlit := fvCoord_litVertFV φ σ i j pol
      have hrt_eq : (varVal φ σ i == pol) = pathRight φ σ j k := by
        rw [pathRight_eq_beq, hpi, hpp]
      rw [hrt_eq] at hlit
      have hy_lit : fvY φ σ (litVertFV i j pol) = 1 / 2 + ((j : ℝ) + 2) * varScale φ.length i := by
        rw [fvY_eq_half_sub, hlit]; split_ifs <;> ring
      have hj_le : (j : ℝ) + 2 ≤ ((φ.length + 3 : ℕ) : ℝ) := by push_cast; linarith
      have ht_big : 10 * ((φ.length : ℝ) + 10) < pathT φ.vars.length φ.length j k := by
        rw [pathT_eq_mul]
        have hM1 : (100 : ℝ) * ((φ.length : ℝ) + 10) ≤ macroUnit φ.vars.length φ.length := by
          linarith [Nat.cast_nonneg (α := ℝ) (frameSpan φ.vars.length φ.length)]
        nlinarith only [hidx, hM1, Nat.cast_nonneg (α := ℝ) φ.length]
      have hjs_le : ((j : ℝ) + 2) * varScale φ.length i ≤ 1 / 10 :=
        (mul_le_mul_of_nonneg_right hj_le hs.le).trans hsb
      have hjs_nn : 0 ≤ ((j : ℝ) + 2) * varScale φ.length i :=
        mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j]) hs.le
      rcases pathRole_cases φ σ j k with hr0 | hr1 | hr2
      · have hrt := pathRight_of_role_zero hvalid hsat hj hk hr0
        have hl1_lt : (i : ℝ) + 1 - ((j : ℝ) + 1) * varScale φ.length i <
            (fvCoord φ σ (.pathM2 j k)).1 := by
          have hj1s : 0 ≤ ((j : ℝ) + 1) * varScale φ.length i :=
            mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j]) hs.le
          rw [fvCoord_pathM2_role0 hr0, hpi]
          linarith only [ht_big, hjs_le, hj1s, hj_r, hi_r, hK_r, Nat.cast_nonneg (α := ℝ) j,
            Nat.cast_nonneg (α := ℝ) φ.length]
        left
        refine ⟨by rw [hy_lit, fvY_eq_half_sub, fvCoord_pathM2_role0 hr0, hpi]; ring,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, k, hi, hj, hk, hr0, hpi,
            by rw [fvYBucket_pathM2_role0 hr0, hpi],
            by rw [fvY_eq_half_sub, fvCoord_pathM2_role0 hr0, hpi]; ring, ?_, ?_⟩)))⟩
        · simp only [hlit, hrt, ↓reduceIte, min_eq_right hl1_lt.le]
        · simp only [hlit, hrt, ↓reduceIte, max_eq_left hl1_lt.le]
      · cases hrt : pathRight φ σ j k
        · right; right
          refine ⟨by rw [hlit, fvCoord_pathM2_role1 hr1, hpi]; simp only [hrt, ↓reduceIte,
              Bool.false_eq_true],
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨i, j, k, hi, hj, hk, hr1, hrt, hpi, by simp [hr1, hrt, hpi], ?_, ?_⟩))))))⟩
          · rw [hy_lit, fvY_eq_half_sub, fvCoord_pathM2_role1 hr1]
            simp only [hrt, ↓reduceIte, Bool.false_eq_true]
            rw [min_eq_right (by linarith [ht_big, hjs_le, Nat.cast_nonneg (α := ℝ) j])]
          · rw [hy_lit, fvY_eq_half_sub, fvCoord_pathM2_role1 hr1]
            simp only [hrt, ↓reduceIte, Bool.false_eq_true]
            rw [max_eq_left (by linarith [ht_big, hjs_le, Nat.cast_nonneg (α := ℝ) j])]; ring
        · right; left
          refine ⟨by rw [hlit, fvCoord_pathM2_role1 hr1, hpi]; simp only [hrt, ↓reduceIte],
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨i, j, k, hi, hj, hk, hr1, hrt, hpi, by simp [hr1, hrt, hpi], ?_, ?_⟩))))))⟩
          · rw [hy_lit, fvY_eq_half_sub, fvCoord_pathM2_role1 hr1]; simp only [hrt, ↓reduceIte]
            rw [min_eq_right (by linarith [ht_big, hjs_le, Nat.cast_nonneg (α := ℝ) j])]
          · rw [hy_lit, fvY_eq_half_sub, fvCoord_pathM2_role1 hr1]; simp only [hrt, ↓reduceIte]
            rw [max_eq_left (by linarith [ht_big, hjs_le, Nat.cast_nonneg (α := ℝ) j])]; ring
      · have hjnn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
        have hφnn : (0 : ℝ) ≤ (φ.length : ℝ) := Nat.cast_nonneg _
        cases hrt : pathRight φ σ j k
        · right; left
          refine ⟨by rw [hlit, fvCoord_pathM2_role2 hr2, hpi]; simp only [hrt, ↓reduceIte,
              Bool.false_eq_true],
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨i, j, k, hi, hj, hk, hr2, hrt, hpi, by simp [hr2, hrt, hpi], ?_, ?_⟩))))))⟩
          · rw [hy_lit, fvY_eq_half_sub, fvCoord_pathM2_role2 hr2]
            simp only [hrt, ↓reduceIte, Bool.false_eq_true]
            rw [min_eq_left (by linarith only [ht_big, hjs_nn, hj_r, hjnn, hφnn])]; ring
          · rw [hy_lit, fvY_eq_half_sub, fvCoord_pathM2_role2 hr2]
            simp only [hrt, ↓reduceIte, Bool.false_eq_true]
            rw [max_eq_right (by linarith only [ht_big, hjs_nn, hj_r, hjnn, hφnn])]
        · right; right
          refine ⟨by rw [hlit, fvCoord_pathM2_role2 hr2, hpi]; simp only [hrt, ↓reduceIte],
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨i, j, k, hi, hj, hk, hr2, hrt, hpi, by simp [hr2, hrt, hpi], ?_, ?_⟩)))))))⟩
          · rw [hy_lit, fvY_eq_half_sub, fvCoord_pathM2_role2 hr2]; simp only [hrt, ↓reduceIte]
            rw [min_eq_left (by linarith only [ht_big, hjs_nn, hj_r, hjnn, hφnn])]; ring
          · rw [hy_lit, fvY_eq_half_sub, fvCoord_pathM2_role2 hr2]; simp only [hrt, ↓reduceIte]
            rw [max_eq_right (by linarith only [ht_big, hjs_nn, hj_r, hjnn, hφnn])]

end ForwardEdgeClassification

end Papers.arxiv_1908_06504
