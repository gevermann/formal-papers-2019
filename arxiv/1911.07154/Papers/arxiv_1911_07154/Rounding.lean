module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasamin Nazari, "Sparse Hopsets in
   Congested Clique", arXiv:1911.07154, https://arxiv.org/abs/1911.07154. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1911_07154.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scale-by-Scale Hopbound Recursion and Klein–Subramanian Rounding

This module formalizes Lemma `lem:rec_hopbound` (Section 3) and Lemma `lem:rounding` (Section 4)
in Yasamin Nazari, *Sparse Hopsets in Congested Clique* (`arXiv:1911.07154`,
`main.tex:169-171, 205-210`).

## Main results

* `rec_hopbound_exists_walk`: Lemma `lem:rec_hopbound` (`main.tex:169-171`), showing that hopsets
  covering distance scales up to `R` with hopbound `β` yield `(2β + 1)`-hop `(1 + ε)`-stretch
  paths for distance scale `(R, 2R]`.
* `klein_subramanian_rounding`: Lemma `lem:rounding` (`main.tex:208-210`), proving the sharp
  integer rounding bound `ŵ(π) ≤ ⌊2ℓ / ε₀⌋ + ℓ` and `w(π) ≤ η · ŵ(π) ≤ (1 + ε₀) · w(π)`.
* `rounding_literal_ceil_false_on_K3`: concrete `K₃` counterexample showing that no integer
  edge weighting satisfies the literal `⌈2ℓ / ε₀⌉` bound simultaneously with `w(π) ≤ η · ŵ(π)`
  when `ℓ = 2` and `ε₀ = 4 / 5`.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_1911_07154

universe u

/-! ### Section 3: Lemma `lem:rec_hopbound` (`main.tex:169-171`) -/

/-- Walk prefix decomposition at the last vertex within distance `R` from `u`: any walk from `u`
to `v` of length `> R` decomposes into a prefix `u ⇝ x` of weight `≤ R`, a single edge `(x, y)`,
and a suffix `y ⇝ v` of weight `< walkLength p - R`. -/
private theorem walk_split_at_threshold {V : Type u} {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {u v : V} (p : G.Walk u v) {R : ℝ}
    (hR : 0 ≤ R) (hgt : R < SimpleGraph.walkLength w p) :
    ∃ (x y : V) (p₁ : G.Walk u x) (_ : G.Adj x y) (p₂ : G.Walk y v),
      SimpleGraph.walkLength w p₁ ≤ R ∧
      R < SimpleGraph.walkLength w p₁ + w s(x, y) ∧
      SimpleGraph.walkLength w p₁ + w s(x, y) + SimpleGraph.walkLength w p₂ =
        SimpleGraph.walkLength w p := by
  induction p generalizing R with
  | nil =>
    simp only [SimpleGraph.walkLength_nil] at hgt
    linarith
  | @cons a b c hab q ih =>
    rw [SimpleGraph.walkLength_cons] at hgt
    by_cases h1 : R < w s(a, b)
    · refine ⟨a, b, SimpleGraph.Walk.nil, hab, q, ?_, ?_, ?_⟩
      · simpa only [SimpleGraph.walkLength_nil] using hR
      · simpa only [SimpleGraph.walkLength_nil, zero_add] using h1
      · simp only [SimpleGraph.walkLength_nil, zero_add, SimpleGraph.walkLength_cons]
    · push Not at h1
      have hR' : 0 ≤ R - w s(a, b) := sub_nonneg.mpr h1
      have hgt' : R - w s(a, b) < SimpleGraph.walkLength w q := by linarith
      obtain ⟨x, y, p₁, hadj, p₂, hp₁, hcross, hsum⟩ := ih hR' hgt'
      refine ⟨x, y, SimpleGraph.Walk.cons hab p₁, hadj, p₂, ?_, ?_, ?_⟩
      · rw [SimpleGraph.walkLength_cons]; linarith
      · rw [SimpleGraph.walkLength_cons]; linarith
      · rw [SimpleGraph.walkLength_cons, SimpleGraph.walkLength_cons]; linarith

/-- **Lemma `lem:rec_hopbound`** (`main.tex:169-171`, Cohen 2000 / Elkin–Neiman 2016):
Suppose `(G ⊔ H, unionWeight G H w wH)` already provides `(β, ε)`-stretch paths for all vertex
pairs with `d_G(u, v) ≤ R` (e.g. `R = 2^k`, with scales `≤ k` covered by `⋃_{i=log β}^k H^i`).
Then for every pair `(u, v)` with `d_G(u, v) ≤ 2 * R` (in particular `(2^k, 2^(k+1)]`), there is
a `(2 * β + 1)`-hop path in `G ⊔ H` of length at most `(1 + ε) · d_G(u, v)`. -/
theorem rec_hopbound_exists_walk {V : Type u} [Finite V] {G H : SimpleGraph V}
    {w wH : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    (hwH : ∀ ⦃a b : V⦄, H.Adj a b → 0 ≤ wH s(a, b))
    {β : ℕ} {ε R : ℝ} (hε : 0 ≤ ε) (hR : 0 ≤ R)
    (hprev : ∀ x y : V, graphDist G w x y ≤ ENNReal.ofReal R →
      hopDist (G ⊔ H) (unionWeight G H w wH) β x y ≤ ENNReal.ofReal (1 + ε) * graphDist G w x y)
    {u v : V} (huv : graphDist G w u v ≤ ENNReal.ofReal (2 * R)) :
    hopDist (G ⊔ H) (unionWeight G H w wH) (2 * β + 1) u v ≤
      ENNReal.ofReal (1 + ε) * graphDist G w u v := by
  by_cases hle : graphDist G w u v ≤ ENNReal.ofReal R
  · exact (hopDist_anti_hops (by omega : β ≤ 2 * β + 1) u v).trans (hprev u v hle)
  · have hreach : G.Reachable u v := by
      by_contra hnr
      rw [graphDist_eq_top_of_not_reachable hnr] at huv
      exact ENNReal.ofReal_ne_top (top_le_iff.mp huv)
    obtain ⟨p, -, hp⟩ := exists_isPath_eq_graphDist hw hreach
    have hp_nonneg : 0 ≤ SimpleGraph.walkLength w p := SimpleGraph.walkLength_nonneg w hw p
    have hgt : R < SimpleGraph.walkLength w p := by
      by_contra hnot
      push Not at hnot
      exact hle (hp ▸ ENNReal.ofReal_le_ofReal hnot)
    have hp_le : SimpleGraph.walkLength w p ≤ 2 * R := by
      rw [← hp] at huv
      exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp huv
    obtain ⟨x, y, p₁, hadj, p₂, hp₁_le, hcross, hsum⟩ := walk_split_at_threshold p hR hgt
    have hp₁_nonneg : 0 ≤ SimpleGraph.walkLength w p₁ := SimpleGraph.walkLength_nonneg w hw p₁
    have hp₂_nonneg : 0 ≤ SimpleGraph.walkLength w p₂ := SimpleGraph.walkLength_nonneg w hw p₂
    have hp₂_le : SimpleGraph.walkLength w p₂ ≤ R := by linarith
    have hux : graphDist G w u x ≤ ENNReal.ofReal R :=
      (graphDist_le_of_walk p₁).trans (ENNReal.ofReal_le_ofReal hp₁_le)
    have hyv : graphDist G w y v ≤ ENNReal.ofReal R :=
      (graphDist_le_of_walk p₂).trans (ENNReal.ofReal_le_ofReal hp₂_le)
    have hxy_adj : (G ⊔ H).Adj x y := Or.inl hadj
    have hxy_hop : hopDist (G ⊔ H) (unionWeight G H w wH) 1 x y ≤ ENNReal.ofReal (w s(x, y)) :=
      (hopDist_adj_le le_rfl hxy_adj).trans
        (ENNReal.ofReal_le_ofReal (unionWeight_le_left G H w wH hadj))
    have hwnn : ∀ ⦃a b : V⦄, (G ⊔ H).Adj a b → 0 ≤ unionWeight G H w wH s(a, b) :=
      unionWeight_nonneg hw hwH
    have h1 : hopDist (G ⊔ H) (unionWeight G H w wH) (β + 1 + β) u v ≤
        hopDist (G ⊔ H) (unionWeight G H w wH) β u x +
        hopDist (G ⊔ H) (unionWeight G H w wH) 1 x y +
        hopDist (G ⊔ H) (unionWeight G H w wH) β y v := by
      calc hopDist (G ⊔ H) (unionWeight G H w wH) (β + 1 + β) u v
          ≤ hopDist (G ⊔ H) (unionWeight G H w wH) (β + 1) u y +
            hopDist (G ⊔ H) (unionWeight G H w wH) β y v :=
            hopDist_triangle_add hwnn (β + 1) β u y v
        _ ≤ (hopDist (G ⊔ H) (unionWeight G H w wH) β u x +
              hopDist (G ⊔ H) (unionWeight G H w wH) 1 x y) +
            hopDist (G ⊔ H) (unionWeight G H w wH) β y v :=
            add_le_add (hopDist_triangle_add hwnn β 1 u x y) le_rfl
    have hhop_eq : β + 1 + β = 2 * β + 1 := by omega
    rw [hhop_eq] at h1
    have h1e_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + ε) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    calc hopDist (G ⊔ H) (unionWeight G H w wH) (2 * β + 1) u v
        ≤ hopDist (G ⊔ H) (unionWeight G H w wH) β u x +
          hopDist (G ⊔ H) (unionWeight G H w wH) 1 x y +
          hopDist (G ⊔ H) (unionWeight G H w wH) β y v := h1
      _ ≤ ENNReal.ofReal (1 + ε) * graphDist G w u x +
          ENNReal.ofReal (w s(x, y)) +
          ENNReal.ofReal (1 + ε) * graphDist G w y v :=
          add_le_add (add_le_add (hprev u x hux) hxy_hop) (hprev y v hyv)
      _ ≤ ENNReal.ofReal (1 + ε) * ENNReal.ofReal (SimpleGraph.walkLength w p₁) +
          ENNReal.ofReal (1 + ε) * ENNReal.ofReal (w s(x, y)) +
          ENNReal.ofReal (1 + ε) * ENNReal.ofReal (SimpleGraph.walkLength w p₂) := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · exact mul_le_mul_right (graphDist_le_of_walk p₁) _
          · calc ENNReal.ofReal (w s(x, y)) = 1 * ENNReal.ofReal (w s(x, y)) := (one_mul _).symm
              _ ≤ ENNReal.ofReal (1 + ε) * ENNReal.ofReal (w s(x, y)) := by gcongr
          · exact mul_le_mul_right (graphDist_le_of_walk p₂) _
      _ = ENNReal.ofReal (1 + ε) *
            (ENNReal.ofReal (SimpleGraph.walkLength w p₁) + ENNReal.ofReal (w s(x, y)) +
              ENNReal.ofReal (SimpleGraph.walkLength w p₂)) := by ring
      _ = ENNReal.ofReal (1 + ε) * graphDist G w u v := by
          rw [← ENNReal.ofReal_add hp₁_nonneg (hw hadj),
            ← ENNReal.ofReal_add (add_nonneg hp₁_nonneg (hw hadj)) hp₂_nonneg, hsum, hp]

/-! ### Section 4: Lemma `lem:rounding` (`main.tex:205-210`) & Counterexample -/

/-- Klein–Subramanian rounded integer edge weight `ŵ(e) = ⌈w(e) / η⌉` (`main.tex:205`). -/
@[expose]
noncomputable def roundedIntWeight {V : Type u} (w : Sym2 V → ℝ) (η : ℝ) (e : Sym2 V) : ℕ :=
  Nat.ceil (w e / η)

/-- Evaluation of `roundedIntWeight` as the ceiling of the scaled edge weight. -/
theorem roundedIntWeight_eq_ceil {V : Type u} (w : Sym2 V → ℝ) (η : ℝ) (e : Sym2 V) :
    roundedIntWeight w η e = Nat.ceil (w e / η) :=
  rfl

/-- Real-valued view of the Klein–Subramanian rounded weights. -/
noncomputable def roundedWeight {V : Type u} (w : Sym2 V → ℝ) (η : ℝ) (e : Sym2 V) : ℝ :=
  (roundedIntWeight w η e : ℝ)

/-- Evaluation of `roundedWeight` as the real cast of `roundedIntWeight`. -/
@[simp]
theorem roundedWeight_apply {V : Type u} (w : Sym2 V → ℝ) (η : ℝ) (e : Sym2 V) :
    roundedWeight w η e = (roundedIntWeight w η e : ℝ) := by
  rfl

/-- Every positively weighted edge rounds to an integer weight at least `1`. -/
theorem roundedIntWeight_pos {V : Type u} {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b)) {η : ℝ} (hη : 0 < η)
    ⦃a b : V⦄ (hab : G.Adj a b) : 1 ≤ roundedIntWeight w η s(a, b) :=
  Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos (hw hab) hη)).ne'

/-- Real-valued rounded weights are unit lower-bounded whenever original weights are positive. -/
theorem roundedWeight_isUnitLowerBounded {V : Type u} {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b)) {η : ℝ} (hη : 0 < η) :
    IsUnitLowerBounded G (roundedWeight w η) := by
  intro a b hab
  simp only [roundedWeight]
  exact_mod_cast roundedIntWeight_pos hw hη hab

/-- General lower and upper bounds on rounded walk lengths for any walk of at most `ℓ` hops. -/
theorem walkLength_rounded_bounds {V : Type u} {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) {η : ℝ} (hη : 0 < η)
    {u v : V} (p : G.Walk u v) :
    SimpleGraph.walkLength w p ≤ η * SimpleGraph.walkLength (roundedWeight w η) p ∧
    η * SimpleGraph.walkLength (roundedWeight w η) p ≤
      SimpleGraph.walkLength w p + (p.length : ℝ) * η := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    simp only [SimpleGraph.walkLength_cons, SimpleGraph.Walk.length_cons, Nat.cast_add,
      Nat.cast_one]
    have hceil_ge : w s(a, b) / η ≤ roundedWeight w η s(a, b) := Nat.le_ceil _
    have hceil_lt : roundedWeight w η s(a, b) < w s(a, b) / η + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (hw hab) hη.le)
    have hmul_ge : w s(a, b) ≤ η * roundedWeight w η s(a, b) := by
      have := mul_le_mul_of_nonneg_left hceil_ge hη.le
      rwa [mul_div_cancel₀ _ hη.ne'] at this
    have hmul_le : η * roundedWeight w η s(a, b) ≤ w s(a, b) + η := by
      have := mul_le_mul_of_nonneg_left hceil_lt.le hη.le
      rw [mul_add, mul_div_cancel₀ _ hη.ne', mul_one] at this
      exact this
    constructor <;> linarith [ih.1, ih.2]

/-- **Lemma `lem:rounding` (sharp repaired form)** (`main.tex:208-210`, Klein–Subramanian 1997):
With `η = ε₀ R / ℓ` and integer edge weights `ŵ(e) = ⌈w(e) / η⌉ ≥ 1`, every walk `π` with at most
`ℓ` hops and `R ≤ w(π) ≤ 2 R` satisfies:
1. `ŵ(π) ≤ ⌊2 ℓ / ε₀⌋ + ℓ` (sharply repairing the source's `⌈2 ℓ / ε₀⌉`, which omits the `+ ℓ`
   rounding term; see `rounding_literal_ceil_false_on_K3`), and
2. `w(π) ≤ η · ŵ(π) ≤ (1 + ε₀) · w(π)` (fixing the typo `1 + ε` for `1 + ε₀` in `main.tex:209`). -/
theorem klein_subramanian_rounding {V : Type u} {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b)) {R ε₀ : ℝ} {ℓ : ℕ}
    (hR : 0 < R) (hε₀ : 0 < ε₀) (hℓ : 0 < ℓ) :
    let η := ε₀ * R / (ℓ : ℝ)
    IsUnitLowerBounded G (roundedWeight w η) ∧
    ∀ ⦃u v : V⦄ (p : G.Walk u v), p.length ≤ ℓ →
      R ≤ SimpleGraph.walkLength w p → SimpleGraph.walkLength w p ≤ 2 * R →
      SimpleGraph.walkLength (roundedWeight w η) p ≤ (Nat.floor (2 * (ℓ : ℝ) / ε₀) + ℓ : ℝ) ∧
      SimpleGraph.walkLength w p ≤ η * SimpleGraph.walkLength (roundedWeight w η) p ∧
      η * SimpleGraph.walkLength (roundedWeight w η) p ≤ (1 + ε₀) * SimpleGraph.walkLength w p := by
  intro η
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hη : 0 < η := div_pos (mul_pos hε₀ hR) hℓR
  refine ⟨roundedWeight_isUnitLowerBounded hw hη, fun u v p hplen hlo hhi ↦ ?_⟩
  have hw0 : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b) := fun a b h ↦ (hw h).le
  obtain ⟨hlow, hupp⟩ := walkLength_rounded_bounds hw0 hη p
  have hplenR : (p.length : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr hplen
  have hηmul : (p.length : ℝ) * η ≤ ε₀ * R := by
    calc (p.length : ℝ) * η ≤ (ℓ : ℝ) * (ε₀ * R / (ℓ : ℝ)) :=
          mul_le_mul_of_nonneg_right hplenR hη.le
      _ = ε₀ * R := mul_div_cancel₀ _ hℓR.ne'
  have hstretch : η * SimpleGraph.walkLength (roundedWeight w η) p ≤
      (1 + ε₀) * SimpleGraph.walkLength w p := by
    have : ε₀ * R ≤ ε₀ * SimpleGraph.walkLength w p := mul_le_mul_of_nonneg_left hlo hε₀.le
    linarith
  have hnat : ∃ k : ℕ, SimpleGraph.walkLength (roundedWeight w η) p = (k : ℝ) := by
    clear hplen hlo hhi hlow hupp hplenR hηmul hstretch
    induction p with
    | nil => exact ⟨0, by simp⟩
    | @cons a b _ _ q ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨roundedIntWeight w η s(a, b) + k, by
        simp only [SimpleGraph.walkLength_cons, roundedWeight, hk, Nat.cast_add]⟩
  obtain ⟨k, hk⟩ := hnat
  have hk_real : (k : ℝ) ≤ 2 * (ℓ : ℝ) / ε₀ + (ℓ : ℝ) := by
    have hmul : η * (k : ℝ) ≤ 2 * R + (ℓ : ℝ) * η := by
      rw [← hk]
      have : (p.length : ℝ) * η ≤ (ℓ : ℝ) * η := mul_le_mul_of_nonneg_right hplenR hη.le
      linarith
    have h1 : (k : ℝ) ≤ (2 * R + (ℓ : ℝ) * η) / η := (le_div_iff₀ hη).mpr (by linarith)
    have h2 : (2 * R + (ℓ : ℝ) * η) / η = 2 * (ℓ : ℝ) / ε₀ + (ℓ : ℝ) := by
      have hne1 : η ≠ 0 := hη.ne'
      have hne2 : ε₀ ≠ 0 := hε₀.ne'
      have hne3 : R ≠ 0 := hR.ne'
      have hne4 : (ℓ : ℝ) ≠ 0 := hℓR.ne'
      dsimp only [η] at hne1 ⊢
      field_simp
    linarith
  have hk_nat : k ≤ Nat.floor (2 * (ℓ : ℝ) / ε₀) + ℓ := by
    have hsub : ((k - ℓ : ℕ) : ℝ) ≤ 2 * (ℓ : ℝ) / ε₀ := by
      by_cases hkl : ℓ ≤ k
      · rw [Nat.cast_sub hkl]; linarith
      · have : k - ℓ = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hkl)
        rw [this, Nat.cast_zero]
        positivity
    have := Nat.le_floor hsub
    omega
  refine ⟨?_, hlow, hstretch⟩
  rw [hk]
  exact_mod_cast hk_nat

/-- **Case 1 Formalization Note counterexample (`main.tex:208-210`)**:
On the complete triangle `K₃` with uniform edge weights `w(e) = R > 0`, `ℓ = 2`, and `ε₀ = 4/5`
(so `η = 2 R / 5` and `⌈2 ℓ / ε₀⌉ = 5`), **no** integer edge weighting `ŵ : Sym2 (Fin 3) → ℕ`
can simultaneously satisfy `w(π) ≤ η · ŵ(π)` and `ŵ(π) ≤ ⌈2 ℓ / ε₀⌉` for every `≤ 2`-hop path
`π` with `R ≤ w(π) ≤ 2 R`. Every 2-edge path forces `ŵ(e₁) + ŵ(e₂) = 5`, yielding
`2 (ŵ(0,1) + ŵ(1,2) + ŵ(2,0)) = 15`, impossible in `ℕ`. -/
theorem rounding_literal_ceil_false_on_K3 {R : ℝ} (hR : 0 < R) :
    let G : SimpleGraph (Fin 3) := ⊤
    let w : Sym2 (Fin 3) → ℝ := fun _ ↦ R
    let ℓ : ℕ := 2
    let ε₀ : ℝ := 4 / 5
    let η : ℝ := ε₀ * R / (ℓ : ℝ)
    ¬ ∃ wHat : Sym2 (Fin 3) → ℕ,
        ∀ (u v : Fin 3) (p : G.Walk u v), p.length ≤ ℓ →
          R ≤ SimpleGraph.walkLength w p → SimpleGraph.walkLength w p ≤ 2 * R →
          SimpleGraph.walkLength (fun e ↦ (wHat e : ℝ)) p ≤ (Nat.ceil (2 * (ℓ : ℝ) / ε₀) : ℝ) ∧
          SimpleGraph.walkLength w p ≤ η * SimpleGraph.walkLength (fun e ↦ (wHat e : ℝ)) p := by
  intro G w ℓ ε₀ η ⟨wHat, h⟩
  have hceil : Nat.ceil (2 * (ℓ : ℝ) / ε₀) = 5 := by
    have : 2 * (ℓ : ℝ) / ε₀ = (5 : ℕ) := by norm_num [ℓ, ε₀]
    rw [this, Nat.ceil_natCast]
  have hη : η = 2 * R / 5 := by dsimp [η, ℓ, ε₀]; ring
  have hpair : ∀ (a b c : Fin 3), a ≠ b → b ≠ c → wHat s(a, b) + wHat s(b, c) = 5 := by
    intro a b c hab hbc
    let p : G.Walk a c := SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc SimpleGraph.Walk.nil)
    have hlen : p.length ≤ ℓ := by simp [p, ℓ]
    have hwp : SimpleGraph.walkLength w p = 2 * R := by
      simp only [p, SimpleGraph.walkLength_cons, SimpleGraph.walkLength_nil, w]; ring
    obtain ⟨hhi, hlo⟩ := h a c p hlen (by linarith) (by linarith)
    simp only [p, SimpleGraph.walkLength_cons, SimpleGraph.walkLength_nil, add_zero, hceil, hwp,
      hη] at hhi hlo
    have hle5 : wHat s(a, b) + wHat s(b, c) ≤ 5 := by exact_mod_cast hhi
    have hge5 : (5 : ℝ) ≤ (wHat s(a, b) : ℝ) + (wHat s(b, c) : ℝ) := by
      have hdiv : 2 * R / 5 * 5 = 2 * R := by ring
      nlinarith
    have hge5n : 5 ≤ wHat s(a, b) + wHat s(b, c) := by exact_mod_cast hge5
    omega
  have h012 := hpair 0 1 2 (by decide) (by decide)
  have h120 := hpair 1 2 0 (by decide) (by decide)
  have h201 := hpair 2 0 1 (by decide) (by decide)
  rw [Sym2.eq_swap (a := (2 : Fin 3)) (b := (0 : Fin 3))] at h120 h201
  omega

end Papers.arxiv_1911_07154
