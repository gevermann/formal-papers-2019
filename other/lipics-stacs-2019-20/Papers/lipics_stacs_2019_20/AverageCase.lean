module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Cook and Turlough Neary,
   "Average-Case Completeness in Tag Systems", lipics-stacs-2019-20, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2019.20. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2019_20.TagSystemNP
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import CslibFrontier.Computability.Complexity.Classes.AverageCase.BoundedHalting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Average-Case Completeness of Bounded Halting for Nondeterministic 2-Tag Systems

This module formalizes:
- Definitions 3–10 (average polynomial functions, average polynomial time, Ptime reductions,
  dilations, nonrare dilations, Ptime randomized reductions, and the distributional bounded
  halting problems for binary NTMs and nondeterministic 2-tag systems);
- **Theorem 13** (`theorem13_tag2_average_case_complete`): the distributional bounded halting
  problem for nondeterministic 2-tag systems is complete for average-case NP under Ptime
  randomized reductions;
- Joint non-vacuity witnesses on concrete intended-domain objects.
-/

public section

namespace Papers.lipics_stacs_2019_20

open scoped ENNReal
open Turing.MultiTapeTM Cslib.Complexity

/-! ## 1. Definitions 3–10: Distributional Complexity & Bounded Halting Problems -/

/-- A distributional problem `(D, μ)` in the Cook–Neary framework: a domain `D ⊆ {0, 1}*` of
valid instances, a decision language `L_D ⊆ D`, and an unnormalized weight function
`μ : {0, 1}* → ℝ≥0∞` vanishing outside `D`. -/
structure CNDistProblem where
  /-- Set of valid encoded instances. -/
  domain : Set (List Bool)
  /-- Decision language of positive instances. -/
  lang : Set (List Bool)
  /-- Instance weight / probability mass `μ(w)`. -/
  weight : List Bool → ℝ≥0∞
  /-- Weight vanishes outside the instance domain. -/
  weight_zero_of_not_mem : ∀ w, w ∉ domain → weight w = 0

/-- Embed any `Cslib.Complexity.DistProblem` (with length-indexed ensemble `P.ens`) into a
`CNDistProblem` via the standard `(|x| + 1)^{-2} · D_{|x|}(x)` weighting. -/
noncomputable def ofDistProblem (P : DistProblem) : CNDistProblem where
  domain := Set.univ
  lang := P.lang
  weight x := ((x.length + 1 : ℕ) : ℝ≥0∞)⁻¹ ^ 2 * P.ens.dist x.length x
  weight_zero_of_not_mem _ h := absurd (Set.mem_univ _) h

/-- **Definition 3 (Average polynomial function)**: `f : {0, 1}* → ℝ≥0∞` is polynomial on average
with respect to a length-indexed distribution `μ` if there exist `ε > 0` and finite `C` such that
`∑_{|w| = n} μ_n(w) · (f w)^ε ≤ C · (n + 1)` for all `n`. -/
def IsAvgPolyFunc (μ : ℕ → List Bool → ℝ≥0∞) (f : List Bool → ℝ≥0∞) : Prop :=
  ∃ (ε : ℝ) (C : ℝ≥0∞), 0 < ε ∧ C ≠ ⊤ ∧
    ∀ n : ℕ, ∑ w ∈ wordsOfLen n, μ n w * (f w) ^ ε ≤ C * ((n + 1 : ℕ) : ℝ≥0∞)

/-- **Definition 4 (Average polynomial time)**: an algorithm with running time `runtime` runs in
average polynomial time with respect to `μ` if `runtime` is bounded by an average polynomial
function with respect to `μ`. -/
def IsAvgPolyTime (μ : ℕ → List Bool → ℝ≥0∞) (runtime : List Bool → ℕ) : Prop :=
  ∃ f : List Bool → ℝ≥0∞, IsAvgPolyFunc μ f ∧ ∀ w, (runtime w : ℝ≥0∞) ≤ f w

/-- **Definition 5 (Ptime reduction between distributional problems)**: a polynomial-time
computable map `g` preserving domain and membership, and satisfying the domination condition
`∑_{g(w) = y} μ(w) ≤ p(|y|) · μ'(y)`. -/
structure PtimeDistReduction (D D' : CNDistProblem) where
  /-- Reduction function `g`. -/
  g : List Bool → List Bool
  /-- Domination polynomial `p`. -/
  p : Polynomial ℕ
  /-- `g` is computable in polynomial time. -/
  polyTime : ComputableInPolyTime g encBits encBits
  /-- `g` maps instances of `D` to instances of `D'`. -/
  maps_domain : ∀ w ∈ D.domain, g w ∈ D'.domain
  /-- Condition 1: `g(w) ∈ L_{D'} ↔ w ∈ L_D` for all `w ∈ D`. -/
  correct : ∀ w ∈ D.domain, g w ∈ D'.lang ↔ w ∈ D.lang
  /-- Condition 2 (domination): `∑_{g(w) = y} μ(w) ≤ p(|y|) · μ'(y)`. -/
  dominates : ∀ y ∈ D'.domain,
    (∑' w : {w : List Bool // w ∈ D.domain ∧ g w = y}, D.weight w.1) ≤
      ((p.eval y.length : ℕ) : ℝ≥0∞) * D'.weight y

/-- **Definition 6 (Dilation of a distributional problem)**: maps each `w ∈ D` to
`{pf2 w s | s ∈ S w}` for a nonempty finite set `S w` of binary padding words. -/
structure Dilation (D : CNDistProblem) where
  /-- Finite set of allowed padding strings for each instance. -/
  S : List Bool → Finset (List Bool)
  /-- Nonemptiness on valid instances. -/
  nonempty : ∀ w ∈ D.domain, (S w).Nonempty

/-- Normalization denominator `∑_{s ∈ S_w} 2^{-|s|}` in Definitions 6–7. -/
noncomputable def Dilation.padSum {D : CNDistProblem} (Δ : Dilation D) (w : List Bool) : ℝ≥0∞ :=
  ∑ s ∈ Δ.S w, ((2 : ℝ≥0∞) ^ s.length)⁻¹

/-- **Equation (2)**: rarity function `R_Δ(w) = (∑_{s ∈ S_w} 2^{-|s|})⁻¹`. -/
noncomputable def Dilation.rarity {D : CNDistProblem} (Δ : Dilation D) (w : List Bool) : ℝ≥0∞ :=
  (Δ.padSum w)⁻¹

/-- The dilated distributional problem `(D_Δ, μ_Δ)` associated with a dilation `Δ`
(Definition 6). -/
noncomputable def Dilation.problem {D : CNDistProblem} (Δ : Dilation D) : CNDistProblem where
  domain := {u | ∃ w ∈ D.domain, ∃ s ∈ Δ.S w, u = pf2 w s}
  lang := {u | ∃ w ∈ D.domain, ∃ s ∈ Δ.S w, u = pf2 w s ∧ w ∈ D.lang}
  weight u := by
    classical
    exact
      let p := unpf2 u
      if p.1 ∈ D.domain ∧ p.2 ∈ Δ.S p.1 ∧ u = pf2 p.1 p.2 then
        D.weight p.1 * ((2 : ℝ≥0∞) ^ p.2.length)⁻¹ * Δ.rarity p.1
      else 0
  weight_zero_of_not_mem u hu := by
    classical
    simp only [Set.mem_ofPred_eq, not_exists, not_and] at hu
    dsimp only
    split_ifs with h
    · exact absurd h.2.2 (hu (unpf2 u).1 h.1 (unpf2 u).2 h.2.1)
    · rfl

theorem Dilation.weight_pf2 {D : CNDistProblem} (Δ : Dilation D)
    {w s : List Bool} (hw : w ∈ D.domain) (hs : s ∈ Δ.S w) :
    Δ.problem.weight (pf2 w s) = D.weight w * ((2 : ℝ≥0∞) ^ s.length)⁻¹ * Δ.rarity w := by
  classical
  simp only [Dilation.problem, unpf2_pf2, hw, hs, and_self, ↓reduceIte]

/-- A dilation is a **Ptime dilation** if the padding set `S_w = {0, 1}^{padLen w}` is sampled
by flipping a polynomial-time computable unary number `padLen w` of uniform random bits. -/
def Dilation.IsPtimeDilation {D : CNDistProblem} (Δ : Dilation D) : Prop :=
  ∃ padLen : List Bool → ℕ,
    ComputableInPolyTime padLen encBits encUnary ∧
    ∀ w ∈ D.domain, Δ.S w = wordsOfLen (padLen w)

/-- **Definition 7 (Nonrare dilation)**: `R_Δ` is polynomial on average with respect to `μ`. -/
def Dilation.IsNonrare {D : CNDistProblem} (Δ : Dilation D)
    (μ : ℕ → List Bool → ℝ≥0∞) : Prop :=
  IsAvgPolyFunc μ Δ.rarity

/-- **Definition 8 (Ptime randomized reduction between distributional problems)**: `(D, μ)`
randomly reduces to `(D', μ')` if `D` has a nonrare Ptime dilation `Δ` whose dilated problem
`Δ.problem` Ptime reduces to `D'`. -/
structure PtimeRandReduction (D D' : CNDistProblem) (μ : ℕ → List Bool → ℝ≥0∞) where
  /-- Underlying dilation `Δ`. -/
  Δ : Dilation D
  /-- `Δ` is a Ptime dilation. -/
  ptimeDilation : Δ.IsPtimeDilation
  /-- `Δ` is nonrare (Definition 7). -/
  nonrare : Δ.IsNonrare μ
  /-- Deterministic Ptime reduction from `Δ.problem` to `D'` (Definition 5). -/
  reduction : PtimeDistReduction Δ.problem D'

/-- Standard Cook–Neary distributional weight
`μ(⟨i⟩, w, t) = 2^{-(|\langle i\rangle| + |w|)} · |\langle i\rangle|^{-2} · |w|^{-2} · t^{-2}`
used in Definitions 9 and 10. -/
noncomputable def tupleWeight (iBits w : List Bool) (t : ℕ) : ℝ≥0∞ :=
  ((2 : ℝ≥0∞) ^ (iBits.length + w.length))⁻¹ *
    ((iBits.length : ℝ≥0∞) ^ 2)⁻¹ *
    ((w.length : ℝ≥0∞) ^ 2)⁻¹ *
    ((t : ℝ≥0∞) ^ 2)⁻¹

/-- **Definition 9 (Distributional bounded halting problem for nondeterministic binary Turing
machines)**. -/
noncomputable def ntmBoundedHalting : CNDistProblem where
  domain := {y | isValidHaltingTuple y}
  lang := {y | isValidHaltingTuple y ∧
    let t := unpf3 y
    (decodeFinBinaryNTM t.1).HaltsWithin t.2.1 t.2.2.length}
  weight y :=
    let t := unpf3 y
    if isValidHaltingTupleBool y then tupleWeight t.1 t.2.1 t.2.2.length else 0
  weight_zero_of_not_mem y hy := by
    simp only [Set.mem_ofPred_eq] at hy
    have hf : isValidHaltingTupleBool y = false :=
      Bool.eq_false_iff.mpr (fun ht => hy ((isValidHaltingTupleBool_eq_true y).mp ht))
    simp [hf]

/-- **Definition 10 (Distributional bounded halting problem for nondeterministic 2-tag
systems)**. -/
noncomputable def tag2BoundedHalting : CNDistProblem where
  domain := {y | isValidHaltingTuple y}
  lang := {y | isValidHaltingTuple y ∧
    let t := unpf3 y
    (decodeFinTagSystem2 t.1).toTagSystem2.HaltsWithin t.2.2.length (t.2.1.map Bool.toNat)}
  weight y :=
    let t := unpf3 y
    if isValidHaltingTupleBool y then tupleWeight t.1 t.2.1 t.2.2.length else 0
  weight_zero_of_not_mem y hy := by
    simp only [Set.mem_ofPred_eq] at hy
    have hf : isValidHaltingTupleBool y = false :=
      Bool.eq_false_iff.mpr (fun ht => hy ((isValidHaltingTupleBool_eq_true y).mp ht))
    simp [hf]

theorem tag2BoundedHalting_weight_pf3 {iBits w : List Bool} {t : ℕ}
    (hi : 1 ≤ iBits.length) (hw : 1 ≤ w.length) (ht : 1 ≤ t) :
    tag2BoundedHalting.weight (pf3 iBits w (List.replicate t true)) = tupleWeight iBits w t := by
  have hv : isValidHaltingTupleBool (pf3 iBits w (List.replicate t true)) = true :=
    (isValidHaltingTupleBool_eq_true _).mpr (isValidHaltingTuple_pf3 hi hw ht)
  simp [tag2BoundedHalting, hv, unpf3_pf3]

/-- `tag2BoundedHalting.lang` belongs to `Cslib.Complexity.NP encBits`. -/
theorem tag2BoundedHalting_mem_NP :
    tag2BoundedHalting.lang ∈ Cslib.Complexity.NP encBits :=
  tag2BoundedHaltingLang_mem_NP

/-! ## 2. Helper Lemmas for Theorem 13 -/

private theorem poly_eval_polyTime (B : Polynomial ℕ) :
    ComputableInPolyTime (fun n => B.eval n) encUnary encUnary := by
  induction B using Polynomial.induction_on' with
  | add p q hp hq =>
    have h := ComputableInPolyTime.unary_add.comp (hp.prod hq)
    have heq : (fun n => (p + q).eval n) = (fun r : ℕ × ℕ => r.1 + r.2) ∘
        fun n => (p.eval n, q.eval n) := by funext n; simp
    rw [heq]; exact h
  | monomial k a =>
    induction k with
    | zero =>
      have heq : (fun n => (Polynomial.monomial 0 a).eval n) = fun _ => a := by
        funext n; simp
      rw [heq]; exact .const a
    | succ k ih =>
      have h := ComputableInPolyTime.unary_mul.comp (ih.prod .id')
      have heq : (fun n => (Polynomial.monomial (k + 1) a).eval n) =
          (fun r : ℕ × ℕ => r.1 * r.2) ∘ fun n => ((Polynomial.monomial k a).eval n, n) := by
        funext n; simp [pow_succ, mul_assoc]
      rw [heq]; exact h

private theorem clog2_le (n : ℕ) : Nat.clog 2 n ≤ n :=
  (Nat.clog_le_iff_le_pow (by omega)).mpr (le_of_lt Nat.lt_two_pow_self)

private theorem poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)

private theorem conciseEncodeBits_injective_on_len {w₁ w₂ s₁ s₂ : List Bool}
    (h1 : s₁.length = totalL w₁.length) (h2 : s₂.length = totalL w₂.length)
    (heq : conciseEncodeBits w₁ s₁ = conciseEncodeBits w₂ s₂) :
    w₁ = w₂ ∧ s₁ = s₂ := by
  have hunzip : ∀ (u₁ s₁ u₂ s₂ : List Bool),
      u₁.length = s₁.length → u₂.length = s₂.length →
      (u₁.zip s₁).flatMap (fun p => [p.1, p.2]) =
        (u₂.zip s₂).flatMap (fun p => [p.1, p.2]) →
      u₁ = u₂ ∧ s₁ = s₂ := by
    intro u₁
    induction u₁ with
    | nil =>
      intro s₁ u₂ s₂ hl1 hl2 h
      cases s₁ with
      | cons _ _ => simp at hl1
      | nil =>
        cases u₂ with
        | nil =>
          cases s₂ with
          | nil => exact ⟨rfl, rfl⟩
          | cons _ _ => simp at hl2
        | cons _ _ =>
          cases s₂ with
          | nil => simp at hl2
          | cons _ _ => simp at h
    | cons a u₁ ih =>
      intro s₁ u₂ s₂ hl1 hl2 h
      cases s₁ with
      | nil => simp at hl1
      | cons b s₁ =>
        cases u₂ with
        | nil =>
          cases s₂ with
          | nil => simp at h
          | cons _ _ => simp at hl2
        | cons a' u₂ =>
          cases s₂ with
          | nil => simp at hl2
          | cons b' s₂ =>
            simp only [List.zip_cons_cons, List.flatMap_cons, List.cons_append,
              List.nil_append] at h
            have ⟨ha, h'⟩ := List.cons.inj h
            have ⟨hb, h''⟩ := List.cons.inj h'
            subst ha; subst hb
            obtain ⟨hu, hs⟩ := ih s₁ u₂ s₂ (by simpa using hl1) (by simpa using hl2) h''
            exact ⟨by rw [hu], by rw [hs]⟩
  have hlen1 : (encodeBitsU w₁).length = s₁.length := by rw [length_encodeBitsU, h1]
  have hlen2 : (encodeBitsU w₂).length = s₂.length := by rw [length_encodeBitsU, h2]
  obtain ⟨hu_eq, hs_eq⟩ := hunzip _ _ _ _ hlen1 hlen2 heq
  have hL_eq : totalL w₁.length = totalL w₂.length := by
    have := congrArg List.length hu_eq
    rwa [length_encodeBitsU, length_encodeBitsU] at this
  have hwn_eq : w₁.length = w₂.length := by
    by_contra hne
    have hmono : ∀ a b, a < b → totalL a < totalL b := by
      intro a b hab
      simp only [totalL_val, padK_val]
      have hclog : ceilLog2 a ≤ ceilLog2 b := Nat.clog_mono_right 2 (le_of_lt hab)
      have hpad : ceilLog2 a + extraC a ≤ ceilLog2 b + extraC b := by
        simp only [extraC_val]
        by_cases hlt : ceilLog2 a < ceilLog2 b
        · split_ifs <;> omega
        · have heqc : ceilLog2 a = ceilLog2 b := by omega
          rw [heqc]
          split_ifs with h1 h2
          · omega
          · exfalso; omega
          · omega
          · omega
      omega
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd hL_eq (ne_of_lt (hmono _ _ h))
    · exact absurd hL_eq.symm (ne_of_lt (hmono _ _ h))
  have hw_eq : w₁ = w₂ := by
    by_cases hw0 : w₁.length = 0
    · have h1nil : w₁ = [] := List.eq_nil_of_length_eq_zero hw0
      have h2nil : w₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact h1nil.trans h2nil.symm
    · have h1' := filter_nonExtra_encodeBitsU (w := w₁) (by omega)
      have h2' := filter_nonExtra_encodeBitsU (w := w₂) (by omega)
      have hK_eq : padK w₁.length = padK w₂.length := by rw [hwn_eq]
      rw [← h1', ← h2', hu_eq, hL_eq, hK_eq]
  exact ⟨hw_eq, hs_eq⟩

private theorem tsum_singleton_le {α : Type*} {p : α → Prop} {f : α → ℝ≥0∞} {a : α}
    (huniq : ∀ x : Subtype p, x.1 = a) :
    (∑' x : Subtype p, f x.1) ≤ f a := by
  by_cases hne : ∃ x : Subtype p, True
  · obtain ⟨x0, _⟩ := hne
    rw [tsum_eq_single x0 (fun x hx => absurd (Subtype.ext ((huniq x).trans (huniq x0).symm)) hx),
      huniq x0]
  · have hempty : IsEmpty (Subtype p) := ⟨fun x => hne ⟨x, trivial⟩⟩
    rw [tsum_empty]
    exact bot_le

/-! ## 3. Theorem 13: Average-Case Completeness of Nondeterministic 2-Tag Systems -/

/-- **Theorem 13 (Cook–Neary)**: The distributional bounded halting problem for nondeterministic
2-tag systems (`tag2BoundedHalting`, Definition 10) is complete for average-case NP under
polynomial-time randomized reductions (Definition 8):
1. `tag2BoundedHalting.lang ∈ Cslib.Complexity.NP encBits`, and
2. Every distributional problem `P ∈ Cslib.Complexity.DistNP` has a nonrare Ptime randomized
   reduction from `ofDistProblem P` to `tag2BoundedHalting`. -/
theorem theorem13_tag2_average_case_complete :
    tag2BoundedHalting.lang ∈ Cslib.Complexity.NP encBits ∧
    ∀ P : DistProblem, P ∈ DistNP →
      Nonempty (PtimeRandReduction (ofDistProblem P) tag2BoundedHalting
        (fun n w => P.ens.dist n w)) := by
  refine ⟨tag2BoundedHalting_mem_NP, fun P hP => ?_⟩
  obtain ⟨M, l, w_enc, B, hM_lg, hl_eq, hB_ge, hcorr, hlen_pos, hlen_le, hinj, hw_poly, hdom⟩ :=
    gurevich_longevity_guard_reduction hP
  obtain ⟨jBits, hj_pos, hj_sim⟩ := exists_finTagEncoding_combined M
  -- Step 1: Nonrare Ptime dilation Δ with padding length `totalL (w_enc v).length`
  let padLen (v : List Bool) : ℕ := totalL (w_enc v).length
  let Δ : Dilation (ofDistProblem P) :=
    { S := fun v => wordsOfLen (padLen v)
      nonempty := fun v _ => wordsOfLen_nonempty (padLen v) }
  have hpadLen_poly : ComputableInPolyTime padLen encBits encUnary := by
    have h := totalL_polyTime.comp (ComputableInPolyTime.length_bits.comp hw_poly)
    have heq : (totalL ∘ List.length ∘ w_enc) = padLen := by
      funext v; simp only [padLen, Function.comp_apply]
    rw [← heq]; exact h
  have hΔ_ptime : Δ.IsPtimeDilation := ⟨padLen, hpadLen_poly, fun _ _ => rfl⟩
  have hΔ_padSum : ∀ v, Δ.padSum v = 1 := by
    intro v
    unfold Dilation.padSum
    have hterm : ∀ s ∈ wordsOfLen (padLen v),
        ((2 : ℝ≥0∞) ^ s.length)⁻¹ = ((2 : ℝ≥0∞) ^ padLen v)⁻¹ := by
      intro s hs; rw [mem_wordsOfLen.mp hs]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_wordsOfLen, nsmul_eq_mul]
    have hpow : ((2 ^ padLen v : ℕ) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ padLen v := by norm_cast
    rw [hpow]
    exact ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top (by simp))
  have hΔ_rarity : ∀ v, Δ.rarity v = 1 := fun v => by simp [Dilation.rarity, hΔ_padSum v]
  have hΔ_nonrare : Δ.IsNonrare (fun n w => P.ens.dist n w) := by
    refine ⟨1, 1, zero_lt_one, by simp, fun n => ?_⟩
    have hsum_le : ∑ w ∈ wordsOfLen n, P.ens.dist n w ≤ 1 := by
      have h1 : ∑ w ∈ wordsOfLen n, P.ens.dist n w ≤ ∑' w, P.ens.dist n w :=
        sum_le_tsum (wordsOfLen n)
      simpa [(P.ens.dist n).tsum_coe] using h1
    have hrew : ∑ w ∈ wordsOfLen n, P.ens.dist n w * (Δ.rarity w) ^ (1 : ℝ) =
        ∑ w ∈ wordsOfLen n, P.ens.dist n w := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hΔ_rarity w, ENNReal.rpow_one, mul_one]
    rw [hrew, one_mul]
    exact hsum_le.trans (by exact_mod_cast (by omega : 1 ≤ n + 1))
  -- Step 2: Reduction `g'` from `Δ.problem` to `tag2BoundedHalting` (Equation (19))
  let tFun (v : List Bool) : ℕ := combBound M.numStates (w_enc v).length (B.eval v.length)
  let g' (u : List Bool) : List Bool :=
    let p := unpf2 u
    pf3 jBits (conciseEncodeBits (w_enc p.1) p.2) (List.replicate (tFun p.1) true)
  have htFun_poly : ComputableInPolyTime tFun encBits encUnary := by
    have h := (combBound_polyTime M.numStates).comp
      ((ComputableInPolyTime.length_bits.comp hw_poly).prod
        ((poly_eval_polyTime B).comp ComputableInPolyTime.length_bits))
    have heq : ((fun p : ℕ × ℕ => combBound M.numStates p.1 p.2) ∘
        fun v => ((List.length ∘ w_enc) v, (B.eval ∘ List.length) v)) = tFun := by
      funext v; simp only [tFun, Function.comp_apply]
    rw [← heq]; exact h
  have hg'_poly : ComputableInPolyTime g' encBits encBits := by
    have hu := unpf2_polyTime
    have hv := (ComputableInPolyTime.fst encBits encBits).comp hu
    have hs := (ComputableInPolyTime.snd encBits encBits).comp hu
    have hconc := conciseEncodeBits_polyTime.comp ((hw_poly.comp hv).prod hs)
    have ht1 := (ComputableInPolyTime.bitsReplicate true).comp (htFun_poly.comp hv)
    have h := pf3_polyTime.comp ((ComputableInPolyTime.const jBits).prod (hconc.prod ht1))
    have heq : ((fun p : List Bool × List Bool × List Bool => pf3 p.1 p.2.1 p.2.2) ∘
        fun u => (jBits,
          ((fun p : List Bool × List Bool => conciseEncodeBits p.1 p.2) ∘
              fun u => ((w_enc ∘ Prod.fst ∘ unpf2) u, (Prod.snd ∘ unpf2) u)) u,
          ((fun n => List.replicate n true) ∘ tFun ∘ Prod.fst ∘ unpf2) u)) = g' := by
      funext u; simp only [g', Function.comp_apply]
    rw [← heq]; exact h
  have htFun_pos : ∀ v, 1 ≤ tFun v := by
    intro v
    have h1 := hlen_pos v
    have hL : 1 ≤ totalL (w_enc v).length := by simp [totalL_val]; omega
    have hprod : 1 ≤ 30 * totalL (w_enc v).length * (padK (w_enc v).length + 1) :=
      Nat.mul_pos (by omega) (Nat.succ_pos _)
    dsimp only [tFun]; rw [combBound_val]
    omega
  have hv_le_tFun : ∀ v, v.length ≤ tFun v := by
    intro v
    have hB := hB_ge v
    have htm : B.eval v.length ≤
        tmSimBound M.numStates (w_enc v).length (padK (w_enc v).length) (B.eval v.length) := by
      rw [tmSimBound_val]
      have h1 : B.eval v.length ≤
          B.eval v.length * ((4 * M.numStates + 45) *
            (2 ^ (padK (w_enc v).length + 1) + 2 * ((w_enc v).length + B.eval v.length + 1) + 4) *
            (Nat.clog 2 (2 ^ (padK (w_enc v).length + 1) +
              2 * ((w_enc v).length + B.eval v.length + 1) + 1) + 4) + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    dsimp only [tFun]; rw [combBound_val]
    omega
  have hconc_len : ∀ v s, s.length = padLen v →
      (conciseEncodeBits (w_enc v) s).length = 2 * padLen v :=
    fun _ _ hs => length_conciseEncodeBits hs
  have hconc_pos : ∀ v s, s.length = padLen v → 1 ≤ (conciseEncodeBits (w_enc v) s).length := by
    intro v s hs
    rw [hconc_len v s hs]
    have := hlen_pos v
    simp [padLen, totalL_val]; omega
  -- Step 3: Domain preservation & correctness (Def 5 condition 1)
  have hmaps : ∀ u ∈ Δ.problem.domain, g' u ∈ tag2BoundedHalting.domain := by
    rintro u ⟨v, _, s, hs, rfl⟩
    have hslen : s.length = padLen v := mem_wordsOfLen.mp hs
    simp only [g', unpf2_pf2, tag2BoundedHalting, Set.mem_ofPred_eq]
    exact isValidHaltingTuple_pf3 hj_pos (hconc_pos v s hslen) (htFun_pos v)
  have hcorrect : ∀ u ∈ Δ.problem.domain, g' u ∈ tag2BoundedHalting.lang ↔ u ∈ Δ.problem.lang := by
    rintro u ⟨v, hv, s, hs, rfl⟩
    have hslen : s.length = padLen v := mem_wordsOfLen.mp hs
    have hval := isValidHaltingTuple_pf3 hj_pos (hconc_pos v s hslen) (htFun_pos v)
    have hmem_Δ : pf2 v s ∈ Δ.problem.lang ↔ v ∈ P.lang := by
      constructor
      · rintro ⟨v', _, s', _, heq, hv'⟩
        have ⟨h1, _⟩ := pf2_injective heq
        rwa [h1]
      · intro hvP; exact ⟨v, hv, s, hs, rfl, hvP⟩
    rw [hmem_Δ]
    simp only [g', unpf2_pf2, tag2BoundedHalting, Set.mem_ofPred_eq, hval, true_and, unpf3_pf3,
      List.length_replicate]
    rw [hj_sim (tFun v) (w_enc v) s]
    have hcor12 := corollary12_nondeterministic_longevity_guard M l hM_lg (hlen_pos v) hslen
    rw [hl_eq v] at hcor12
    rw [hcor12, ← hl_eq v, hcorr v]
  -- Step 4: Polynomial domination bound (Def 5 condition 2, Equations (20)–(25))
  let nP : Polynomial ℕ := Polynomial.C 15 * Polynomial.X + Polynomial.C 12
  let lP : Polynomial ℕ := Polynomial.C 2 * nP + Polynomial.C 2
  let kP : Polynomial ℕ := nP + Polynomial.C 2
  let bP : Polynomial ℕ := Polynomial.C 4 * lP + Polynomial.C 2 * (nP + B + Polynomial.C 1)
  let tPoly : Polynomial ℕ :=
    Polynomial.C 30 * lP * (kP + Polynomial.C 1) +
    Polynomial.C 10 * (nP + Polynomial.C 2 * lP + Polynomial.C 4) * (kP + Polynomial.C 2) +
    B * (Polynomial.C (4 * M.numStates + 45) * (bP + Polynomial.C 4) *
      (bP + Polynomial.C 5) + Polynomial.C 1)
  have htFun_le : ∀ v, tFun v ≤ tPoly.eval v.length := by
    intro v
    set n := (w_enc v).length
    have hn1 : 1 ≤ n := hlen_pos v
    have hn_le : n ≤ nP.eval v.length := by
      have := hlen_le v; simp [nP]; omega
    have hK_le : padK n ≤ kP.eval v.length := by
      have h1 : ceilLog2 n ≤ n := clog2_le n
      have h2 : padK n ≤ n + 2 := by rw [padK_val, extraC_val]; split_ifs <;> omega
      simp [kP]; omega
    have hL_le : totalL n ≤ lP.eval v.length := by
      have h1 : ceilLog2 n ≤ n := clog2_le n
      have h2 : padK n ≤ n + 2 := by rw [padK_val, extraC_val]; split_ifs <;> omega
      have h3 : totalL n ≤ 2 * n + 2 := by simp [totalL_val]; omega
      simp [lP]; omega
    have hpowK : 2 ^ padK n ≤ 2 * totalL n := le_of_lt (two_pow_padK_lt_two_mul_totalL hn1)
    have hpowK1 : 2 ^ (padK n + 1) ≤ 4 * totalL n := by
      rw [pow_succ]; omega
    have hB_le : 2 ^ (padK n + 1) + 2 * (n + B.eval v.length + 1) ≤ bP.eval v.length := by
      simp [bP]; omega
    have hclog_le : Nat.clog 2 (2 ^ (padK n + 1) + 2 * (n + B.eval v.length + 1) + 1) ≤
        bP.eval v.length + 1 :=
      (clog2_le _).trans (by omega)
    have ht1 : 30 * totalL n * (padK n + 1) ≤ 30 * lP.eval v.length * (kP.eval v.length + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 30 hL_le) (by omega)
    have ht2 : 10 * (n + 2 ^ padK n + 4) * (padK n + 2) ≤
        10 * (nP.eval v.length + 2 * lP.eval v.length + 4) * (kP.eval v.length + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 10 (by omega)) (by omega)
    have ht3 : B.eval v.length * ((4 * M.numStates + 45) *
        (2 ^ (padK n + 1) + 2 * (n + B.eval v.length + 1) + 4) *
        (Nat.clog 2 (2 ^ (padK n + 1) + 2 * (n + B.eval v.length + 1) + 1) + 4) + 1) ≤
        B.eval v.length * ((4 * M.numStates + 45) * (bP.eval v.length + 4) *
          (bP.eval v.length + 5) + 1) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)) 1)
    have hne_n : (w_enc v).length = n := rfl
    simp only [tFun, combBound_val, tmSimBound_val, hne_n, tPoly, Polynomial.eval_add,
      Polynomial.eval_mul,
      Polynomial.eval_C]
    omega
  let pDom : Polynomial ℕ :=
    Polynomial.C (64 * 2 ^ jBits.length * jBits.length ^ 2) *
    (Polynomial.C 10 * Polynomial.X + Polynomial.C 7) ^ 2 *
    (Polynomial.C 6 * Polynomial.X + Polynomial.C 5) ^ 2 *
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 1) ^ 4 *
    (Polynomial.C 2 * lP) *
    (Polynomial.C 2 * lP) ^ 2 *
    tPoly ^ 2
  have hpDom_mono : ∀ {a b : ℕ}, a ≤ b → pDom.eval a ≤ pDom.eval b :=
    fun hab => poly_eval_mono pDom hab
  have hdominates : ∀ y ∈ tag2BoundedHalting.domain,
      (∑' u : {u : List Bool // u ∈ Δ.problem.domain ∧ g' u = y}, Δ.problem.weight u.1) ≤
        ((pDom.eval y.length : ℕ) : ℝ≥0∞) * tag2BoundedHalting.weight y := by
    intro y _
    by_cases hex : ∃ u : {u : List Bool // u ∈ Δ.problem.domain ∧ g' u = y}, True
    · obtain ⟨⟨u₀, hu₀_dom, hu₀_eq⟩, _⟩ := hex
      obtain ⟨v₀, _, s₀, hs₀, rfl⟩ := hu₀_dom
      have hs₀_len : s₀.length = padLen v₀ := mem_wordsOfLen.mp hs₀
      have huniq : ∀ u : {u : List Bool // u ∈ Δ.problem.domain ∧ g' u = y}, u.1 = pf2 v₀ s₀ := by
        rintro ⟨u, ⟨v, _, s, hs, rfl⟩, hu_eq⟩
        have hslen : s.length = padLen v := mem_wordsOfLen.mp hs
        have hgy : g' (pf2 v s) = g' (pf2 v₀ s₀) := hu_eq.trans hu₀_eq.symm
        simp only [g', unpf2_pf2] at hgy
        have hconc_eq := (pf3_injective hgy).2.1
        obtain ⟨hw_eq, hs_eq⟩ := conciseEncodeBits_injective_on_len hslen hs₀_len hconc_eq
        change pf2 v s = pf2 v₀ s₀
        rw [hinj hw_eq, hs_eq]
      have htsum_le := tsum_singleton_le (f := Δ.problem.weight) huniq
      refine htsum_le.trans ?_
      rw [← hu₀_eq]
      simp only [g', unpf2_pf2]
      rw [Δ.weight_pf2 (Set.mem_univ v₀) hs₀, hΔ_rarity v₀, mul_one,
        tag2BoundedHalting_weight_pf3 hj_pos (hconc_pos v₀ s₀ hs₀_len) (htFun_pos v₀)]
      have hof_le : (ofDistProblem P).weight v₀ ≤ P.ens.dist v₀.length v₀ := by
        simp only [ofDistProblem]
        have h1 : (((v₀.length + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ 2 ≤ 1 := by
          have hge1 : (1 : ℝ≥0∞) ≤ ((v₀.length + 1 : ℕ) : ℝ≥0∞) := by
            exact_mod_cast (by omega : 1 ≤ v₀.length + 1)
          have hinv : ((v₀.length + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hge1
          simpa using pow_le_pow_left' hinv 2
        calc (((v₀.length + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ 2 * P.ens.dist v₀.length v₀
            ≤ 1 * P.ens.dist v₀.length v₀ := mul_le_mul_of_nonneg_right h1 zero_le
          _ = P.ens.dist v₀.length v₀ := one_mul _
      have hv_le_y : v₀.length ≤ (pf3 jBits (conciseEncodeBits (w_enc v₀) s₀)
          (List.replicate (tFun v₀) true)).length := by
        have h1 := hv_le_tFun v₀
        simp only [pf3_val, pfWord_val, List.length_append, List.length_replicate]
        omega
      set w := w_enc v₀
      set L := padLen v₀
      set K := padK w.length
      set t := tFun v₀
      have hconc_l : (conciseEncodeBits w s₀).length = 2 * L := hconc_len v₀ s₀ hs₀_len
      have hfactor_nat :
          64 * (10 * v₀.length + 7) ^ 2 * (6 * v₀.length + 5) ^ 2 * (2 * v₀.length + 1) ^ 4 *
          (2 ^ jBits.length * 2 ^ K * jBits.length ^ 2 * (2 * L) ^ 2 * t ^ 2) ≤
          pDom.eval v₀.length := by
        have hL_bound : L ≤ lP.eval v₀.length := by
          have h3 : ceilLog2 w.length ≤ w.length := clog2_le _
          have h4 : K ≤ w.length + 2 := by
            dsimp only [K]; rw [padK_val, extraC_val]; split_ifs <;> omega
          have h5 : w.length ≤ 15 * v₀.length + 12 := hlen_le v₀
          have hL_eq' : L = w.length + K := rfl
          simp only [lP, nP, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          omega
        have hpowK_le : 2 ^ K ≤ 2 * lP.eval v₀.length := by
          have h1 : 2 ^ K ≤ 2 * L := le_of_lt (two_pow_padK_lt_two_mul_totalL (hlen_pos v₀))
          omega
        have h2L_le : (2 * L) ^ 2 ≤ (2 * lP.eval v₀.length) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        have ht2_le : t ^ 2 ≤ (tPoly.eval v₀.length) ^ 2 :=
          Nat.pow_le_pow_left (htFun_le v₀) 2
        simp only [pDom, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X]
        have hprod : 2 ^ K * (2 * L) ^ 2 * t ^ 2 ≤
            (2 * lP.eval v₀.length) * (2 * lP.eval v₀.length) ^ 2 * (tPoly.eval v₀.length) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul hpowK_le h2L_le) ht2_le
        calc 64 * (10 * v₀.length + 7) ^ 2 * (6 * v₀.length + 5) ^ 2 * (2 * v₀.length + 1) ^ 4 *
              (2 ^ jBits.length * 2 ^ K * jBits.length ^ 2 * (2 * L) ^ 2 * t ^ 2)
            = (64 * 2 ^ jBits.length * jBits.length ^ 2 *
                (10 * v₀.length + 7) ^ 2 * (6 * v₀.length + 5) ^ 2 * (2 * v₀.length + 1) ^ 4) *
              (2 ^ K * (2 * L) ^ 2 * t ^ 2) := by ring
          _ ≤ (64 * 2 ^ jBits.length * jBits.length ^ 2 *
                (10 * v₀.length + 7) ^ 2 * (6 * v₀.length + 5) ^ 2 * (2 * v₀.length + 1) ^ 4) *
              ((2 * lP.eval v₀.length) * (2 * lP.eval v₀.length) ^ 2 *
                (tPoly.eval v₀.length) ^ 2) :=
              Nat.mul_le_mul_left _ hprod
          _ = _ := by ring
      have hfactor_le :
          ((64 * (10 * v₀.length + 7) ^ 2 * (6 * v₀.length + 5) ^ 2 *
              (2 * v₀.length + 1) ^ 4 : ℕ) : ℝ≥0∞) *
          ((2 ^ jBits.length * 2 ^ K * jBits.length ^ 2 * (2 * L) ^ 2 * t ^ 2 : ℕ) : ℝ≥0∞) ≤
          ((pDom.eval (pf3 jBits (conciseEncodeBits w s₀)
              (List.replicate t true)).length : ℕ) : ℝ≥0∞) := by
        exact_mod_cast (by
          calc 64 * (10 * v₀.length + 7) ^ 2 * (6 * v₀.length + 5) ^ 2 * (2 * v₀.length + 1) ^ 4 *
                (2 ^ jBits.length * 2 ^ K * jBits.length ^ 2 * (2 * L) ^ 2 * t ^ 2)
              ≤ pDom.eval v₀.length := hfactor_nat
            _ ≤ pDom.eval (pf3 jBits (conciseEncodeBits w s₀)
                  (List.replicate t true)).length := hpDom_mono hv_le_y)
      have hmul_inv_eq :
          ((2 ^ jBits.length * 2 ^ K * jBits.length ^ 2 * (2 * L) ^ 2 * t ^ 2 : ℕ) : ℝ≥0∞) *
            tupleWeight jBits (conciseEncodeBits w s₀) t =
          ((2 : ℝ≥0∞) ^ (w.length + L))⁻¹ := by
        unfold tupleWeight
        rw [hconc_l]
        have hpos_j : (jBits.length : ℝ≥0∞) ^ 2 ≠ 0 := by
          have : 0 < jBits.length := by omega
          positivity
        have hpos_L : ((2 * L : ℕ) : ℝ≥0∞) ^ 2 ≠ 0 := by
          have : 0 < 2 * L := by have := hlen_pos v₀; simp [L, padLen, totalL_val]; omega
          positivity
        have hpos_t : (t : ℝ≥0∞) ^ 2 ≠ 0 := by
          have : 0 < t := by have := htFun_pos v₀; omega
          positivity
        have hexp : jBits.length + 2 * L = (jBits.length + K) + (w.length + L) := by
          have : L = w.length + K := rfl
          omega
        rw [hexp, pow_add, ENNReal.mul_inv (Or.inl (by positivity))
          (Or.inl (ENNReal.pow_ne_top (by simp)))]
        have hcast :
            ((2 ^ jBits.length * 2 ^ K * jBits.length ^ 2 * (2 * L) ^ 2 * t ^ 2 : ℕ) : ℝ≥0∞) =
            ((2 : ℝ≥0∞) ^ (jBits.length + K)) * ((jBits.length : ℝ≥0∞) ^ 2) *
              (((2 * L : ℕ) : ℝ≥0∞) ^ 2) * ((t : ℝ≥0∞) ^ 2) := by
          rw [pow_add]; push_cast; ring
        rw [hcast]
        have hc1 : (2 : ℝ≥0∞) ^ (jBits.length + K) * ((2 : ℝ≥0∞) ^ (jBits.length + K))⁻¹ = 1 :=
          ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top (by simp))
        have hc2 : (jBits.length : ℝ≥0∞) ^ 2 * ((jBits.length : ℝ≥0∞) ^ 2)⁻¹ = 1 :=
          ENNReal.mul_inv_cancel hpos_j (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
        have hc3 : ((2 * L : ℕ) : ℝ≥0∞) ^ 2 * (((2 * L : ℕ) : ℝ≥0∞) ^ 2)⁻¹ = 1 :=
          ENNReal.mul_inv_cancel hpos_L (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
        have hc4 : (t : ℝ≥0∞) ^ 2 * ((t : ℝ≥0∞) ^ 2)⁻¹ = 1 :=
          ENNReal.mul_inv_cancel hpos_t (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
        calc ((2 : ℝ≥0∞) ^ (jBits.length + K) * (jBits.length : ℝ≥0∞) ^ 2 *
                ((2 * L : ℕ) : ℝ≥0∞) ^ 2 * (t : ℝ≥0∞) ^ 2) *
              (((2 : ℝ≥0∞) ^ (jBits.length + K))⁻¹ * ((2 : ℝ≥0∞) ^ (w.length + L))⁻¹ *
                ((jBits.length : ℝ≥0∞) ^ 2)⁻¹ * (((2 * L : ℕ) : ℝ≥0∞) ^ 2)⁻¹ *
                ((t : ℝ≥0∞) ^ 2)⁻¹)
            = ((2 : ℝ≥0∞) ^ (jBits.length + K) * ((2 : ℝ≥0∞) ^ (jBits.length + K))⁻¹) *
              ((jBits.length : ℝ≥0∞) ^ 2 * ((jBits.length : ℝ≥0∞) ^ 2)⁻¹) *
              (((2 * L : ℕ) : ℝ≥0∞) ^ 2 * (((2 * L : ℕ) : ℝ≥0∞) ^ 2)⁻¹) *
              ((t : ℝ≥0∞) ^ 2 * ((t : ℝ≥0∞) ^ 2)⁻¹) *
              ((2 : ℝ≥0∞) ^ (w.length + L))⁻¹ := by ring
          _ = ((2 : ℝ≥0∞) ^ (w.length + L))⁻¹ := by rw [hc1, hc2, hc3, hc4]; ring
      have hP_le : P.ens.dist v₀.length v₀ ≤
          ((64 * (10 * v₀.length + 7) ^ 2 * (6 * v₀.length + 5) ^ 2 *
            (2 * v₀.length + 1) ^ 4 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ w.length)⁻¹ := by
        have hd := hdom v₀
        have hc : ((2 : ℝ≥0∞) ^ w.length)⁻¹ * (2 : ℝ≥0∞) ^ w.length = 1 :=
          ENNReal.inv_mul_cancel (by positivity) (ENNReal.pow_ne_top (by simp))
        calc P.ens.dist v₀.length v₀
            = ((2 : ℝ≥0∞) ^ w.length)⁻¹ * ((2 : ℝ≥0∞) ^ w.length * P.ens.dist v₀.length v₀) := by
              rw [← mul_assoc, hc, one_mul]
          _ ≤ ((2 : ℝ≥0∞) ^ w.length)⁻¹ *
                ((64 * (10 * v₀.length + 7) ^ 2 * (6 * v₀.length + 5) ^ 2 *
                  (2 * v₀.length + 1) ^ 4 : ℕ) : ℝ≥0∞) :=
              mul_le_mul_of_nonneg_left hd zero_le
          _ = _ := mul_comm _ _
      rw [hs₀_len]
      calc (ofDistProblem P).weight v₀ * ((2 : ℝ≥0∞) ^ L)⁻¹
          ≤ P.ens.dist v₀.length v₀ * ((2 : ℝ≥0∞) ^ L)⁻¹ :=
            mul_le_mul_of_nonneg_right hof_le zero_le
        _ ≤ (((64 * (10 * v₀.length + 7) ^ 2 * (6 * v₀.length + 5) ^ 2 *
              (2 * v₀.length + 1) ^ 4 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ w.length)⁻¹) *
            ((2 : ℝ≥0∞) ^ L)⁻¹ :=
            mul_le_mul_of_nonneg_right hP_le zero_le
        _ = ((64 * (10 * v₀.length + 7) ^ 2 * (6 * v₀.length + 5) ^ 2 *
              (2 * v₀.length + 1) ^ 4 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (w.length + L))⁻¹ := by
            rw [mul_assoc, pow_add, ENNReal.mul_inv (Or.inl (by positivity))
              (Or.inl (ENNReal.pow_ne_top (by simp)))]
        _ = ((64 * (10 * v₀.length + 7) ^ 2 * (6 * v₀.length + 5) ^ 2 *
              (2 * v₀.length + 1) ^ 4 : ℕ) : ℝ≥0∞) *
            (((2 ^ jBits.length * 2 ^ K * jBits.length ^ 2 * (2 * L) ^ 2 * t ^ 2 : ℕ) : ℝ≥0∞) *
              tupleWeight jBits (conciseEncodeBits w s₀) t) := by
            rw [hmul_inv_eq]
        _ = (((64 * (10 * v₀.length + 7) ^ 2 * (6 * v₀.length + 5) ^ 2 *
              (2 * v₀.length + 1) ^ 4 : ℕ) : ℝ≥0∞) *
            ((2 ^ jBits.length * 2 ^ K * jBits.length ^ 2 * (2 * L) ^ 2 * t ^ 2 : ℕ) : ℝ≥0∞)) *
            tupleWeight jBits (conciseEncodeBits w s₀) t := by rw [← mul_assoc]
        _ ≤ ((pDom.eval (pf3 jBits (conciseEncodeBits w s₀)
              (List.replicate t true)).length : ℕ) : ℝ≥0∞) *
            tupleWeight jBits (conciseEncodeBits w s₀) t :=
            mul_le_mul_of_nonneg_right hfactor_le zero_le
    · have hempty : IsEmpty {u : List Bool // u ∈ Δ.problem.domain ∧ g' u = y} :=
        ⟨fun u => hex ⟨u, trivial⟩⟩
      rw [tsum_empty]
      exact bot_le
  exact ⟨⟨Δ, hΔ_ptime, hΔ_nonrare, ⟨g', pDom, hg'_poly, hmaps, hcorrect, hdominates⟩⟩⟩

/-! ## 4. Joint Non-Vacuity Witnesses on Intended-Domain Objects -/

/-- Concrete 1-state deterministic binary Turing machine that halts immediately when reading
`true` and writes `true` moving right when reading `false`. -/
def sampleBinaryDTM : BinaryDTM where
  numStates := 1
  hpos := Nat.one_pos
  tr _ b :=
    if b then some (true, TMDir.right, none) else some (true, TMDir.right, some ⟨0, Nat.one_pos⟩)

/-- Joint non-vacuity witness for Theorem 2 (`theorem2_deterministic_simulation`) on a concrete
non-trivial deterministic binary Turing machine and nonempty input `[true]`. -/
theorem nonvacuity_theorem2 :
    (tmTagSystem sampleBinaryDTM.toNTM).IsDeterministic ∧
    (tmTagSystem sampleBinaryDTM.toNTM).HaltsWithin
      (tmSimBound sampleBinaryDTM.numStates 1 1 1)
      (tmInitWord sampleBinaryDTM.numStates [true] 1) := by
  have hthm := theorem2_deterministic_simulation sampleBinaryDTM
  have hspec := hthm.2 [true] (by decide)
  have hK : max 1 (Nat.clog 2 ([true] : List Bool).length) = 1 := by decide
  have hM : sampleBinaryDTM.toNTM.HaltsIn [true] 1 := by
    refine ⟨_, .step (.mk (w := true) (d := TMDir.right) (q' := none) ?_) (.zero _), rfl⟩
    simp only [sampleBinaryDTM, Std.le_refl, ↓reduceIte, Int.toNat_zero,
      List.getD_eq_getElem?_getD, List.length_cons, List.length_nil, zero_add, Order.lt_one_iff,
      getElem?_pos, List.getElem_cons_zero, Option.getD_some]
    exact List.mem_singleton_self _
  exact ⟨hthm.1, by simpa [hK] using hspec.2 1 hM⟩

/-- Joint non-vacuity witness for Corollary 12 (`corollary12_nondeterministic_longevity_guard`)
on a concrete nondeterministic binary TM with a 1-step longevity guard and nonempty input. -/
theorem nonvacuity_corollary12 :
    let M : BinaryNTM :=
      { numStates := 1
        hpos := Nat.one_pos
        tr := fun _ b => if b then [(true, TMDir.right, none)] else [] }
    M.HasLongevityGuard (fun _ => 1) ∧
    (combinedTagSystem M).HaltsWithin (combBound M.numStates 1 1)
      (combConciseInput M.numStates [true] [false, false]) := by
  let M : BinaryNTM :=
    { numStates := 1
      hpos := Nat.one_pos
      tr := fun _ b => if b then [(true, TMDir.right, none)] else [] }
  have hlg : M.HasLongevityGuard (fun _ => 1) := by
    intro w ⟨t, cfg, hr, hnone⟩
    cases hr with
    | zero => simp [BinaryNTM.initCfg_state] at hnone
    | step hstep _ =>
      cases hstep with
      | mk hmem =>
        simp only [M, le_refl, ↓reduceIte, Int.toNat_zero, List.getD_eq_getElem?_getD] at hmem
        by_cases hb : w[0]?.getD false = true
        · refine ⟨1, le_rfl, _, .step (.mk (w := true) (d := TMDir.right) (q' := none) ?_)
            (.zero _), rfl⟩
          simp [M, hb]
        · simp [hb] at hmem
  have hcor := corollary12_nondeterministic_longevity_guard M (fun _ => 1) hlg
    (w := [true]) (s := [false, false]) (by decide) (by decide)
  have hM : M.HaltsWithin [true] 1 := by
    refine ⟨1, le_rfl, _, .step (.mk (w := true) (d := TMDir.right) (q' := none) ?_)
      (.zero _), rfl⟩
    simp [M]
  exact ⟨hlg, hcor.mpr hM⟩

/-- Joint non-vacuity witness for `gurevich_longevity_guard_reduction` and Theorem 13
(`theorem13_tag2_average_case_complete`) instantiated on `Cslib.Complexity.BoundedHalting.problem`
(which belongs to `Cslib.Complexity.DistNP`). -/
theorem nonvacuity_theorem13 :
    tag2BoundedHalting.lang ∈ Cslib.Complexity.NP encBits ∧
    Nonempty (PtimeRandReduction (ofDistProblem BoundedHalting.problem) tag2BoundedHalting
      (fun n w => BoundedHalting.problem.ens.dist n w)) :=
  ⟨theorem13_tag2_average_case_complete.1,
    theorem13_tag2_average_case_complete.2 BoundedHalting.problem BoundedHalting.problem_mem_DistNP⟩

end Papers.lipics_stacs_2019_20
