module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boaz Barak, Pravesh K. Kothari, and
   David Steurer, "Small-Set Expansion in Shortcode Graph and the 2-to-2 Conjecture",
   lipics-itcs-2019-9, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2019.9. Original paper
   copyright (c) Boaz Barak, Pravesh K. Kothari, and David Steurer, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2019_9.Defs
public import Papers.lipics_itcs_2019_9.Completeness
public import Papers.lipics_itcs_2019_9.ExpansionToSoundness
public import Papers.lipics_itcs_2019_9.Homomorphism
public import Papers.lipics_itcs_2019_9.ProjectionDensity
public import Papers.lipics_itcs_2019_9.ExpansionTransfer
public import Papers.lipics_itcs_2019_9.SoundnessTransfer
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Equivalence of Expansion Hypotheses and Concrete Non-Vacuity Witnesses

This module proves **Lemma 24 / Theorem 11** (`grassmannExpansion_iff_shortcodeExpansion`):
the Grassmann Expansion Hypothesis (Hypothesis 6) is equivalent to the Degree-2 Shortcode
Expansion Hypothesis (Hypothesis 8).

It also records concrete intended-domain witnesses (for `ℓ = 2, n = 4` and `2 × 2` matrices /
`2 × 2 × 2` tensors) verifying joint non-vacuity of the definitions and proving sharpness of the
nonemptiness side-condition in Lemma 22 (`lemma22_nonempty_necessary`).
-/

namespace Papers.lipics_itcs_2019_9

/-! ### 1. Exact Comparison Between `shortcodeStayProb` and `graphStayProb` -/

/-- Exact comparison between the random-walk staying probability in `shortcodeGraph ℓ m`
(which samples nonzero `a, b`) and `shortcodeStayProb` (which samples uniform `a ∈ 𝔽₂^ℓ`,
`b ∈ 𝔽₂^m`): for nonempty `T ⊆ Mat_{ℓ, m}(𝔽₂)` with `1 ≤ ℓ, 1 ≤ m`,
`graphStayProb (shortcodeGraph ℓ m) T ≤ shortcodeStayProb T`. -/
public theorem graphStayProb_le_shortcodeStayProb {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    {T : Set (Matrix (Fin ℓ) (Fin m) (ZMod 2))} (hTne : T.Nonempty) :
    graphStayProb (shortcodeGraph ℓ m) T ≤ shortcodeStayProb T := by
  classical
  let Triple := Matrix (Fin ℓ) (Fin m) (ZMod 2) × (Fin ℓ → ZMod 2) × (Fin m → ZMod 2)
  have hpart_den :
      Nat.card {t : Triple // t.1 ∈ T ∧ (t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} +
      Nat.card {t : Triple // t.1 ∈ T ∧ ¬(t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} =
      Nat.card {t : Triple // t.1 ∈ T} := by
    let e : {t : Triple // t.1 ∈ T ∧ (t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} ⊕
        {t : Triple // t.1 ∈ T ∧ ¬(t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} ≃
        {t : Triple // t.1 ∈ T} :=
      { toFun := Sum.elim (fun x ↦ ⟨x.1, x.2.1⟩) (fun x ↦ ⟨x.1, x.2.1⟩)
        invFun := fun x ↦
          if h : x.1.2.1 ≠ 0 ∧ x.1.2.2 ≠ 0 then Sum.inl ⟨x.1, x.2, h⟩
          else Sum.inr ⟨x.1, x.2, h⟩
        left_inv := fun s ↦ by
          rcases s with ⟨t, h1, h2⟩ | ⟨t, h1, h2⟩
          · simp [h2]
          · simp [h2]
        right_inv := fun ⟨t, h1⟩ ↦ by
          by_cases h : t.2.1 ≠ 0 ∧ t.2.2 ≠ 0 <;> simp [h] }
    rw [← Nat.card_sum, Nat.card_congr e]
  have hpart_num :
      Nat.card {t : Triple // t.1 ∈ T ∧ t.1 + Matrix.vecMulVec t.2.1 t.2.2 ∈ T ∧
          (t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} +
      Nat.card {t : Triple // t.1 ∈ T ∧ t.1 + Matrix.vecMulVec t.2.1 t.2.2 ∈ T ∧
          ¬(t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} =
      Nat.card {t : Triple // t.1 ∈ T ∧ t.1 + Matrix.vecMulVec t.2.1 t.2.2 ∈ T} := by
    let e : {t : Triple // t.1 ∈ T ∧ t.1 + Matrix.vecMulVec t.2.1 t.2.2 ∈ T ∧
            (t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} ⊕
        {t : Triple // t.1 ∈ T ∧ t.1 + Matrix.vecMulVec t.2.1 t.2.2 ∈ T ∧
            ¬(t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} ≃
        {t : Triple // t.1 ∈ T ∧ t.1 + Matrix.vecMulVec t.2.1 t.2.2 ∈ T} :=
      { toFun := Sum.elim (fun x ↦ ⟨x.1, x.2.1, x.2.2.1⟩) (fun x ↦ ⟨x.1, x.2.1, x.2.2.1⟩)
        invFun := fun x ↦
          if h : x.1.2.1 ≠ 0 ∧ x.1.2.2 ≠ 0 then Sum.inl ⟨x.1, x.2.1, x.2.2, h⟩
          else Sum.inr ⟨x.1, x.2.1, x.2.2, h⟩
        left_inv := fun s ↦ by
          rcases s with ⟨t, h1, h2, h3⟩ | ⟨t, h1, h2, h3⟩
          · simp [h3]
          · simp [h3]
        right_inv := fun ⟨t, h1, h2⟩ ↦ by
          by_cases h : t.2.1 ≠ 0 ∧ t.2.2 ≠ 0 <;> simp [h] }
    rw [← Nat.card_sum, Nat.card_congr e]
  have hdeg_stay :
      Nat.card {t : Triple // t.1 ∈ T ∧ t.1 + Matrix.vecMulVec t.2.1 t.2.2 ∈ T ∧
          ¬(t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} =
      Nat.card {t : Triple // t.1 ∈ T ∧ ¬(t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} := by
    refine Nat.card_congr
      { toFun := fun x ↦ ⟨x.1, x.2.1, x.2.2.2⟩
        invFun := fun x ↦ ⟨x.1, x.2.1, ?_, x.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hzero : Matrix.vecMulVec x.1.2.1 x.1.2.2 = 0 := by
      by_cases ha : x.1.2.1 = 0
      · rw [ha, Matrix.zero_vecMulVec]
      · have hb : x.1.2.2 = 0 := by
          by_contra hb'
          exact x.2.2 ⟨ha, hb'⟩
        rw [hb, Matrix.vecMulVec_zero]
    rw [hzero, add_zero]
    exact x.2.1
  have hnondeg_den :
      Nat.card {t : Triple // t.1 ∈ T ∧ (t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} =
      Nat.card {p : Matrix (Fin ℓ) (Fin m) (ZMod 2) × Matrix (Fin ℓ) (Fin m) (ZMod 2) //
          p.1 ∈ T ∧ (shortcodeGraph ℓ m).Adj p.1 p.2} := by
    let f : {t : Triple // t.1 ∈ T ∧ (t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} →
        {p : Matrix (Fin ℓ) (Fin m) (ZMod 2) × Matrix (Fin ℓ) (Fin m) (ZMod 2) //
          p.1 ∈ T ∧ (shortcodeGraph ℓ m).Adj p.1 p.2} := fun t ↦
      ⟨(t.1.1, t.1.1 + Matrix.vecMulVec t.1.2.1 t.1.2.2), t.2.1,
        (shortcodeGraph_adj_iff_vecMulVec _ _).mpr ⟨t.1.2.1, t.1.2.2, t.2.2.1, t.2.2.2, rfl⟩⟩
    have hbij : Function.Bijective f := by
      constructor
      · rintro ⟨⟨M₁, a₁, b₁⟩, hT₁, ha₁, hb₁⟩ ⟨⟨M₂, a₂, b₂⟩, hT₂, ha₂, hb₂⟩ h
        have hM : M₁ = M₂ := congrArg (fun x ↦ x.1.1) h
        subst hM
        have hsum : M₁ + Matrix.vecMulVec a₁ b₁ = M₁ + Matrix.vecMulVec a₂ b₂ :=
          congrArg (fun x ↦ x.1.2) h
        obtain ⟨ha_eq, hb_eq⟩ := vecMulVec_inj_of_ne_zero ha₁ hb₁ (add_left_cancel hsum)
        subst ha_eq; subst hb_eq; rfl
      · rintro ⟨⟨M, M'⟩, hTM, hAdj⟩
        obtain ⟨a, b, ha, hb, hEq⟩ := (shortcodeGraph_adj_iff_vecMulVec M M').mp hAdj
        exact ⟨⟨(M, a, b), hTM, ha, hb⟩, Subtype.ext (Prod.ext rfl hEq.symm)⟩
    exact Nat.card_congr (Equiv.ofBijective f hbij)
  have hnondeg_num :
      Nat.card {t : Triple // t.1 ∈ T ∧ t.1 + Matrix.vecMulVec t.2.1 t.2.2 ∈ T ∧
          (t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} =
      Nat.card {p : Matrix (Fin ℓ) (Fin m) (ZMod 2) × Matrix (Fin ℓ) (Fin m) (ZMod 2) //
          p.1 ∈ T ∧ p.2 ∈ T ∧ (shortcodeGraph ℓ m).Adj p.1 p.2} := by
    let f : {t : Triple // t.1 ∈ T ∧ t.1 + Matrix.vecMulVec t.2.1 t.2.2 ∈ T ∧
            (t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} →
        {p : Matrix (Fin ℓ) (Fin m) (ZMod 2) × Matrix (Fin ℓ) (Fin m) (ZMod 2) //
          p.1 ∈ T ∧ p.2 ∈ T ∧ (shortcodeGraph ℓ m).Adj p.1 p.2} := fun t ↦
      ⟨(t.1.1, t.1.1 + Matrix.vecMulVec t.1.2.1 t.1.2.2), t.2.1, t.2.2.1,
        (shortcodeGraph_adj_iff_vecMulVec _ _).mpr
          ⟨t.1.2.1, t.1.2.2, t.2.2.2.1, t.2.2.2.2, rfl⟩⟩
    have hbij : Function.Bijective f := by
      constructor
      · rintro ⟨⟨M₁, a₁, b₁⟩, _, _, ha₁, hb₁⟩ ⟨⟨M₂, a₂, b₂⟩, _, _, ha₂, hb₂⟩ h
        have hM : M₁ = M₂ := congrArg (fun x ↦ x.1.1) h
        subst hM
        have hsum : M₁ + Matrix.vecMulVec a₁ b₁ = M₁ + Matrix.vecMulVec a₂ b₂ :=
          congrArg (fun x ↦ x.1.2) h
        obtain ⟨ha_eq, hb_eq⟩ := vecMulVec_inj_of_ne_zero ha₁ hb₁ (add_left_cancel hsum)
        subst ha_eq; subst hb_eq; rfl
      · rintro ⟨⟨M, M'⟩, hTM, hTM', hAdj⟩
        obtain ⟨a, b, ha, hb, hEq⟩ := (shortcodeGraph_adj_iff_vecMulVec M M').mp hAdj
        refine ⟨⟨(M, a, b), hTM, ?_, ha, hb⟩, Subtype.ext (Prod.ext rfl hEq.symm)⟩
        rwa [← hEq]
    exact Nat.card_congr (Equiv.ofBijective f hbij)
  set A := Nat.card {p : Matrix (Fin ℓ) (Fin m) (ZMod 2) × Matrix (Fin ℓ) (Fin m) (ZMod 2) //
    p.1 ∈ T ∧ p.2 ∈ T ∧ (shortcodeGraph ℓ m).Adj p.1 p.2}
  set D := Nat.card {p : Matrix (Fin ℓ) (Fin m) (ZMod 2) × Matrix (Fin ℓ) (Fin m) (ZMod 2) //
    p.1 ∈ T ∧ (shortcodeGraph ℓ m).Adj p.1 p.2}
  set E := Nat.card {t : Triple // t.1 ∈ T ∧ ¬(t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)}
  have hA_le_D : A ≤ D := by
    refine Nat.card_le_card_of_injective
      (f := fun x : {p : Matrix (Fin ℓ) (Fin m) (ZMod 2) × Matrix (Fin ℓ) (Fin m) (ZMod 2) //
          p.1 ∈ T ∧ p.2 ∈ T ∧ (shortcodeGraph ℓ m).Adj p.1 p.2} ↦
        (⟨x.1, x.2.1, x.2.2.2⟩ :
          {p : Matrix (Fin ℓ) (Fin m) (ZMod 2) × Matrix (Fin ℓ) (Fin m) (ZMod 2) //
            p.1 ∈ T ∧ (shortcodeGraph ℓ m).Adj p.1 p.2})) ?_
    intro x y h
    exact Subtype.ext (congrArg
      (fun z : {p : Matrix (Fin ℓ) (Fin m) (ZMod 2) × Matrix (Fin ℓ) (Fin m) (ZMod 2) //
          p.1 ∈ T ∧ (shortcodeGraph ℓ m).Adj p.1 p.2} ↦ z.1) h)
  have hD_pos : 0 < D := by
    obtain ⟨M₀, hM₀⟩ := hTne
    let a₀ : Fin ℓ → ZMod 2 := Pi.single ⟨0, hℓ⟩ 1
    let b₀ : Fin m → ZMod 2 := Pi.single ⟨0, hm⟩ 1
    have ha₀ : a₀ ≠ 0 := fun h ↦
      (one_ne_zero (α := ZMod 2)) (by simpa [a₀] using congrFun h ⟨0, hℓ⟩)
    have hb₀ : b₀ ≠ 0 := fun h ↦
      (one_ne_zero (α := ZMod 2)) (by simpa [b₀] using congrFun h ⟨0, hm⟩)
    have hne : Nonempty {p : Matrix (Fin ℓ) (Fin m) (ZMod 2) × Matrix (Fin ℓ) (Fin m) (ZMod 2) //
        p.1 ∈ T ∧ (shortcodeGraph ℓ m).Adj p.1 p.2} :=
      ⟨⟨(M₀, M₀ + Matrix.vecMulVec a₀ b₀), hM₀,
        (shortcodeGraph_adj_iff_vecMulVec _ _).mpr ⟨a₀, b₀, ha₀, hb₀, rfl⟩⟩⟩
    exact Nat.card_pos_iff.mpr ⟨hne, Subtype.finite⟩
  rw [graphStayProb_eq, shortcodeStayProb_eq, ← hpart_num, ← hpart_den, hdeg_stay,
    hnondeg_num, hnondeg_den]
  have hD_posR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hDE_posR : (0 : ℝ) < ((D + E : ℕ) : ℝ) := by positivity
  rw [div_le_div_iff₀ hD_posR hDE_posR]
  push_cast
  have hA_le_DR : (A : ℝ) ≤ (D : ℝ) := by exact_mod_cast hA_le_D
  have hE_nn : (0 : ℝ) ≤ (E : ℝ) := by positivity
  nlinarith

/-- Upper-bound companion to `graphStayProb_le_shortcodeStayProb`: the degenerate (`a = 0 ∨ b = 0`)
contribution to `shortcodeStayProb T` is at most `2⁻ᵐ + 2⁻ˡ`, so
`shortcodeStayProb T ≤ graphStayProb (shortcodeGraph ℓ m) T + 1 / 2^m + 1 / 2^ℓ`. -/
public theorem shortcodeStayProb_le_graphStayProb_add {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    {T : Set (Matrix (Fin ℓ) (Fin m) (ZMod 2))} (hTne : T.Nonempty) :
    shortcodeStayProb T ≤
      graphStayProb (shortcodeGraph ℓ m) T + 1 / (2 : ℝ) ^ m + 1 / (2 : ℝ) ^ ℓ := by
  classical
  let Triple := Matrix (Fin ℓ) (Fin m) (ZMod 2) × (Fin ℓ → ZMod 2) × (Fin m → ZMod 2)
  have hpart_den :
      Nat.card {t : Triple // t.1 ∈ T ∧ (t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} +
      Nat.card {t : Triple // t.1 ∈ T ∧ ¬(t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} =
      Nat.card {t : Triple // t.1 ∈ T} := by
    let e : {t : Triple // t.1 ∈ T ∧ (t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} ⊕
        {t : Triple // t.1 ∈ T ∧ ¬(t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} ≃
        {t : Triple // t.1 ∈ T} :=
      { toFun := Sum.elim (fun x ↦ ⟨x.1, x.2.1⟩) (fun x ↦ ⟨x.1, x.2.1⟩)
        invFun := fun x ↦
          if h : x.1.2.1 ≠ 0 ∧ x.1.2.2 ≠ 0 then Sum.inl ⟨x.1, x.2, h⟩
          else Sum.inr ⟨x.1, x.2, h⟩
        left_inv := fun s ↦ by
          rcases s with ⟨t, h1, h2⟩ | ⟨t, h1, h2⟩
          · simp [h2]
          · simp [h2]
        right_inv := fun ⟨t, h1⟩ ↦ by
          by_cases h : t.2.1 ≠ 0 ∧ t.2.2 ≠ 0 <;> simp [h] }
    rw [← Nat.card_sum, Nat.card_congr e]
  have hpart_num :
      Nat.card {t : Triple // t.1 ∈ T ∧ t.1 + Matrix.vecMulVec t.2.1 t.2.2 ∈ T ∧
          (t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} +
      Nat.card {t : Triple // t.1 ∈ T ∧ t.1 + Matrix.vecMulVec t.2.1 t.2.2 ∈ T ∧
          ¬(t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} =
      Nat.card {t : Triple // t.1 ∈ T ∧ t.1 + Matrix.vecMulVec t.2.1 t.2.2 ∈ T} := by
    let e : {t : Triple // t.1 ∈ T ∧ t.1 + Matrix.vecMulVec t.2.1 t.2.2 ∈ T ∧
            (t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} ⊕
        {t : Triple // t.1 ∈ T ∧ t.1 + Matrix.vecMulVec t.2.1 t.2.2 ∈ T ∧
            ¬(t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} ≃
        {t : Triple // t.1 ∈ T ∧ t.1 + Matrix.vecMulVec t.2.1 t.2.2 ∈ T} :=
      { toFun := Sum.elim (fun x ↦ ⟨x.1, x.2.1, x.2.2.1⟩) (fun x ↦ ⟨x.1, x.2.1, x.2.2.1⟩)
        invFun := fun x ↦
          if h : x.1.2.1 ≠ 0 ∧ x.1.2.2 ≠ 0 then Sum.inl ⟨x.1, x.2.1, x.2.2, h⟩
          else Sum.inr ⟨x.1, x.2.1, x.2.2, h⟩
        left_inv := fun s ↦ by
          rcases s with ⟨t, h1, h2, h3⟩ | ⟨t, h1, h2, h3⟩
          · simp [h3]
          · simp [h3]
        right_inv := fun ⟨t, h1, h2⟩ ↦ by
          by_cases h : t.2.1 ≠ 0 ∧ t.2.2 ≠ 0 <;> simp [h] }
    rw [← Nat.card_sum, Nat.card_congr e]
  have hdeg_stay :
      Nat.card {t : Triple // t.1 ∈ T ∧ t.1 + Matrix.vecMulVec t.2.1 t.2.2 ∈ T ∧
          ¬(t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} =
      Nat.card {t : Triple // t.1 ∈ T ∧ ¬(t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} := by
    refine Nat.card_congr
      { toFun := fun x ↦ ⟨x.1, x.2.1, x.2.2.2⟩
        invFun := fun x ↦ ⟨x.1, x.2.1, ?_, x.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hzero : Matrix.vecMulVec x.1.2.1 x.1.2.2 = 0 := by
      by_cases ha : x.1.2.1 = 0
      · rw [ha, Matrix.zero_vecMulVec]
      · have hb : x.1.2.2 = 0 := by
          by_contra hb'
          exact x.2.2 ⟨ha, hb'⟩
        rw [hb, Matrix.vecMulVec_zero]
    rw [hzero, add_zero]
    exact x.2.1
  have hnondeg_den :
      Nat.card {t : Triple // t.1 ∈ T ∧ (t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} =
      Nat.card {p : Matrix (Fin ℓ) (Fin m) (ZMod 2) × Matrix (Fin ℓ) (Fin m) (ZMod 2) //
          p.1 ∈ T ∧ (shortcodeGraph ℓ m).Adj p.1 p.2} := by
    let f : {t : Triple // t.1 ∈ T ∧ (t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} →
        {p : Matrix (Fin ℓ) (Fin m) (ZMod 2) × Matrix (Fin ℓ) (Fin m) (ZMod 2) //
          p.1 ∈ T ∧ (shortcodeGraph ℓ m).Adj p.1 p.2} := fun t ↦
      ⟨(t.1.1, t.1.1 + Matrix.vecMulVec t.1.2.1 t.1.2.2), t.2.1,
        (shortcodeGraph_adj_iff_vecMulVec _ _).mpr ⟨t.1.2.1, t.1.2.2, t.2.2.1, t.2.2.2, rfl⟩⟩
    have hbij : Function.Bijective f := by
      constructor
      · rintro ⟨⟨M₁, a₁, b₁⟩, hT₁, ha₁, hb₁⟩ ⟨⟨M₂, a₂, b₂⟩, hT₂, ha₂, hb₂⟩ h
        have hM : M₁ = M₂ := congrArg (fun x ↦ x.1.1) h
        subst hM
        have hsum : M₁ + Matrix.vecMulVec a₁ b₁ = M₁ + Matrix.vecMulVec a₂ b₂ :=
          congrArg (fun x ↦ x.1.2) h
        obtain ⟨ha_eq, hb_eq⟩ := vecMulVec_inj_of_ne_zero ha₁ hb₁ (add_left_cancel hsum)
        subst ha_eq; subst hb_eq; rfl
      · rintro ⟨⟨M, M'⟩, hTM, hAdj⟩
        obtain ⟨a, b, ha, hb, hEq⟩ := (shortcodeGraph_adj_iff_vecMulVec M M').mp hAdj
        exact ⟨⟨(M, a, b), hTM, ha, hb⟩, Subtype.ext (Prod.ext rfl hEq.symm)⟩
    exact Nat.card_congr (Equiv.ofBijective f hbij)
  have hnondeg_num :
      Nat.card {t : Triple // t.1 ∈ T ∧ t.1 + Matrix.vecMulVec t.2.1 t.2.2 ∈ T ∧
          (t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} =
      Nat.card {p : Matrix (Fin ℓ) (Fin m) (ZMod 2) × Matrix (Fin ℓ) (Fin m) (ZMod 2) //
          p.1 ∈ T ∧ p.2 ∈ T ∧ (shortcodeGraph ℓ m).Adj p.1 p.2} := by
    let f : {t : Triple // t.1 ∈ T ∧ t.1 + Matrix.vecMulVec t.2.1 t.2.2 ∈ T ∧
            (t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} →
        {p : Matrix (Fin ℓ) (Fin m) (ZMod 2) × Matrix (Fin ℓ) (Fin m) (ZMod 2) //
          p.1 ∈ T ∧ p.2 ∈ T ∧ (shortcodeGraph ℓ m).Adj p.1 p.2} := fun t ↦
      ⟨(t.1.1, t.1.1 + Matrix.vecMulVec t.1.2.1 t.1.2.2), t.2.1, t.2.2.1,
        (shortcodeGraph_adj_iff_vecMulVec _ _).mpr
          ⟨t.1.2.1, t.1.2.2, t.2.2.2.1, t.2.2.2.2, rfl⟩⟩
    have hbij : Function.Bijective f := by
      constructor
      · rintro ⟨⟨M₁, a₁, b₁⟩, _, _, ha₁, hb₁⟩ ⟨⟨M₂, a₂, b₂⟩, _, _, ha₂, hb₂⟩ h
        have hM : M₁ = M₂ := congrArg (fun x ↦ x.1.1) h
        subst hM
        have hsum : M₁ + Matrix.vecMulVec a₁ b₁ = M₁ + Matrix.vecMulVec a₂ b₂ :=
          congrArg (fun x ↦ x.1.2) h
        obtain ⟨ha_eq, hb_eq⟩ := vecMulVec_inj_of_ne_zero ha₁ hb₁ (add_left_cancel hsum)
        subst ha_eq; subst hb_eq; rfl
      · rintro ⟨⟨M, M'⟩, hTM, hTM', hAdj⟩
        obtain ⟨a, b, ha, hb, hEq⟩ := (shortcodeGraph_adj_iff_vecMulVec M M').mp hAdj
        refine ⟨⟨(M, a, b), hTM, ?_, ha, hb⟩, Subtype.ext (Prod.ext rfl hEq.symm)⟩
        rwa [← hEq]
    exact Nat.card_congr (Equiv.ofBijective f hbij)
  set A := Nat.card {p : Matrix (Fin ℓ) (Fin m) (ZMod 2) × Matrix (Fin ℓ) (Fin m) (ZMod 2) //
    p.1 ∈ T ∧ p.2 ∈ T ∧ (shortcodeGraph ℓ m).Adj p.1 p.2}
  set D := Nat.card {p : Matrix (Fin ℓ) (Fin m) (ZMod 2) × Matrix (Fin ℓ) (Fin m) (ZMod 2) //
    p.1 ∈ T ∧ (shortcodeGraph ℓ m).Adj p.1 p.2}
  set E := Nat.card {t : Triple // t.1 ∈ T ∧ ¬(t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)}
  set N := Nat.card {M : Matrix (Fin ℓ) (Fin m) (ZMod 2) // M ∈ T}
  -- Exact cardinalities `D + E = N * 2^ℓ * 2^m` and `E ≤ N * (2^ℓ + 2^m)`.
  have hDE_eq : D + E = N * (2 ^ ℓ * 2 ^ m) := by
    rw [← hnondeg_den, hpart_den]
    let e : {t : Triple // t.1 ∈ T} ≃
        {M : Matrix (Fin ℓ) (Fin m) (ZMod 2) // M ∈ T} ×
          ((Fin ℓ → ZMod 2) × (Fin m → ZMod 2)) :=
      { toFun := fun t ↦ (⟨t.1.1, t.2⟩, t.1.2)
        invFun := fun p ↦ ⟨(p.1.1, p.2), p.1.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod]
    simp only [N, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hE_le : E ≤ N * (2 ^ ℓ + 2 ^ m) := by
    let e : {t : Triple // t.1 ∈ T ∧ ¬(t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} ≃
        {M : Matrix (Fin ℓ) (Fin m) (ZMod 2) // M ∈ T} ×
          {ab : (Fin ℓ → ZMod 2) × (Fin m → ZMod 2) // ¬(ab.1 ≠ 0 ∧ ab.2 ≠ 0)} :=
      { toFun := fun t ↦ (⟨t.1.1, t.2.1⟩, ⟨t.1.2, t.2.2⟩)
        invFun := fun p ↦ ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [show E = Nat.card {t : Triple // t.1 ∈ T ∧ ¬(t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)} from rfl,
      Nat.card_congr e, Nat.card_prod]
    refine Nat.mul_le_mul_left N ?_
    have hcard_ab :
        Nat.card {ab : (Fin ℓ → ZMod 2) × (Fin m → ZMod 2) // ¬(ab.1 ≠ 0 ∧ ab.2 ≠ 0)} ≤
        Nat.card ((Fin ℓ → ZMod 2) ⊕ (Fin m → ZMod 2)) := by
      refine Nat.card_le_card_of_injective
        (f := fun ab : {ab : (Fin ℓ → ZMod 2) × (Fin m → ZMod 2) //
            ¬(ab.1 ≠ 0 ∧ ab.2 ≠ 0)} ↦
          if ab.1.1 = 0 then Sum.inr ab.1.2 else Sum.inl ab.1.1) ?_
      intro x y h
      apply Subtype.ext
      by_cases hx : x.1.1 = 0 <;> by_cases hy : y.1.1 = 0
      · simp only [hx, hy, ↓reduceIte, Sum.inr.injEq] at h
        exact Prod.ext (hx.trans hy.symm) h
      · simp [hx, hy] at h
      · simp [hx, hy] at h
      · simp only [hx, hy, ↓reduceIte, Sum.inl.injEq] at h
        have hx2 : x.1.2 = 0 := by
          by_contra h'
          exact x.2 ⟨hx, h'⟩
        have hy2 : y.1.2 = 0 := by
          by_contra h'
          exact y.2 ⟨hy, h'⟩
        exact Prod.ext h (hx2.trans hy2.symm)
    have hsum_card :
        Nat.card ((Fin ℓ → ZMod 2) ⊕ (Fin m → ZMod 2)) = 2 ^ ℓ + 2 ^ m := by
      rw [Nat.card_sum]
      simp only [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    omega
  have hD_pos : 0 < D := by
    obtain ⟨M₀, hM₀⟩ := hTne
    let a₀ : Fin ℓ → ZMod 2 := Pi.single ⟨0, hℓ⟩ 1
    let b₀ : Fin m → ZMod 2 := Pi.single ⟨0, hm⟩ 1
    have ha₀ : a₀ ≠ 0 := fun h ↦
      (one_ne_zero (α := ZMod 2)) (by simpa [a₀] using congrFun h ⟨0, hℓ⟩)
    have hb₀ : b₀ ≠ 0 := fun h ↦
      (one_ne_zero (α := ZMod 2)) (by simpa [b₀] using congrFun h ⟨0, hm⟩)
    have hne : Nonempty {p : Matrix (Fin ℓ) (Fin m) (ZMod 2) × Matrix (Fin ℓ) (Fin m) (ZMod 2) //
        p.1 ∈ T ∧ (shortcodeGraph ℓ m).Adj p.1 p.2} :=
      ⟨⟨(M₀, M₀ + Matrix.vecMulVec a₀ b₀), hM₀,
        (shortcodeGraph_adj_iff_vecMulVec _ _).mpr ⟨a₀, b₀, ha₀, hb₀, rfl⟩⟩⟩
    exact Nat.card_pos_iff.mpr ⟨hne, Subtype.finite⟩
  have hN_pos : 0 < N := by
    obtain ⟨M₀, hM₀⟩ := hTne
    exact Nat.card_pos_iff.mpr ⟨⟨⟨M₀, hM₀⟩⟩, Subtype.finite⟩
  rw [shortcodeStayProb_eq, graphStayProb_eq, ← hpart_num, ← hpart_den, hdeg_stay,
    hnondeg_num, hnondeg_den]
  have hD_posR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hDE_posR : (0 : ℝ) < ((D + E : ℕ) : ℝ) := by positivity
  have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hstep1 : ((A + E : ℕ) : ℝ) / ((D + E : ℕ) : ℝ) =
      (A : ℝ) / ((D + E : ℕ) : ℝ) + (E : ℝ) / ((D + E : ℕ) : ℝ) := by
    push_cast
    exact add_div _ _ _
  have hstep2 : (A : ℝ) / ((D + E : ℕ) : ℝ) ≤ (A : ℝ) / (D : ℝ) := by
    have hle : (D : ℝ) ≤ ((D + E : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right D E
    exact div_le_div_of_nonneg_left (by positivity) hD_posR hle
  have hstep3 : (E : ℝ) / ((D + E : ℕ) : ℝ) ≤ 1 / (2 : ℝ) ^ m + 1 / (2 : ℝ) ^ ℓ := by
    rw [hDE_eq]
    have hE_leR : (E : ℝ) ≤ (N : ℝ) * ((2 : ℝ) ^ ℓ + (2 : ℝ) ^ m) := by
      exact_mod_cast hE_le
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ * (2 : ℝ) ^ m := by positivity
    have hden_eq : ((N * (2 ^ ℓ * 2 ^ m) : ℕ) : ℝ) = (N : ℝ) * ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ m) := by
      push_cast; ring
    rw [hden_eq]
    calc
      (E : ℝ) / ((N : ℝ) * ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ m))
          ≤ ((N : ℝ) * ((2 : ℝ) ^ ℓ + (2 : ℝ) ^ m)) /
              ((N : ℝ) * ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ m)) :=
            div_le_div_of_nonneg_right hE_leR (by positivity)
      _ = ((2 : ℝ) ^ ℓ + (2 : ℝ) ^ m) / ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ m) := by
            rw [mul_div_mul_left _ _ (ne_of_gt hN_posR)]
      _ = 1 / (2 : ℝ) ^ m + 1 / (2 : ℝ) ^ ℓ := by
            field_simp
  linarith

/-! ### 2. Singleton Nice Sets in Small Dimensions -/

/-- Any singleton `{M₀}` in `Mat_{ℓ, m}(𝔽₂)` is `ℓ`-nice (cut out by `ℓ` standard-basis left
constraints). -/
private lemma singleton_isShortcodeNiceSet_left {ℓ m : ℕ}
    (M₀ : Matrix (Fin ℓ) (Fin m) (ZMod 2)) :
    IsShortcodeNiceSet ℓ ({M₀} : Set (Matrix (Fin ℓ) (Fin m) (ZMod 2))) := by
  rw [isShortcodeNiceSet_iff]
  refine ⟨ℓ, 0, by omega, Fin.elim0, Fin.elim0,
    fun i ↦ Pi.single i (1 : ZMod 2), fun i ↦ M₀ i, ?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g _ i
    exact Fin.elim0 i
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hi := congrFun hg i
    simpa [Finset.sum_apply, Pi.single_apply] using hi
  · ext M
    simp only [Set.mem_singleton_iff, mem_shortcodeConstraintSet]
    constructor
    · rintro rfl
      refine ⟨fun i ↦ Fin.elim0 i, fun i ↦ ?_⟩
      ext j
      simp [Matrix.vecMul, dotProduct, Pi.single_apply]
    · rintro ⟨_, hleft⟩
      ext i j
      have hij := congrFun (hleft i) j
      simpa [Matrix.vecMul, dotProduct, Pi.single_apply] using hij

/-- Any singleton `{M₀}` in `Mat_{ℓ, m}(𝔽₂)` is `m`-nice (cut out by `m` standard-basis right
constraints). -/
private lemma singleton_isShortcodeNiceSet_right {ℓ m : ℕ}
    (M₀ : Matrix (Fin ℓ) (Fin m) (ZMod 2)) :
    IsShortcodeNiceSet m ({M₀} : Set (Matrix (Fin ℓ) (Fin m) (ZMod 2))) := by
  rw [isShortcodeNiceSet_iff]
  refine ⟨0, m, by omega, fun j ↦ Pi.single j (1 : ZMod 2), fun j i ↦ M₀ i j,
    Fin.elim0, Fin.elim0, ?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hj := congrFun hg j
    simpa [Finset.sum_apply, Pi.single_apply] using hj
  · rw [Fintype.linearIndependent_iff]
    intro g _ i
    exact Fin.elim0 i
  · ext M
    simp only [Set.mem_singleton_iff, mem_shortcodeConstraintSet]
    constructor
    · rintro rfl
      refine ⟨fun j ↦ ?_, fun i ↦ Fin.elim0 i⟩
      ext i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    · rintro ⟨hright, _⟩
      ext i j
      have hij := congrFun (hright j) i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hij

/-- Density of a set `S` inside any singleton `{x}` with `x ∈ S` is `1`. -/
private lemma subsetDensity_singleton {α : Type*} {S : Set α} {x : α} (hx : x ∈ S) :
    subsetDensity S {x} = 1 := by
  rw [subsetDensity_eq]
  have h1 : Nat.card {y : α // y ∈ S ∧ y ∈ ({x} : Set α)} = 1 := by
    refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b ↦ ?_⟩, ⟨⟨x, hx, rfl⟩⟩⟩
    exact Subtype.ext (a.2.2.trans b.2.2.symm)
  have h2 : Nat.card {y : α // y ∈ ({x} : Set α)} = 1 := by
    refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b ↦ ?_⟩, ⟨⟨x, rfl⟩⟩⟩
    exact Subtype.ext (a.2.trans b.2.symm)
  rw [h1, h2]
  norm_num

/-! ### 3. Lemma 24 / Theorem 11: Equivalence of Expansion Hypotheses -/

/-- **Lemma 24 / Theorem 11 (`←` direction)**: the Degree-2 Shortcode Expansion Hypothesis
(Hypothesis 8) implies the Grassmann Expansion Hypothesis (Hypothesis 6). -/
public theorem shortcodeExpansion_implies_grassmannExpansion
    (hSE : ShortcodeExpansionConjecture) : GrassmannExpansionConjecture := by
  classical
  rw [grassmannExpansionConjecture_iff]
  intro η hη0 hη1
  obtain ⟨δ, hδ0, r, hSE_spec⟩ := (shortcodeExpansionConjecture_iff.mp hSE) (1 - η) (by linarith)
  refine ⟨(288 / 1000 : ℝ) * δ, by positivity, r, ?_⟩
  intro ℓ n hℓ hℓn S hSne hExp
  -- Step 1: Convert `graphExpansion < η` to `graphStayProb ≥ 1 - η`.
  have hStay : graphStayProb (grassmannGraph ℓ n) S ≥ 1 - η := by
    obtain ⟨V₀, hV₀⟩ := hSne
    have hdeg_pos : 0 < Nat.card {W : GrassmannVertex ℓ n // (grassmannGraph ℓ n).Adj V₀ W} := by
      rw [card_neighbors_grassmannGraph hℓ hℓn.le V₀]
      have h1 : 1 < 2 ^ ℓ := Nat.one_lt_pow (by omega) (by decide)
      have h2 : 1 < 2 ^ (n - ℓ) := Nat.one_lt_pow (by omega) (by decide)
      exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    obtain ⟨⟨W₀, hAdj⟩⟩ := Nat.card_pos_iff.mp hdeg_pos |>.1
    have hsum := graphExpansion_add_graphStayProb (grassmannGraph ℓ n) S ⟨⟨(V₀, W₀), hV₀, hAdj⟩⟩
    linarith
  -- Step 2: Apply Lemma 21 to find a basis `B` with nonempty `T = {M | φ_B⁻¹ M ∈ S}`
  -- having `graphStayProb ≥ 1 - η`, hence `shortcodeStayProb T ≥ 1 - η`.
  obtain ⟨B, hTne, hTstayG⟩ := exists_basis_shortcode_graphStayProb_ge hℓ hℓn hSne hStay
  let T : Set (Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2)) :=
    {M | shortcodeToGrassmann hℓn.le B M ∈ S}
  have hTstay : shortcodeStayProb T ≥ 1 - η :=
    le_trans hTstayG (graphStayProb_le_shortcodeStayProb hℓ (by omega) hTne)
  -- Step 3: Apply the Shortcode Expansion Hypothesis to `T`.
  obtain ⟨r', hr'_le, U, hUnice, hUne, hUdens⟩ :=
    hSE_spec ℓ (n - ℓ) hℓ (by omega) T hTne hTstay
  -- Step 4: Pull back the `r'`-nice set `U` via Lemma 22 (converse) to an `r'`-nice set `F`
  -- in `𝒢(ℓ, n)` with `φ_B⁻¹ '' U = F ∩ 𝒱_ℓ(B)`.
  obtain ⟨F, hFnice, hFimg⟩ := preimage_shortcodeNiceSet_eq_inter hℓn.le B hUnice
  obtain ⟨Q, W, hQW_dim, rfl⟩ := (isGrassmannNiceSet_iff r' F).mp hFnice
  refine ⟨Q, W, by omega, ?_⟩
  -- Nonemptiness of `F ∩ 𝒱_ℓ(B)` from `U.Nonempty`.
  have hFinter_ne : (grassmannNiceSet ℓ n Q W ∩ fullProjSet hℓn.le B).Nonempty := by
    obtain ⟨M₀, hM₀⟩ := hUne
    rw [← hFimg]
    exact ⟨shortcodeToGrassmann hℓn.le B M₀, M₀, hM₀, rfl⟩
  -- `|U| = |F ∩ 𝒱_ℓ(B)|` and `|T ∩ U| ≤ |S ∩ F|`.
  have hU_iff : ∀ M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2),
      M ∈ U ↔ shortcodeToGrassmann hℓn.le B M ∈ grassmannNiceSet ℓ n Q W := by
    intro M
    constructor
    · intro hM
      have hmem : shortcodeToGrassmann hℓn.le B M ∈
          grassmannNiceSet ℓ n Q W ∩ fullProjSet hℓn.le B := by
        rw [← hFimg]
        exact ⟨M, hM, rfl⟩
      exact hmem.1
    · intro hM
      have hmem : shortcodeToGrassmann hℓn.le B M ∈
          shortcodeToGrassmann hℓn.le B '' U := by
        rw [hFimg]
        exact ⟨hM, shortcodeToGrassmann_mem_fullProjSet hℓn.le B M⟩
      rcases hmem with ⟨M', hM', hEq⟩
      rwa [← shortcodeToGrassmann_injective hℓn.le B hEq]
  have hU_card :
      Nat.card {M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2) // M ∈ U} =
      Nat.card {V : GrassmannVertex ℓ n //
        V ∈ grassmannNiceSet ℓ n Q W ∧ V ∈ fullProjSet hℓn.le B} := by
    refine Nat.card_congr
      { toFun := fun M ↦ ⟨shortcodeToGrassmann hℓn.le B M.1,
          (hU_iff M.1).mp M.2, shortcodeToGrassmann_mem_fullProjSet hℓn.le B M.1⟩
        invFun := fun V ↦ ⟨grassmannToShortcode hℓn.le B V.1 V.2.2,
          (hU_iff _).mpr (by simpa [shortcodeToGrassmann_grassmannToShortcode] using V.2.1)⟩
        left_inv := fun M ↦ Subtype.ext (grassmannToShortcode_shortcodeToGrassmann hℓn.le B M.1)
        right_inv := fun V ↦
          Subtype.ext (shortcodeToGrassmann_grassmannToShortcode hℓn.le B V.2.2) }
  have hTU_le :
      Nat.card {M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2) // M ∈ T ∧ M ∈ U} ≤
      Nat.card {V : GrassmannVertex ℓ n // V ∈ S ∧ V ∈ grassmannNiceSet ℓ n Q W} := by
    refine Nat.card_le_card_of_injective
      (f := fun M : {M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2) // M ∈ T ∧ M ∈ U} ↦
        (⟨shortcodeToGrassmann hℓn.le B M.1, M.2.1, (hU_iff M.1).mp M.2.2⟩ :
          {V : GrassmannVertex ℓ n // V ∈ S ∧ V ∈ grassmannNiceSet ℓ n Q W})) ?_
    intro M₁ M₂ h
    exact Subtype.ext (shortcodeToGrassmann_injective hℓn.le B (congrArg Subtype.val h))
  -- Combine with the Euler-product projection density bound `|F ∩ 𝒱_ℓ(B)| ≥ (288/1000) |F|`.
  have hProj := card_fullProj_inter_niceSet_ge hℓn.le B Q W hFinter_ne
  have hU_pos : (0 : ℝ) < (Nat.card {M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2) // M ∈ U} : ℝ) := by
    obtain ⟨M₀, hM₀⟩ := hUne
    exact_mod_cast Nat.card_pos_iff.mpr ⟨⟨⟨M₀, hM₀⟩⟩, Subtype.finite⟩
  have hF_pos : (0 : ℝ) <
      (Nat.card {V : GrassmannVertex ℓ n // V ∈ grassmannNiceSet ℓ n Q W} : ℝ) := by
    obtain ⟨V₀, hV₀, _⟩ := hFinter_ne
    exact_mod_cast Nat.card_pos_iff.mpr ⟨⟨⟨V₀, hV₀⟩⟩, Subtype.finite⟩
  rw [subsetDensity_eq] at hUdens ⊢
  have h1 : δ * (Nat.card {M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2) // M ∈ U} : ℝ) ≤
      (Nat.card {M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2) // M ∈ T ∧ M ∈ U} : ℝ) :=
    (le_div_iff₀ hU_pos).mp hUdens
  have h2 : (Nat.card {M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2) // M ∈ T ∧ M ∈ U} : ℝ) ≤
      (Nat.card {V : GrassmannVertex ℓ n // V ∈ S ∧ V ∈ grassmannNiceSet ℓ n Q W} : ℝ) := by
    exact_mod_cast hTU_le
  have h3 : (288 / 1000 : ℝ) *
      (Nat.card {V : GrassmannVertex ℓ n // V ∈ grassmannNiceSet ℓ n Q W} : ℝ) ≤
      (Nat.card {M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2) // M ∈ U} : ℝ) := by
    rw [hU_card]
    exact hProj
  rw [ge_iff_le, le_div_iff₀ hF_pos]
  nlinarith

/-- Helper for the large-dimension case of `grassmannExpansion_implies_shortcodeExpansion`,
parameterized directly by `1 ≤ ℓ < n` and `m = n - ℓ` to avoid matrix reindexing. -/
private lemma grassmannExpansion_implies_shortcode_large {ℓ n rG : ℕ} {η₀ δ : ℝ}
    (hℓ : 1 ≤ ℓ) (hℓn : ℓ < n) (hη0 : 0 < η₀) (hδ0 : 0 < δ)
    (hGE_spec : ∀ S : Set (GrassmannVertex ℓ n), S.Nonempty →
      graphExpansion (grassmannGraph ℓ n) S < 1 - η₀ / 5 →
      ∃ (Q W : Submodule (ZMod 2) (Fin n → ZMod 2)),
        Module.finrank (ZMod 2) Q + (n - Module.finrank (ZMod 2) W) ≤ rG ∧
        subsetDensity S (grassmannNiceSet ℓ n Q W) ≥ δ)
    {S : Set (Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2))} (hSne : S.Nonempty)
    (hStayG : graphStayProb (shortcodeGraph ℓ (n - ℓ)) S ≥ η₀ / 2) :
    ∃ r' ≤ rG, ∃ T : Set (Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2)),
      IsShortcodeNiceSet r' T ∧ T.Nonempty ∧ subsetDensity S T ≥ δ := by
  classical
  let B : BasisEquiv n := LinearEquiv.refl (ZMod 2) (Fin n → ZMod 2)
  let S' : Set (GrassmannVertex ℓ n) := shortcodeToGrassmann hℓn.le B '' S
  have hS'ne : S'.Nonempty := by
    obtain ⟨M₀, hM₀⟩ := hSne
    exact ⟨shortcodeToGrassmann hℓn.le B M₀, M₀, hM₀, rfl⟩
  -- Step 1: Lemma 20 gives staying probability ≥ η₀ / 4 in `𝒢(ℓ, n)`, hence expansion < 1 - η₀ / 5.
  have hS'stay : graphStayProb (grassmannGraph ℓ n) S' ≥ (η₀ / 2) / 2 :=
    preimage_graphStayProb_ge_half hℓ hℓn B hStayG
  have hS'exp : graphExpansion (grassmannGraph ℓ n) S' < 1 - η₀ / 5 := by
    obtain ⟨V₀, hV₀⟩ := hS'ne
    have hdeg_pos : 0 < Nat.card {W : GrassmannVertex ℓ n // (grassmannGraph ℓ n).Adj V₀ W} := by
      rw [card_neighbors_grassmannGraph hℓ hℓn.le V₀]
      have h1 : 1 < 2 ^ ℓ := Nat.one_lt_pow (by omega) (by decide)
      have h2 : 1 < 2 ^ (n - ℓ) := Nat.one_lt_pow (by omega) (by decide)
      exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    obtain ⟨⟨W₀, hAdj⟩⟩ := Nat.card_pos_iff.mp hdeg_pos |>.1
    have hsum := graphExpansion_add_graphStayProb (grassmannGraph ℓ n) S' ⟨⟨(V₀, W₀), hV₀, hAdj⟩⟩
    linarith
  -- Step 2: Apply Grassmann Expansion Hypothesis to `S'`.
  obtain ⟨Q, W, hr'_le, hFdens⟩ := hGE_spec S' hS'ne hS'exp
  set r' := Module.finrank (ZMod 2) Q + (n - Module.finrank (ZMod 2) W)
  let F := grassmannNiceSet ℓ n Q W
  -- Step 3: Since `subsetDensity S' F ≥ δ > 0`, `S' ∩ F` is nonempty; hence `F ∩ 𝒱_ℓ(B)` is too.
  have hS'F_ne : (S' ∩ F).Nonempty := by
    by_contra hempty
    have h0 : Nat.card {V : GrassmannVertex ℓ n // V ∈ S' ∧ V ∈ F} = 0 := by
      rw [Nat.card_eq_zero]
      left
      refine ⟨fun ⟨V, h1, h2⟩ ↦ hempty ⟨V, h1, h2⟩⟩
    rw [subsetDensity_eq, h0] at hFdens
    simp only [Nat.cast_zero, zero_div] at hFdens
    linarith
  have hFproj_ne : (F ∩ fullProjSet hℓn.le B).Nonempty := by
    obtain ⟨V₀, ⟨M₀, _, rfl⟩, hV₀F⟩ := hS'F_ne
    exact ⟨shortcodeToGrassmann hℓn.le B M₀, hV₀F,
      shortcodeToGrassmann_mem_fullProjSet hℓn.le B M₀⟩
  -- Step 4: Apply Lemma 22 (forward) to obtain an `r'`-nice set `T = {M | φ_B⁻¹ M ∈ F}`.
  have hFnice : IsGrassmannNiceSet r' F := (isGrassmannNiceSet_iff r' F).mpr ⟨Q, W, rfl, rfl⟩
  let T : Set (Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2)) :=
    {M | shortcodeToGrassmann hℓn.le B M ∈ F}
  have hTnice : IsShortcodeNiceSet r' T :=
    image_grassmannNiceSet_isShortcodeNiceSet hℓn.le B hFnice hFproj_ne
  have hTne : T.Nonempty := by
    obtain ⟨V₀, ⟨M₀, _, rfl⟩, hV₀F⟩ := hS'F_ne
    exact ⟨M₀, hV₀F⟩
  -- Step 5: Compare densities: `|S ∩ T| = |S' ∩ F|` and `|T| ≤ |F|`.
  have hST_eq :
      Nat.card {M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2) // M ∈ S ∧ M ∈ T} =
      Nat.card {V : GrassmannVertex ℓ n // V ∈ S' ∧ V ∈ F} := by
    let f : {M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2) // M ∈ S ∧ M ∈ T} →
        {V : GrassmannVertex ℓ n // V ∈ S' ∧ V ∈ F} := fun M ↦
      ⟨shortcodeToGrassmann hℓn.le B M.1, ⟨M.1, M.2.1, rfl⟩, M.2.2⟩
    have hbij : Function.Bijective f := by
      constructor
      · intro M₁ M₂ h
        exact Subtype.ext (shortcodeToGrassmann_injective hℓn.le B (congrArg Subtype.val h))
      · rintro ⟨V, ⟨M, hMS, rfl⟩, hVF⟩
        exact ⟨⟨M, hMS, hVF⟩, rfl⟩
    exact Nat.card_congr (Equiv.ofBijective f hbij)
  have hT_le_F :
      Nat.card {M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2) // M ∈ T} ≤
      Nat.card {V : GrassmannVertex ℓ n // V ∈ F} := by
    refine Nat.card_le_card_of_injective
      (f := fun M : {M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2) // M ∈ T} ↦
        (⟨shortcodeToGrassmann hℓn.le B M.1, M.2⟩ :
          {V : GrassmannVertex ℓ n // V ∈ F})) ?_
    intro M₁ M₂ h
    exact Subtype.ext (shortcodeToGrassmann_injective hℓn.le B (congrArg Subtype.val h))
  refine ⟨r', hr'_le, T, hTnice, hTne, ?_⟩
  rw [subsetDensity_eq] at hFdens ⊢
  rw [hST_eq]
  have hT_pos : (0 : ℝ) <
      (Nat.card {M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2) // M ∈ T} : ℝ) := by
    obtain ⟨M₀, hM₀⟩ := hTne
    exact_mod_cast Nat.card_pos_iff.mpr ⟨⟨⟨M₀, hM₀⟩⟩, Subtype.finite⟩
  have hT_le_FR : (Nat.card {M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2) // M ∈ T} : ℝ) ≤
      (Nat.card {V : GrassmannVertex ℓ n // V ∈ F} : ℝ) := by
    exact_mod_cast hT_le_F
  exact le_trans hFdens (div_le_div_of_nonneg_left (by positivity) hT_pos hT_le_FR)

/-- **Lemma 24 / Theorem 11 (`→` direction)**: the Grassmann Expansion Hypothesis (Hypothesis 6)
implies the Degree-2 Shortcode Expansion Hypothesis (Hypothesis 8). -/
public theorem grassmannExpansion_implies_shortcodeExpansion
    (hGE : GrassmannExpansionConjecture) : ShortcodeExpansionConjecture := by
  classical
  rw [shortcodeExpansionConjecture_iff]
  intro η hη0
  let η₀ : ℝ := min η 1
  have hη₀_pos : 0 < η₀ := lt_min hη0 one_pos
  have hη₀_le1 : η₀ ≤ 1 := min_le_right η 1
  have hη₀_le : η₀ ≤ η := min_le_left η 1
  obtain ⟨δ, hδ0, rG, hGE_spec⟩ :=
    (grassmannExpansionConjecture_iff.mp hGE) (1 - η₀ / 5) (by linarith) (by linarith)
  -- Choose threshold `r₀` with `2^r₀ > 4 / η₀`, so `2⁻ˡ + 2⁻ᵐ < η₀ / 2` whenever `r₀ < ℓ, m`.
  obtain ⟨r₀, hr₀_nat⟩ := exists_nat_gt (4 / η₀)
  have hr₀ : (4 / η₀ : ℝ) < (2 : ℝ) ^ r₀ := by
    have h1 : (r₀ : ℝ) < ((2 ^ r₀ : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
    push_cast at h1
    linarith
  refine ⟨min δ 1, lt_min hδ0 one_pos, max rG r₀, ?_⟩
  intro ℓ m hℓ hm S hSne hStay
  by_cases hℓ_small : ℓ ≤ r₀
  · -- Small-`ℓ` case: any singleton `{M₀} ⊆ S` is `ℓ`-nice (`ℓ ≤ max rG r₀`) with density `1`.
    obtain ⟨M₀, hM₀⟩ := hSne
    refine ⟨ℓ, le_trans hℓ_small (le_max_right rG r₀), {M₀},
      singleton_isShortcodeNiceSet_left M₀, ⟨M₀, rfl⟩, ?_⟩
    rw [subsetDensity_singleton hM₀]
    exact min_le_right δ 1
  · by_cases hm_small : m ≤ r₀
    · -- Small-`m` case: any singleton `{M₀} ⊆ S` is `m`-nice (`m ≤ max rG r₀`) with density `1`.
      obtain ⟨M₀, hM₀⟩ := hSne
      refine ⟨m, le_trans hm_small (le_max_right rG r₀), {M₀},
        singleton_isShortcodeNiceSet_right M₀, ⟨M₀, rfl⟩, ?_⟩
      rw [subsetDensity_singleton hM₀]
      exact min_le_right δ 1
    · -- Large-dimension case (`r₀ < ℓ` and `r₀ < m`): degenerate contribution is `< η₀ / 2`,
      -- so `graphStayProb (shortcodeGraph ℓ m) S ≥ η₀ / 2`, and we transfer via Lemma 20 & 22.
      have hr₀_lt_ℓ : r₀ < ℓ := Nat.lt_of_not_le hℓ_small
      have hr₀_lt_m : r₀ < m := Nat.lt_of_not_le hm_small
      have hpow_ℓ : (4 / η₀ : ℝ) < (2 : ℝ) ^ ℓ :=
        lt_trans hr₀ (pow_lt_pow_right₀ (by norm_num) hr₀_lt_ℓ)
      have hpow_m : (4 / η₀ : ℝ) < (2 : ℝ) ^ m :=
        lt_trans hr₀ (pow_lt_pow_right₀ (by norm_num) hr₀_lt_m)
      have hinv_ℓ : 1 / (2 : ℝ) ^ ℓ < η₀ / 4 := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : (4 : ℝ) < η₀ * (2 : ℝ) ^ ℓ := by
          have := (div_lt_iff₀ hη₀_pos).mp hpow_ℓ
          linarith
        linarith
      have hinv_m : 1 / (2 : ℝ) ^ m < η₀ / 4 := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : (4 : ℝ) < η₀ * (2 : ℝ) ^ m := by
          have := (div_lt_iff₀ hη₀_pos).mp hpow_m
          linarith
        linarith
      have hStay_ub := shortcodeStayProb_le_graphStayProb_add hℓ hm hSne
      have hStayG : graphStayProb (shortcodeGraph ℓ m) S ≥ η₀ / 2 := by linarith
      obtain ⟨n, hℓn, rfl⟩ : ∃ n : ℕ, ℓ < n ∧ m = n - ℓ := ⟨ℓ + m, by omega, by omega⟩
      obtain ⟨r', hr'_le, T, hTnice, hTne, hTdens⟩ :=
        grassmannExpansion_implies_shortcode_large hℓ hℓn hη₀_pos hδ0
          (hGE_spec ℓ n hℓ hℓn) hSne hStayG
      exact ⟨r', le_trans hr'_le (le_max_left rG r₀), T, hTnice, hTne,
        le_trans (min_le_left δ 1) hTdens⟩

/-- **Theorem 11 / Lemma 24**: the Grassmann Expansion Hypothesis (Hypothesis 6) is equivalent to
the Degree-2 Shortcode Expansion Hypothesis (Hypothesis 8). -/
public theorem grassmannExpansion_iff_shortcodeExpansion :
    GrassmannExpansionConjecture ↔ ShortcodeExpansionConjecture :=
  ⟨grassmannExpansion_implies_shortcodeExpansion, shortcodeExpansion_implies_grassmannExpansion⟩

/-! ### 4. Concrete Intended-Domain Non-Vacuity & Sharpness Witnesses -/

/-- Intended-domain witness: every vertex of `𝒢(2, 4)` has exact degree `18 = 2 * 3 * 3`. -/
public theorem grassmann_degree_2_4 (V : GrassmannVertex 2 4) :
    Nat.card {W : GrassmannVertex 2 4 // (grassmannGraph 2 4).Adj V W} = 18 := by
  rw [card_neighbors_grassmannGraph (by decide : 1 ≤ 2) (by decide : 2 ≤ 4) V]
  norm_num

/-- Intended-domain witness: every vertex of `𝒮_{2, 2}` has exact degree `9 = 3 * 3`. -/
public theorem shortcode_degree_2_2 (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    Nat.card {N : Matrix (Fin 2) (Fin 2) (ZMod 2) // (shortcodeGraph 2 2).Adj M N} = 9 := by
  rw [card_neighbors_shortcodeGraph M]
  norm_num

/-- Intended-domain witness for Fact 1: the linear labeling on `𝒢(2, 4)` induced by the first
coordinate functional passes Test 1 with probability `1`. -/
public theorem grassmann_completeness_witness_2_4 :
    grassmannTestProb (grassmannLinearLabeling 2 (LinearMap.proj (R := ZMod 2) (0 : Fin 4))) = 1 :=
  grassmann_completeness (by decide : 1 ≤ 2) (by decide : 2 < 4)
    (LinearMap.proj (R := ZMod 2) (0 : Fin 4))

/-- Intended-domain witness for Fact 3: the row-evaluation labeling `M ↦ M *ᵥ e₀ + 1` on
`Mat_{2, 2}(𝔽₂)` passes Test 2 with probability `1`. -/
public theorem shortcode_completeness_witness_2_2 :
    shortcode2to2TestProb
      (shortcodeRowEval 2 (Pi.single (0 : Fin 2) (1 : ZMod 2)) (1 : ZMod 2)) = 1 :=
  shortcode_completeness 2 (Pi.single 0 1) 1

/-- Intended-domain witness for Lemma 12: on `2 × 2 × 2` tensors over `𝔽₂`, the degree-3 linear
labeling with `y = e₀, z = e₀` passes Test 4 (with nonzero `a`) with exact probability `3 / 4`. -/
public theorem degree3_shortcode_witness_2_2_2 :
    degree3UniqueTestProbNonzeroA
      (degree3LinearLabeling 2 (Pi.single (0 : Fin 2) (1 : ZMod 2))
        (Pi.single (0 : Fin 2) (1 : ZMod 2))) = 3 / 4 := by
  have hy : (Pi.single (0 : Fin 2) (1 : ZMod 2) : Fin 2 → ZMod 2) ≠ 0 := fun h ↦
    (one_ne_zero (α := ZMod 2)) (by simpa using congrFun h 0)
  exact degree3_shortcode_completeness_exact (by decide : 1 ≤ 2) hy hy

/-- **Sharpness witness for Lemma 22**: in `𝒢(2, 4)` with the standard basis `B = id`,
the `1`-nice set `S = grassmannNiceSet 2 4 ⊥ {v | v 0 = 0}` is nonempty (`span {e₁, e₂} ∈ S`),
yet `S ∩ 𝒱₂(id) = ∅`, and `∅` is **not** a `1`-nice set in `𝒮_{2, 2}`. Thus the nonemptiness
side-condition `(S ∩ fullProjSet hℓn B).Nonempty` in Lemma 22 is mathematically necessary. -/
public theorem lemma22_nonempty_necessary :
    ∃ (S : Set (GrassmannVertex 2 4)),
      IsGrassmannNiceSet 1 S ∧
      S.Nonempty ∧
      S ∩ fullProjSet (by decide : 2 ≤ 4) (LinearEquiv.refl (ZMod 2) (Fin 4 → ZMod 2)) = ∅ ∧
      ¬ IsShortcodeNiceSet 1
        ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) |
          shortcodeToGrassmann (by decide : 2 ≤ 4)
            (LinearEquiv.refl (ZMod 2) (Fin 4 → ZMod 2)) M ∈ S}) := by
  let B : BasisEquiv 4 := LinearEquiv.refl (ZMod 2) (Fin 4 → ZMod 2)
  let h24 : 2 ≤ 4 := by decide
  let L : (Fin 4 → ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj (R := ZMod 2) (0 : Fin 4)
  let W : Submodule (ZMod 2) (Fin 4 → ZMod 2) := LinearMap.ker L
  let S : Set (GrassmannVertex 2 4) := grassmannNiceSet 2 4 ⊥ W
  have hW_dim : Module.finrank (ZMod 2) W = 3 := by
    have hsurj : LinearMap.range L = ⊤ := by
      rw [eq_top_iff]
      intro c _
      exact ⟨c • Pi.single 0 1, by simp [L]⟩
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    rw [hsurj, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      Module.finrank_self] at hrk
    change Module.finrank (ZMod 2) (LinearMap.ker L) = 3
    omega
  have hSnice : IsGrassmannNiceSet 1 S := by
    rw [isGrassmannNiceSet_iff]
    refine ⟨⊥, W, ?_, rfl⟩
    rw [finrank_bot, hW_dim]
  have hSne : S.Nonempty := by
    let v : Fin 2 → Fin 4 → ZMod 2 := ![Pi.single 1 1, Pi.single 2 1]
    have hv_indep : LinearIndependent (ZMod 2) v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h1 : g 0 = 0 := by
        have := congrFun hg 1
        simpa [Fin.sum_univ_two, v] using this
      have h2 : g 1 = 0 := by
        have := congrFun hg 2
        simpa [Fin.sum_univ_two, v] using this
      intro i
      fin_cases i <;> assumption
    let V : GrassmannVertex 2 4 :=
      ⟨Submodule.span (ZMod 2) (Set.range v), by
        rw [finrank_span_eq_card hv_indep, Fintype.card_fin]⟩
    refine ⟨V, mem_grassmannNiceSet.mpr ⟨bot_le, ?_⟩⟩
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp [W, L, v]
  have hinter_empty : S ∩ fullProjSet h24 B = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro V ⟨hVS, hVB⟩
    have hVW : V.1 ≤ W := (mem_grassmannNiceSet.mp hVS).2
    have htop : (V.1.map B.symm.toLinearMap).map (firstProj h24) = ⊤ :=
      (mem_fullProjSet h24 B V).mp hVB
    have he0 : Pi.single (0 : Fin 2) (1 : ZMod 2) ∈
        (V.1.map B.symm.toLinearMap).map (firstProj h24) := by
      rw [htop]; trivial
    rcases Submodule.mem_map.mp he0 with ⟨w, hw, hwe0⟩
    rcases Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩
    have hu0 : u 0 = 0 := hVW hu
    have h1 : firstProj h24 (B.symm u) 0 = 1 := by
      simpa using congrFun hwe0 0
    have h0 : firstProj h24 (B.symm u) 0 = 0 := by
      simpa [B] using hu0
    exact (one_ne_zero (α := ZMod 2)) (h1.symm.trans h0)
  have hpre_empty :
      ({M : Matrix (Fin 2) (Fin 2) (ZMod 2) | shortcodeToGrassmann h24 B M ∈ S} : Set _) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro M hM
    have hmem : shortcodeToGrassmann h24 B M ∈ S ∩ fullProjSet h24 B :=
      ⟨hM, shortcodeToGrassmann_mem_fullProjSet h24 B M⟩
    rw [hinter_empty] at hmem
    exact hmem
  have hnot_nice : ¬ IsShortcodeNiceSet 1 (∅ : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
    intro h
    obtain ⟨r₁, r₂, hr12, q, t, rL, sL, hq_indep, hrL_indep, hempty⟩ :=
      (isShortcodeNiceSet_iff 1 _).mp h
    have hcases : (r₁ = 1 ∧ r₂ = 0) ∨ (r₁ = 0 ∧ r₂ = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- `r₁ = 1, r₂ = 0`: `rL 0 ≠ 0`, so `rL 0 ᵥ* M = sL 0` has a solution `M`.
      have hr0 : rL 0 ≠ 0 := hrL_indep.ne_zero 0
      have hex_i : ∃ i₀ : Fin 2, rL 0 i₀ = 1 := by
        by_contra hnot
        push Not at hnot
        apply hr0
        ext i
        rcases zmod_two_eq_zero_or_one (rL 0 i) with hi | hi
        · exact hi
        · exact absurd hi (hnot i)
      obtain ⟨i₀, hi₀⟩ := hex_i
      let M : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
        Matrix.of fun i j ↦ if i = i₀ then sL 0 j else 0
      have hM_mem : M ∈ shortcodeConstraintSet q t rL sL := by
        rw [mem_shortcodeConstraintSet]
        refine ⟨fun i ↦ Fin.elim0 i, fun j ↦ ?_⟩
        fin_cases j
        ext k
        simp [M, Matrix.vecMul, dotProduct, hi₀]
      rw [← hempty] at hM_mem
      exact hM_mem
    · -- `r₁ = 0, r₂ = 1`: `q 0 ≠ 0`, so `M *ᵥ q 0 = t 0` has a solution `M`.
      have hq0 : q 0 ≠ 0 := hq_indep.ne_zero 0
      have hex_j : ∃ j₀ : Fin 2, q 0 j₀ = 1 := by
        by_contra hnot
        push Not at hnot
        apply hq0
        ext j
        rcases zmod_two_eq_zero_or_one (q 0 j) with hj | hj
        · exact hj
        · exact absurd hj (hnot j)
      obtain ⟨j₀, hj₀⟩ := hex_j
      let M : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
        Matrix.of fun i j ↦ if j = j₀ then t 0 i else 0
      have hM_mem : M ∈ shortcodeConstraintSet q t rL sL := by
        rw [mem_shortcodeConstraintSet]
        refine ⟨fun i ↦ ?_, fun j ↦ Fin.elim0 j⟩
        fin_cases i
        ext k
        simp [M, Matrix.mulVec, dotProduct, hj₀]
      rw [← hempty] at hM_mem
      exact hM_mem
  refine ⟨S, hSnice, hSne, hinter_empty, ?_⟩
  rw [hpre_empty]
  exact hnot_nice

end Papers.lipics_itcs_2019_9
