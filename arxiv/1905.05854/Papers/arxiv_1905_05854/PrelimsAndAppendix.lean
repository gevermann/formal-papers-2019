module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Jokić, Ivica Nakić, "On Structured
   Lyapunov Functions and Dissipativity in Interconnected LTI Systems", arXiv:1905.05854 (v1),
   https://arxiv.org/abs/1905.05854v1, DOI: https://doi.org/10.1109/TAC.2019.2915751. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1905_05854.Defs
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Matrix
import PaperLib.Optimization.RobustControl.BlockSProcedure
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Interconnected Dissipativity Sufficiency, Robust S-Procedure LMIs, and Coupling Scaling

This module formalizes the preliminary sufficiency propositions and the appendix robustness and
scaling results of Andrej Jokić and Ivica Nakić, *On Structured Lyapunov Functions and
Dissipativity in Interconnected LTI Systems* (`arXiv:1905.05854v1`), under standard Lean axioms:

1. **Interconnection-neutral dissipativity and stability sufficiency**:
   - `prop1_general` and `prop1_lti`: strict dissipativity of a well-posed interconnection of two
     strictly dissipative open systems under interconnection-neutral internal supply functions,
     both for general nonlinear/abstract systems and specialized to two-port LTI systems with
     quadratic supply and additive block-diagonal quadratic storage.
   - `prop2_general`, `prop2_lti`, and `prop2_lti_isHurwitzStable`: Lyapunov stability of a
     well-posed autonomous interconnection of two strictly dissipative systems with positive
     definite storage functions under interconnection-neutral supply rates, in both general and
     LTI forms.
2. **Full-block S-procedure characterizations of robust stability and robust performance**:
   - `MultiplierNonnegOn`: positive semidefiniteness of a full-block multiplier across an
     uncertainty set.
   - `robStability_fixedP_iff` and `robStability_iff`: equivalence between robust exponential
     stability of an uncertain autonomous feedback system on a nonempty compact uncertainty set
     and feasibility of the stability multiplier linear matrix inequalities.
   - `performanceSProcedure_partB_fixedP_iff`, `performanceSProcedure_partB_iff`,
     `posDef_of_isHurwitzStable_of_lyapunov_negDef`, and `performanceSProcedure_partA_iff`:
     equivalence between well-posedness, robust exponential stability, and robust strict
     dissipativity of an uncertain open feedback system on a nonempty compact uncertainty set and
     feasibility of the performance multiplier linear matrix inequalities.
   - `robStability_empty_counterexample` and `performanceSProcedure_empty_counterexample`:
     concrete `Fin 1` counterexamples establishing the necessity of `Hset.Nonempty` (omitted in
     the source statement of the appendix theorems).
3. **Coupling-gain scaling of strictly dissipative interconnections**:
   - `scaledInterconnectTwo` and `lemma1_scaled_dissipative`: invariance of strict quadratic
     dissipativity with additive supply and additive storage when scaling the interconnection
     coupling blocks by `α ∈ [0, 1]` (and more generally `α ∈ [-1, 1]`).
-/

public section

open Matrix

namespace Papers.arxiv_1905_05854

/-! ### Private algebraic and matrix-positivity helpers -/

private lemma sum_elim_dotProduct {α β : Type*} [Fintype α] [Fintype β]
    (a c : α → ℝ) (b d : β → ℝ) :
    Sum.elim a b ⬝ᵥ Sum.elim c d = a ⬝ᵥ c + b ⬝ᵥ d := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma fromBlocks_mulVec_elim {m₁ m₂ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A : Matrix m₁ n₁ ℝ) (B : Matrix m₁ n₂ ℝ) (C : Matrix m₂ n₁ ℝ) (D : Matrix m₂ n₂ ℝ)
    (x : n₁ → ℝ) (y : n₂ → ℝ) :
    Matrix.fromBlocks A B C D *ᵥ Sum.elim x y =
      Sum.elim (A *ᵥ x + B *ᵥ y) (C *ᵥ x + D *ᵥ y) := by
  simp [Matrix.fromBlocks_mulVec]

private lemma sum_elim_ne_zero_iff {α β : Type*} (x : α → ℝ) (y : β → ℝ) :
    Sum.elim x y ≠ 0 ↔ x ≠ 0 ∨ y ≠ 0 := by
  rw [ne_eq, ← not_and_or]
  refine not_congr ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hx, hy⟩ ↦ ?_⟩
  · ext a; simpa using congrFun h (Sum.inl a)
  · ext b; simpa using congrFun h (Sum.inr b)
  · ext z; cases z <;> simp [hx, hy]

private lemma sum_elim_comp {α β γ : Type*} (v : α ⊕ β → γ) :
    Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by
  ext z; cases z <;> rfl

private lemma isSymm_fromBlocks_diag {ι₁ ι₂ : Type*}
    {P₁ : Matrix ι₁ ι₁ ℝ} {P₂ : Matrix ι₂ ι₂ ℝ} (h₁ : P₁.IsSymm) (h₂ : P₂.IsSymm) :
    (Matrix.fromBlocks P₁ 0 0 P₂).IsSymm := by
  simp [Matrix.IsSymm, Matrix.fromBlocks_transpose, h₁.eq, h₂.eq]

private lemma posDef_fromBlocks_diag {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {P₁ : Matrix ι₁ ι₁ ℝ} {P₂ : Matrix ι₂ ι₂ ℝ} (h₁ : P₁.PosDef) (h₂ : P₂.PosDef) :
    (Matrix.fromBlocks P₁ 0 0 P₂).PosDef := by
  cases nonempty_fintype ι₁
  cases nonempty_fintype ι₂
  have hsymm : (Matrix.fromBlocks P₁ 0 0 P₂).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.2
      (isSymm_fromBlocks_diag (Matrix.isHermitian_iff_isSymm.1 h₁.1)
        (Matrix.isHermitian_iff_isSymm.1 h₂.1))
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  rw [← sum_elim_comp x] at hx ⊢
  let x₁ := x ∘ Sum.inl
  let x₂ := x ∘ Sum.inr
  have hx12 : x₁ ≠ 0 ∨ x₂ ≠ 0 := (sum_elim_ne_zero_iff x₁ x₂).1 hx
  simp only [star_trivial, fromBlocks_mulVec_elim, Matrix.zero_mulVec, add_zero, zero_add,
    sum_elim_dotProduct]
  have hnn₁ : 0 ≤ x₁ ⬝ᵥ (P₁ *ᵥ x₁) := by
    simpa [star_trivial] using h₁.posSemidef.dotProduct_mulVec_nonneg x₁
  have hnn₂ : 0 ≤ x₂ ⬝ᵥ (P₂ *ᵥ x₂) := by
    simpa [star_trivial] using h₂.posSemidef.dotProduct_mulVec_nonneg x₂
  rcases hx12 with hx₁ | hx₂
  · exact add_pos_of_pos_of_nonneg (by simpa [star_trivial] using h₁.dotProduct_mulVec_pos hx₁)
      hnn₂
  · exact add_pos_of_nonneg_of_pos hnn₁
      (by simpa [star_trivial] using h₂.dotProduct_mulVec_pos hx₂)

private lemma isUnit_of_mulVec_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (h : ∀ w : n → ℝ, M *ᵥ w = 0 → w = 0) : IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  rcases Matrix.exists_mulVec_eq_zero_iff.2 hdet with ⟨w, hw, hMw⟩
  exact hw (h w hMw)

private lemma eq_inv_mulVec_of_one_sub_mul {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] {D : Matrix q p ℝ} {H : Matrix p q ℝ}
    (hwp : IsUnit (1 - D * H)) {w c : q → ℝ} {v : p → ℝ}
    (hv : v = H *ᵥ w) (hw : w = c + D *ᵥ v) :
    w = (1 - D * H)⁻¹ *ᵥ c := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 hwp
  have heq : (1 - D * H) *ᵥ w = c := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← hv]
    ext i
    have hi := congrFun hw i
    simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
    linarith
  calc w = ((1 - D * H)⁻¹ * (1 - D * H)) *ᵥ w := by
        rw [Matrix.nonsing_inv_mul _ hd, Matrix.one_mulVec]
    _ = (1 - D * H)⁻¹ *ᵥ ((1 - D * H) *ᵥ w) := by rw [← Matrix.mulVec_mulVec]
    _ = (1 - D * H)⁻¹ *ᵥ c := by rw [heq]

/-! ### 1. Interconnection-Neutral Dissipativity and Stability Sufficiency -/

/-- General interconnection-neutral strict dissipativity sufficiency: if two open subsystems are
strictly dissipative with respect to additively decomposed supply functions whose internal parts
are interconnection neutral, and their interconnection `v₁ = w₂`, `v₂ = w₁` is well-posed, then
the interconnected system is dissipative everywhere and strictly dissipative with respect to the
sum of the exogenous supply functions along the sum of the storage functions. -/
theorem prop1_general {X₁ X₂ V₁ V₂ D₁ D₂ Z₁ Z₂ : Type*}
    [Zero X₁] [Zero X₂] [Zero V₁] [Zero V₂] [Zero D₁] [Zero D₂]
    {Vdot₁ : X₁ → V₁ → D₁ → ℝ} {Vdot₂ : X₂ → V₂ → D₂ → ℝ}
    {w₁ : X₁ → V₁ → D₁ → V₂} {w₂ : X₂ → V₂ → D₂ → V₁}
    {z₁ : X₁ → V₁ → D₁ → Z₁} {z₂ : X₂ → V₂ → D₂ → Z₂}
    {s₁_ext : D₁ → Z₁ → ℝ} {s₂_ext : D₂ → Z₂ → ℝ}
    {s₁_int : V₁ → V₂ → ℝ} {s₂_int : V₂ → V₁ → ℝ}
    {v₁_sol : X₁ → X₂ → D₁ → D₂ → V₁} {v₂_sol : X₁ → X₂ → D₁ → D₂ → V₂}
    (hdiss₁_le : ∀ x₁ v₁ d₁,
      Vdot₁ x₁ v₁ d₁ ≤ s₁_ext d₁ (z₁ x₁ v₁ d₁) + s₁_int v₁ (w₁ x₁ v₁ d₁))
    (hdiss₁_lt : ∀ x₁ v₁ d₁, (x₁ ≠ 0 ∨ v₁ ≠ 0 ∨ d₁ ≠ 0) →
      Vdot₁ x₁ v₁ d₁ < s₁_ext d₁ (z₁ x₁ v₁ d₁) + s₁_int v₁ (w₁ x₁ v₁ d₁))
    (hdiss₂_le : ∀ x₂ v₂ d₂,
      Vdot₂ x₂ v₂ d₂ ≤ s₂_ext d₂ (z₂ x₂ v₂ d₂) + s₂_int v₂ (w₂ x₂ v₂ d₂))
    (hdiss₂_lt : ∀ x₂ v₂ d₂, (x₂ ≠ 0 ∨ v₂ ≠ 0 ∨ d₂ ≠ 0) →
      Vdot₂ x₂ v₂ d₂ < s₂_ext d₂ (z₂ x₂ v₂ d₂) + s₂_int v₂ (w₂ x₂ v₂ d₂))
    (hneut : ∀ v₁ w₁, s₁_int v₁ w₁ + s₂_int w₁ v₁ = 0)
    (hwp₁ : ∀ x₁ x₂ d₁ d₂, v₁_sol x₁ x₂ d₁ d₂ = w₂ x₂ (v₂_sol x₁ x₂ d₁ d₂) d₂)
    (hwp₂ : ∀ x₁ x₂ d₁ d₂, v₂_sol x₁ x₂ d₁ d₂ = w₁ x₁ (v₁_sol x₁ x₂ d₁ d₂) d₁) :
    (∀ x₁ x₂ d₁ d₂,
      Vdot₁ x₁ (v₁_sol x₁ x₂ d₁ d₂) d₁ + Vdot₂ x₂ (v₂_sol x₁ x₂ d₁ d₂) d₂ ≤
        s₁_ext d₁ (z₁ x₁ (v₁_sol x₁ x₂ d₁ d₂) d₁) +
          s₂_ext d₂ (z₂ x₂ (v₂_sol x₁ x₂ d₁ d₂) d₂)) ∧
    (∀ x₁ x₂ d₁ d₂, (x₁ ≠ 0 ∨ x₂ ≠ 0 ∨ d₁ ≠ 0 ∨ d₂ ≠ 0) →
      Vdot₁ x₁ (v₁_sol x₁ x₂ d₁ d₂) d₁ + Vdot₂ x₂ (v₂_sol x₁ x₂ d₁ d₂) d₂ <
        s₁_ext d₁ (z₁ x₁ (v₁_sol x₁ x₂ d₁ d₂) d₁) +
          s₂_ext d₂ (z₂ x₂ (v₂_sol x₁ x₂ d₁ d₂) d₂)) := by
  constructor
  · intro x₁ x₂ d₁ d₂
    let v₁ := v₁_sol x₁ x₂ d₁ d₂
    let v₂ := v₂_sol x₁ x₂ d₁ d₂
    have h₁ := hdiss₁_le x₁ v₁ d₁
    have h₂ := hdiss₂_le x₂ v₂ d₂
    rw [← hwp₂ x₁ x₂ d₁ d₂] at h₁
    rw [← hwp₁ x₁ x₂ d₁ d₂] at h₂
    have hn := hneut v₁ v₂
    linarith
  · intro x₁ x₂ d₁ d₂ hne
    let v₁ := v₁_sol x₁ x₂ d₁ d₂
    let v₂ := v₂_sol x₁ x₂ d₁ d₂
    have hn := hneut v₁ v₂
    rcases hne with hx₁ | hx₂ | hd₁ | hd₂
    · have h₁ := hdiss₁_lt x₁ v₁ d₁ (Or.inl hx₁)
      have h₂ := hdiss₂_le x₂ v₂ d₂
      rw [← hwp₂ x₁ x₂ d₁ d₂] at h₁
      rw [← hwp₁ x₁ x₂ d₁ d₂] at h₂
      linarith
    · have h₁ := hdiss₁_le x₁ v₁ d₁
      have h₂ := hdiss₂_lt x₂ v₂ d₂ (Or.inl hx₂)
      rw [← hwp₂ x₁ x₂ d₁ d₂] at h₁
      rw [← hwp₁ x₁ x₂ d₁ d₂] at h₂
      linarith
    · have h₁ := hdiss₁_lt x₁ v₁ d₁ (Or.inr (Or.inr hd₁))
      have h₂ := hdiss₂_le x₂ v₂ d₂
      rw [← hwp₂ x₁ x₂ d₁ d₂] at h₁
      rw [← hwp₁ x₁ x₂ d₁ d₂] at h₂
      linarith
    · have h₁ := hdiss₁_le x₁ v₁ d₁
      have h₂ := hdiss₂_lt x₂ v₂ d₂ (Or.inr (Or.inr hd₂))
      rw [← hwp₂ x₁ x₂ d₁ d₂] at h₁
      rw [← hwp₁ x₁ x₂ d₁ d₂] at h₂
      linarith

/-- LTI interconnection-neutral strict dissipativity sufficiency: if two two-port open LTI
systems `G₁` and `G₂` are strictly dissipative with respect to `s₁_int.directSum s₁_ext` and
`s₂_int.directSum s₂_ext` with storage matrices `P₁` and `P₂`, their interconnection is
well-posed, and `s₁_int` and `s₂_int` are interconnection neutral, then
`interconnectTwo G₁ G₂` is strictly dissipative with respect to `s₁_ext.directSum s₂_ext` and
`Matrix.fromBlocks P₁ 0 0 P₂`. -/
theorem prop1_lti {ι_x1 ι_x2 ι_w1 ι_w2 ι_d1 ι_d2 ι_z1 ι_z2 : Type*}
    [Fintype ι_x1] [Fintype ι_x2] [Fintype ι_w1] [Fintype ι_w2]
    [Fintype ι_d1] [Fintype ι_d2] [Fintype ι_z1] [Fintype ι_z2]
    [DecidableEq ι_w1] [DecidableEq ι_w2]
    {G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1}
    {G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2}
    (hwp : IsWellPosedPair G₁ G₂)
    {s₁_ext : QuadraticSupply ι_d1 ι_z1} {s₂_ext : QuadraticSupply ι_d2 ι_z2}
    {s₁_int : QuadraticSupply ι_w2 ι_w1} {s₂_int : QuadraticSupply ι_w1 ι_w2}
    (hneut : s₁_int.IsNeutral s₂_int)
    {P₁ : Matrix ι_x1 ι_x1 ℝ} {P₂ : Matrix ι_x2 ι_x2 ℝ}
    (h1 : G₁.toLTISystem.IsStrictlyDissipative (s₁_int.directSum s₁_ext) P₁)
    (h2 : G₂.toLTISystem.IsStrictlyDissipative (s₂_int.directSum s₂_ext) P₂) :
    (interconnectTwo G₁ G₂).IsStrictlyDissipative (s₁_ext.directSum s₂_ext)
      (Matrix.fromBlocks P₁ 0 0 P₂) := by
  rcases (G₁.isStrictlyDissipative_toLTISystem_iff s₁_int s₁_ext P₁).1 h1 with ⟨hP₁, h1_lt⟩
  rcases (G₂.isStrictlyDissipative_toLTISystem_iff s₂_int s₂_ext P₂).1 h2 with ⟨hP₂, h2_lt⟩
  have h1_le : ∀ x₁ v₁ d₁,
      2 * (x₁ ⬝ᵥ (P₁ *ᵥ (G₁.A *ᵥ x₁ + G₁.B *ᵥ v₁ + G₁.E *ᵥ d₁))) ≤
        s₁_ext.eval d₁ (G₁.F *ᵥ x₁ + G₁.K *ᵥ v₁ + G₁.L *ᵥ d₁) +
          s₁_int.eval v₁ (G₁.C *ᵥ x₁ + G₁.D *ᵥ v₁) := by
    intro x₁ v₁ d₁
    by_cases h0 : x₁ = 0 ∧ v₁ = 0 ∧ d₁ = 0
    · rcases h0 with ⟨rfl, rfl, rfl⟩
      simp
    · have hne : x₁ ≠ 0 ∨ v₁ ≠ 0 ∨ d₁ ≠ 0 := by tauto
      linarith [h1_lt x₁ v₁ d₁ hne]
  have h2_le : ∀ x₂ v₂ d₂,
      2 * (x₂ ⬝ᵥ (P₂ *ᵥ (G₂.A *ᵥ x₂ + G₂.B *ᵥ v₂ + G₂.E *ᵥ d₂))) ≤
        s₂_ext.eval d₂ (G₂.F *ᵥ x₂ + G₂.K *ᵥ v₂ + G₂.L *ᵥ d₂) +
          s₂_int.eval v₂ (G₂.C *ᵥ x₂ + G₂.D *ᵥ v₂) := by
    intro x₂ v₂ d₂
    by_cases h0 : x₂ = 0 ∧ v₂ = 0 ∧ d₂ = 0
    · rcases h0 with ⟨rfl, rfl, rfl⟩
      simp
    · have hne : x₂ ≠ 0 ∨ v₂ ≠ 0 ∨ d₂ ≠ 0 := by tauto
      linarith [h2_lt x₂ v₂ d₂ hne]
  rw [LTISystem.isStrictlyDissipative_iff]
  refine ⟨isSymm_fromBlocks_diag hP₁ hP₂, fun x d hxd ↦ ?_⟩
  rw [← sum_elim_comp x, ← sum_elim_comp d] at hxd ⊢
  let x₁ := x ∘ Sum.inl
  let x₂ := x ∘ Sum.inr
  let d₁ := d ∘ Sum.inl
  let d₂ := d ∘ Sum.inr
  have hne : x₁ ≠ 0 ∨ x₂ ≠ 0 ∨ d₁ ≠ 0 ∨ d₂ ≠ 0 := by
    rw [sum_elim_ne_zero_iff, sum_elim_ne_zero_iff] at hxd
    tauto
  let sol := fun a₁ a₂ ↦ (interconnectTwo_signals_unique hwp a₁ a₂).1.exists.choose
  have hsol : ∀ a₁ a₂,
      (sol a₁ a₂).2.2.1 = G₁.C *ᵥ a₁ + G₁.D *ᵥ (sol a₁ a₂).1 ∧
      (sol a₁ a₂).2.2.2 = G₂.C *ᵥ a₂ + G₂.D *ᵥ (sol a₁ a₂).2.1 ∧
      (sol a₁ a₂).1 = (sol a₁ a₂).2.2.2 ∧
      (sol a₁ a₂).2.1 = (sol a₁ a₂).2.2.1 :=
    fun a₁ a₂ ↦ (interconnectTwo_signals_unique hwp a₁ a₂).1.exists.choose_spec
  have hgen := (prop1_general
    (Vdot₁ := fun a₁ v₁ b₁ ↦ 2 * (a₁ ⬝ᵥ (P₁ *ᵥ (G₁.A *ᵥ a₁ + G₁.B *ᵥ v₁ + G₁.E *ᵥ b₁))))
    (Vdot₂ := fun a₂ v₂ b₂ ↦ 2 * (a₂ ⬝ᵥ (P₂ *ᵥ (G₂.A *ᵥ a₂ + G₂.B *ᵥ v₂ + G₂.E *ᵥ b₂))))
    (w₁ := fun a₁ v₁ _ ↦ G₁.C *ᵥ a₁ + G₁.D *ᵥ v₁)
    (w₂ := fun a₂ v₂ _ ↦ G₂.C *ᵥ a₂ + G₂.D *ᵥ v₂)
    (z₁ := fun a₁ v₁ b₁ ↦ G₁.F *ᵥ a₁ + G₁.K *ᵥ v₁ + G₁.L *ᵥ b₁)
    (z₂ := fun a₂ v₂ b₂ ↦ G₂.F *ᵥ a₂ + G₂.K *ᵥ v₂ + G₂.L *ᵥ b₂)
    (s₁_ext := s₁_ext.eval) (s₂_ext := s₂_ext.eval)
    (s₁_int := s₁_int.eval) (s₂_int := s₂_int.eval)
    (v₁_sol := fun a₁ a₂ _ _ ↦ (sol a₁ a₂).1)
    (v₂_sol := fun a₁ a₂ _ _ ↦ (sol a₁ a₂).2.1)
    h1_le
    (fun a₁ v₁ b₁ h ↦ by linarith [h1_lt a₁ v₁ b₁ h])
    h2_le
    (fun a₂ v₂ b₂ h ↦ by linarith [h2_lt a₂ v₂ b₂ h])
    (QuadraticSupply.isNeutral_iff.1 hneut)
    (fun a₁ a₂ _ _ ↦ (hsol a₁ a₂).2.2.1.trans (hsol a₁ a₂).2.1)
    (fun a₁ a₂ _ _ ↦ (hsol a₁ a₂).2.2.2.trans (hsol a₁ a₂).1)).2 x₁ x₂ d₁ d₂ hne
  rcases hsol x₁ x₂ with ⟨hw₁, hw₂, hv₁, hv₂⟩
  rcases (interconnectTwo_signals_unique hwp x₁ x₂).2
    (sol x₁ x₂).1 (sol x₁ x₂).2.1 (sol x₁ x₂).2.2.1 (sol x₁ x₂).2.2.2
    hw₁ hw₂ hv₁ hv₂ d₁ d₂ with ⟨hAB, hCD⟩
  change 2 * (Sum.elim x₁ x₂ ⬝ᵥ (Matrix.fromBlocks P₁ 0 0 P₂ *ᵥ
      ((interconnectTwo G₁ G₂).A *ᵥ Sum.elim x₁ x₂ +
        (interconnectTwo G₁ G₂).B *ᵥ Sum.elim d₁ d₂))) <
    (s₁_ext.directSum s₂_ext).eval (Sum.elim d₁ d₂)
      ((interconnectTwo G₁ G₂).C *ᵥ Sum.elim x₁ x₂ +
        (interconnectTwo G₁ G₂).D *ᵥ Sum.elim d₁ d₂)
  rw [hAB, hCD]
  simp only [fromBlocks_mulVec_elim, Matrix.zero_mulVec, add_zero, zero_add,
    sum_elim_dotProduct, QuadraticSupply.directSum_eval]
  linarith

/-- General autonomous interconnection Lyapunov sufficiency: if two autonomous subsystems are
strictly dissipative with respect to interconnection-neutral supply rates along positive definite
storage functions `V₁_fn` and `V₂_fn` and their interconnection is well-posed, then the sum
`V₁_fn x₁ + V₂_fn x₂` is positive definite and has strictly negative time derivative at every
nonzero state `(x₁, x₂)`. -/
theorem prop2_general {X₁ X₂ V₁ V₂ : Type*}
    [Zero X₁] [Zero X₂] [Zero V₁] [Zero V₂]
    {V₁_fn : X₁ → ℝ} {V₂_fn : X₂ → ℝ}
    {Vdot₁ : X₁ → V₁ → ℝ} {Vdot₂ : X₂ → V₂ → ℝ}
    {w₁ : X₁ → V₁ → V₂} {w₂ : X₂ → V₂ → V₁}
    {s₁_int : V₁ → V₂ → ℝ} {s₂_int : V₂ → V₁ → ℝ}
    {v₁_sol : X₁ → X₂ → V₁} {v₂_sol : X₁ → X₂ → V₂}
    (hV₁_zero : V₁_fn 0 = 0) (hV₁_pos : ∀ x₁, x₁ ≠ 0 → 0 < V₁_fn x₁)
    (hV₂_zero : V₂_fn 0 = 0) (hV₂_pos : ∀ x₂, x₂ ≠ 0 → 0 < V₂_fn x₂)
    (hdiss₁_le : ∀ x₁ v₁, Vdot₁ x₁ v₁ ≤ s₁_int v₁ (w₁ x₁ v₁))
    (hdiss₁_lt : ∀ x₁ v₁, (x₁ ≠ 0 ∨ v₁ ≠ 0) → Vdot₁ x₁ v₁ < s₁_int v₁ (w₁ x₁ v₁))
    (hdiss₂_le : ∀ x₂ v₂, Vdot₂ x₂ v₂ ≤ s₂_int v₂ (w₂ x₂ v₂))
    (hdiss₂_lt : ∀ x₂ v₂, (x₂ ≠ 0 ∨ v₂ ≠ 0) → Vdot₂ x₂ v₂ < s₂_int v₂ (w₂ x₂ v₂))
    (hneut : ∀ v₁ w₁, s₁_int v₁ w₁ + s₂_int w₁ v₁ = 0)
    (hwp₁ : ∀ x₁ x₂, v₁_sol x₁ x₂ = w₂ x₂ (v₂_sol x₁ x₂))
    (hwp₂ : ∀ x₁ x₂, v₂_sol x₁ x₂ = w₁ x₁ (v₁_sol x₁ x₂)) :
    V₁_fn 0 + V₂_fn 0 = 0 ∧
    (∀ x₁ x₂, (x₁ ≠ 0 ∨ x₂ ≠ 0) → 0 < V₁_fn x₁ + V₂_fn x₂) ∧
    (∀ x₁ x₂, (x₁ ≠ 0 ∨ x₂ ≠ 0) →
      Vdot₁ x₁ (v₁_sol x₁ x₂) + Vdot₂ x₂ (v₂_sol x₁ x₂) < 0) := by
  classical
  refine ⟨by rw [hV₁_zero, hV₂_zero, add_zero], ?_, ?_⟩
  · intro x₁ x₂ hne
    have hnn₁ : 0 ≤ V₁_fn x₁ := by
      by_cases hx₁ : x₁ = 0
      · rw [hx₁, hV₁_zero]
      · exact (hV₁_pos x₁ hx₁).le
    have hnn₂ : 0 ≤ V₂_fn x₂ := by
      by_cases hx₂ : x₂ = 0
      · rw [hx₂, hV₂_zero]
      · exact (hV₂_pos x₂ hx₂).le
    rcases hne with hx₁ | hx₂
    · exact add_pos_of_pos_of_nonneg (hV₁_pos x₁ hx₁) hnn₂
    · exact add_pos_of_nonneg_of_pos hnn₁ (hV₂_pos x₂ hx₂)
  · intro x₁ x₂ hne
    let v₁ := v₁_sol x₁ x₂
    let v₂ := v₂_sol x₁ x₂
    have hn := hneut v₁ v₂
    rcases hne with hx₁ | hx₂
    · have h₁ := hdiss₁_lt x₁ v₁ (Or.inl hx₁)
      have h₂ := hdiss₂_le x₂ v₂
      rw [← hwp₂ x₁ x₂] at h₁
      rw [← hwp₁ x₁ x₂] at h₂
      linarith
    · have h₁ := hdiss₁_le x₁ v₁
      have h₂ := hdiss₂_lt x₂ v₂ (Or.inl hx₂)
      rw [← hwp₂ x₁ x₂] at h₁
      rw [← hwp₁ x₁ x₂] at h₂
      linarith

/-- LTI autonomous interconnection Lyapunov sufficiency: if `G₁` and `G₂` are strictly dissipative
with respect to interconnection-neutral supply rates `s₁_int` and `s₂_int` with positive definite
storage matrices `P₁` and `P₂` and their autonomous interconnection is well-posed, then
`interconnectAutoMatrix G₁ G₂` admits the block-diagonal quadratic Lyapunov matrix
`Matrix.fromBlocks P₁ 0 0 P₂`. -/
theorem prop2_lti {ι_x1 ι_x2 ι_w1 ι_w2 : Type*}
    [Fintype ι_x1] [Fintype ι_x2] [Fintype ι_w1] [Fintype ι_w2]
    [DecidableEq ι_w1] [DecidableEq ι_w2]
    {G₁ : LTISystem ι_x1 ι_w2 ι_w1} {G₂ : LTISystem ι_x2 ι_w1 ι_w2}
    (hwp : IsWellPosedAutoPair G₁ G₂)
    {s₁_int : QuadraticSupply ι_w2 ι_w1} {s₂_int : QuadraticSupply ι_w1 ι_w2}
    (hneut : s₁_int.IsNeutral s₂_int)
    {P₁ : Matrix ι_x1 ι_x1 ℝ} {P₂ : Matrix ι_x2 ι_x2 ℝ}
    (hP₁ : P₁.PosDef) (hP₂ : P₂.PosDef)
    (h1 : G₁.IsStrictlyDissipative s₁_int P₁)
    (h2 : G₂.IsStrictlyDissipative s₂_int P₂) :
    AdmitsQuadraticLyapunov (interconnectAutoMatrix G₁ G₂) (Matrix.fromBlocks P₁ 0 0 P₂) := by
  rw [admitsQuadraticLyapunov_iff_forall_dot_lt_zero]
  refine ⟨posDef_fromBlocks_diag hP₁ hP₂, fun x hx ↦ ?_⟩
  rw [← sum_elim_comp x] at hx ⊢
  let x₁ := x ∘ Sum.inl
  let x₂ := x ∘ Sum.inr
  have hne : x₁ ≠ 0 ∨ x₂ ≠ 0 := (sum_elim_ne_zero_iff x₁ x₂).1 hx
  let sol := fun a₁ a₂ ↦ (interconnectAutoMatrix_mulVec hwp a₁ a₂).1.exists.choose
  have hsol : ∀ a₁ a₂,
      (sol a₁ a₂).2.2.1 = G₁.C *ᵥ a₁ + G₁.D *ᵥ (sol a₁ a₂).1 ∧
      (sol a₁ a₂).2.2.2 = G₂.C *ᵥ a₂ + G₂.D *ᵥ (sol a₁ a₂).2.1 ∧
      (sol a₁ a₂).1 = (sol a₁ a₂).2.2.2 ∧
      (sol a₁ a₂).2.1 = (sol a₁ a₂).2.2.1 :=
    fun a₁ a₂ ↦ (interconnectAutoMatrix_mulVec hwp a₁ a₂).1.exists.choose_spec
  have hgen := (prop2_general
    (V₁_fn := fun a₁ ↦ a₁ ⬝ᵥ (P₁ *ᵥ a₁))
    (V₂_fn := fun a₂ ↦ a₂ ⬝ᵥ (P₂ *ᵥ a₂))
    (Vdot₁ := fun a₁ v₁ ↦ 2 * (a₁ ⬝ᵥ (P₁ *ᵥ (G₁.A *ᵥ a₁ + G₁.B *ᵥ v₁))))
    (Vdot₂ := fun a₂ v₂ ↦ 2 * (a₂ ⬝ᵥ (P₂ *ᵥ (G₂.A *ᵥ a₂ + G₂.B *ᵥ v₂))))
    (w₁ := fun a₁ v₁ ↦ G₁.C *ᵥ a₁ + G₁.D *ᵥ v₁)
    (w₂ := fun a₂ v₂ ↦ G₂.C *ᵥ a₂ + G₂.D *ᵥ v₂)
    (s₁_int := s₁_int.eval) (s₂_int := s₂_int.eval)
    (v₁_sol := fun a₁ a₂ ↦ (sol a₁ a₂).1)
    (v₂_sol := fun a₁ a₂ ↦ (sol a₁ a₂).2.1)
    (by simp) (fun a₁ ha₁ ↦ by simpa [star_trivial] using hP₁.dotProduct_mulVec_pos ha₁)
    (by simp) (fun a₂ ha₂ ↦ by simpa [star_trivial] using hP₂.dotProduct_mulVec_pos ha₂)
    h1.le_all (LTISystem.isStrictlyDissipative_iff.1 h1).2
    h2.le_all (LTISystem.isStrictlyDissipative_iff.1 h2).2
    (QuadraticSupply.isNeutral_iff.1 hneut)
    (fun a₁ a₂ ↦ (hsol a₁ a₂).2.2.1.trans (hsol a₁ a₂).2.1)
    (fun a₁ a₂ ↦ (hsol a₁ a₂).2.2.2.trans (hsol a₁ a₂).1)).2.2 x₁ x₂ hne
  rcases hsol x₁ x₂ with ⟨hw₁, hw₂, hv₁, hv₂⟩
  have hA := (interconnectAutoMatrix_mulVec hwp x₁ x₂).2
    (sol x₁ x₂).1 (sol x₁ x₂).2.1 (sol x₁ x₂).2.2.1 (sol x₁ x₂).2.2.2 hw₁ hw₂ hv₁ hv₂
  change 2 * (Sum.elim x₁ x₂ ⬝ᵥ (Matrix.fromBlocks P₁ 0 0 P₂ *ᵥ
      (interconnectAutoMatrix G₁ G₂ *ᵥ Sum.elim x₁ x₂))) < 0
  rw [hA]
  simp only [fromBlocks_mulVec_elim, Matrix.zero_mulVec, add_zero, zero_add, sum_elim_dotProduct]
  linarith

/-- Hurwitz stability corollary for a well-posed autonomous interconnection of strictly
dissipative LTI systems with positive definite storage matrices under interconnection-neutral
supply rates. -/
theorem prop2_lti_isHurwitzStable {ι_x1 ι_x2 ι_w1 ι_w2 : Type*}
    [Fintype ι_x1] [Fintype ι_x2] [Fintype ι_w1] [Fintype ι_w2]
    [DecidableEq ι_x1] [DecidableEq ι_x2] [DecidableEq ι_w1] [DecidableEq ι_w2]
    {G₁ : LTISystem ι_x1 ι_w2 ι_w1} {G₂ : LTISystem ι_x2 ι_w1 ι_w2}
    (hwp : IsWellPosedAutoPair G₁ G₂)
    {s₁_int : QuadraticSupply ι_w2 ι_w1} {s₂_int : QuadraticSupply ι_w1 ι_w2}
    (hneut : s₁_int.IsNeutral s₂_int)
    {P₁ : Matrix ι_x1 ι_x1 ℝ} {P₂ : Matrix ι_x2 ι_x2 ℝ}
    (hP₁ : P₁.PosDef) (hP₂ : P₂.PosDef)
    (h1 : G₁.IsStrictlyDissipative s₁_int P₁)
    (h2 : G₂.IsStrictlyDissipative s₂_int P₂) :
    (interconnectAutoMatrix G₁ G₂).IsHurwitzStable :=
  (prop2_lti hwp hneut hP₁ hP₂ h1 h2).isHurwitzStable

/-! ### 2. Full-Block S-Procedure Characterizations of Robust Stability and Performance -/

section SProcedure

variable {ι_x ι_v ι_w ι_d ι_z : Type*}

/-- Positive semidefiniteness of the full-block multiplier `[[Q, S], [Sᵀ, R]]` restricted to the
graph `[H; I]` of every uncertainty matrix `H ∈ Hset`. -/
def MultiplierNonnegOn [Fintype ι_v] [Fintype ι_w] [DecidableEq ι_w]
    (Hset : Set (Matrix ι_v ι_w ℝ))
    (Q : Matrix ι_v ι_v ℝ) (S : Matrix ι_v ι_w ℝ) (R : Matrix ι_w ι_w ℝ) : Prop :=
  ∀ H ∈ Hset,
    ((Matrix.fromRows H 1)ᵀ * Matrix.fromBlocks Q S Sᵀ R * Matrix.fromRows H 1).PosSemidef

theorem multiplierNonnegOn_def [Fintype ι_v] [Fintype ι_w] [DecidableEq ι_w]
    (Hset : Set (Matrix ι_v ι_w ℝ))
    (Q : Matrix ι_v ι_v ℝ) (S : Matrix ι_v ι_w ℝ) (R : Matrix ι_w ι_w ℝ) :
    MultiplierNonnegOn Hset Q S R =
      ∀ H ∈ Hset,
        ((Matrix.fromRows H 1)ᵀ * Matrix.fromBlocks Q S Sᵀ R *
          Matrix.fromRows H 1).PosSemidef := by
  rfl

@[simp, grind =]
theorem multiplierNonnegOn_iff [Fintype ι_v] [Fintype ι_w] [DecidableEq ι_w]
    {Hset : Set (Matrix ι_v ι_w ℝ)}
    {Q : Matrix ι_v ι_v ℝ} {S : Matrix ι_v ι_w ℝ} {R : Matrix ι_w ι_w ℝ} :
    MultiplierNonnegOn Hset Q S R ↔
      ∀ H ∈ Hset,
        ((Matrix.fromRows H 1)ᵀ * Matrix.fromBlocks Q S Sᵀ R *
          Matrix.fromRows H 1).PosSemidef := by
  rfl

private lemma multiplierNonnegOn_quadForm_nonneg [Fintype ι_v] [Fintype ι_w] [DecidableEq ι_w]
    {Hset : Set (Matrix ι_v ι_w ℝ)} {Q : Matrix ι_v ι_v ℝ}
    {S : Matrix ι_v ι_w ℝ} {R : Matrix ι_w ι_w ℝ}
    (hm : MultiplierNonnegOn Hset Q S R) {H : Matrix ι_v ι_w ℝ} (hH : H ∈ Hset)
    (w : ι_w → ℝ) :
    0 ≤ (Sum.elim (H *ᵥ w) w) ⬝ᵥ (Matrix.fromBlocks Q S Sᵀ R *ᵥ Sum.elim (H *ᵥ w) w) := by
  have hpsd := (multiplierNonnegOn_iff.1 hm H hH).dotProduct_mulVec_nonneg w
  simp only [star_trivial] at hpsd
  have hrows : Matrix.fromRows H (1 : Matrix ι_w ι_w ℝ) *ᵥ w = Sum.elim (H *ᵥ w) w := by
    ext k; cases k <;> simp [Matrix.fromRows_mulVec]
  have hconj :
      w ⬝ᵥ (((Matrix.fromRows H 1)ᵀ * Matrix.fromBlocks Q S Sᵀ R *
          Matrix.fromRows H 1) *ᵥ w) =
        (Sum.elim (H *ᵥ w) w) ⬝ᵥ (Matrix.fromBlocks Q S Sᵀ R *ᵥ Sum.elim (H *ᵥ w) w) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hrows]
  rwa [hconj] at hpsd

/-- Fixed-Lyapunov-matrix full-block S-procedure equivalence for robust exponential stability of
an uncertain autonomous feedback system over a nonempty compact uncertainty set `Hset`. -/
theorem robStability_fixedP_iff [Fintype ι_x] [Fintype ι_v] [Fintype ι_w]
    [DecidableEq ι_x] [DecidableEq ι_v] [DecidableEq ι_w]
    (G₀ : LTISystem ι_x ι_v ι_w) {Hset : Set (Matrix ι_v ι_w ℝ)}
    (hHne : Hset.Nonempty) (hHcomp : IsCompact Hset)
    {P : Matrix ι_x ι_x ℝ} (hP : P.PosDef) :
    G₀.IsRobustlyExpStableWith Hset P ↔
      ∃ (Q : Matrix ι_v ι_v ℝ) (S : Matrix ι_v ι_w ℝ) (R : Matrix ι_w ι_w ℝ),
        Q.IsSymm ∧ R.IsSymm ∧ MultiplierNonnegOn Hset Q S R ∧
          (-(G₀.stabLMIb P Q S R)).PosDef := by
  have hPsymm : P.IsSymm := Matrix.isHermitian_iff_isSymm.1 hP.1
  constructor
  · intro hrob
    rcases LTISystem.isRobustlyExpStableWith_iff.1 hrob with ⟨hwp, _, hlyap⟩
    let M₀ : Matrix (ι_x ⊕ ι_v) (ι_x ⊕ ι_v) ℝ := G₀.stabLMIb P 0 0 0
    let U : Matrix (ι_v ⊕ ι_w) (ι_x ⊕ ι_v) ℝ :=
      Matrix.fromBlocks 0 (1 : Matrix ι_v ι_v ℝ) G₀.C G₀.D
    have hM₀_symm : M₀.IsSymm :=
      G₀.isSymm_stabLMIb 0 hPsymm Matrix.isSymm_zero Matrix.isSymm_zero
    have hM₀_add : ∀ (Q : Matrix ι_v ι_v ℝ) (S : Matrix ι_v ι_w ℝ) (R : Matrix ι_w ι_w ℝ),
        M₀ + Uᵀ * Matrix.fromBlocks Q S Sᵀ R * U = G₀.stabLMIb P Q S R := by
      intro Q S R
      dsimp only [M₀]
      rw [G₀.stabLMIb_def P 0 0 0, G₀.stabLMIb_def P Q S R]
      have hzero : Matrix.fromBlocks (0 : Matrix ι_v ι_v ℝ) (0 : Matrix ι_v ι_w ℝ)
          (0 : Matrix ι_v ι_w ℝ)ᵀ (0 : Matrix ι_w ι_w ℝ) = 0 := by
        simp [Matrix.fromBlocks_zero]
      rw [hzero, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    have hneg : ∀ H ∈ Hset, ∀ ξ : ι_x ⊕ ι_v → ℝ, ξ ≠ 0 →
        (U *ᵥ ξ) ∘ Sum.inl = H *ᵥ ((U *ᵥ ξ) ∘ Sum.inr) → ξ ⬝ᵥ (M₀ *ᵥ ξ) < 0 := by
      intro H hH ξ hξ hU
      rw [← sum_elim_comp ξ] at hξ hU ⊢
      let x := ξ ∘ Sum.inl
      let v := ξ ∘ Sum.inr
      have hU_eval : U *ᵥ Sum.elim x v = Sum.elim v (G₀.C *ᵥ x + G₀.D *ᵥ v) := by
        simp [U, fromBlocks_mulVec_elim]
      rw [hU_eval] at hU
      let w := G₀.C *ᵥ x + G₀.D *ᵥ v
      have hv : v = H *ᵥ w := by simpa [w] using hU
      have hwpH : IsUnit (1 - G₀.D * H) := LTISystem.isWellPosedOn_iff.1 hwp H hH
      have hw_sol : w = (1 - G₀.D * H)⁻¹ *ᵥ (G₀.C *ᵥ x) :=
        eq_inv_mulVec_of_one_sub_mul hwpH hv rfl
      have hx : x ≠ 0 := by
        intro hx0
        have hw0 : w = 0 := by simp [hw_sol, hx0]
        have hv0 : v = 0 := by simp [hv, hw0]
        exact ((sum_elim_ne_zero_iff x v).1 hξ).elim (fun h ↦ h hx0) (fun h ↦ h hv0)
      have hfb : G₀.feedbackMatrix H *ᵥ x = G₀.A *ᵥ x + G₀.B *ᵥ v := by
        have hbeh := (G₀.feedbackMatrix_mulVec hwpH x).2
        simpa [← hw_sol, ← hv] using hbeh
      have hdot := AdmitsQuadraticLyapunov.dot_lt_zero
        (admitsQuadraticLyapunov_iff.2 ⟨hP, hlyap H hH⟩) hx
      have hquad := G₀.quadForm_stabLMIb (0 : Matrix ι_v ι_v ℝ) 0 0 hPsymm x v
      have hzero : Matrix.fromBlocks (0 : Matrix ι_v ι_v ℝ) (0 : Matrix ι_v ι_w ℝ)
          (0 : Matrix ι_v ι_w ℝ)ᵀ (0 : Matrix ι_w ι_w ℝ) = 0 := by
        simp [Matrix.fromBlocks_zero]
      dsimp only [M₀]
      rw [hquad, hzero, Matrix.zero_mulVec, dotProduct_zero, add_zero, ← hfb]
      exact hdot
    rcases RobustControl.fullBlockSProcedure_necessity hM₀_symm U hHne hHcomp hneg with
      ⟨Q, S, R, hQ, hR, hm, hLMI⟩
    rw [hM₀_add Q S R] at hLMI
    exact ⟨Q, S, R, hQ, hR, multiplierNonnegOn_iff.2 hm, hLMI⟩
  · rintro ⟨Q, S, R, hQ, hR, hm, hLMI⟩
    have hLMI_pt := (G₀.neg_stabLMIb_posDef_iff S hPsymm hQ hR).1 hLMI
    have hwp : G₀.IsWellPosedOn Hset := by
      rw [LTISystem.isWellPosedOn_iff]
      intro H hH
      refine isUnit_of_mulVec_eq_zero fun w hw ↦ ?_
      by_contra hw0
      have hw_eq : w = G₀.D *ᵥ (H *ᵥ w) := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at hw
        ext i
        have hi := congrFun hw i
        simp only [Pi.sub_apply, Pi.zero_apply] at hi
        linarith
      let v := H *ᵥ w
      have hv0 : v ≠ 0 := by
        intro hv
        apply hw0
        simpa [v, hv] using hw_eq
      have hlt := hLMI_pt 0 v (Or.inr hv0)
      simp only [Matrix.mulVec_zero, zero_add, zero_dotProduct, mul_zero, ← hw_eq, v] at hlt
      linarith [multiplierNonnegOn_quadForm_nonneg hm hH w]
    rw [LTISystem.isRobustlyExpStableWith_iff]
    refine ⟨hwp, hP, fun H hH ↦ ?_⟩
    have hwpH : IsUnit (1 - G₀.D * H) := LTISystem.isWellPosedOn_iff.1 hwp H hH
    refine (admitsQuadraticLyapunov_iff.1
      (admitsQuadraticLyapunov_iff_forall_dot_lt_zero.2 ⟨hP, fun x hx ↦ ?_⟩)).2
    let w := (1 - G₀.D * H)⁻¹ *ᵥ (G₀.C *ᵥ x)
    let v := H *ᵥ w
    rcases G₀.feedbackMatrix_mulVec hwpH x with ⟨hw, hfb⟩
    have hlt := hLMI_pt x v (Or.inl hx)
    rw [← hw, ← hfb] at hlt
    linarith [multiplierNonnegOn_quadForm_nonneg hm hH w]

/-- Full-block S-procedure characterization of robust exponential stability for an uncertain
autonomous feedback system over a nonempty compact uncertainty set `Hset`. -/
theorem robStability_iff [Fintype ι_x] [Fintype ι_v] [Fintype ι_w]
    [DecidableEq ι_x] [DecidableEq ι_v] [DecidableEq ι_w]
    (G₀ : LTISystem ι_x ι_v ι_w) {Hset : Set (Matrix ι_v ι_w ℝ)}
    (hHne : Hset.Nonempty) (hHcomp : IsCompact Hset) :
    G₀.IsRobustlyExpStable Hset ↔
      ∃ (P : Matrix ι_x ι_x ℝ) (Q : Matrix ι_v ι_v ℝ)
        (S : Matrix ι_v ι_w ℝ) (R : Matrix ι_w ι_w ℝ),
        P.PosDef ∧ Q.IsSymm ∧ R.IsSymm ∧ MultiplierNonnegOn Hset Q S R ∧
          (-(G₀.stabLMIb P Q S R)).PosDef := by
  rw [LTISystem.isRobustlyExpStable_iff]
  constructor
  · rintro ⟨P, hrob⟩
    have hP : P.PosDef := (LTISystem.isRobustlyExpStableWith_iff.1 hrob).2.1
    rcases (robStability_fixedP_iff G₀ hHne hHcomp hP).1 hrob with ⟨Q, S, R, hQ, hR, hm, hLMI⟩
    exact ⟨P, Q, S, R, hP, hQ, hR, hm, hLMI⟩
  · rintro ⟨P, Q, S, R, hP, hQ, hR, hm, hLMI⟩
    exact ⟨P, (robStability_fixedP_iff G₀ hHne hHcomp hP).2 ⟨Q, S, R, hQ, hR, hm, hLMI⟩⟩

/-- Fixed-storage-matrix full-block S-procedure equivalence for robust strict dissipativity of a
well-posed uncertain open feedback system over a nonempty compact uncertainty set `Hset`. -/
theorem performanceSProcedure_partB_fixedP_iff
    [Fintype ι_x] [Fintype ι_v] [Fintype ι_w] [Fintype ι_d] [Fintype ι_z]
    [DecidableEq ι_x] [DecidableEq ι_v] [DecidableEq ι_w] [DecidableEq ι_d]
    (G₀ : UncertainOpenLTI ι_x ι_v ι_w ι_d ι_z) (sP : QuadraticSupply ι_d ι_z)
    {Hset : Set (Matrix ι_v ι_w ℝ)} (hHne : Hset.Nonempty) (hHcomp : IsCompact Hset)
    (hwp : G₀.IsWellPosedOn Hset) {P : Matrix ι_x ι_x ℝ} (hP : P.IsSymm) :
    G₀.IsRobustlyStrictlyDissipativeWith Hset sP P ↔
      ∃ (Q : Matrix ι_v ι_v ℝ) (S : Matrix ι_v ι_w ℝ) (R : Matrix ι_w ι_w ℝ),
        Q.IsSymm ∧ R.IsSymm ∧ MultiplierNonnegOn Hset Q S R ∧
          (-(G₀.perfLMI2b sP P Q S R)).PosDef := by
  constructor
  · intro hdiss
    rcases UncertainOpenLTI.isRobustlyStrictlyDissipativeWith_iff.1 hdiss with ⟨_, hdissH⟩
    let M₀ : Matrix ((ι_x ⊕ ι_v) ⊕ ι_d) ((ι_x ⊕ ι_v) ⊕ ι_d) ℝ :=
      G₀.perfLMI2b sP P 0 0 0
    let U : Matrix (ι_v ⊕ ι_w) ((ι_x ⊕ ι_v) ⊕ ι_d) ℝ :=
      Matrix.fromBlocks (Matrix.fromCols 0 (1 : Matrix ι_v ι_v ℝ)) 0
        (Matrix.fromCols G₀.C G₀.D) G₀.M
    have hM₀_symm : M₀.IsSymm :=
      G₀.isSymm_perfLMI2b sP 0 hP Matrix.isSymm_zero Matrix.isSymm_zero
    have hM₀_add : ∀ (Q : Matrix ι_v ι_v ℝ) (S : Matrix ι_v ι_w ℝ) (R : Matrix ι_w ι_w ℝ),
        M₀ + Uᵀ * Matrix.fromBlocks Q S Sᵀ R * U = G₀.perfLMI2b sP P Q S R := by
      intro Q S R
      dsimp only [M₀]
      rw [G₀.perfLMI2b_def sP P 0 0 0, G₀.perfLMI2b_def sP P Q S R]
      have hzero : Matrix.fromBlocks (0 : Matrix ι_v ι_v ℝ) (0 : Matrix ι_v ι_w ℝ)
          (0 : Matrix ι_v ι_w ℝ)ᵀ (0 : Matrix ι_w ι_w ℝ) = 0 := by
        simp [Matrix.fromBlocks_zero]
      rw [hzero, Matrix.mul_zero, Matrix.zero_mul, add_zero]
      abel
    have hneg : ∀ H ∈ Hset, ∀ ξ : (ι_x ⊕ ι_v) ⊕ ι_d → ℝ, ξ ≠ 0 →
        (U *ᵥ ξ) ∘ Sum.inl = H *ᵥ ((U *ᵥ ξ) ∘ Sum.inr) → ξ ⬝ᵥ (M₀ *ᵥ ξ) < 0 := by
      intro H hH ξ hξ hU
      let xv := ξ ∘ Sum.inl
      let d := ξ ∘ Sum.inr
      let x := xv ∘ Sum.inl
      let v := xv ∘ Sum.inr
      have hξ_eq : Sum.elim (Sum.elim x v) d = ξ := by
        rw [sum_elim_comp, sum_elim_comp]
      rw [← hξ_eq] at hξ hU ⊢
      have hU_eval :
          U *ᵥ Sum.elim (Sum.elim x v) d =
            Sum.elim v (G₀.C *ᵥ x + G₀.D *ᵥ v + G₀.M *ᵥ d) := by
        simp [U, fromBlocks_mulVec_elim]
      rw [hU_eval] at hU
      let w := G₀.C *ᵥ x + G₀.D *ᵥ v + G₀.M *ᵥ d
      have hv : v = H *ᵥ w := by simpa [w] using hU
      have hwpH : IsUnit (1 - G₀.D * H) := UncertainOpenLTI.isWellPosedOn_iff.1 hwp H hH
      have hw_sol : w = (1 - G₀.D * H)⁻¹ *ᵥ (G₀.C *ᵥ x + G₀.M *ᵥ d) :=
        eq_inv_mulVec_of_one_sub_mul hwpH hv (by dsimp only [w]; abel)
      have hxd : x ≠ 0 ∨ d ≠ 0 := by
        by_contra h0
        push Not at h0
        rcases h0 with ⟨hx0, hd0⟩
        have hw0 : w = 0 := by simp [hw_sol, hx0, hd0]
        have hv0 : v = 0 := by simp [hv, hw0]
        apply hξ
        simp [hx0, hv0, hd0]
      rcases G₀.feedbackLTI_eval hwpH x d with ⟨_, hAB, hCD⟩
      have hAB' : (G₀.feedbackLTI H).A *ᵥ x + (G₀.feedbackLTI H).B *ᵥ d =
          G₀.A *ᵥ x + G₀.B *ᵥ v + G₀.E *ᵥ d := by
        simpa [← hw_sol, ← hv] using hAB
      have hCD' : (G₀.feedbackLTI H).C *ᵥ x + (G₀.feedbackLTI H).D *ᵥ d =
          G₀.K *ᵥ x + G₀.F *ᵥ v + G₀.L *ᵥ d := by
        simpa [← hw_sol, ← hv] using hCD
      have hlt := (LTISystem.isStrictlyDissipative_iff.1 (hdissH H hH)).2 x d hxd
      rw [hAB', hCD'] at hlt
      have hquad := G₀.quadForm_perfLMI2b sP (0 : Matrix ι_v ι_v ℝ) 0 0 hP x v d
      have hzero : Matrix.fromBlocks (0 : Matrix ι_v ι_v ℝ) (0 : Matrix ι_v ι_w ℝ)
          (0 : Matrix ι_v ι_w ℝ)ᵀ (0 : Matrix ι_w ι_w ℝ) = 0 := by
        simp [Matrix.fromBlocks_zero]
      dsimp only [M₀]
      rw [hquad, hzero, Matrix.zero_mulVec, dotProduct_zero, add_zero]
      linarith
    rcases RobustControl.fullBlockSProcedure_necessity hM₀_symm U hHne hHcomp hneg with
      ⟨Q, S, R, hQ, hR, hm, hLMI⟩
    rw [hM₀_add Q S R] at hLMI
    exact ⟨Q, S, R, hQ, hR, multiplierNonnegOn_iff.2 hm, hLMI⟩
  · rintro ⟨Q, S, R, hQ, hR, hm, hLMI⟩
    have hLMI_pt := (G₀.neg_perfLMI2b_posDef_iff sP S hP hQ hR).1 hLMI
    rw [UncertainOpenLTI.isRobustlyStrictlyDissipativeWith_iff]
    refine ⟨hwp, fun H hH ↦ ?_⟩
    have hwpH : IsUnit (1 - G₀.D * H) := UncertainOpenLTI.isWellPosedOn_iff.1 hwp H hH
    rw [LTISystem.isStrictlyDissipative_iff]
    refine ⟨hP, fun x d hxd ↦ ?_⟩
    let w := (1 - G₀.D * H)⁻¹ *ᵥ (G₀.C *ᵥ x + G₀.M *ᵥ d)
    let v := H *ᵥ w
    rcases G₀.feedbackLTI_eval hwpH x d with ⟨hw, hAB, hCD⟩
    have hxvd : x ≠ 0 ∨ v ≠ 0 ∨ d ≠ 0 := by tauto
    have hlt := hLMI_pt x v d hxvd
    rw [← hw, ← hAB, ← hCD] at hlt
    linarith [multiplierNonnegOn_quadForm_nonneg hm hH w]

/-- Full-block S-procedure characterization of robust strict dissipativity for a well-posed
uncertain open feedback system over a nonempty compact uncertainty set `Hset`. -/
theorem performanceSProcedure_partB_iff
    [Fintype ι_x] [Fintype ι_v] [Fintype ι_w] [Fintype ι_d] [Fintype ι_z]
    [DecidableEq ι_x] [DecidableEq ι_v] [DecidableEq ι_w] [DecidableEq ι_d]
    (G₀ : UncertainOpenLTI ι_x ι_v ι_w ι_d ι_z) (sP : QuadraticSupply ι_d ι_z)
    {Hset : Set (Matrix ι_v ι_w ℝ)} (hHne : Hset.Nonempty) (hHcomp : IsCompact Hset)
    (hwp : G₀.IsWellPosedOn Hset) :
    G₀.IsRobustlyStrictlyDissipative Hset sP ↔
      ∃ (P : Matrix ι_x ι_x ℝ) (Q : Matrix ι_v ι_v ℝ)
        (S : Matrix ι_v ι_w ℝ) (R : Matrix ι_w ι_w ℝ),
        P.IsSymm ∧ Q.IsSymm ∧ R.IsSymm ∧ MultiplierNonnegOn Hset Q S R ∧
          (-(G₀.perfLMI2b sP P Q S R)).PosDef := by
  rw [UncertainOpenLTI.isRobustlyStrictlyDissipative_iff]
  constructor
  · rintro ⟨P, hdiss⟩
    rcases hHne with ⟨H₀, hH₀⟩
    have hP : P.IsSymm :=
      ((UncertainOpenLTI.isRobustlyStrictlyDissipativeWith_iff.1 hdiss).2 H₀ hH₀).isSymm
    rcases (performanceSProcedure_partB_fixedP_iff G₀ sP ⟨H₀, hH₀⟩ hHcomp hwp hP).1 hdiss with
      ⟨Q, S, R, hQ, hR, hm, hLMI⟩
    exact ⟨P, Q, S, R, hP, hQ, hR, hm, hLMI⟩
  · rintro ⟨P, Q, S, R, hP, hQ, hR, hm, hLMI⟩
    exact ⟨P, (performanceSProcedure_partB_fixedP_iff G₀ sP hHne hHcomp hwp hP).2
      ⟨Q, S, R, hQ, hR, hm, hLMI⟩⟩

/-- Hurwitz strict Lyapunov positivity: if `A` is Hurwitz stable, `P` is symmetric, and
`-(Aᵀ * P + P * A)` is positive definite, then `P` is positive definite. -/
theorem posDef_of_isHurwitzStable_of_lyapunov_negDef
    [Fintype ι_x] [DecidableEq ι_x] {A P : Matrix ι_x ι_x ℝ}
    (hA : A.IsHurwitzStable) (hP : P.IsSymm) (hlyap : (-(Aᵀ * P + P * A)).PosDef) :
    P.PosDef := by
  have hP_psd : P.PosSemidef := hA.posSemidef_of_lyapunov_nonpos hP hlyap.posSemidef
  open scoped MatrixOrder in
  let C : Matrix ι_x ι_x ℝ := (CFC.sqrt (-(Aᵀ * P + P * A)))ᵀ
  have hCC : Cᵀ * C = -(Aᵀ * P + P * A) := by
    simpa [C, Matrix.transpose_transpose] using hlyap.posSemidef.sqrt_mul_transpose_sqrt
  have hres : (-(Aᵀ * P + P * A) - Cᵀ * C).PosSemidef := by
    rw [hCC, sub_self]
    exact Matrix.PosSemidef.zero
  have hobs : A.IsObservable C := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    by_contra hx0
    have h0 : C *ᵥ x = 0 := by simpa using hx 0
    have hpos : 0 < x ⬝ᵥ ((-(Aᵀ * P + P * A)) *ᵥ x) := by
      simpa [star_trivial] using hlyap.dotProduct_mulVec_pos hx0
    rw [← hCC, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      h0, zero_dotProduct] at hpos
    exact lt_irrefl 0 hpos
  exact Matrix.posDef_of_isHurwitzStable_of_posSemidef_lyapunov_of_isObservable
    hA hP_psd hres hobs

/-- Full-block S-procedure characterization of joint well-posedness, robust exponential
stability, and robust strict dissipativity for an uncertain open feedback system over a nonempty
compact uncertainty set `Hset` under output nonpositivity `(-sP.R).PosSemidef`. -/
theorem performanceSProcedure_partA_iff
    [Fintype ι_x] [Fintype ι_v] [Fintype ι_w] [Fintype ι_d] [Fintype ι_z]
    [DecidableEq ι_x] [DecidableEq ι_v] [DecidableEq ι_w] [DecidableEq ι_d]
    (G₀ : UncertainOpenLTI ι_x ι_v ι_w ι_d ι_z) (sP : QuadraticSupply ι_d ι_z)
    {Hset : Set (Matrix ι_v ι_w ℝ)} (hHne : Hset.Nonempty) (hHcomp : IsCompact Hset)
    (hRP : (-sP.R).PosSemidef) :
    (G₀.IsWellPosedOn Hset ∧ G₀.IsRobustlyExpStable Hset ∧
        G₀.IsRobustlyStrictlyDissipative Hset sP) ↔
      ∃ (P : Matrix ι_x ι_x ℝ) (Q : Matrix ι_v ι_v ℝ)
        (S : Matrix ι_v ι_w ℝ) (R : Matrix ι_w ι_w ℝ),
        P.PosDef ∧ Q.IsSymm ∧ R.IsSymm ∧ MultiplierNonnegOn Hset Q S R ∧
          (-(G₀.perfLMI2b sP P Q S R)).PosDef := by
  have hout : ∀ z : ι_z → ℝ, sP.eval 0 z ≤ 0 :=
    QuadraticSupply.isOutputNonpos_iff_forall.1
      (QuadraticSupply.isOutputNonpos_iff_neg_R_posSemidef.2 hRP)
  constructor
  · rintro ⟨hwp, hexp, hdiss⟩
    rcases UncertainOpenLTI.isRobustlyExpStable_iff.1 hexp with ⟨P₁, hexp₁⟩
    rcases UncertainOpenLTI.isRobustlyExpStableWith_iff.1 hexp₁ with ⟨_, hP₁, hlyap₁⟩
    rcases UncertainOpenLTI.isRobustlyStrictlyDissipative_iff.1 hdiss with ⟨P₂, hdiss₂⟩
    rcases UncertainOpenLTI.isRobustlyStrictlyDissipativeWith_iff.1 hdiss₂ with ⟨_, hdiss₂H⟩
    rcases hHne with ⟨H₀, hH₀⟩
    let A₀ := (G₀.feedbackLTI H₀).A
    have hA₀ : A₀.IsHurwitzStable :=
      (admitsQuadraticLyapunov_iff.2 ⟨hP₁, hlyap₁ H₀ hH₀⟩).isHurwitzStable
    have hP₂symm : P₂.IsSymm := (hdiss₂H H₀ hH₀).isSymm
    have hlyap₂ : (-(A₀ᵀ * P₂ + P₂ * A₀)).PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos
        (Matrix.isHermitian_iff_isSymm.2 ?_) fun x hx ↦ ?_
      · rw [Matrix.IsSymm, Matrix.transpose_neg, Matrix.transpose_add, Matrix.transpose_mul,
          Matrix.transpose_mul, Matrix.transpose_transpose, hP₂symm.eq, add_comm]
      · have hlt := (LTISystem.isStrictlyDissipative_iff.1 (hdiss₂H H₀ hH₀)).2 x 0 (Or.inl hx)
        simp only [Matrix.mulVec_zero, add_zero] at hlt
        have hle := hout ((G₀.feedbackLTI H₀).C *ᵥ x)
        have hcomm : x ⬝ᵥ ((A₀ᵀ * P₂) *ᵥ x) = x ⬝ᵥ (P₂ *ᵥ (A₀ *ᵥ x)) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
            Matrix.dotProduct_mulVec, ← hP₂symm.eq, Matrix.vecMul_transpose, dotProduct_comm,
            hP₂symm.eq]
        simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, Matrix.add_mulVec,
          dotProduct_add]
        rw [hcomm, ← Matrix.mulVec_mulVec]
        linarith
    have hP₂ : P₂.PosDef := posDef_of_isHurwitzStable_of_lyapunov_negDef hA₀ hP₂symm hlyap₂
    rcases (performanceSProcedure_partB_fixedP_iff G₀ sP ⟨H₀, hH₀⟩ hHcomp hwp hP₂symm).1 hdiss₂
      with ⟨Q, S, R, hQ, hR, hm, hLMI⟩
    exact ⟨P₂, Q, S, R, hP₂, hQ, hR, hm, hLMI⟩
  · rintro ⟨P, Q, S, R, hP, hQ, hR, hm, hLMI⟩
    have hPsymm : P.IsSymm := Matrix.isHermitian_iff_isSymm.1 hP.1
    have hLMI_pt := (G₀.neg_perfLMI2b_posDef_iff sP S hPsymm hQ hR).1 hLMI
    have hwp : G₀.IsWellPosedOn Hset := by
      rw [UncertainOpenLTI.isWellPosedOn_iff]
      intro H hH
      refine isUnit_of_mulVec_eq_zero fun w hw ↦ ?_
      by_contra hw0
      have hw_eq : w = G₀.D *ᵥ (H *ᵥ w) := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at hw
        ext i
        have hi := congrFun hw i
        simp only [Pi.sub_apply, Pi.zero_apply] at hi
        linarith
      let v := H *ᵥ w
      have hv0 : v ≠ 0 := by
        intro hv
        apply hw0
        simpa [v, hv] using hw_eq
      have hlt := hLMI_pt 0 v 0 (Or.inr (Or.inl hv0))
      simp only [Matrix.mulVec_zero, zero_add, add_zero, zero_dotProduct, mul_zero,
        ← hw_eq, v] at hlt
      linarith [multiplierNonnegOn_quadForm_nonneg hm hH w, hout (G₀.F *ᵥ (H *ᵥ w))]
    have hdissP : G₀.IsRobustlyStrictlyDissipativeWith Hset sP P :=
      (performanceSProcedure_partB_fixedP_iff G₀ sP hHne hHcomp hwp hPsymm).2
        ⟨Q, S, R, hQ, hR, hm, hLMI⟩
    have hexpP : G₀.IsRobustlyExpStableWith Hset P := by
      rw [UncertainOpenLTI.isRobustlyExpStableWith_iff]
      refine ⟨hwp, hP, fun H hH ↦ ?_⟩
      have hdissH := (UncertainOpenLTI.isRobustlyStrictlyDissipativeWith_iff.1 hdissP).2 H hH
      refine (admitsQuadraticLyapunov_iff.1
        (admitsQuadraticLyapunov_iff_forall_dot_lt_zero.2 ⟨hP, fun x hx ↦ ?_⟩)).2
      have hlt := (LTISystem.isStrictlyDissipative_iff.1 hdissH).2 x 0 (Or.inl hx)
      simp only [Matrix.mulVec_zero, add_zero] at hlt
      linarith [hout ((G₀.feedbackLTI H).C *ᵥ x)]
    exact ⟨hwp, UncertainOpenLTI.isRobustlyExpStable_iff.2 ⟨P, hexpP⟩,
      UncertainOpenLTI.isRobustlyStrictlyDissipative_iff.2 ⟨P, hdissP⟩⟩

/-! ### Empty-uncertainty-set counterexamples (necessity of `Hset.Nonempty`) -/

/-- Counterexample on `Fin 1` showing that when `Hset = ∅`, an unstable nominal plant `A = 1`
is compactly and vacuously robustly exponentially stable on `Hset`, yet no positive definite `P`
and multiplier `(Q, S, R)` can satisfy the strict stability LMI `-(G₀.stabLMIb P Q S R) ≻ 0`. -/
theorem robStability_empty_counterexample :
    let G₀ : LTISystem (Fin 1) (Fin 1) (Fin 1) := ⟨1, 0, 0, 0⟩
    let Hset : Set (Matrix (Fin 1) (Fin 1) ℝ) := ∅
    IsCompact Hset ∧
    G₀.IsRobustlyExpStable Hset ∧
    ¬ ∃ (P Q S R : Matrix (Fin 1) (Fin 1) ℝ),
      P.PosDef ∧ Q.IsSymm ∧ R.IsSymm ∧ MultiplierNonnegOn Hset Q S R ∧
        (-(G₀.stabLMIb P Q S R)).PosDef := by
  intro G₀ Hset
  refine ⟨isCompact_empty, ?_, ?_⟩
  · rw [LTISystem.isRobustlyExpStable_iff]
    refine ⟨1, LTISystem.isRobustlyExpStableWith_iff.2
      ⟨LTISystem.isWellPosedOn_iff.2 fun _ hH ↦ False.elim hH,
        Matrix.PosDef.one, fun _ hH ↦ False.elim hH⟩⟩
  · rintro ⟨P, Q, S, R, hP, hQ, hR, _, hLMI⟩
    have hPsymm : P.IsSymm := Matrix.isHermitian_iff_isSymm.1 hP.1
    let e : Fin 1 → ℝ := fun _ ↦ 1
    have he : e ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    have hlt := (G₀.neg_stabLMIb_posDef_iff S hPsymm hQ hR).1 hLMI e 0 (Or.inl he)
    have hpos : 0 < e ⬝ᵥ (P *ᵥ e) := by
      simpa [star_trivial] using hP.dotProduct_mulVec_pos he
    have hsum0 : Sum.elim (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ) = 0 := by
      ext k; cases k <;> rfl
    simp only [G₀, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero, hsum0, zero_dotProduct] at hlt
    linarith

/-- Counterexample on `Fin 1` showing that when `Hset = ∅`, an uncertain open plant with `A = 1`
and zero coupling/exogenous blocks is compactly and vacuously well-posed, robustly exponentially
stable, and robustly strictly dissipative with respect to the zero supply `sP = 0`
(`(-sP.R).PosSemidef`), yet no `(P, Q, S, R)` whatsoever satisfies
`-(G₀.perfLMI2b sP P Q S R) ≻ 0`. -/
theorem performanceSProcedure_empty_counterexample :
    let G₀ : UncertainOpenLTI (Fin 1) (Fin 1) (Fin 1) (Fin 1) (Fin 1) :=
      ⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩
    let sP : QuadraticSupply (Fin 1) (Fin 1) := QuadraticSupply.zero
    let Hset : Set (Matrix (Fin 1) (Fin 1) ℝ) := ∅
    IsCompact Hset ∧
    (-sP.R).PosSemidef ∧
    G₀.IsWellPosedOn Hset ∧
    G₀.IsRobustlyExpStable Hset ∧
    G₀.IsRobustlyStrictlyDissipative Hset sP ∧
    ¬ ∃ (P Q S R : Matrix (Fin 1) (Fin 1) ℝ), (-(G₀.perfLMI2b sP P Q S R)).PosDef := by
  intro G₀ sP Hset
  have hwp : G₀.IsWellPosedOn Hset :=
    UncertainOpenLTI.isWellPosedOn_iff.2 fun _ hH ↦ False.elim hH
  refine ⟨isCompact_empty, ?_, hwp, ?_, ?_, ?_⟩
  · simp [sP, Matrix.PosSemidef.zero]
  · exact UncertainOpenLTI.isRobustlyExpStable_iff.2
      ⟨1, UncertainOpenLTI.isRobustlyExpStableWith_iff.2
        ⟨hwp, Matrix.PosDef.one, fun _ hH ↦ False.elim hH⟩⟩
  · exact UncertainOpenLTI.isRobustlyStrictlyDissipative_iff.2
      ⟨1, UncertainOpenLTI.isRobustlyStrictlyDissipativeWith_iff.2
        ⟨hwp, fun _ hH ↦ False.elim hH⟩⟩
  · rintro ⟨P, Q, S, R, hLMI⟩
    let e : Fin 1 → ℝ := fun _ ↦ 1
    let u : ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) → ℝ := Sum.elim (Sum.elim 0 0) e
    have hu : u ≠ 0 := fun h ↦ one_ne_zero (congrFun h (Sum.inr 0))
    have hpos : 0 < u ⬝ᵥ ((-(G₀.perfLMI2b sP P Q S R)) *ᵥ u) := by
      simpa [star_trivial] using hLMI.dotProduct_mulVec_pos hu
    have hmul0 : G₀.perfLMI2b sP P Q S R *ᵥ u = 0 := by
      have hsP : sP.toBlockMatrix = 0 := by
        simp [sP, QuadraticSupply.toBlockMatrix_def, Matrix.fromBlocks_zero]
      have hcols0 : Matrix.fromCols (0 : Matrix (Fin 1) (Fin 1) ℝ)
          (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
        ext i j; cases j <;> rfl
      have hsum0 : Sum.elim (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ) = 0 := by
        ext k; cases k <;> rfl
      rw [G₀.perfLMI2b_def, hsP, Matrix.mul_zero, Matrix.zero_mul, sub_zero,
        Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      simp [G₀, u, hcols0, hsum0, fromBlocks_mulVec_elim]
    rw [Matrix.neg_mulVec, hmul0, neg_zero, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos

end SProcedure

/-! ### 3. Coupling-Gain Scaling of Strictly Dissipative Interconnections -/

section ScaledInterconnect

variable {ι_x1 ι_x2 ι_w1 ι_w2 ι_d1 ι_d2 ι_z1 ι_z2 : Type*}

/-- Interconnected open LTI system with zero feed-through matrices (`Dᵢ = 0`, `Kᵢ = 0`, `Lᵢ = 0`)
whose off-diagonal interconnection blocks `B₁ C₂` and `B₂ C₁` are scaled by `α : ℝ`. -/
def scaledInterconnectTwo [Fintype ι_w1] [Fintype ι_w2] (α : ℝ)
    (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1)
    (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2) :
    LTISystem (ι_x1 ⊕ ι_x2) (ι_d1 ⊕ ι_d2) (ι_z1 ⊕ ι_z2) where
  A := Matrix.fromBlocks G₁.A (α • (G₁.B * G₂.C)) (α • (G₂.B * G₁.C)) G₂.A
  B := Matrix.fromBlocks G₁.E 0 0 G₂.E
  C := Matrix.fromBlocks G₁.F 0 0 G₂.F
  D := 0

theorem scaledInterconnectTwo_def [Fintype ι_w1] [Fintype ι_w2] (α : ℝ)
    (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1)
    (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2) :
    scaledInterconnectTwo α G₁ G₂ =
      { A := Matrix.fromBlocks G₁.A (α • (G₁.B * G₂.C)) (α • (G₂.B * G₁.C)) G₂.A
        B := Matrix.fromBlocks G₁.E 0 0 G₂.E
        C := Matrix.fromBlocks G₁.F 0 0 G₂.F
        D := 0 } := by
  rfl

@[simp]
theorem scaledInterconnectTwo_A [Fintype ι_w1] [Fintype ι_w2] (α : ℝ)
    (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1)
    (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2) :
    (scaledInterconnectTwo α G₁ G₂).A =
      Matrix.fromBlocks G₁.A (α • (G₁.B * G₂.C)) (α • (G₂.B * G₁.C)) G₂.A := by
  rfl

@[simp]
theorem scaledInterconnectTwo_B [Fintype ι_w1] [Fintype ι_w2] (α : ℝ)
    (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1)
    (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2) :
    (scaledInterconnectTwo α G₁ G₂).B = Matrix.fromBlocks G₁.E 0 0 G₂.E := by
  rfl

@[simp]
theorem scaledInterconnectTwo_C [Fintype ι_w1] [Fintype ι_w2] (α : ℝ)
    (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1)
    (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2) :
    (scaledInterconnectTwo α G₁ G₂).C = Matrix.fromBlocks G₁.F 0 0 G₂.F := by
  rfl

@[simp]
theorem scaledInterconnectTwo_D [Fintype ι_w1] [Fintype ι_w2] (α : ℝ)
    (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1)
    (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2) :
    (scaledInterconnectTwo α G₁ G₂).D = 0 := by
  rfl

theorem scaledInterconnectTwo_one_eq_interconnectTwo
    [Fintype ι_w1] [Fintype ι_w2] [DecidableEq ι_w1] [DecidableEq ι_w2]
    {G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1}
    {G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2}
    (hD₁ : G₁.D = 0) (hD₂ : G₂.D = 0)
    (hK₁ : G₁.K = 0) (hK₂ : G₂.K = 0)
    (hL₁ : G₁.L = 0) (hL₂ : G₂.L = 0) :
    scaledInterconnectTwo 1 G₁ G₂ = interconnectTwo G₁ G₂ := by
  rcases interconnectTwo_of_zero_D hD₁ hD₂ with ⟨hA, hC⟩
  ext i j
  · simp [hA]
  · simp
  · simp [hC, hK₁, hK₂]
  · simp [hL₁, hL₂, Matrix.fromBlocks_zero]

/-- Symmetric-interval coupling-scaling invariance: if `interconnectTwo G₁ G₂` (with `Dᵢ = 0`,
`Kᵢ = 0`, `Lᵢ = 0`) is strictly dissipative with respect to `s₁_ext.directSum s₂_ext` and
`Matrix.fromBlocks P₁ 0 0 P₂`, then `scaledInterconnectTwo α G₁ G₂` remains strictly dissipative
with respect to the same additive supply and storage for all `α ∈ [-1, 1]`. -/
theorem lemma1_scaled_dissipative_Icc_neg_one
    [Fintype ι_x1] [Fintype ι_x2] [Fintype ι_w1] [Fintype ι_w2]
    [Fintype ι_d1] [Fintype ι_d2] [Fintype ι_z1] [Fintype ι_z2]
    [DecidableEq ι_w1] [DecidableEq ι_w2]
    {G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1}
    {G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2}
    (hD₁ : G₁.D = 0) (hD₂ : G₂.D = 0)
    (hK₁ : G₁.K = 0) (hK₂ : G₂.K = 0)
    (hL₁ : G₁.L = 0) (hL₂ : G₂.L = 0)
    {s₁_ext : QuadraticSupply ι_d1 ι_z1} {s₂_ext : QuadraticSupply ι_d2 ι_z2}
    {P₁ : Matrix ι_x1 ι_x1 ℝ} {P₂ : Matrix ι_x2 ι_x2 ℝ}
    (hdiss : (interconnectTwo G₁ G₂).IsStrictlyDissipative (s₁_ext.directSum s₂_ext)
      (Matrix.fromBlocks P₁ 0 0 P₂))
    {α : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1) :
    (scaledInterconnectTwo α G₁ G₂).IsStrictlyDissipative (s₁_ext.directSum s₂_ext)
      (Matrix.fromBlocks P₁ 0 0 P₂) := by
  rw [← scaledInterconnectTwo_one_eq_interconnectTwo hD₁ hD₂ hK₁ hK₂ hL₁ hL₂] at hdiss
  rcases LTISystem.isStrictlyDissipative_iff.1 hdiss with ⟨hP, hdiss₁⟩
  rw [LTISystem.isStrictlyDissipative_iff]
  refine ⟨hP, fun x d hxd ↦ ?_⟩
  rw [← sum_elim_comp x, ← sum_elim_comp d] at hxd ⊢
  let x₁ := x ∘ Sum.inl
  let x₂ := x ∘ Sum.inr
  let d₁ := d ∘ Sum.inl
  let d₂ := d ∘ Sum.inr
  have hne_pos : Sum.elim x₁ x₂ ≠ 0 ∨ Sum.elim d₁ d₂ ≠ 0 := hxd
  have hne_neg : Sum.elim x₁ (-x₂) ≠ 0 ∨ Sum.elim d₁ (-d₂) ≠ 0 := by
    rw [sum_elim_ne_zero_iff, sum_elim_ne_zero_iff] at hxd ⊢
    simpa [neg_eq_zero] using hxd
  have hlt_pos := hdiss₁ (Sum.elim x₁ x₂) (Sum.elim d₁ d₂) hne_pos
  have hlt_neg := hdiss₁ (Sum.elim x₁ (-x₂)) (Sum.elim d₁ (-d₂)) hne_neg
  have hexpand : ∀ (β : ℝ) (y₂ : ι_x2 → ℝ) (e₂ : ι_d2 → ℝ),
      2 * (Sum.elim x₁ y₂ ⬝ᵥ (Matrix.fromBlocks P₁ 0 0 P₂ *ᵥ
          ((scaledInterconnectTwo β G₁ G₂).A *ᵥ Sum.elim x₁ y₂ +
            (scaledInterconnectTwo β G₁ G₂).B *ᵥ Sum.elim d₁ e₂))) =
        2 * (x₁ ⬝ᵥ (P₁ *ᵥ (G₁.A *ᵥ x₁ + G₁.E *ᵥ d₁))) +
        2 * (y₂ ⬝ᵥ (P₂ *ᵥ (G₂.A *ᵥ y₂ + G₂.E *ᵥ e₂))) +
        β * (2 * (x₁ ⬝ᵥ (P₁ *ᵥ ((G₁.B * G₂.C) *ᵥ y₂))) +
          2 * (y₂ ⬝ᵥ (P₂ *ᵥ ((G₂.B * G₁.C) *ᵥ x₁)))) := by
    intro β y₂ e₂
    simp only [scaledInterconnectTwo_A, scaledInterconnectTwo_B, Matrix.mulVec_add,
      fromBlocks_mulVec_elim, Matrix.zero_mulVec, add_zero, zero_add, Matrix.smul_mulVec,
      Matrix.mulVec_smul, dotProduct_add, sum_elim_dotProduct, dotProduct_smul, dotProduct_zero,
      smul_eq_mul]
    ring
  have hsup : ∀ (β : ℝ) (y₂ : ι_x2 → ℝ) (e₂ : ι_d2 → ℝ),
      (s₁_ext.directSum s₂_ext).eval (Sum.elim d₁ e₂)
          ((scaledInterconnectTwo β G₁ G₂).C *ᵥ Sum.elim x₁ y₂ +
            (scaledInterconnectTwo β G₁ G₂).D *ᵥ Sum.elim d₁ e₂) =
        s₁_ext.eval d₁ (G₁.F *ᵥ x₁) + s₂_ext.eval e₂ (G₂.F *ᵥ y₂) := by
    intro β y₂ e₂
    simp [fromBlocks_mulVec_elim]
  rw [hexpand 1 x₂ d₂, hsup 1 x₂ d₂] at hlt_pos
  rw [hexpand 1 (-x₂) (-d₂), hsup 1 (-x₂) (-d₂)] at hlt_neg
  have hneg_quad₂ :
      (-x₂) ⬝ᵥ (P₂ *ᵥ (G₂.A *ᵥ (-x₂) + G₂.E *ᵥ (-d₂))) =
        x₂ ⬝ᵥ (P₂ *ᵥ (G₂.A *ᵥ x₂ + G₂.E *ᵥ d₂)) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_neg, dotProduct_add, dotProduct_neg,
      neg_dotProduct]
    ring
  have hneg_sup₂ : s₂_ext.eval (-d₂) (G₂.F *ᵥ (-x₂)) = s₂_ext.eval d₂ (G₂.F *ᵥ x₂) := by
    simp [QuadraticSupply.eval_eq_quadratic, Matrix.mulVec_neg]
  have hneg_cross :
      2 * (x₁ ⬝ᵥ (P₁ *ᵥ ((G₁.B * G₂.C) *ᵥ (-x₂)))) +
          2 * ((-x₂) ⬝ᵥ (P₂ *ᵥ ((G₂.B * G₁.C) *ᵥ x₁))) =
        -(2 * (x₁ ⬝ᵥ (P₁ *ᵥ ((G₁.B * G₂.C) *ᵥ x₂))) +
          2 * (x₂ ⬝ᵥ (P₂ *ᵥ ((G₂.B * G₁.C) *ᵥ x₁)))) := by
    simp only [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct]
    ring
  rw [hneg_quad₂, hneg_sup₂, hneg_cross] at hlt_neg
  rw [hexpand α x₂ d₂, hsup α x₂ d₂]
  rcases hα with ⟨hα_lo, hα_hi⟩
  set q₀ := 2 * (x₁ ⬝ᵥ (P₁ *ᵥ (G₁.A *ᵥ x₁ + G₁.E *ᵥ d₁))) +
      2 * (x₂ ⬝ᵥ (P₂ *ᵥ (G₂.A *ᵥ x₂ + G₂.E *ᵥ d₂)))
  set qc := 2 * (x₁ ⬝ᵥ (P₁ *ᵥ ((G₁.B * G₂.C) *ᵥ x₂))) +
      2 * (x₂ ⬝ᵥ (P₂ *ᵥ ((G₂.B * G₁.C) *ᵥ x₁)))
  set s₀ := s₁_ext.eval d₁ (G₁.F *ᵥ x₁) + s₂_ext.eval d₂ (G₂.F *ᵥ x₂)
  by_cases hα1 : α = 1
  · subst hα1; linarith
  · have hid : 2 * (q₀ + α * qc - s₀) =
        (1 + α) * (q₀ + 1 * qc - s₀) + (1 - α) * (q₀ + 1 * (-qc) - s₀) := by ring
    have h₁ : (1 + α) * (q₀ + 1 * qc - s₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have h₂ : (1 - α) * (q₀ + 1 * (-qc) - s₀) < 0 :=
      mul_neg_of_pos_of_neg (by linarith [lt_of_le_of_ne hα_hi hα1]) (by linarith)
    linarith

/-- Coupling-scaling invariance on `[0, 1]`: if `interconnectTwo G₁ G₂` (with `Dᵢ = 0`,
`Kᵢ = 0`, `Lᵢ = 0`) is strictly dissipative with respect to `s₁_ext.directSum s₂_ext` and
`Matrix.fromBlocks P₁ 0 0 P₂`, then `scaledInterconnectTwo α G₁ G₂` is strictly dissipative with
respect to the same additive supply and storage for all `α ∈ [0, 1]`. -/
theorem lemma1_scaled_dissipative
    [Fintype ι_x1] [Fintype ι_x2] [Fintype ι_w1] [Fintype ι_w2]
    [Fintype ι_d1] [Fintype ι_d2] [Fintype ι_z1] [Fintype ι_z2]
    [DecidableEq ι_w1] [DecidableEq ι_w2]
    {G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1}
    {G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2}
    (hD₁ : G₁.D = 0) (hD₂ : G₂.D = 0)
    (hK₁ : G₁.K = 0) (hK₂ : G₂.K = 0)
    (hL₁ : G₁.L = 0) (hL₂ : G₂.L = 0)
    {s₁_ext : QuadraticSupply ι_d1 ι_z1} {s₂_ext : QuadraticSupply ι_d2 ι_z2}
    {P₁ : Matrix ι_x1 ι_x1 ℝ} {P₂ : Matrix ι_x2 ι_x2 ℝ}
    (hdiss : (interconnectTwo G₁ G₂).IsStrictlyDissipative (s₁_ext.directSum s₂_ext)
      (Matrix.fromBlocks P₁ 0 0 P₂))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (scaledInterconnectTwo α G₁ G₂).IsStrictlyDissipative (s₁_ext.directSum s₂_ext)
      (Matrix.fromBlocks P₁ 0 0 P₂) :=
  lemma1_scaled_dissipative_Icc_neg_one hD₁ hD₂ hK₁ hK₂ hL₁ hL₂ hdiss
    ⟨by linarith [hα.1], hα.2⟩

end ScaledInterconnect

end Papers.arxiv_1905_05854
