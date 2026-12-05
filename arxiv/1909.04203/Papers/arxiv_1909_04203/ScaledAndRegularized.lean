module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. B. Scott, Eric Mjolsness, "Novel
   diffusion-derived distance measures for graphs", arXiv:1909.04203 (v1),
   https://arxiv.org/abs/1909.04203. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.BundledFun
public import Papers.arxiv_1909_04203.Defs
public import Papers.arxiv_1909_04203.ProlongationConstraints
public import Papers.arxiv_1909_04203.MetricProperties
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Diffusion-Derived Distance Measures for Graphs: Time-Scaled and Regularized Distances

Triangle inequalities, symmetry, self-vanishing, infimum attainment, and `PseudoMetric`
instances for the Time-Scaled Graph Diffusion Distance (`\tilde{D}_r`, `GDWEC.tex:620-665`),
the regularized exponential diffusion distance (`D_{\mathrm{reg}}`, `GDWEC.tex:1465-1526`), and
the regularized linear diffusion distance (`\tilde{D}_{\mathrm{reg}}`, `GDWEC.tex:1528-1531`)
for C. B. Scott and E. Mjolsness, *Novel diffusion-derived distance measures for graphs*
(`arXiv:1909.04203v1`, `GDWEC.tex`), built under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* Time-Scaled Graph Diffusion Distance (`GDWEC.tex:620-665`):
  `tsgddObj_eq_norm_sq_scaled_laplacian`, `tsgdd_self`,
  `exists_isMinOn_tsgddObj_isOrthoProlongation`, `tsgdd_triangle`,
  `tsgdd_triangle_isOrthoProlongation`, `tsgdd_triangle_isSparseProlongation`,
  `tsgdd_symm_isOrthoProlongation`, `isPseudometric_tsgdd_isOrthoProlongation`,
  `tsgddPseudoMetric`, `tsgddPseudoMetric_apply`.
* Regularized exponential diffusion distance (`GDWEC.tex:1465-1526`):
  `regExpDiffDist_self`, `regExpDiffDistAtTime_triangle`, `regExpDiffDist_triangle`,
  `regExpDiffDist_triangle_isOrthoProlongation`, `regExpDiffDist_triangle_isSparseProlongation`,
  `isPseudometric_regExpDiffDist_isOrthoProlongation`, `regExpDiffPseudoMetric`,
  `regExpDiffPseudoMetric_apply`.
* Regularized linear diffusion distance (`GDWEC.tex:1528-1531`):
  `regLinearDiffDist_self`, `regLinearDiffDist_triangle`,
  `regLinearDiffDist_triangle_isOrthoProlongation`,
  `regLinearDiffDist_triangle_isSparseProlongation`,
  `isPseudometric_regLinearDiffDist_isOrthoProlongation`, `regLinearDiffPseudoMetric`,
  `regLinearDiffPseudoMetric_apply`.
-/

public section

open scoped Matrix.Norms.Frobenius

namespace Papers.arxiv_1909_04203

/-! ### 1. Time-Scaled Graph Diffusion Distance (`GDWEC.tex:620-665`) -/

section TimeScaledTriangle

/-- Rewriting the TSGDD squared objective `tsgddObj r G₁ G₂ P` as the squared Frobenius
commutator of size-rescaled Laplacians `|Vᵢ|^(-2r) • L(Gᵢ)` (`GDWEC.tex:635-652`). -/
theorem tsgddObj_eq_norm_sq_scaled_laplacian
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (r : ℝ) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hn₁ : 0 < Fintype.card V₁) (hn₂ : 0 < Fintype.card V₂) (P : Matrix V₂ V₁ ℝ) :
    tsgddObj r G₁ G₂ P =
      ‖P * (((Fintype.card V₁ : ℝ) ^ (-2 * r)) • paperLaplacian G₁) -
        (((Fintype.card V₂ : ℝ) ^ (-2 * r)) • paperLaplacian G₂) * P‖ ^ 2 := by
  rw [tsgddObj_def]
  let a : ℝ := Fintype.card V₁
  let b : ℝ := Fintype.card V₂
  have ha : 0 < a := Nat.cast_pos.mpr hn₁
  have hb : 0 < b := Nat.cast_pos.mpr hn₂
  have hc_nonneg : 0 ≤ (a * b) ^ (-r) := Real.rpow_nonneg (by positivity) _
  have hc_sq : ((a * b) ^ (-r)) ^ 2 = (a * b) ^ (-2 * r) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
  have hc₁ : (a * b) ^ (-r) * (1 / (a / b) ^ r) = a ^ (-2 * r) := by
    have hbr_ne : b ^ r ≠ 0 := (Real.rpow_pos_of_pos hb r).ne'
    have hbnr_ne : b ^ (-r) ≠ 0 := (Real.rpow_pos_of_pos hb (-r)).ne'
    calc (a * b) ^ (-r) * (1 / (a / b) ^ r)
        = (a ^ (-r) * b ^ (-r)) * (1 / (a ^ r / b ^ r)) := by
            rw [Real.mul_rpow ha.le hb.le, Real.div_rpow ha.le hb.le]
      _ = (a ^ (-r) / a ^ r) * (b ^ (-r) * b ^ r) := by
            field_simp [hbr_ne, hbnr_ne, (Real.rpow_pos_of_pos ha r).ne']
      _ = a ^ (-r - r) * b ^ (-r + r) := by rw [← Real.rpow_sub ha, ← Real.rpow_add hb]
      _ = a ^ (-2 * r) := by rw [show -r - r = -2 * r by ring, show -r + r = 0 by ring,
            Real.rpow_zero, mul_one]
  have hc₂ : (a * b) ^ (-r) * (a / b) ^ r = b ^ (-2 * r) := by
    calc (a * b) ^ (-r) * (a / b) ^ r
        = (a ^ (-r) * b ^ (-r)) * (a ^ r / b ^ r) := by
            rw [Real.mul_rpow ha.le hb.le, Real.div_rpow ha.le hb.le]
      _ = (a ^ (-r) * a ^ r) * (b ^ (-r) / b ^ r) := by ring
      _ = a ^ (-r + r) * b ^ (-r - r) := by rw [← Real.rpow_add ha, ← Real.rpow_sub hb]
      _ = b ^ (-2 * r) := by rw [show -r + r = 0 by ring, show -r - r = -2 * r by ring,
            Real.rpow_zero, one_mul]
  have hmat :
      P * ((a ^ (-2 * r)) • paperLaplacian G₁) - ((b ^ (-2 * r)) • paperLaplacian G₂) * P =
        ((a * b) ^ (-r)) • ((1 / (a / b) ^ r) • (P * paperLaplacian G₁) -
          ((a / b) ^ r) • (paperLaplacian G₂ * P)) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← hc₁, ← hc₂, ← smul_smul, ← smul_smul, ← smul_sub]
  change ((a * b) ^ (-2 * r)) * linearDiffObj G₁ G₂ ((a / b) ^ r) P =
    ‖P * ((a ^ (-2 * r)) • paperLaplacian G₁) - ((b ^ (-2 * r)) • paperLaplacian G₂) * P‖ ^ 2
  rw [hmat, norm_smul, Real.norm_of_nonneg hc_nonneg, mul_pow, hc_sq, linearDiffObj_def]

/-- Self-vanishing `\tilde{D}_r(G, G) = 0` whenever the identity matrix satisfies `C 1`. -/
theorem tsgdd_self
    {V : Type*} [Fintype V] [DecidableEq V] {C : Matrix V V ℝ → Prop} (hOne : C 1)
    (r : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] :
    tsgdd C r G G = 0 := by
  have hobj : tsgddObj r G G (1 : Matrix V V ℝ) = 0 := by
    rw [tsgddObj_def, linearDiffObj_def]
    by_cases hn : Fintype.card V = 0
    · have hV : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
      have hz :
          (1 / ((Fintype.card V : ℝ) / (Fintype.card V : ℝ)) ^ r) •
              ((1 : Matrix V V ℝ) * paperLaplacian G) -
            (((Fintype.card V : ℝ) / (Fintype.card V : ℝ)) ^ r) •
              (paperLaplacian G * (1 : Matrix V V ℝ)) = 0 :=
        Matrix.ext fun i _ ↦ (hV.false i).elim
      rw [hz, norm_zero, sq, mul_zero, mul_zero]
    · have hdiv : ((Fintype.card V : ℝ) / (Fintype.card V : ℝ)) ^ r = 1 := by
        rw [div_self (Nat.cast_ne_zero.mpr hn), Real.one_rpow]
      rw [hdiv, div_one, one_smul, one_smul, Matrix.one_mul, Matrix.mul_one, sub_self, norm_zero,
        sq, mul_zero, mul_zero]
  have hsq : tsgddSq C r G G = 0 := by
    refine le_antisymm ?_ (tsgddSq_nonneg C r G G)
    rw [tsgddSq_def]
    have hbdd : BddBelow {v : ℝ | ∃ P : Matrix V V ℝ, C P ∧ v = tsgddObj r G G P} :=
      ⟨0, fun _ ⟨P, _, hv⟩ ↦ hv ▸ tsgddObj_nonneg r G G P⟩
    exact hobj ▸ csInf_le hbdd ⟨1, hOne, rfl⟩
  rw [tsgdd_def, hsq, Real.sqrt_zero]

/-- When `|V₁| ≤ |V₂|`, the continuous TSGDD objective `tsgddObj r G₁ G₂` attains its minimum
over the compact nonempty set `{P : Matrix V₂ V₁ ℝ | IsOrthoProlongation P}`
(`GDWEC.tex:936-939`). -/
theorem exists_isMinOn_tsgddObj_isOrthoProlongation
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (r : ℝ) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hcard : Fintype.card V₁ ≤ Fintype.card V₂) :
    ∃ P : Matrix V₂ V₁ ℝ, IsOrthoProlongation P ∧
      IsMinOn (tsgddObj r G₁ G₂) {Q : Matrix V₂ V₁ ℝ | IsOrthoProlongation Q} P := by
  obtain ⟨P₀, hP₀⟩ := exists_isOrthoProlongation_of_card_le hcard
  have hcont : Continuous (tsgddObj r G₁ G₂) := by
    rw [show tsgddObj r G₁ G₂ = fun P : Matrix V₂ V₁ ℝ ↦
        (((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ)) ^ (-2 * r)) *
          ‖(1 / ((Fintype.card V₁ : ℝ) / (Fintype.card V₂ : ℝ)) ^ r) • (P * paperLaplacian G₁) -
            (((Fintype.card V₁ : ℝ) / (Fintype.card V₂ : ℝ)) ^ r) •
              (paperLaplacian G₂ * P)‖ ^ 2 from
      funext fun P ↦ by rw [tsgddObj_def, linearDiffObj_def]]
    fun_prop
  exact (isCompact_isOrthoProlongation V₁ V₂).exists_isMinOn ⟨P₀, hP₀⟩ hcont.continuousOn

/-- Triangle inequality for the Time-Scaled Graph Diffusion Distance `\tilde{D}_r` (`r : ℝ`)
on nonempty finite graphs under any transitive constraint implying column-orthonormality
(`GDWEC.tex:620-665`). -/
theorem tsgdd_triangle.{u}
    {V₁ V₂ V₃ : Type u} [Fintype V₁] [Fintype V₂] [Fintype V₃]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
    {C : ∀ {W₁ W₂ : Type u} [Fintype W₁] [Fintype W₂] [DecidableEq W₁] [DecidableEq W₂],
      Matrix W₂ W₁ ℝ → Prop}
    (hTrans : IsTransitiveConstraint C)
    (hOrtho : ∀ {W₁ W₂ : Type u} [Fintype W₁] [Fintype W₂] [DecidableEq W₁] [DecidableEq W₂]
      {P : Matrix W₂ W₁ ℝ}, C P → IsOrthoProlongation P)
    (r : ℝ) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    (hn₁ : 0 < Fintype.card V₁) (hn₂ : 0 < Fintype.card V₂) (hn₃ : 0 < Fintype.card V₃)
    (h₁₂ : ∃ P₂₁ : Matrix V₂ V₁ ℝ, C P₂₁) (h₂₃ : ∃ P₃₂ : Matrix V₃ V₂ ℝ, C P₃₂) :
    tsgdd C r G₁ G₃ ≤ tsgdd C r G₁ G₂ + tsgdd C r G₂ G₃ := by
  rw [tsgdd_def, tsgdd_def, tsgdd_def, tsgddSq_def, tsgddSq_def, tsgddSq_def]
  simp_rw [tsgddObj_eq_norm_sq_scaled_laplacian r G₁ G₃ hn₁ hn₃,
    tsgddObj_eq_norm_sq_scaled_laplacian r G₁ G₂ hn₁ hn₂,
    tsgddObj_eq_norm_sq_scaled_laplacian r G₂ G₃ hn₂ hn₃]
  refine sqrt_sInf_sq_triangle (fun _ ↦ norm_nonneg _) h₁₂ h₂₃ fun P₂₁ P₃₂ hP₂₁ hP₃₂ ↦ ?_
  exact ⟨P₃₂ * P₂₁, isTransitiveConstraint_iff.mp hTrans hP₃₂ hP₂₁,
    norm_prolongation_commutator_mul_le
      (((Fintype.card V₁ : ℝ) ^ (-2 * r)) • paperLaplacian G₁)
      (((Fintype.card V₂ : ℝ) ^ (-2 * r)) • paperLaplacian G₂)
      (((Fintype.card V₃ : ℝ) ^ (-2 * r)) • paperLaplacian G₃)
      (hOrtho hP₂₁) (hOrtho hP₃₂)⟩

/-- Specialization of the TSGDD triangle inequality (`GDWEC.tex:620-665`) to `IsOrthoProlongation`
on nonempty ordered-size graphs `0 < |V₁| ≤ |V₂| ≤ |V₃|`. -/
theorem tsgdd_triangle_isOrthoProlongation.{u}
    {V₁ V₂ V₃ : Type u} [Fintype V₁] [Fintype V₂] [Fintype V₃]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
    (r : ℝ) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    (hn₁ : 0 < Fintype.card V₁)
    (h₁₂ : Fintype.card V₁ ≤ Fintype.card V₂) (h₂₃ : Fintype.card V₂ ≤ Fintype.card V₃) :
    tsgdd IsOrthoProlongation r G₁ G₃ ≤
      tsgdd IsOrthoProlongation r G₁ G₂ + tsgdd IsOrthoProlongation r G₂ G₃ :=
  tsgdd_triangle isTransitiveConstraint_isOrthoProlongation (fun h ↦ h) r G₁ G₂ G₃
    hn₁ (lt_of_lt_of_le hn₁ h₁₂) (lt_of_lt_of_le (lt_of_lt_of_le hn₁ h₁₂) h₂₃)
    (exists_isOrthoProlongation_of_card_le h₁₂) (exists_isOrthoProlongation_of_card_le h₂₃)

/-- Specialization of the TSGDD triangle inequality (`GDWEC.tex:620-665`, `667`) to
`IsSparseProlongation s`. -/
theorem tsgdd_triangle_isSparseProlongation.{u}
    (s r : ℝ) {V₁ V₂ V₃ : Type u} [Fintype V₁] [Fintype V₂] [Fintype V₃]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    (hn₁ : 0 < Fintype.card V₁) (hn₂ : 0 < Fintype.card V₂) (hn₃ : 0 < Fintype.card V₃)
    (h₁₂ : ∃ P₂₁ : Matrix V₂ V₁ ℝ, IsSparseProlongation s P₂₁)
    (h₂₃ : ∃ P₃₂ : Matrix V₃ V₂ ℝ, IsSparseProlongation s P₃₂) :
    tsgdd (IsSparseProlongation s) r G₁ G₃ ≤
      tsgdd (IsSparseProlongation s) r G₁ G₂ + tsgdd (IsSparseProlongation s) r G₂ G₃ :=
  tsgdd_triangle (isTransitiveConstraint_isSparseProlongation s)
    (fun h ↦ ((isSparseProlongation_iff s).mp h).1) r G₁ G₂ G₃ hn₁ hn₂ hn₃ h₁₂ h₂₃

private theorem tsgddObj_transpose_of_card_eq
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (r : ℝ) (hcard : Fintype.card V₁ = Fintype.card V₂)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (P : Matrix V₂ V₁ ℝ) :
    tsgddObj r G₁ G₂ P = tsgddObj r G₂ G₁ P.transpose := by
  by_cases hn : Fintype.card V₁ = 0
  · have hV₁ : IsEmpty V₁ := Fintype.card_eq_zero_iff.mp hn
    have hV₂ : IsEmpty V₂ := Fintype.card_eq_zero_iff.mp (hcard ▸ hn)
    have h1 : tsgddObj r G₁ G₂ P = 0 := by
      rw [tsgddObj_def, linearDiffObj_def,
        show (1 / ((Fintype.card V₁ : ℝ) / (Fintype.card V₂ : ℝ)) ^ r) • (P * paperLaplacian G₁) -
          (((Fintype.card V₁ : ℝ) / (Fintype.card V₂ : ℝ)) ^ r) • (paperLaplacian G₂ * P) = 0 from
          Matrix.ext fun _ j ↦ (hV₁.false j).elim, norm_zero, sq, mul_zero, mul_zero]
    have h2 : tsgddObj r G₂ G₁ P.transpose = 0 := by
      rw [tsgddObj_def, linearDiffObj_def,
        show (1 / ((Fintype.card V₂ : ℝ) / (Fintype.card V₁ : ℝ)) ^ r) •
            (P.transpose * paperLaplacian G₂) -
          (((Fintype.card V₂ : ℝ) / (Fintype.card V₁ : ℝ)) ^ r) •
            (paperLaplacian G₁ * P.transpose) = 0 from
          Matrix.ext fun _ j ↦ (hV₂.false j).elim, norm_zero, sq, mul_zero, mul_zero]
    exact h1.trans h2.symm
  · have hdiv₁ : ((Fintype.card V₁ : ℝ) / (Fintype.card V₂ : ℝ)) ^ r = 1 := by
      rw [hcard, div_self (Nat.cast_ne_zero.mpr (hcard ▸ hn)), Real.one_rpow]
    have hdiv₂ : ((Fintype.card V₂ : ℝ) / (Fintype.card V₁ : ℝ)) ^ r = 1 := by
      rw [hcard, div_self (Nat.cast_ne_zero.mpr (hcard ▸ hn)), Real.one_rpow]
    have hlin := linearDiffObj_inv_transpose G₁ G₂ 1 P
    rw [div_one] at hlin
    rw [tsgddObj_def, tsgddObj_def, hdiv₁, hdiv₂, hcard, hlin]

/-- Symmetry of `tsgdd IsOrthoProlongation r` on equal-cardinality graphs. -/
theorem tsgdd_symm_isOrthoProlongation
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (r : ℝ) (hcard : Fintype.card V₁ = Fintype.card V₂)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    tsgdd IsOrthoProlongation r G₁ G₂ = tsgdd IsOrthoProlongation r G₂ G₁ := by
  rw [tsgdd_def, tsgdd_def]; congr 1; rw [tsgddSq_def, tsgddSq_def]; congr 1; ext v
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact ⟨P.transpose, (isOrthoProlongation_transpose_iff_of_card_eq hcard P).mp hP,
      tsgddObj_transpose_of_card_eq r hcard G₁ G₂ P⟩
  · rintro ⟨Q, hQ, rfl⟩
    exact ⟨Q.transpose, (isOrthoProlongation_transpose_iff_of_card_eq hcard.symm Q).mp hQ,
      tsgddObj_transpose_of_card_eq r hcard.symm G₂ G₁ Q⟩

/-- On graphs over a nonempty finite vertex set `V`, `\tilde{D}_r` under `IsOrthoProlongation`
forms a pseudometric (`GDWEC.tex:480`, `620-665`). -/
theorem isPseudometric_tsgdd_isOrthoProlongation
    (V : Type*) [Fintype V] [DecidableEq V] (hn : 0 < Fintype.card V) (r : ℝ) :
    IsPseudometric fun G₁ G₂ : SimpleGraph V ↦
      @tsgdd V V _ _ _ _ IsOrthoProlongation r G₁ G₂
        (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj) := by
  rw [isPseudometric_iff, isPremetric_iff]
  refine ⟨⟨fun G₁ G₂ ↦ @tsgdd_nonneg V V _ _ _ _ IsOrthoProlongation r G₁ G₂
    (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj), fun G₁ G₂ ↦ ?_⟩, fun G₁ G₂ G₃ ↦ ?_⟩
  · exact @tsgdd_symm_isOrthoProlongation V V _ _ _ _ r rfl G₁ G₂
      (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj)
  · exact @tsgdd_triangle_isOrthoProlongation V V V _ _ _ _ _ _ r G₁ G₂ G₃
      (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj) (Classical.decRel G₃.Adj)
      hn le_rfl le_rfl

/-- Mathlib `PseudoMetric` structure on `SimpleGraph V` induced by `\tilde{D}_r` under
`IsOrthoProlongation` on a nonempty finite vertex set `V` (`GDWEC.tex:480`, `620-665`). -/
@[expose] noncomputable def tsgddPseudoMetric
    (V : Type*) [Fintype V] [DecidableEq V] (hn : 0 < Fintype.card V) (r : ℝ) :
    PseudoMetric (SimpleGraph V) ℝ where
  toFun G₁ G₂ := @tsgdd V V _ _ _ _ IsOrthoProlongation r G₁ G₂
    (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj)
  refl' G := @tsgdd_self V _ _ IsOrthoProlongation (isOrthoProlongation_one V) r G
    (Classical.decRel G.Adj)
  symm' G₁ G₂ := @tsgdd_symm_isOrthoProlongation V V _ _ _ _ r rfl G₁ G₂
    (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj)
  triangle' G₁ G₂ G₃ :=
    @tsgdd_triangle_isOrthoProlongation V V V _ _ _ _ _ _ r G₁ G₂ G₃
      (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj) (Classical.decRel G₃.Adj)
      hn le_rfl le_rfl

/-- Evaluation of `tsgddPseudoMetric`. -/
@[simp] theorem tsgddPseudoMetric_apply
    (V : Type*) [Fintype V] [DecidableEq V] (hn : 0 < Fintype.card V) (r : ℝ)
    (G₁ G₂ : SimpleGraph V) :
    tsgddPseudoMetric V hn r G₁ G₂ =
      @tsgdd V V _ _ _ _ IsOrthoProlongation r G₁ G₂
        (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj) := rfl

end TimeScaledTriangle

/-! ### 2. Regularized Exponential Diffusion Distance (`GDWEC.tex:1465-1526`) -/

section RegularizedExpTriangle

private theorem norm_prolongation_six_term_le
    {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃] [DecidableEq V₁] [DecidableEq V₂]
    (K₁ K₁' : Matrix V₁ V₁ ℝ) (K₂ K₂a K₂b : Matrix V₂ V₂ ℝ) (K₃ K₃' : Matrix V₃ V₃ ℝ)
    {P₂₁ : Matrix V₂ V₁ ℝ} {P₃₂ : Matrix V₃ V₂ ℝ}
    (hO₂₁ : IsOrthoProlongation P₂₁) (hO₃₂ : IsOrthoProlongation P₃₂) :
    ‖(P₃₂ * P₂₁) * K₁ - K₃ * (P₃₂ * P₂₁)‖ ≤
      (‖P₂₁ * K₁' - K₂a * P₂₁‖ + ‖K₁' - K₁‖ + ‖K₂ * P₂₁ - K₂a * P₂₁‖) +
        (‖P₃₂ * K₂b - K₃' * P₃₂‖ + ‖K₂b - K₂‖ + ‖K₃ * P₃₂ - K₃' * P₃₂‖) := by
  have hO₃₁ : IsOrthoProlongation (P₃₂ * P₂₁) := hO₃₂.mul hO₂₁
  let A₁ := (P₃₂ * P₂₁) * (K₁ - K₁')
  let A₂ := P₃₂ * (P₂₁ * K₁' - K₂a * P₂₁)
  let A₃ := P₃₂ * ((K₂a - K₂) * P₂₁)
  let B₁ := (P₃₂ * (K₂ - K₂b)) * P₂₁
  let B₂ := (P₃₂ * K₂b - K₃' * P₃₂) * P₂₁
  let B₃ := ((K₃' - K₃) * P₃₂) * P₂₁
  have htel : (P₃₂ * P₂₁) * K₁ - K₃ * (P₃₂ * P₂₁) = (A₁ + A₂ + A₃) + (B₁ + B₂ + B₃) := by
    simp only [A₁, A₂, A₃, B₁, B₂, B₃, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
  have ht1 : ‖A₁‖ ≤ ‖K₁' - K₁‖ := by
    rw [norm_sub_rev K₁' K₁]; exact frobenius_norm_mul_left_le_of_isOrthoProlongation hO₃₁ _
  have ht2 : ‖A₂‖ ≤ ‖P₂₁ * K₁' - K₂a * P₂₁‖ :=
    frobenius_norm_mul_left_le_of_isOrthoProlongation hO₃₂ _
  have ht3 : ‖A₃‖ ≤ ‖K₂ * P₂₁ - K₂a * P₂₁‖ := by
    rw [show K₂ * P₂₁ - K₂a * P₂₁ = -((K₂a - K₂) * P₂₁) by rw [Matrix.sub_mul, neg_sub], norm_neg]
    exact frobenius_norm_mul_left_le_of_isOrthoProlongation hO₃₂ _
  have ht4 : ‖B₁‖ ≤ ‖K₂b - K₂‖ := by
    rw [norm_sub_rev K₂b K₂]
    exact le_trans (frobenius_norm_mul_right_le_of_isOrthoProlongation hO₂₁ _)
      (frobenius_norm_mul_left_le_of_isOrthoProlongation hO₃₂ _)
  have ht5 : ‖B₂‖ ≤ ‖P₃₂ * K₂b - K₃' * P₃₂‖ :=
    frobenius_norm_mul_right_le_of_isOrthoProlongation hO₂₁ _
  have ht6 : ‖B₃‖ ≤ ‖K₃ * P₃₂ - K₃' * P₃₂‖ := by
    rw [show K₃ * P₃₂ - K₃' * P₃₂ = -((K₃' - K₃) * P₃₂) by rw [Matrix.sub_mul, neg_sub], norm_neg]
    exact frobenius_norm_mul_right_le_of_isOrthoProlongation hO₂₁ _
  rw [htel]
  linarith [norm_add_le (A₁ + A₂ + A₃) (B₁ + B₂ + B₃), norm_add_le (A₁ + A₂) A₃,
    norm_add_le A₁ A₂, norm_add_le (B₁ + B₂) B₃, norm_add_le B₁ B₂]

private theorem frobenius_norm_mul_right_eq_of_isOrthoProlongation_transpose
    {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃] [DecidableEq V₂]
    {P : Matrix V₂ V₁ ℝ} (hPt : IsOrthoProlongation P.transpose) (M : Matrix V₃ V₂ ℝ) :
    ‖M * P‖ = ‖M‖ := by
  have hsq : ‖M * P‖ ^ 2 = ‖M‖ ^ 2 := by
    rw [← frobenius_norm_transpose, Matrix.transpose_mul,
      frobenius_norm_sq_mul_left_of_isOrthoProlongation hPt, frobenius_norm_transpose]
  nlinarith [norm_nonneg (M * P), norm_nonneg M]

private theorem sInf_triangle_of_pair
    {α₁₂ α₂₃ : Type*} {p₁₂ : α₁₂ → Prop} {p₂₃ : α₂₃ → Prop}
    {f₁₂ : α₁₂ → ℝ → ℝ} {f₂₃ : α₂₃ → ℝ → ℝ} {S₁₃ : Set ℝ}
    (hne₁₂ : ∃ x, p₁₂ x) (hne₂₃ : ∃ y, p₂₃ y)
    (hpair : ∀ x a y b, p₁₂ x → 0 < a → p₂₃ y → 0 < b → sInf S₁₃ ≤ f₁₂ x a + f₂₃ y b) :
    sInf S₁₃ ≤
      sInf {r : ℝ | ∃ (x : α₁₂) (a : ℝ), p₁₂ x ∧ 0 < a ∧ r = f₁₂ x a} +
        sInf {r : ℝ | ∃ (y : α₂₃) (b : ℝ), p₂₃ y ∧ 0 < b ∧ r = f₂₃ y b} := by
  obtain ⟨x₀, hx₀⟩ := hne₁₂; obtain ⟨y₀, hy₀⟩ := hne₂₃
  have hstep₁ : ∀ y b, p₂₃ y → 0 < b →
      sInf S₁₃ - f₂₃ y b ≤ sInf {r : ℝ | ∃ (x : α₁₂) (a : ℝ), p₁₂ x ∧ 0 < a ∧ r = f₁₂ x a} :=
    fun y b hy hb ↦ le_csInf ⟨f₁₂ x₀ 1, x₀, 1, hx₀, zero_lt_one, rfl⟩
      fun _ ⟨x, a, hx, ha, hr⟩ ↦ hr ▸ by linarith [hpair x a y b hx ha hy hb]
  have hstep₂ : sInf S₁₃ - sInf {r : ℝ | ∃ (x : α₁₂) (a : ℝ), p₁₂ x ∧ 0 < a ∧ r = f₁₂ x a} ≤
      sInf {r : ℝ | ∃ (y : α₂₃) (b : ℝ), p₂₃ y ∧ 0 < b ∧ r = f₂₃ y b} :=
    le_csInf ⟨f₂₃ y₀ 1, y₀, 1, hy₀, zero_lt_one, rfl⟩
      fun _ ⟨y, b, hy, hb, hr⟩ ↦ hr ▸ by linarith [hstep₁ y b hy hb]
  linarith

/-- Self-vanishing `D_{\mathrm{reg}}(G, G) = 0` whenever the identity matrix satisfies `C 1`. -/
theorem regExpDiffDist_self
    {V : Type*} [Fintype V] [DecidableEq V] {C : Matrix V V ℝ → Prop} (hOne : C 1)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    regExpDiffDist C G G = 0 := by
  have ht0 : ∀ t : ℝ, regExpDiffDistAtTime C G G t = 0 := fun t ↦ by
    refine le_antisymm ?_ (regExpDiffDistAtTime_nonneg C G G t)
    rw [regExpDiffDistAtTime_def]
    have hbdd : BddBelow {r : ℝ | ∃ (P : Matrix V V ℝ) (α : ℝ),
        C P ∧ 0 < α ∧ r = regExpDiffObj G G t α P} :=
      ⟨0, fun _ ⟨P, α, _, _, hr⟩ ↦ hr ▸ regExpDiffObj_nonneg G G t α P⟩
    refine le_trans (csInf_le hbdd ⟨1, 1, hOne, zero_lt_one, rfl⟩) ?_
    simp only [regExpDiffObj_def, div_one, mul_one, Matrix.one_mul, sub_self, norm_zero, add_zero,
      le_rfl]
  refine le_antisymm ?_ (regExpDiffDist_nonneg C G G)
  rw [regExpDiffDist_def]
  refine csSup_le ⟨regExpDiffDistAtTime C G G 0, 0, le_rfl, rfl⟩ ?_
  rintro _ ⟨t, _, rfl⟩
  exact (ht0 t).le

/-- Fixed-time triangle inequality `D_reg(G₁, G₃ | t) ≤ D_reg(G₁, G₂ | t) + D_reg(G₂, G₃ | t)`
under any transitive constraint implying column-orthonormality (`GDWEC.tex:1469-1512`). -/
theorem regExpDiffDistAtTime_triangle.{u}
    {V₁ V₂ V₃ : Type u} [Fintype V₁] [Fintype V₂] [Fintype V₃]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
    {C : ∀ {W₁ W₂ : Type u} [Fintype W₁] [Fintype W₂] [DecidableEq W₁] [DecidableEq W₂],
      Matrix W₂ W₁ ℝ → Prop}
    (hTrans : IsTransitiveConstraint C)
    (hOrtho : ∀ {W₁ W₂ : Type u} [Fintype W₁] [Fintype W₂] [DecidableEq W₁] [DecidableEq W₂]
      {P : Matrix W₂ W₁ ℝ}, C P → IsOrthoProlongation P)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    (t : ℝ) (h₁₂ : ∃ P₂₁ : Matrix V₂ V₁ ℝ, C P₂₁) (h₂₃ : ∃ P₃₂ : Matrix V₃ V₂ ℝ, C P₃₂) :
    regExpDiffDistAtTime C G₁ G₃ t ≤
      regExpDiffDistAtTime C G₁ G₂ t + regExpDiffDistAtTime C G₂ G₃ t := by
  let S₁₃ := {r : ℝ | ∃ (P : Matrix V₃ V₁ ℝ) (α : ℝ),
    C P ∧ 0 < α ∧ r = regExpDiffObj G₁ G₃ t α P}
  have hbdd₁₃ : BddBelow S₁₃ :=
    ⟨0, fun _ ⟨P, α, _, _, hr⟩ ↦ hr ▸ regExpDiffObj_nonneg G₁ G₃ t α P⟩
  rw [regExpDiffDistAtTime_def, regExpDiffDistAtTime_def, regExpDiffDistAtTime_def]
  refine sInf_triangle_of_pair (S₁₃ := S₁₃) h₁₂ h₂₃ fun P₂₁ α₂₁ P₃₂ α₃₂ hCP₂₁ _ hCP₃₂ _ ↦ ?_
  have hCP₃₁ : C (P₃₂ * P₂₁) := isTransitiveConstraint_iff.mp hTrans hCP₃₂ hCP₂₁
  have hat_one : sInf S₁₃ ≤
      ‖(P₃₂ * P₂₁) * lapExpKernel G₁ t - lapExpKernel G₃ t * (P₃₂ * P₂₁)‖ := by
    refine le_trans (csInf_le hbdd₁₃ ⟨P₃₂ * P₂₁, 1, hCP₃₁, zero_lt_one, rfl⟩) ?_
    simp only [regExpDiffObj_def, div_one, mul_one, sub_self, norm_zero, add_zero, le_rfl]
  rw [regExpDiffObj_def, regExpDiffObj_def]
  exact le_trans hat_one (norm_prolongation_six_term_le
    (lapExpKernel G₁ t) (lapExpKernel G₁ (t / α₂₁))
    (lapExpKernel G₂ t) (lapExpKernel G₂ (t * α₂₁)) (lapExpKernel G₂ (t / α₃₂))
    (lapExpKernel G₃ t) (lapExpKernel G₃ (t * α₃₂)) (hOrtho hCP₂₁) (hOrtho hCP₃₂))

/-- Supremum-over-time triangle inequality `D_reg(G₁, G₃) ≤ D_reg(G₁, G₂) + D_reg(G₂, G₃)`
under any transitive constraint implying column-orthonormality (`GDWEC.tex:1465-1526`). -/
theorem regExpDiffDist_triangle.{u}
    {V₁ V₂ V₃ : Type u} [Fintype V₁] [Fintype V₂] [Fintype V₃]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
    {C : ∀ {W₁ W₂ : Type u} [Fintype W₁] [Fintype W₂] [DecidableEq W₁] [DecidableEq W₂],
      Matrix W₂ W₁ ℝ → Prop}
    (hTrans : IsTransitiveConstraint C)
    (hOrtho : ∀ {W₁ W₂ : Type u} [Fintype W₁] [Fintype W₂] [DecidableEq W₁] [DecidableEq W₂]
      {P : Matrix W₂ W₁ ℝ}, C P → IsOrthoProlongation P)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    (h₁₂ : ∃ P₂₁ : Matrix V₂ V₁ ℝ, C P₂₁) (h₂₃ : ∃ P₃₂ : Matrix V₃ V₂ ℝ, C P₃₂) :
    regExpDiffDist C G₁ G₃ ≤ regExpDiffDist C G₁ G₂ + regExpDiffDist C G₂ G₃ := by
  rw [regExpDiffDist_def]
  refine csSup_le ⟨regExpDiffDistAtTime C G₁ G₃ 0, 0, le_rfl, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  have htri_t := regExpDiffDistAtTime_triangle hTrans hOrtho G₁ G₂ G₃ t h₁₂ h₂₃
  have hle₁₂ : regExpDiffDistAtTime C G₁ G₂ t ≤ regExpDiffDist C G₁ G₂ := by
    rw [regExpDiffDist_def]
    exact le_csSup (bddAbove_regExpDiffDistAtTime_range hOrtho G₁ G₂) ⟨t, ht, rfl⟩
  have hle₂₃ : regExpDiffDistAtTime C G₂ G₃ t ≤ regExpDiffDist C G₂ G₃ := by
    rw [regExpDiffDist_def]
    exact le_csSup (bddAbove_regExpDiffDistAtTime_range hOrtho G₂ G₃) ⟨t, ht, rfl⟩
  exact le_trans htri_t (add_le_add hle₁₂ hle₂₃)

/-- Specialization of the regularized exponential triangle inequality to `IsOrthoProlongation` on
ordered-size graphs `|V₁| ≤ |V₂| ≤ |V₃|`. -/
theorem regExpDiffDist_triangle_isOrthoProlongation.{u}
    {V₁ V₂ V₃ : Type u} [Fintype V₁] [Fintype V₂] [Fintype V₃]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    (h₁₂ : Fintype.card V₁ ≤ Fintype.card V₂) (h₂₃ : Fintype.card V₂ ≤ Fintype.card V₃) :
    regExpDiffDist IsOrthoProlongation G₁ G₃ ≤
      regExpDiffDist IsOrthoProlongation G₁ G₂ + regExpDiffDist IsOrthoProlongation G₂ G₃ :=
  regExpDiffDist_triangle isTransitiveConstraint_isOrthoProlongation (fun h ↦ h) G₁ G₂ G₃
    (exists_isOrthoProlongation_of_card_le h₁₂) (exists_isOrthoProlongation_of_card_le h₂₃)

/-- Specialization of the regularized exponential triangle inequality to
`IsSparseProlongation s`. -/
theorem regExpDiffDist_triangle_isSparseProlongation.{u}
    (s : ℝ) {V₁ V₂ V₃ : Type u} [Fintype V₁] [Fintype V₂] [Fintype V₃]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    (h₁₂ : ∃ P₂₁ : Matrix V₂ V₁ ℝ, IsSparseProlongation s P₂₁)
    (h₂₃ : ∃ P₃₂ : Matrix V₃ V₂ ℝ, IsSparseProlongation s P₃₂) :
    regExpDiffDist (IsSparseProlongation s) G₁ G₃ ≤
      regExpDiffDist (IsSparseProlongation s) G₁ G₂ +
        regExpDiffDist (IsSparseProlongation s) G₂ G₃ :=
  regExpDiffDist_triangle (isTransitiveConstraint_isSparseProlongation s)
    (fun h ↦ ((isSparseProlongation_iff s).mp h).1) G₁ G₂ G₃ h₁₂ h₂₃

private theorem regExpDiffObj_inv_transpose_of_card_eq
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (hcard : Fintype.card V₁ = Fintype.card V₂)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (t α : ℝ) {P : Matrix V₂ V₁ ℝ} (hP : IsOrthoProlongation P) :
    regExpDiffObj G₂ G₁ t (1 / α) P.transpose = regExpDiffObj G₁ G₂ t α P := by
  have hPt : IsOrthoProlongation P.transpose :=
    (isOrthoProlongation_transpose_iff_of_card_eq hcard P).mp hP
  have hdiv : t / (1 / α) = t * α := by rw [div_div_eq_mul_div, div_one]
  have hmul : t * (1 / α) = t / α := by ring
  rw [regExpDiffObj_def, regExpDiffObj_def, hdiv, hmul]
  have ht1 :
      ‖P.transpose * lapExpKernel G₂ (t * α) - lapExpKernel G₁ (t / α) * P.transpose‖ =
        ‖P * lapExpKernel G₁ (t / α) - lapExpKernel G₂ (t * α) * P‖ := by
    have hmat :
        P.transpose * lapExpKernel G₂ (t * α) - lapExpKernel G₁ (t / α) * P.transpose =
          -((P * lapExpKernel G₁ (t / α) - lapExpKernel G₂ (t * α) * P).transpose) := by
      rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
        (isSymm_lapExpKernel G₁ (t / α)).eq, (isSymm_lapExpKernel G₂ (t * α)).eq, neg_sub]
    rw [hmat, norm_neg, frobenius_norm_transpose]
  have ht2 :
      ‖lapExpKernel G₂ (t * α) - lapExpKernel G₂ t‖ =
        ‖lapExpKernel G₂ t * P - lapExpKernel G₂ (t * α) * P‖ := by
    rw [← Matrix.sub_mul,
      frobenius_norm_mul_right_eq_of_isOrthoProlongation_transpose hPt, norm_sub_rev]
  have ht3 :
      ‖lapExpKernel G₁ t * P.transpose - lapExpKernel G₁ (t / α) * P.transpose‖ =
        ‖lapExpKernel G₁ (t / α) - lapExpKernel G₁ t‖ := by
    rw [← Matrix.sub_mul,
      frobenius_norm_mul_right_eq_of_isOrthoProlongation_transpose
        (by rwa [Matrix.transpose_transpose]), norm_sub_rev]
  linarith

private theorem regExpDiffDist_symm_isOrthoProlongation
    {V : Type*} [Fintype V] [DecidableEq V]
    (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    regExpDiffDist IsOrthoProlongation G₁ G₂ = regExpDiffDist IsOrthoProlongation G₂ G₁ := by
  have hat : ∀ t : ℝ, regExpDiffDistAtTime IsOrthoProlongation G₁ G₂ t =
      regExpDiffDistAtTime IsOrthoProlongation G₂ G₁ t := fun t ↦ by
    rw [regExpDiffDistAtTime_def, regExpDiffDistAtTime_def]
    congr 1; ext r
    constructor
    · rintro ⟨P, α, hP, hα, rfl⟩
      exact ⟨P.transpose, 1 / α, (isOrthoProlongation_transpose_iff_of_card_eq rfl P).mp hP,
        one_div_pos.mpr hα, (regExpDiffObj_inv_transpose_of_card_eq rfl G₁ G₂ t α hP).symm⟩
    · rintro ⟨Q, β, hQ, hβ, rfl⟩
      exact ⟨Q.transpose, 1 / β, (isOrthoProlongation_transpose_iff_of_card_eq rfl Q).mp hQ,
        one_div_pos.mpr hβ, (regExpDiffObj_inv_transpose_of_card_eq rfl G₂ G₁ t β hQ).symm⟩
  rw [regExpDiffDist_def, regExpDiffDist_def]
  simp_rw [hat]

/-- On graphs over a common finite vertex set `V`, the regularized diffusion distance `D_reg`
under `IsOrthoProlongation` forms a pseudometric (`GDWEC.tex:1465-1526`). -/
theorem isPseudometric_regExpDiffDist_isOrthoProlongation
    (V : Type*) [Fintype V] [DecidableEq V] :
    IsPseudometric fun G₁ G₂ : SimpleGraph V ↦
      @regExpDiffDist V V _ _ _ _ IsOrthoProlongation G₁ G₂
        (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj) := by
  rw [isPseudometric_iff, isPremetric_iff]
  refine ⟨⟨fun G₁ G₂ ↦ @regExpDiffDist_nonneg V V _ _ _ _ IsOrthoProlongation G₁ G₂
    (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj), fun G₁ G₂ ↦ ?_⟩, fun G₁ G₂ G₃ ↦ ?_⟩
  · exact @regExpDiffDist_symm_isOrthoProlongation V _ _ G₁ G₂
      (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj)
  · exact @regExpDiffDist_triangle_isOrthoProlongation V V V _ _ _ _ _ _ G₁ G₂ G₃
      (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj) (Classical.decRel G₃.Adj)
      le_rfl le_rfl

/-- Mathlib `PseudoMetric` structure on `SimpleGraph V` induced by `D_{\mathrm{reg}}` under
`IsOrthoProlongation` (`GDWEC.tex:1465-1526`). -/
@[expose] noncomputable def regExpDiffPseudoMetric
    (V : Type*) [Fintype V] [DecidableEq V] : PseudoMetric (SimpleGraph V) ℝ where
  toFun G₁ G₂ := @regExpDiffDist V V _ _ _ _ IsOrthoProlongation G₁ G₂
    (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj)
  refl' G := @regExpDiffDist_self V _ _ IsOrthoProlongation (isOrthoProlongation_one V) G
    (Classical.decRel G.Adj)
  symm' G₁ G₂ := by
    exact @regExpDiffDist_symm_isOrthoProlongation V _ _ G₁ G₂
      (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj)
  triangle' G₁ G₂ G₃ :=
    @regExpDiffDist_triangle_isOrthoProlongation V V V _ _ _ _ _ _ G₁ G₂ G₃
      (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj) (Classical.decRel G₃.Adj)
      le_rfl le_rfl

/-- Evaluation of `regExpDiffPseudoMetric`. -/
@[simp] theorem regExpDiffPseudoMetric_apply
    (V : Type*) [Fintype V] [DecidableEq V] (G₁ G₂ : SimpleGraph V) :
    regExpDiffPseudoMetric V G₁ G₂ =
      @regExpDiffDist V V _ _ _ _ IsOrthoProlongation G₁ G₂
        (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj) := rfl

end RegularizedExpTriangle

/-! ### 3. Regularized Linear Diffusion Distance (`GDWEC.tex:1528-1531`) -/

section RegularizedLinearTriangle

/-- Self-vanishing `\tilde{D}_{\mathrm{reg}}(G, G) = 0` whenever the identity matrix satisfies
`C 1`. -/
theorem regLinearDiffDist_self
    {V : Type*} [Fintype V] [DecidableEq V] {C : Matrix V V ℝ → Prop} (hOne : C 1)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    regLinearDiffDist C G G = 0 := by
  refine le_antisymm ?_ (regLinearDiffDist_nonneg C G G)
  rw [regLinearDiffDist_def]
  have hbdd : BddBelow {r : ℝ | ∃ (P : Matrix V V ℝ) (α : ℝ),
      C P ∧ 0 < α ∧ r = regLinearDiffObj G G α P} :=
    ⟨0, fun _ ⟨P, α, _, _, hr⟩ ↦ hr ▸ regLinearDiffObj_nonneg G G α P⟩
  refine le_trans (csInf_le hbdd ⟨1, 1, hOne, zero_lt_one, rfl⟩) ?_
  simp only [regLinearDiffObj_def, div_one, one_smul, Matrix.one_mul, Matrix.mul_one, sub_self,
    norm_zero, add_zero, le_rfl]

/-- Triangle inequality `\tilde{D}_{\mathrm{reg}}(G₁, G₃) ≤ \tilde{D}_{\mathrm{reg}}(G₁, G₂) +
\tilde{D}_{\mathrm{reg}}(G₂, G₃)` under any transitive constraint implying column-orthonormality
(`GDWEC.tex:1528-1531`). -/
theorem regLinearDiffDist_triangle.{u}
    {V₁ V₂ V₃ : Type u} [Fintype V₁] [Fintype V₂] [Fintype V₃]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
    {C : ∀ {W₁ W₂ : Type u} [Fintype W₁] [Fintype W₂] [DecidableEq W₁] [DecidableEq W₂],
      Matrix W₂ W₁ ℝ → Prop}
    (hTrans : IsTransitiveConstraint C)
    (hOrtho : ∀ {W₁ W₂ : Type u} [Fintype W₁] [Fintype W₂] [DecidableEq W₁] [DecidableEq W₂]
      {P : Matrix W₂ W₁ ℝ}, C P → IsOrthoProlongation P)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    (h₁₂ : ∃ P₂₁ : Matrix V₂ V₁ ℝ, C P₂₁) (h₂₃ : ∃ P₃₂ : Matrix V₃ V₂ ℝ, C P₃₂) :
    regLinearDiffDist C G₁ G₃ ≤ regLinearDiffDist C G₁ G₂ + regLinearDiffDist C G₂ G₃ := by
  let S₁₃ := {r : ℝ | ∃ (P : Matrix V₃ V₁ ℝ) (α : ℝ),
    C P ∧ 0 < α ∧ r = regLinearDiffObj G₁ G₃ α P}
  have hbdd₁₃ : BddBelow S₁₃ :=
    ⟨0, fun _ ⟨P, α, _, _, hr⟩ ↦ hr ▸ regLinearDiffObj_nonneg G₁ G₃ α P⟩
  rw [regLinearDiffDist_def, regLinearDiffDist_def, regLinearDiffDist_def]
  refine sInf_triangle_of_pair (S₁₃ := S₁₃) h₁₂ h₂₃ fun P₂₁ α₂₁ P₃₂ α₃₂ hCP₂₁ _ hCP₃₂ _ ↦ ?_
  have hCP₃₁ : C (P₃₂ * P₂₁) := isTransitiveConstraint_iff.mp hTrans hCP₃₂ hCP₂₁
  have hat_one : sInf S₁₃ ≤
      ‖(P₃₂ * P₂₁) * paperLaplacian G₁ - paperLaplacian G₃ * (P₃₂ * P₂₁)‖ := by
    refine le_trans (csInf_le hbdd₁₃ ⟨P₃₂ * P₂₁, 1, hCP₃₁, zero_lt_one, rfl⟩) ?_
    simp only [regLinearDiffObj_def, div_one, one_smul, sub_self, norm_zero, add_zero, le_rfl]
  have h6 := norm_prolongation_six_term_le
    (paperLaplacian G₁) ((1 / α₂₁) • paperLaplacian G₁)
    (paperLaplacian G₂) (α₂₁ • paperLaplacian G₂) ((1 / α₃₂) • paperLaplacian G₂)
    (paperLaplacian G₃) (α₃₂ • paperLaplacian G₃) (hOrtho hCP₂₁) (hOrtho hCP₃₂)
  simp only [Matrix.mul_smul, Matrix.smul_mul] at h6
  rw [regLinearDiffObj_def, regLinearDiffObj_def]
  exact le_trans hat_one h6

/-- Specialization of the regularized linear triangle inequality to `IsOrthoProlongation` on
ordered-size graphs `|V₁| ≤ |V₂| ≤ |V₃|`. -/
theorem regLinearDiffDist_triangle_isOrthoProlongation.{u}
    {V₁ V₂ V₃ : Type u} [Fintype V₁] [Fintype V₂] [Fintype V₃]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    (h₁₂ : Fintype.card V₁ ≤ Fintype.card V₂) (h₂₃ : Fintype.card V₂ ≤ Fintype.card V₃) :
    regLinearDiffDist IsOrthoProlongation G₁ G₃ ≤
      regLinearDiffDist IsOrthoProlongation G₁ G₂ +
        regLinearDiffDist IsOrthoProlongation G₂ G₃ :=
  regLinearDiffDist_triangle isTransitiveConstraint_isOrthoProlongation (fun h ↦ h) G₁ G₂ G₃
    (exists_isOrthoProlongation_of_card_le h₁₂) (exists_isOrthoProlongation_of_card_le h₂₃)

/-- Specialization of the regularized linear triangle inequality to `IsSparseProlongation s`. -/
theorem regLinearDiffDist_triangle_isSparseProlongation.{u}
    (s : ℝ) {V₁ V₂ V₃ : Type u} [Fintype V₁] [Fintype V₂] [Fintype V₃]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    (h₁₂ : ∃ P₂₁ : Matrix V₂ V₁ ℝ, IsSparseProlongation s P₂₁)
    (h₂₃ : ∃ P₃₂ : Matrix V₃ V₂ ℝ, IsSparseProlongation s P₃₂) :
    regLinearDiffDist (IsSparseProlongation s) G₁ G₃ ≤
      regLinearDiffDist (IsSparseProlongation s) G₁ G₂ +
        regLinearDiffDist (IsSparseProlongation s) G₂ G₃ :=
  regLinearDiffDist_triangle (isTransitiveConstraint_isSparseProlongation s)
    (fun h ↦ ((isSparseProlongation_iff s).mp h).1) G₁ G₂ G₃ h₁₂ h₂₃

private theorem regLinearDiffObj_inv_transpose_of_card_eq
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (hcard : Fintype.card V₁ = Fintype.card V₂)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (α : ℝ) {P : Matrix V₂ V₁ ℝ} (hP : IsOrthoProlongation P) :
    regLinearDiffObj G₂ G₁ (1 / α) P.transpose = regLinearDiffObj G₁ G₂ α P := by
  have hPt : IsOrthoProlongation P.transpose :=
    (isOrthoProlongation_transpose_iff_of_card_eq hcard P).mp hP
  rw [regLinearDiffObj_def, regLinearDiffObj_def, one_div_one_div]
  have ht1 :
      ‖α • (P.transpose * paperLaplacian G₂) - (1 / α) • (paperLaplacian G₁ * P.transpose)‖ =
        ‖(1 / α) • (P * paperLaplacian G₁) - α • (paperLaplacian G₂ * P)‖ := by
    have hmat :
        α • (P.transpose * paperLaplacian G₂) - (1 / α) • (paperLaplacian G₁ * P.transpose) =
          -(((1 / α) • (P * paperLaplacian G₁) - α • (paperLaplacian G₂ * P)).transpose) := by
      rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
        Matrix.transpose_mul, Matrix.transpose_mul, (isSymm_paperLaplacian G₁).eq,
        (isSymm_paperLaplacian G₂).eq, neg_sub]
    rw [hmat, norm_neg, frobenius_norm_transpose]
  have ht2 :
      ‖α • paperLaplacian G₂ - paperLaplacian G₂‖ =
        ‖paperLaplacian G₂ * P - α • (paperLaplacian G₂ * P)‖ := by
    rw [← Matrix.smul_mul, ← Matrix.sub_mul,
      frobenius_norm_mul_right_eq_of_isOrthoProlongation_transpose hPt, norm_sub_rev]
  have ht3 :
      ‖paperLaplacian G₁ * P.transpose - (1 / α) • (paperLaplacian G₁ * P.transpose)‖ =
        ‖(1 / α) • paperLaplacian G₁ - paperLaplacian G₁‖ := by
    rw [← Matrix.smul_mul, ← Matrix.sub_mul,
      frobenius_norm_mul_right_eq_of_isOrthoProlongation_transpose
        (by rwa [Matrix.transpose_transpose]), norm_sub_rev]
  linarith

private theorem regLinearDiffDist_symm_isOrthoProlongation
    {V : Type*} [Fintype V] [DecidableEq V]
    (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    regLinearDiffDist IsOrthoProlongation G₁ G₂ =
      regLinearDiffDist IsOrthoProlongation G₂ G₁ := by
  rw [regLinearDiffDist_def, regLinearDiffDist_def]
  congr 1; ext r
  constructor
  · rintro ⟨P, α, hP, hα, rfl⟩
    exact ⟨P.transpose, 1 / α, (isOrthoProlongation_transpose_iff_of_card_eq rfl P).mp hP,
      one_div_pos.mpr hα, (regLinearDiffObj_inv_transpose_of_card_eq rfl G₁ G₂ α hP).symm⟩
  · rintro ⟨Q, β, hQ, hβ, rfl⟩
    exact ⟨Q.transpose, 1 / β, (isOrthoProlongation_transpose_iff_of_card_eq rfl Q).mp hQ,
      one_div_pos.mpr hβ, (regLinearDiffObj_inv_transpose_of_card_eq rfl G₂ G₁ β hQ).symm⟩

/-- On graphs over a common finite vertex set `V`, the regularized linear diffusion distance
`\tilde{D}_{\mathrm{reg}}` under `IsOrthoProlongation` forms a pseudometric
(`GDWEC.tex:1528-1531`). -/
theorem isPseudometric_regLinearDiffDist_isOrthoProlongation
    (V : Type*) [Fintype V] [DecidableEq V] :
    IsPseudometric fun G₁ G₂ : SimpleGraph V ↦
      @regLinearDiffDist V V _ _ _ _ IsOrthoProlongation G₁ G₂
        (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj) := by
  rw [isPseudometric_iff, isPremetric_iff]
  refine ⟨⟨fun G₁ G₂ ↦ @regLinearDiffDist_nonneg V V _ _ _ _ IsOrthoProlongation G₁ G₂
    (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj), fun G₁ G₂ ↦ ?_⟩, fun G₁ G₂ G₃ ↦ ?_⟩
  · exact @regLinearDiffDist_symm_isOrthoProlongation V _ _ G₁ G₂
      (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj)
  · exact @regLinearDiffDist_triangle_isOrthoProlongation V V V _ _ _ _ _ _ G₁ G₂ G₃
      (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj) (Classical.decRel G₃.Adj)
      le_rfl le_rfl

/-- Mathlib `PseudoMetric` structure on `SimpleGraph V` induced by `\tilde{D}_{\mathrm{reg}}`
under `IsOrthoProlongation` (`GDWEC.tex:1528-1531`). -/
@[expose] noncomputable def regLinearDiffPseudoMetric
    (V : Type*) [Fintype V] [DecidableEq V] : PseudoMetric (SimpleGraph V) ℝ where
  toFun G₁ G₂ := @regLinearDiffDist V V _ _ _ _ IsOrthoProlongation G₁ G₂
    (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj)
  refl' G := @regLinearDiffDist_self V _ _ IsOrthoProlongation (isOrthoProlongation_one V) G
    (Classical.decRel G.Adj)
  symm' G₁ G₂ := by
    exact @regLinearDiffDist_symm_isOrthoProlongation V _ _ G₁ G₂
      (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj)
  triangle' G₁ G₂ G₃ :=
    @regLinearDiffDist_triangle_isOrthoProlongation V V V _ _ _ _ _ _ G₁ G₂ G₃
      (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj) (Classical.decRel G₃.Adj)
      le_rfl le_rfl

/-- Evaluation of `regLinearDiffPseudoMetric`. -/
@[simp] theorem regLinearDiffPseudoMetric_apply
    (V : Type*) [Fintype V] [DecidableEq V] (G₁ G₂ : SimpleGraph V) :
    regLinearDiffPseudoMetric V G₁ G₂ =
      @regLinearDiffDist V V _ _ _ _ IsOrthoProlongation G₁ G₂
        (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj) := rfl

end RegularizedLinearTriangle

end Papers.arxiv_1909_04203
