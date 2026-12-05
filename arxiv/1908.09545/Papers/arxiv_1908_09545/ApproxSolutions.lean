module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pallavi U. Shikhare, Kishor D. Kucche, and J. Vanterler da C. Sousa, "On the Nonlinear Impulsive
Volterra-Fredholm Integrodifferential Equations", arXiv:1908.09545 (staged 2019-08-26 source),
https://arxiv.org/abs/1908.09545. Original paper copyright (c) 2019 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated, formalized, and repaired where noted in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_1908_09545.MildSolutions
public import TauCeti.Analysis.Semigroups.Generator.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Semigroups.Identity

/-!
# ε-Approximate Solutions, Impulsive Variation of Constants, and Residual Counterexample

Formalization of `ε`-approximate solutions, the impulsive variation-of-constants formula, the
mild-residual bound, and the counterexample refuting the unguarded `ε`-approximate bound
`\eqref{F12}` from Section 6 of Pallavi U. Shikhare, Kishor D. Kucche, and J. Vanterler da C.
Sousa, *On the Nonlinear Impulsive Volterra–Fredholm Integrodifferential Equations*
(`main.tex`, lines 528–580):

1. **`ε`-approximate solutions**: `IsVFIIDEApproxSolution` (`_def`, `_iff`, `.isImpulsiveContOn`,
   `.apply_zero`, `.tendsto_jump`, `.toImpulsivePC`, `.toImpulsivePB`).
2. **Impulsive variation of constants and residual bound**:
   `impulsive_variation_of_constants` and `norm_sub_vfiideEval_le_of_isVFIIDEApproxSolution`.
3. **Counterexample to unguarded `\eqref{F12}` and uniqueness**:
   `not_vfiide_approx_bound_and_not_unique`.

## Main declarations

- `Papers.arxiv_1908_09545.IsVFIIDEApproxSolution`, `isVFIIDEApproxSolution_def`,
  `isVFIIDEApproxSolution_iff`, `IsVFIIDEApproxSolution.isImpulsiveContOn`,
  `IsVFIIDEApproxSolution.apply_zero`, `IsVFIIDEApproxSolution.tendsto_jump`,
  `IsVFIIDEApproxSolution.toImpulsivePC`, `IsVFIIDEApproxSolution.toImpulsivePB`
- `Papers.arxiv_1908_09545.impulsive_variation_of_constants`
- `Papers.arxiv_1908_09545.norm_sub_vfiideEval_le_of_isVFIIDEApproxSolution`
- `Papers.arxiv_1908_09545.not_vfiide_approx_bound_and_not_unique`

## Source correspondence

- Section 6, Definition 6.1 (lines 528–535, `ε`-approximate solutions):
  `IsVFIIDEApproxSolution`, `impulsive_variation_of_constants`, and
  `norm_sub_vfiideEval_le_of_isVFIIDEApproxSolution`.
- Section 6, Theorem 6.2 (, lines 536–546, unguarded bound refuted):
  `not_vfiide_approx_bound_and_not_unique`.

## Formalization Notes

In `main.tex` (Section 6, lines 528–580):
- Line 531 asks for `w'` on all of `[0, b]` despite jump discontinuities at `\tau_k`;
  `IsVFIIDEApproxSolution` restricts differentiability to `(0, b) \ Set.range τ`.
- Line 568 sums the defect over `1..n` instead of `\tau_k < \tau`, giving `(\tau + n)` rather
  than `\tau` in `norm_sub_vfiideEval_le_of_isVFIIDEApproxSolution`.
- Lines 538–546 omit the Fredholm smallness hypothesis `vfiideFredholmSmallness < 1` in
  `\eqref{F12}` and uniqueness, refuted by `not_vfiide_approx_bound_and_not_unique`.
-/

public section

namespace Papers.arxiv_1908_09545

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped NNReal Topology

/-! ### 1. ε-approximate solutions -/

section ApproxSolutions

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A function `w : ℝ → X` is an *`ε`-approximate solution* of the impulsive Volterra–Fredholm
integrodifferential equation on `[0, b]` if it is impulsive piecewise continuous on `[0, b]` with
impulse set `Set.range τ`, satisfies `w 0 = w₀` and the jump conditions at `τ k`, and admits a
derivative `w'` on `(0, b) \ Set.range τ` with integrable defect `r = w' - A w` on `[0, b]`
satisfying `‖r σ - vfiideForcing G F₁ F₂ b w σ‖ ≤ ε` for all `σ ∈ (0, b) \ Set.range τ`. -/
def IsVFIIDEApproxSolution (S : StronglyContinuousSemigroup X) (b : ℝ) {n : ℕ} (τ : Fin n → ℝ)
    (G : ℝ → X → X → X → X) (F₁ F₂ : ℝ → ℝ → X → X) (I : Fin n → X → X) (w₀ : X) (ε : ℝ)
    (w : ℝ → X) : Prop :=
  IsImpulsiveContOn (Icc 0 b) (range τ) w ∧ w 0 = w₀ ∧
    (∀ k : Fin n, Tendsto w (𝓝[Icc 0 b ∩ Ioi (τ k)] (τ k)) (𝓝 (w (τ k) + I k (w (τ k))))) ∧
    ∃ w' r : ℝ → X, IntegrableOn r (Icc 0 b) ∧
      (∀ σ ∈ Ioo 0 b \ range τ, ∃ hσ : w σ ∈ S.domain, HasDerivAt w (w' σ) σ ∧
        w' σ - S.generator ⟨w σ, by rw [S.generator_domain]; exact hσ⟩ = r σ ∧
        ‖r σ - vfiideForcing G F₁ F₂ b w σ‖ ≤ ε)

/-- Definitional unfolding of `IsVFIIDEApproxSolution`. -/
theorem isVFIIDEApproxSolution_def (S : StronglyContinuousSemigroup X) (b : ℝ) {n : ℕ}
    (τ : Fin n → ℝ) (G : ℝ → X → X → X → X) (F₁ F₂ : ℝ → ℝ → X → X) (I : Fin n → X → X)
    (w₀ : X) (ε : ℝ) (w : ℝ → X) :
    IsVFIIDEApproxSolution S b τ G F₁ F₂ I w₀ ε w ↔
      IsImpulsiveContOn (Icc 0 b) (range τ) w ∧ w 0 = w₀ ∧
        (∀ k : Fin n, Tendsto w (𝓝[Icc 0 b ∩ Ioi (τ k)] (τ k))
          (𝓝 (w (τ k) + I k (w (τ k))))) ∧
        ∃ w' r : ℝ → X, IntegrableOn r (Icc 0 b) ∧
          (∀ σ ∈ Ioo 0 b \ range τ, ∃ hσ : w σ ∈ S.domain, HasDerivAt w (w' σ) σ ∧
            w' σ - S.generator ⟨w σ, by rw [S.generator_domain]; exact hσ⟩ = r σ ∧
            ‖r σ - vfiideForcing G F₁ F₂ b w σ‖ ≤ ε) := Iff.rfl

@[simp, grind =]
theorem isVFIIDEApproxSolution_iff (S : StronglyContinuousSemigroup X) (b : ℝ) {n : ℕ}
    (τ : Fin n → ℝ) (G : ℝ → X → X → X → X) (F₁ F₂ : ℝ → ℝ → X → X) (I : Fin n → X → X)
    (w₀ : X) (ε : ℝ) (w : ℝ → X) :
    IsVFIIDEApproxSolution S b τ G F₁ F₂ I w₀ ε w ↔
      IsImpulsiveContOn (Icc 0 b) (range τ) w ∧ w 0 = w₀ ∧
        (∀ k : Fin n, Tendsto w (𝓝[Icc 0 b ∩ Ioi (τ k)] (τ k))
          (𝓝 (w (τ k) + I k (w (τ k))))) ∧
        ∃ w' r : ℝ → X, IntegrableOn r (Icc 0 b) ∧
          (∀ σ ∈ Ioo 0 b \ range τ, ∃ hσ : w σ ∈ S.domain, HasDerivAt w (w' σ) σ ∧
            w' σ - S.generator ⟨w σ, by rw [S.generator_domain]; exact hσ⟩ = r σ ∧
            ‖r σ - vfiideForcing G F₁ F₂ b w σ‖ ≤ ε) := Iff.rfl

namespace IsVFIIDEApproxSolution

section
variable {S : StronglyContinuousSemigroup X} {b : ℝ} {n : ℕ} {τ : Fin n → ℝ}
  {G : ℝ → X → X → X → X} {F₁ F₂ : ℝ → ℝ → X → X} {I : Fin n → X → X} {w₀ : X} {ε : ℝ} {w : ℝ → X}

/-- Impulsive piecewise continuity on `[0, b]` of an `ε`-approximate solution. -/
theorem isImpulsiveContOn (hw : IsVFIIDEApproxSolution S b τ G F₁ F₂ I w₀ ε w) :
    IsImpulsiveContOn (Icc 0 b) (range τ) w := hw.1

/-- Initial condition `w 0 = w₀` of an `ε`-approximate solution. -/
theorem apply_zero (hw : IsVFIIDEApproxSolution S b τ G F₁ F₂ I w₀ ε w) : w 0 = w₀ := hw.2.1

/-- Right-limit jump condition at `τ k` of an `ε`-approximate solution. -/
theorem tendsto_jump (hw : IsVFIIDEApproxSolution S b τ G F₁ F₂ I w₀ ε w) (k : Fin n) :
    Tendsto w (𝓝[Icc 0 b ∩ Ioi (τ k)] (τ k)) (𝓝 (w (τ k) + I k (w (τ k)))) := hw.2.2.1 k

/-- Truncate an `ε`-approximate solution to `ImpulsivePC b τ X`. -/
@[expose] def toImpulsivePC (hw : IsVFIIDEApproxSolution S b τ G F₁ F₂ I w₀ ε w) :
    ImpulsivePC b τ X where
  toFun := fun t ↦ if t ∈ Icc 0 b then w t else 0
  isImpulsiveContOn' := hw.isImpulsiveContOn.congr fun _ ht ↦ ite_eq_left ht
  eq_zero_of_notMem' := fun _ ht ↦ ite_eq_right ht

@[simp] theorem toImpulsivePC_apply (hw : IsVFIIDEApproxSolution S b τ G F₁ F₂ I w₀ ε w) (t : ℝ) :
    hw.toImpulsivePC t = if t ∈ Icc 0 b then w t else 0 := rfl

/-- Agreement of `hw.toImpulsivePC` with `w` on `[0, b]`. -/
theorem toImpulsivePC_eqOn (hw : IsVFIIDEApproxSolution S b τ G F₁ F₂ I w₀ ε w) :
    EqOn hw.toImpulsivePC w (Icc 0 b) := fun _ ht ↦ ite_eq_left ht

/-- Truncate an `ε`-approximate solution to `ImpulsivePB b τ γ X`. -/
@[expose] def toImpulsivePB (γ : ℝ) (hw : IsVFIIDEApproxSolution S b τ G F₁ F₂ I w₀ ε w) :
    ImpulsivePB b τ γ X := ⟨hw.toImpulsivePC⟩

@[simp] theorem toImpulsivePB_apply (γ : ℝ)
    (hw : IsVFIIDEApproxSolution S b τ G F₁ F₂ I w₀ ε w) (t : ℝ) :
    hw.toImpulsivePB γ t = if t ∈ Icc 0 b then w t else 0 := rfl

/-- Agreement of `hw.toImpulsivePB γ` with `w` on `[0, b]`. -/
theorem toImpulsivePB_eqOn (γ : ℝ) (hw : IsVFIIDEApproxSolution S b τ G F₁ F₂ I w₀ ε w) :
    EqOn (hw.toImpulsivePB γ) w (Icc 0 b) := fun _ ht ↦ ite_eq_left ht

end
end IsVFIIDEApproxSolution

/-! ### 2. Impulsive variation-of-constants formula and residual bound -/

section VariationOfConstants

variable [CompleteSpace X]

private lemma intervalIntegrable_realOperator_sub
    (S : StronglyContinuousSemigroup X) {g : ℝ → X} {b t : ℝ}
    (hg : IntegrableOn g (Set.Icc 0 b)) (ht : t ∈ Set.Icc 0 b) :
    IntervalIntegrable (fun σ ↦ S.realOperator (t - σ) (g σ)) volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (stronglyContinuousSemigroup_integrableOn_realOperator_sub_Icc S hg ht)

private lemma subinterval_variation_of_constants
    (S : StronglyContinuousSemigroup X) {a c : ℝ} {wtilde w' r : ℝ → X}
    (hac : a ≤ c) (hwtilde_cont : ContinuousOn wtilde (Icc a c))
    (hg'_int : IntervalIntegrable (fun σ ↦ S.realOperator (c - σ) (r σ)) volume a c)
    (hderiv : ∀ σ ∈ Ioo a c, ∃ hσ : wtilde σ ∈ S.domain, HasDerivAt wtilde (w' σ) σ ∧
      w' σ - S.generator ⟨wtilde σ, by rw [S.generator_domain]; exact hσ⟩ = r σ) :
    wtilde c = S.realOperator (c - a) (wtilde a) + ∫ σ in a..c, S.realOperator (c - σ) (r σ) := by
  rcases hac.eq_or_lt with rfl | hac_lt; · simp
  let g : ℝ → X := fun σ ↦ S.realOperator (c - σ) (wtilde σ)
  let g' : ℝ → X := fun σ ↦ S.realOperator (c - σ) (r σ)
  have hg_cont : ContinuousOn g (Icc a c) :=
    S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn hwtilde_cont
  have hg_deriv : ∀ σ ∈ Ioo a c, HasDerivWithinAt g (g' σ) (Ioi σ) σ := by
    intro σ hσ; obtain ⟨hdom, hw', heq⟩ := hderiv σ hσ; have hσc : 0 < c - σ := sub_pos.mpr hσ.2
    let gen_y : X := S.generator ⟨wtilde σ, by rw [S.generator_domain]; exact hdom⟩
    have hfull := S.realOperator_hasDerivWithinAt_Ici ⟨wtilde σ, hdom⟩ hσc.le
    rw [S.realOperator_generator_map ⟨wtilde σ, hdom⟩] at hfull
    have hback := ((hfull.hasDerivAt (Ici_mem_nhds hσc)).comp_const_sub c σ).hasDerivWithinAt
      (s := Ioi σ)
    have hquot : HasDerivWithinAt wtilde (w' σ) (Ioi σ) σ := hw'.hasDerivWithinAt
    rw [hasDerivWithinAt_iff_tendsto_slope' (notMem_Ioi.mpr le_rfl)] at hback hquot ⊢
    have hsum := (S.tendsto_realOperator_apply
      (((continuous_sub_left c).tendsto σ).mono_left nhdsWithin_le_nhds) hquot).add hback
    rw [show S.realOperator (c - σ) (w' σ) + -S.realOperator (c - σ) gen_y = g' σ by
      rw [← sub_eq_add_neg, ← map_sub, heq]] at hsum
    refine hsum.congr fun u ↦ ?_; simp only [g, slope_def_module, map_smul, map_sub, smul_sub]; abel
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hac_lt.le hg_cont
    hg_deriv hg'_int
  rw [show g c = wtilde c by simp [g]] at hftc
  calc wtilde c = g a + (wtilde c - g a) := by abel
    _ = _ := by rw [← hftc]

private lemma subinterval_jump_variation_of_constants
    (S : StronglyContinuousSemigroup X) {b : ℝ} {n : ℕ} {τ : Fin n → ℝ} {w w' r : ℝ → X}
    (hw_pc : IsImpulsiveContOn (Set.Icc 0 b) (Set.range τ) w)
    (hr_int : IntegrableOn r (Set.Icc 0 b))
    (hw_deriv : ∀ σ ∈ Set.Ioo 0 b \ Set.range τ, ∃ hσ : w σ ∈ S.domain,
      HasDerivAt w (w' σ) σ ∧
      w' σ - S.generator ⟨w σ, by rw [S.generator_domain]; exact hσ⟩ = r σ)
    {a c : ℝ} (ha0 : 0 ≤ a) (hac : a < c) (hcb : c ≤ b)
    (hdisj : ∀ σ ∈ Set.Ioo a c, σ ∉ Set.range τ)
    {l_a : X} (hla : Tendsto w (𝓝[Set.Icc 0 b ∩ Set.Ioi a] a) (𝓝 l_a)) :
    w c = S.realOperator (c - a) l_a + ∫ σ in a..c, S.realOperator (c - σ) (r σ) := by
  let wtilde : ℝ → X := fun σ ↦ if σ = a then l_a else w σ
  have hwtilde_eq : ∀ σ ∈ Set.Ioo a c, wtilde σ = w σ := fun σ hσ ↦ ite_eq_right (ne_of_gt hσ.1)
  have hcont : ContinuousOn wtilde (Set.Icc a c) := by
    intro σ hσ; rcases eq_or_lt_of_le hσ.1 with hσa | hσa
    · rw [← hσa]
      have hsplit : Set.Icc a c = insert a (Set.Ioc a c) := by
        ext x; simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_Ioc]
        constructor
        · exact fun h ↦ (eq_or_lt_of_le h.1).imp Eq.symm fun hx ↦ ⟨hx, h.2⟩
        · rintro (rfl | ⟨hxa, hxc⟩); exacts [⟨le_rfl, hac.le⟩, ⟨hxa.le, hxc⟩]
      have hsub : Set.Ioc a c ⊆ Set.Icc 0 b ∩ Set.Ioi a := fun x hx ↦
        ⟨⟨ha0.trans hx.1.le, hx.2.trans hcb⟩, hx.1⟩
      have hl : Tendsto wtilde (𝓝[Set.Ioc a c] a) (𝓝 (wtilde a)) := by
        rw [show wtilde a = l_a from ite_eq_left rfl]
        exact (hla.mono_left (nhdsWithin_mono a hsub)).congr'
          (eventuallyEq_of_mem self_mem_nhdsWithin fun x hx ↦
            (ite_eq_right (ne_of_gt hx.1)).symm)
      rw [ContinuousWithinAt, hsplit, nhdsWithin_insert]
      exact tendsto_sup.mpr ⟨tendsto_pure_nhds wtilde a, hl⟩
    · have hev : w =ᶠ[𝓝[Set.Icc a c] σ] wtilde :=
        eventually_of_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hσa)) fun x (hx : a < x) ↦
          (ite_eq_right (ne_of_gt hx)).symm
      have hsub_icc : Set.Icc a c ⊆ Set.Icc 0 b := fun x hx ↦ ⟨ha0.trans hx.1, hx.2.trans hcb⟩
      have hw_cont : ContinuousWithinAt w (Set.Icc a c) σ := by
        rcases eq_or_lt_of_le hσ.2 with rfl | hσc
        · by_cases hστ : σ ∈ Set.range τ
          · exact (hw_pc.continuousWithinAt_left_of_mem (hsub_icc hσ) hστ).mono
              fun x hx ↦ ⟨⟨ha0.trans hx.1, hx.2.trans hcb⟩, hx.2⟩
          · exact (hw_pc.continuousWithinAt_of_notMem (hsub_icc hσ) hστ).mono hsub_icc
        · exact (hw_pc.continuousWithinAt_of_notMem (hsub_icc hσ)
            (hdisj σ ⟨hσa, hσc⟩)).mono hsub_icc
      exact hw_cont.congr_of_eventuallyEq hev.symm (ite_eq_right (ne_of_gt hσa))
  have hg'_int := (intervalIntegrable_realOperator_sub S hr_int ⟨ha0.trans hac.le, hcb⟩).mono_set
    (by rw [Set.uIcc_of_le hac.le, Set.uIcc_of_le (ha0.trans hac.le)]
        exact Set.Icc_subset_Icc_left ha0)
  have hderiv' : ∀ σ ∈ Set.Ioo a c, ∃ hσ : wtilde σ ∈ S.domain, HasDerivAt wtilde (w' σ) σ ∧
      w' σ - S.generator ⟨wtilde σ, by rw [S.generator_domain]; exact hσ⟩ = r σ := by
    intro σ hσ
    obtain ⟨hdom, hdw, heq⟩ := hw_deriv σ ⟨⟨ha0.trans_lt hσ.1, hσ.2.trans_le hcb⟩, hdisj σ hσ⟩
    have hev : w =ᶠ[𝓝 σ] wtilde := eventually_of_mem (isOpen_Ioi.mem_nhds hσ.1)
      fun x (hx : a < x) ↦ (ite_eq_right (ne_of_gt hx)).symm
    have hdom' : wtilde σ ∈ S.domain := by rw [hwtilde_eq σ hσ]; exact hdom
    refine ⟨hdom', hdw.congr_of_eventuallyEq hev.symm, ?_⟩
    have hgen_eq : S.generator ⟨wtilde σ, by rw [S.generator_domain]; exact hdom'⟩ =
        S.generator ⟨w σ, by rw [S.generator_domain]; exact hdom⟩ := by
      congr 1; exact Subtype.ext (hwtilde_eq σ hσ)
    rw [hgen_eq]; exact heq
  have hsub := subinterval_variation_of_constants S hac.le hcont hg'_int hderiv'
  rwa [show wtilde c = w c from ite_eq_right (ne_of_gt hac),
    show wtilde a = l_a from ite_eq_left rfl] at hsub

/-- **Impulsive variation-of-constants formula.**
Any impulsive piecewise continuous function `w` on `[0, b]` with `w 0 = w₀`, right jump
`I k (w (τ k))` at each `τ k`, and derivative `w' σ = A (w σ) + r σ` on `(0, b) \ Set.range τ`
for an integrable defect `r` on `[0, b]` satisfies the exact variation-of-constants identity at
every `t ∈ [0, b]`. -/
theorem impulsive_variation_of_constants
    (S : StronglyContinuousSemigroup X) (b : ℝ) {n : ℕ} (τ : Fin n → ℝ)
    (I : Fin n → X → X) (w₀ : X) {w w' r : ℝ → X}
    (hτ_mono : StrictMono τ) (hτ : ∀ k : Fin n, 0 < τ k ∧ τ k < b)
    (hw_pc : IsImpulsiveContOn (Set.Icc 0 b) (Set.range τ) w) (hw_zero : w 0 = w₀)
    (hw_jump : ∀ k : Fin n,
      Tendsto w (𝓝[Set.Icc 0 b ∩ Set.Ioi (τ k)] (τ k)) (𝓝 (w (τ k) + I k (w (τ k)))))
    (hr_int : IntegrableOn r (Set.Icc 0 b))
    (hw_deriv : ∀ σ ∈ Set.Ioo 0 b \ Set.range τ, ∃ hσ : w σ ∈ S.domain, HasDerivAt w (w' σ) σ ∧
      w' σ - S.generator ⟨w σ, by rw [S.generator_domain]; exact hσ⟩ = r σ) :
    ∀ t ∈ Set.Icc 0 b,
      w t = S.realOperator t w₀ + (∫ σ in (0 : ℝ)..t, S.realOperator (t - σ) (r σ)) +
        ∑ k : Fin n with τ k < t, S.realOperator (t - τ k) (I k (w (τ k))) := by
  have hstep : ∀ m : ℕ, m ≤ n → ∀ t ∈ Set.Icc 0 b, (∀ k : Fin n, m ≤ k.val → t ≤ τ k) →
      w t = S.realOperator t w₀ + (∫ σ in (0 : ℝ)..t, S.realOperator (t - σ) (r σ)) +
        ∑ k : Fin n with τ k < t, S.realOperator (t - τ k) (I k (w (τ k))) := by
    intro m; induction m with
    | zero =>
      intro _ t ht hle_all; rcases ht.1.eq_or_lt with rfl | ht_pos
      · have hfilt : (Finset.univ.filter fun k : Fin n ↦ τ k < 0) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun k _ ↦ not_lt.mpr (hτ k).1.le
        simp [hw_zero, hfilt]
      · have hdisj : ∀ σ ∈ Set.Ioo 0 t, σ ∉ Set.range τ := by
          rintro σ hσ ⟨k, rfl⟩; exact not_lt.mpr (hle_all k (Nat.zero_le k.val)) hσ.2
        have h0_not : (0 : ℝ) ∉ Set.range τ := by rintro ⟨k, hk⟩; linarith [(hτ k).1]
        have hla : Tendsto w (𝓝[Set.Icc 0 b ∩ Set.Ioi 0] 0) (𝓝 w₀) := by
          rw [← hw_zero]
          exact (hw_pc.continuousWithinAt_of_notMem ⟨le_rfl, ht.1.trans ht.2⟩ h0_not).mono_left
            (nhdsWithin_mono 0 Set.inter_subset_left)
        have hsub := subinterval_jump_variation_of_constants S hw_pc hr_int hw_deriv
          le_rfl ht_pos ht.2 hdisj hla
        have hfilt : (Finset.univ.filter fun k : Fin n ↦ τ k < t) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun k _ ↦ not_lt.mpr (hle_all k (Nat.zero_le k.val))
        rw [sub_zero] at hsub; rw [hsub, hfilt, Finset.sum_empty, add_zero]
    | succ m ih =>
      intro hm t ht hle_all; let k₀ : Fin n := ⟨m, hm⟩
      rcases le_or_gt t (τ k₀) with htt0 | hτ0t
      · refine ih (Nat.le_of_succ_le hm) t ht fun k hk ↦ ?_
        rcases eq_or_lt_of_le hk with hkm | hmk
        · rw [show k = k₀ from Fin.ext hkm.symm]; exact htt0
        · exact hle_all k hmk
      · have hk₀_mem : τ k₀ ∈ Set.Icc 0 b := ⟨(hτ k₀).1.le, (hτ k₀).2.le⟩
        have h_tau0 := ih (Nat.le_of_succ_le hm) (τ k₀) hk₀_mem fun k hk ↦ hτ_mono.monotone hk
        have hdisj : ∀ σ ∈ Set.Ioo (τ k₀) t, σ ∉ Set.range τ := by
          rintro σ hσ ⟨k, rfl⟩; by_cases hk : m + 1 ≤ k.val
          · exact not_lt.mpr (hle_all k hk) hσ.2
          · exact not_lt.mpr (hτ_mono.monotone (show k.val ≤ m by omega)) hσ.1
        have hsub := subinterval_jump_variation_of_constants S hw_pc hr_int hw_deriv
          hk₀_mem.1 hτ0t ht.2 hdisj (hw_jump k₀)
        have hS0 : S.realOperator (t - τ k₀) (S.realOperator (τ k₀) w₀) = S.realOperator t w₀ := by
          rw [← S.realOperator_add_apply (t - τ k₀) (τ k₀) (sub_nonneg.mpr hτ0t.le) hk₀_mem.1,
            sub_add_cancel]
        have hg'_t := intervalIntegrable_realOperator_sub S hr_int ht
        have hg'_sub := hg'_t.mono_set (by
          rw [Set.uIcc_of_le hτ0t.le, Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_left hk₀_mem.1)
        have hg'_left := hg'_t.mono_set (by
          rw [Set.uIcc_of_le hk₀_mem.1, Set.uIcc_of_le ht.1]
          exact Set.Icc_subset_Icc_right hτ0t.le)
        have hSint_push : S.realOperator (t - τ k₀) (∫ σ in (0 : ℝ)..τ k₀,
            S.realOperator (τ k₀ - σ) (r σ)) = ∫ σ in (0 : ℝ)..τ k₀,
            S.realOperator (t - σ) (r σ) := by
          rw [← (S.realOperator (t - τ k₀)).intervalIntegral_comp_comm
            (intervalIntegrable_realOperator_sub S hr_int hk₀_mem)]
          refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
          rw [Set.uIcc_of_le hk₀_mem.1] at hσ
          rw [← S.realOperator_add_apply (t - τ k₀) (τ k₀ - σ)
            (sub_nonneg.mpr hτ0t.le) (sub_nonneg.mpr hσ.2), sub_add_sub_cancel]
        have hSum_push : S.realOperator (t - τ k₀) (∑ j : Fin n with τ j < τ k₀,
            S.realOperator (τ k₀ - τ j) (I j (w (τ j)))) =
            ∑ j : Fin n with τ j < τ k₀, S.realOperator (t - τ j) (I j (w (τ j))) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [← S.realOperator_add_apply (t - τ k₀) (τ k₀ - τ j)
            (sub_nonneg.mpr hτ0t.le) (sub_nonneg.mpr (Finset.mem_filter.mp hj).2.le),
            sub_add_sub_cancel]
        have hfilt_ins : (Finset.univ.filter fun j : Fin n ↦ τ j < t) =
            insert k₀ (Finset.univ.filter fun j : Fin n ↦ τ j < τ k₀) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          refine ⟨fun hjt ↦ ?_, fun h ↦ h.elim (fun hj ↦ hj ▸ hτ0t) (fun hj ↦ hj.trans hτ0t)⟩
          rcases eq_or_ne j k₀ with rfl | hj_ne
          · exact Or.inl rfl
          · refine Or.inr (hτ_mono ?_)
            have hjm : j.val < m + 1 := by
              by_contra hge; push Not at hge; exact not_lt.mpr (hle_all j hge) hjt
            have hj_ne_m : j.val ≠ m := fun h ↦ hj_ne (Fin.ext h)
            change j.val < m; omega
        rw [hsub]; nth_rw 1 [h_tau0]; rw [map_add, map_add, map_add, hS0, hSint_push, hSum_push,
          hfilt_ins, Finset.sum_insert (by simp),
          ← intervalIntegral.integral_add_adjacent_intervals hg'_left hg'_sub]; abel
  intro t ht; exact hstep n le_rfl t ht fun k hk ↦ absurd hk (not_le_of_gt k.isLt)

/-- **Mild-residual bound for `ε`-approximate solutions.**
Every `ε`-approximate solution `w` with integrable forcing `vfiideForcing G F₁ F₂ b w` on `[0, b]`
satisfies `‖w t - vfiideEval S b τ G F₁ F₂ I w₀ w t‖ ≤ ε * M * t` at every `t ∈ [0, b]`. -/
theorem norm_sub_vfiideEval_le_of_isVFIIDEApproxSolution
    (S : StronglyContinuousSemigroup X) (b : ℝ) {n : ℕ} (τ : Fin n → ℝ)
    (G : ℝ → X → X → X → X) (F₁ F₂ : ℝ → ℝ → X → X) (I : Fin n → X → X)
    (w₀ : X) {ε M : ℝ} {w : ℝ → X} (hτ_mono : StrictMono τ)
    (hτ : ∀ k : Fin n, 0 < τ k ∧ τ k < b) (hM : ∀ t ∈ Set.Icc 0 b, ‖S.realOperator t‖ ≤ M)
    (hw : IsVFIIDEApproxSolution S b τ G F₁ F₂ I w₀ ε w)
    (hInt : IntegrableOn (vfiideForcing G F₁ F₂ b w) (Set.Icc 0 b)) :
    ∀ t ∈ Set.Icc 0 b, ‖w t - vfiideEval S b τ G F₁ F₂ I w₀ w t‖ ≤ ε * M * t := by
  intro t ht
  have hM_nn : 0 ≤ M := (norm_nonneg (S.realOperator 0)).trans (hM 0 ⟨le_rfl, ht.1.trans ht.2⟩)
  obtain ⟨hw_pc, hw_zero, hw_jump, w', r, hr_int, hr_spec⟩ :=
    (isVFIIDEApproxSolution_iff S b τ G F₁ F₂ I w₀ ε w).mp hw
  have hvoc := impulsive_variation_of_constants S b τ I w₀ hτ_mono hτ hw_pc hw_zero hw_jump
    hr_int (fun σ hσ ↦ let ⟨hdom, hd, heq, _⟩ := hr_spec σ hσ; ⟨hdom, hd, heq⟩) t ht
  have hSr := intervalIntegrable_realOperator_sub S hr_int ht
  have hSf := intervalIntegrable_realOperator_sub S hInt ht
  have hdiff : w t - vfiideEval S b τ G F₁ F₂ I w₀ w t =
      ∫ σ in (0 : ℝ)..t, S.realOperator (t - σ) (r σ - vfiideForcing G F₁ F₂ b w σ) := by
    rw [hvoc, vfiideEval_def]
    rw [← intervalIntegral.integral_congr fun σ (_ : σ ∈ Set.uIcc 0 t) ↦ (map_sub
      (S.realOperator (t - σ)) (r σ) (vfiideForcing G F₁ F₂ b w σ)).symm,
      intervalIntegral.integral_sub hSr hSf]; abel
  have hSdiff : IntervalIntegrable
      (fun σ ↦ S.realOperator (t - σ) (r σ - vfiideForcing G F₁ F₂ b w σ))
      volume 0 t := by simp_rw [map_sub]; exact hSr.sub hSf
  have hnull : ({0, b} ∪ Set.range τ : Set ℝ)ᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]
    exact ((Set.finite_singleton 0 |>.union (Set.finite_singleton b)).union
      (Set.finite_range τ)).measure_zero volume
  have hae : ∀ᵐ σ ∂volume.restrict (Set.Icc 0 t),
      ‖S.realOperator (t - σ) (r σ - vfiideForcing G F₁ F₂ b w σ)‖ ≤ M * ε := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hnull] with σ hσ_not hσ_icc
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      not_or] at hσ_not
    obtain ⟨_, _, _, hbd⟩ := hr_spec σ ⟨⟨lt_of_le_of_ne hσ_icc.1 (Ne.symm hσ_not.1.1),
      lt_of_le_of_ne (hσ_icc.2.trans ht.2) hσ_not.1.2⟩, hσ_not.2⟩
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hM (t - σ)
      ⟨sub_nonneg.mpr hσ_icc.2, by linarith [hσ_icc.1, ht.2]⟩) hbd (norm_nonneg _) hM_nn)
  have hmono := intervalIntegral.integral_mono_ae_restrict ht.1 hSdiff.norm
    intervalIntegrable_const hae
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  rw [hdiff]; exact (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
    (hmono.trans_eq (by ring))

end VariationOfConstants

end ApproxSolutions

/-! ### 3. Counterexample disproving the unguarded ε-approximate bound -/

section Counterexample

/-- **Counterexample to the unguarded `ε`-approximate data dependence bound and uniqueness.**
Even when all `(H1)–(H3)` hold with strictly positive constants on `X = ℝ` and `S = id`, the
linear system with `b = 1`, `n = 1`, `τ 0 = 1/2`, `G _ _ _ w = w`, `F₁ _ _ _ = 0`,
`F₂ _ _ x = 2 * x`, `I _ _ = 0`, `w₀ = 0`, `M = 1`, `L_G = 1`, `L_F₁ = 1`, `L_F₂ = 2`,
`L_I _ = 1`, `γ = 1` admits two distinct `0`-approximate (and exact mild) solutions `w₁ ≡ 0` and
`w₂ t = t` sharing `w₀ = 0`, refuting both the unguarded inequality `\eqref{F12}` and unguarded
uniqueness. -/
theorem not_vfiide_approx_bound_and_not_unique :
    ∃ (S : StronglyContinuousSemigroup ℝ) (b : ℝ) (n : ℕ) (τ : Fin n → ℝ) (γ : ℝ)
      (G : ℝ → ℝ → ℝ → ℝ → ℝ) (F₁ F₂ : ℝ → ℝ → ℝ → ℝ) (I : Fin n → ℝ → ℝ) (w₀ : ℝ)
      (M L_G L_F₁ L_F₂ : ℝ) (L_I : Fin n → ℝ) (w₁ w₂ : ℝ → ℝ),
      0 < b ∧ 0 < n ∧ StrictMono τ ∧ (∀ k : Fin n, 0 < τ k ∧ τ k < b) ∧ 0 < γ ∧
      0 < M ∧ (∀ t ∈ Icc 0 b, ‖S.realOperator t‖ ≤ M) ∧
      0 < L_G ∧ 0 < L_F₁ ∧ 0 < L_F₂ ∧ (∀ k : Fin n, 0 < L_I k) ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2.1 p.2.2.2) (Icc 0 b ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ F₁ p.1 p.2.1 p.2.2) (Icc 0 b ×ˢ Icc 0 b ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ F₂ p.1 p.2.1 p.2.2) (Icc 0 b ×ˢ Icc 0 b ×ˢ univ) ∧
      (∀ t ∈ Icc 0 b, ∀ v₁ v₂ v₃ u₁ u₂ u₃ : ℝ,
        ‖G t v₁ v₂ v₃ - G t u₁ u₂ u₃‖ ≤ L_G * (‖v₁ - u₁‖ + ‖v₂ - u₂‖ + ‖v₃ - u₃‖)) ∧
      (∀ t ∈ Icc 0 b, ∀ σ ∈ Icc 0 b, ∀ u v : ℝ, ‖F₁ t σ u - F₁ t σ v‖ ≤ L_F₁ * ‖u - v‖) ∧
      (∀ t ∈ Icc 0 b, ∀ σ ∈ Icc 0 b, ∀ u v : ℝ, ‖F₂ t σ u - F₂ t σ v‖ ≤ L_F₂ * ‖u - v‖) ∧
      (∀ k : Fin n, ∀ u v : ℝ, ‖I k u - I k v‖ ≤ L_I k * ‖u - v‖) ∧
      ∃ (hw₁ : IsVFIIDEApproxSolution S b τ G F₁ F₂ I w₀ 0 w₁)
        (hw₂ : IsVFIIDEApproxSolution S b τ G F₁ F₂ I w₀ 0 w₂),
        IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀ w₁ ∧ IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀ w₂ ∧
        w₁ 1 ≠ w₂ 1 ∧ 0 < ‖hw₁.toImpulsivePB γ - hw₂.toImpulsivePB γ‖ ∧
        ¬ (‖hw₁.toImpulsivePB γ - hw₂.toImpulsivePB γ‖ ≤
          ((0 + 0) * M * (b + (n : ℝ)) + M * ‖w₀ - w₀‖) * (∏ k : Fin n, (1 + M * L_I k)) *
            Real.exp (M * L_G * b + M * L_G * L_F₁ * (b ^ 2 / 2) + M * L_G * L_F₂ * b ^ 2)) := by
  let S := StronglyContinuousSemigroup.id ℝ; let b : ℝ := 1; let τ : Fin 1 → ℝ := fun _ ↦ 1 / 2
  let γ : ℝ := 1; let G : ℝ → ℝ → ℝ → ℝ → ℝ := fun _ _ _ w ↦ w
  let F₁ : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0; let F₂ : ℝ → ℝ → ℝ → ℝ := fun _ _ x ↦ 2 * x
  let I : Fin 1 → ℝ → ℝ := fun _ _ ↦ 0; let w₀ : ℝ := 0; let M : ℝ := 1; let L_G : ℝ := 1
  let L_F₁ : ℝ := 1; let L_F₂ : ℝ := 2; let L_I : Fin 1 → ℝ := fun _ ↦ 1
  let w₁ : ℝ → ℝ := fun _ ↦ 0; let w₂ : ℝ → ℝ := fun t ↦ t
  have hS_op : ∀ t : ℝ, S.realOperator t = ContinuousLinearMap.id ℝ ℝ := fun t ↦ by
    rw [StronglyContinuousSemigroup.realOperator_def]; exact StronglyContinuousSemigroup.id_apply _
  have hw₁_forc : ∀ σ : ℝ, vfiideForcing G F₁ F₂ b w₁ σ = 0 := fun σ ↦ by
    simp [vfiideForcing_apply, G, F₂, w₁]
  have hw₂_forc : ∀ σ : ℝ, vfiideForcing G F₁ F₂ b w₂ σ = 1 := fun σ ↦ by
    rw [vfiideForcing_apply]; dsimp [G, F₂, w₂, b]
    rw [intervalIntegral.integral_const_mul, integral_id]; norm_num
  have hgen_id : ∀ x : ℝ, ∀ hx : x ∈ S.generator.domain, S.generator ⟨x, hx⟩ = 0 := fun x hx ↦ by
    have h0 := (LinearPMap.ext_iff.mp
      (StronglyContinuousSemigroup.id_generator_eq_zero (X := ℝ))).2 (x := x) (hf := hx)
      (hg := by simp)
    simpa using h0
  have hw₁_approx : IsVFIIDEApproxSolution S b τ G F₁ F₂ I w₀ 0 w₁ := by
    rw [isVFIIDEApproxSolution_iff]
    refine ⟨IsImpulsiveContOn.of_continuousOn continuousOn_const, rfl,
      fun k ↦ by simpa [w₁, I] using tendsto_const_nhds,
      fun _ ↦ 0, fun _ ↦ 0, integrableOn_zero, fun σ _ ↦
        ⟨StronglyContinuousSemigroup.mem_id_domain _, hasDerivAt_const σ 0,
          by rw [hgen_id, sub_zero], by simp only [zero_sub, norm_neg]; rw [hw₁_forc σ]; simp⟩⟩
  have hw₂_approx : IsVFIIDEApproxSolution S b τ G F₁ F₂ I w₀ 0 w₂ := by
    rw [isVFIIDEApproxSolution_iff]
    refine ⟨IsImpulsiveContOn.of_continuousOn continuousOn_id, rfl, fun k ↦
      (continuous_id.continuousAt.continuousWithinAt.tendsto).trans_eq (by simp [w₂, I]),
      fun _ ↦ 1, fun _ ↦ 1,
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 b)).integrableOn_Icc,
      fun σ _ ↦ ⟨StronglyContinuousSemigroup.mem_id_domain _, hasDerivAt_id σ,
        by rw [hgen_id, sub_zero], by rw [hw₂_forc σ]; simp⟩⟩
  have hw₁_mild : IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀ w₁ := by
    rw [isVFIIDEMildSolution_iff]
    refine ⟨IsImpulsiveContOn.of_continuousOn continuousOn_const, rfl, fun t _ ↦ ?_⟩
    simp_rw [vfiideEval_def, hw₁_forc, hS_op]; simp [I, w₀, w₁]
  have hw₂_mild : IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀ w₂ := by
    rw [isVFIIDEMildSolution_iff]
    refine ⟨IsImpulsiveContOn.of_continuousOn continuousOn_id, rfl, fun t _ ↦ ?_⟩
    simp_rw [vfiideEval_def, hw₂_forc, hS_op]; simp [I, w₀, w₂]
  have hnorm_pos : 0 < ‖hw₁_approx.toImpulsivePB γ - hw₂_approx.toImpulsivePB γ‖ := by
    have h1 : (1 : ℝ) ∈ Icc 0 b := ⟨zero_le_one, le_rfl⟩
    have hpt := (hw₁_approx.toImpulsivePB γ -
      hw₂_approx.toImpulsivePB γ).exp_neg_mul_norm_apply_le_norm h1
    rw [ImpulsivePB.sub_apply, hw₁_approx.toImpulsivePB_eqOn γ h1,
      hw₂_approx.toImpulsivePB_eqOn γ h1, show ‖w₁ 1 - w₂ 1‖ = 1 by simp [w₁, w₂], mul_one] at hpt
    exact (Real.exp_pos (-γ * 1)).trans_le hpt
  refine ⟨S, b, 1, τ, γ, G, F₁, F₂, I, w₀, M, L_G, L_F₁, L_F₂, L_I, w₁, w₂,
    one_pos, one_pos, fun i j hij ↦ absurd hij (by omega), fun _ ↦ by norm_num [τ, b],
    one_pos, one_pos, fun t _ ↦ by rw [hS_op t]; exact ContinuousLinearMap.norm_id_le,
    one_pos, one_pos, two_pos, fun _ ↦ one_pos,
    by dsimp [G]; fun_prop, by dsimp [F₁]; fun_prop, by dsimp [F₂]; fun_prop,
    ?_, ?_, ?_, ?_, hw₁_approx, hw₂_approx, hw₁_mild, hw₂_mild, by simp [w₁, w₂], hnorm_pos, ?_⟩
  · intro _ _ v₁ v₂ v₃ u₁ u₂ u₃; dsimp [G, L_G]; simp only [one_mul]
    linarith [abs_nonneg (v₁ - u₁), abs_nonneg (v₂ - u₂)]
  · intro _ _ _ _ u v; dsimp [F₁, L_F₁]; simp [abs_nonneg]
  · intro _ _ _ _ u v; dsimp [F₂, L_F₂]
    simp only [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), le_refl]
  · intro _ u v; dsimp [I, L_I]; simp [abs_nonneg]
  · simp only [add_zero, zero_mul, sub_self, norm_zero, mul_zero, not_le]; exact hnorm_pos

end Counterexample

end

end Papers.arxiv_1908_09545

end
