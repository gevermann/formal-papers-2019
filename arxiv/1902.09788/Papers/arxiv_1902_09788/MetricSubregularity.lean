module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernest K. Ryu, Robert Hannah, Wotao Yin,
   "Scaled Relative Graphs: Nonexpansive operators via 2D Euclidean Geometry", arXiv:1902.09788v4,
   https://arxiv.org/abs/1902.09788, DOI: https://doi.org/10.1007/s10107-021-01639-w. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1902_09788.MetricSubregularityCore

/-!
# Metric Subregularity: Sharp Contraction Rate and Step-Size Regime Analysis

Second module for Section 5 (lines 4714–5844) of `arXiv:1902.09788v4` (`main.tex`), proved under
standard Lean axioms, building on `Papers.arxiv_1902_09788.MetricSubregularityCore` to establish the
sharp DRS contraction rate (`drsSubregRate`), step-size counterexamples (`α > γ`), and amended
sharp contraction theorem (`α ≤ γ`):

- Sharp contraction rate `drsSubregRate` for `0 < L < 1 / γ` and `θ ∈ (0, 1)`:
  positivity and strict `< 1` bound (`drsSubregRate_pos_and_lt_one`), tightness in both orders for
  all `0 < α` (`drs_subreg_contraction_tight`, `drs_subreg_contraction_swapped_tight`), explicit
  counterexamples when `α > γ` (`erratum_drsSubreg_rational_disproof`,
  `erratum_drsSubreg_exists_not_subset_of_gt`), and the amended sharp containment when `α ≤ γ`
  (`drs_subreg_contraction_subset_of_le`, `drs_subreg_contraction_swapped_subset_of_le`).

Infinite-dimensional intended-domain non-vacuity witnesses on `lp (fun _ : ℕ ↦ ℝ) 2` live in
`Papers.arxiv_1902_09788.MetricSubregularityWitnesses`.

## Main declarations

- `drsSubregRate`, `drsSubregRate_def`, `drsSubregRate_pos_and_lt_one`,
  `erratum_drsSubreg_rational_disproof`, `erratum_drsSubreg_exists_not_subset_of_gt`,
  `drs_subreg_contraction_tight`, `drs_subreg_contraction_swapped_tight`,
  `drs_subreg_contraction_subset_of_le`, `drs_subreg_contraction_swapped_subset_of_le`

## Source correspondence

Anchored to `arXiv:1902.09788v4` (`main.tex`), Section 5.2 (lines 5002–5027 and line 5834):
- Section 5.2, Theorem 5.2, Part 2 (lines 5016–5027 and proof line 5834):
  `drsSubregRate`, `drsSubregRate_pos_and_lt_one`, `drs_subreg_contraction_tight`,
  `drs_subreg_contraction_swapped_tight`, `drs_subreg_contraction_subset_of_le`,
  `drs_subreg_contraction_swapped_subset_of_le`.

## Formalization Notes

In Section 5.2, Theorem 5.2, Part 2 (`arXiv:1902.09788v4`, `main.tex`, lines 5016–5027 and
line 5834), the source states `D_{α,θ}(𝒜, ℬ) ⊆ ℒ_R` and `D_{α,θ}(ℬ, 𝒜) ⊆ ℒ_R` for all
`α ∈ (0, ∞)` when `0 < L < 1 / γ` and `θ ∈ (0, 1)`, writing on line 5834 that the cases
`α / γ ≥ 1` or `α L ≥ 1` follow from similar reasoning. That claim fails whenever `α > γ`: the
reflected resolvent `2 J_{α A} - Id` of `A = γ⁻¹ Id ∈ ℳ ∩ (ℒ_γ)⁻¹` is the negative scalar
`((γ - α) / (γ + α)) Id` (`u < 0`), while `B = 0 ∈ ℳ ∩ ℒ_L` gives `2 J_{α B} - Id = Id`, so
`D_{α,θ}(A, B) = (1 - 2 α θ / (γ + α)) Id`, whose squared Lipschitz constant is strictly larger
than `R ^ 2` for small `L` and small `θ ∈ (0, 1)` (e.g., at `γ = 1`, `L = 1 / 20`, `α = 2`,
`θ = 1 / 10`, where `(13 / 15) ^ 2 = 169 / 225 > 9376 / 12625 = R ^ 2`, formalized in
`erratum_drsSubreg_rational_disproof` and `erratum_drsSubreg_exists_not_subset_of_gt`). Adding the
sharp regime hypothesis `α ≤ γ` makes both `D_{α,θ}(𝒜, ℬ) ⊆ ℒ_R` and `D_{α,θ}(ℬ, 𝒜) ⊆ ℒ_R` hold
(`drs_subreg_contraction_subset_of_le` and `drs_subreg_contraction_swapped_subset_of_le`). (When
`α ≤ γ` and `L < 1 / γ`, we automatically have `α L < α / γ ≤ 1`, so `α ≤ γ` is both necessary
and sufficient.)
-/

@[expose] public section

namespace Papers.arxiv_1902_09788

open ComplexConjugate Filter MonotoneOperator Set Topology
open scoped ENNReal InnerProductSpace Pointwise Real

universe u

private lemma norm_sq_complex_eq' (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  simpa [Complex.normSq_apply, sq] using (Complex.normSq_eq_norm_sq z).symm

/-! ### Sharp Contraction Rate, Step-Size Regime (`α > γ`), and Amended Contraction (`α ≤ γ`) -/

/-- Sharp Douglas–Rachford contraction factor
`R = √(1 - 4 θ (1 - θ) (1 - γ L)² / ((1 + γ² / α²)(1 + α² L²)))` for a `γ`-inverse Lipschitz
monotone operator paired with an `L`-Lipschitz monotone operator. -/
noncomputable def drsSubregRate (γ L α θ : ℝ) : ℝ :=
  Real.sqrt
    (1 - 4 * θ * (1 - θ) * (1 - γ * L) ^ 2 / ((1 + γ ^ 2 / α ^ 2) * (1 + α ^ 2 * L ^ 2)))

theorem drsSubregRate_def (γ L α θ : ℝ) :
    drsSubregRate γ L α θ =
      Real.sqrt
        (1 - 4 * θ * (1 - θ) * (1 - γ * L) ^ 2 / ((1 + γ ^ 2 / α ^ 2) * (1 + α ^ 2 * L ^ 2))) :=
  rfl

private lemma drsSubregRate_radicand_eq {γ L α θ : ℝ} (hγ : γ ≠ 0) (hα : α ≠ 0) :
    (1 - θ) ^ 2 + 2 * θ * (1 - θ) *
        (1 - 2 * (α / γ - α * L) ^ 2 / ((1 + (α / γ) ^ 2) * (1 + (α * L) ^ 2))) + θ ^ 2 =
      1 - 4 * θ * (1 - θ) * (1 - γ * L) ^ 2 / ((1 + γ ^ 2 / α ^ 2) * (1 + α ^ 2 * L ^ 2)) := by
  have h1 : 0 < 1 + (α / γ) ^ 2 := by positivity
  have h2 : 0 < 1 + (α * L) ^ 2 := by positivity
  have h3 : 0 < 1 + γ ^ 2 / α ^ 2 := by positivity
  field_simp [hγ, hα, h1.ne', h2.ne', h3.ne']; ring

private lemma drsSubregRate_radicand_mem_Ioo {γ L α θ : ℝ} (hγ : 0 < γ) (hL_pos : 0 < L)
    (hα : 0 < α) (hL_lt : L < 1 / γ) (hθ : θ ∈ Set.Ioo 0 1) :
    1 - 4 * θ * (1 - θ) * (1 - γ * L) ^ 2 / ((1 + γ ^ 2 / α ^ 2) * (1 + α ^ 2 * L ^ 2)) ∈
      Set.Ioo 0 1 := by
  have hγL_pos : 0 < γ * L := mul_pos hγ hL_pos
  have hγL_lt : γ * L < 1 := (lt_div_iff₀' hγ).mp hL_lt
  have h1m_pos : 0 < (1 - γ * L) ^ 2 := sq_pos_of_pos (sub_pos.mpr hγL_lt)
  have h1m_lt1 : (1 - γ * L) ^ 2 < 1 := by nlinarith
  have hθ_prod_pos : 0 < 4 * θ * (1 - θ) := by
    have h1 : 0 < 1 - θ := sub_pos.mpr hθ.2
    have h2 : 0 < θ := hθ.1
    positivity
  have hθ_prod_le1 : 4 * θ * (1 - θ) ≤ 1 := by nlinarith [sq_nonneg (2 * θ - 1)]
  have hden1 : 1 < 1 + γ ^ 2 / α ^ 2 := lt_add_of_pos_right 1 (by positivity)
  have hden2 : 1 < 1 + α ^ 2 * L ^ 2 := lt_add_of_pos_right 1 (by positivity)
  have hden_gt1 : 1 < (1 + γ ^ 2 / α ^ 2) * (1 + α ^ 2 * L ^ 2) := by
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ < (1 + γ ^ 2 / α ^ 2) * (1 + α ^ 2 * L ^ 2) :=
        mul_lt_mul' hden1.le hden2 zero_le_one (zero_lt_one.trans hden1)
  have hnum_pos : 0 < 4 * θ * (1 - θ) * (1 - γ * L) ^ 2 := mul_pos hθ_prod_pos h1m_pos
  have hnum_lt1 : 4 * θ * (1 - θ) * (1 - γ * L) ^ 2 < 1 := by
    calc 4 * θ * (1 - θ) * (1 - γ * L) ^ 2
        ≤ 1 * (1 - γ * L) ^ 2 := mul_le_mul_of_nonneg_right hθ_prod_le1 h1m_pos.le
      _ = (1 - γ * L) ^ 2 := one_mul _
      _ < 1 := h1m_lt1
  have hfrac_pos : 0 < 4 * θ * (1 - θ) * (1 - γ * L) ^ 2 /
      ((1 + γ ^ 2 / α ^ 2) * (1 + α ^ 2 * L ^ 2)) :=
    div_pos hnum_pos (by positivity)
  have hfrac_lt1 : 4 * θ * (1 - θ) * (1 - γ * L) ^ 2 /
      ((1 + γ ^ 2 / α ^ 2) * (1 + α ^ 2 * L ^ 2)) < 1 := by
    rw [div_lt_one (by positivity)]; exact hnum_lt1.trans hden_gt1
  exact ⟨sub_pos.mpr hfrac_lt1, sub_lt_self 1 hfrac_pos⟩

/-- For `0 < γ`, `0 < L < 1 / γ`, `0 < α`, and `θ ∈ (0, 1)`, `drsSubregRate γ L α θ` lies strictly
in `(0, 1)`. -/
theorem drsSubregRate_pos_and_lt_one {γ L α θ : ℝ} (hγ : 0 < γ) (hL_pos : 0 < L)
    (hα : 0 < α) (hL_lt : L < 1 / γ) (hθ : θ ∈ Set.Ioo 0 1) :
    drsSubregRate γ L α θ ∈ Set.Ioo 0 1 := by
  have hmem := drsSubregRate_radicand_mem_Ioo hγ hL_pos hα hL_lt hθ
  rw [drsSubregRate_def]
  exact ⟨Real.sqrt_pos.mpr hmem.1, Real.sqrt_lt' (by norm_num) |>.mpr (by simpa using hmem.2)⟩

private lemma drsSubregRate_sq {γ L α θ : ℝ} (hγ : 0 < γ) (hL_pos : 0 < L)
    (hα : 0 < α) (hL_lt : L < 1 / γ) (hθ : θ ∈ Set.Ioo 0 1) :
    drsSubregRate γ L α θ ^ 2 =
      1 - 4 * θ * (1 - θ) * (1 - γ * L) ^ 2 / ((1 + γ ^ 2 / α ^ 2) * (1 + α ^ 2 * L ^ 2)) := by
  rw [drsSubregRate_def, Real.sq_sqrt (drsSubregRate_radicand_mem_Ioo hγ hL_pos hα hL_lt hθ).1.le]

/-! #### Explicit Counterexamples When `α > γ` -/

private lemma scalar_inv_lip_witness {γ α θ L : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L) (hα : 0 < α) :
    let zA : ℂ := ((1 / γ : ℝ) : ℂ)
    let zB : ℂ := (0 : ℂ)
    HilbertOperator.of (complexMulOpULift.{u} zA) ∈
        monotoneClass.{u} ∩ classInv (lipschitzClass.{u} γ) ∧
      HilbertOperator.of (complexMulOpULift.{u} zB) ∈
        monotoneClass.{u} ∩ lipschitzClass.{u} L ∧
      drsSetOp α θ (complexMulOpULift.{u} zA) (complexMulOpULift.{u} zB) =
        complexMulOpULift.{u} (((1 - 2 * α * θ / (γ + α) : ℝ) : ℂ)) ∧
      drsSetOp α θ (complexMulOpULift.{u} zB) (complexMulOpULift.{u} zA) =
        complexMulOpULift.{u} (((1 - 2 * α * θ / (γ + α) : ℝ) : ℂ)) := by
  intro zA zB
  have h1A : (1 : ℂ) + (α : ℂ) * zA ≠ 0 := by
    dsimp [zA]
    have hpos : (0 : ℝ) < 1 + α * (1 / γ) := by positivity
    exact_mod_cast hpos.ne'
  have h1B : (1 : ℂ) + (α : ℂ) * zB ≠ 0 := by simp [zB]
  have hA_mono : HilbertOperator.of (complexMulOpULift.{u} zA) ∈ monotoneClass.{u} :=
    isSetMonotone_complexMulOpULift (by simp only [zA, Complex.ofReal_re]; positivity)
  have hA_inv : HilbertOperator.of (complexMulOpULift.{u} zA) ∈
      classInv (lipschitzClass.{u} γ) := by
    change complexMulOpULift.{u} zA ∈ onSpace _ (classInv (lipschitzClass.{u} γ))
    rw [mem_onSpace_classInv_lipschitzClass_iff]
    intro x y u v hu hv
    have hsq := norm_sub_sq_of_mem_complexMulOpULift hu hv
    have hn : ‖zA‖ = 1 / γ := by
      dsimp [zA]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hn] at hsq
    have hmul : ‖x - y‖ ^ 2 = (γ * ‖u - v‖) ^ 2 := by rw [mul_pow, hsq]; field_simp [hγ.ne']
    exact ((sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hγ.le (norm_nonneg _))).mp hmul).le
  have hB_mono : HilbertOperator.of (complexMulOpULift.{u} zB) ∈ monotoneClass.{u} :=
    isSetMonotone_complexMulOpULift (by simp [zB])
  have hB_lip : HilbertOperator.of (complexMulOpULift.{u} zB) ∈ lipschitzClass.{u} L :=
    isSetLipschitz_complexMulOpULift_iff.mpr (by simp [zB, hL])
  have hz_eq : (1 - (θ : ℂ)) + (θ : ℂ) *
      ((((1 : ℂ) - (α : ℂ) * zA) / ((1 : ℂ) + (α : ℂ) * zA)) *
       (((1 : ℂ) - (α : ℂ) * zB) / ((1 : ℂ) + (α : ℂ) * zB))) =
      ((1 - 2 * α * θ / (γ + α) : ℝ) : ℂ) := by
    dsimp [zA, zB]
    have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
    have hga : (γ : ℂ) + (α : ℂ) ≠ 0 := by
      exact_mod_cast (add_pos hγ hα).ne'
    have h1Ac : (1 : ℂ) + (α : ℂ) * ((1 / γ : ℝ) : ℂ) ≠ 0 := by
      have hp : (0 : ℝ) < 1 + α * (1 / γ) := by positivity
      exact_mod_cast hp.ne'
    push_cast
    field_simp [hγc, hga, h1Ac]
    ring
  have hz_eq' : (1 - (θ : ℂ)) + (θ : ℂ) *
      ((((1 : ℂ) - (α : ℂ) * zB) / ((1 : ℂ) + (α : ℂ) * zB)) *
       (((1 : ℂ) - (α : ℂ) * zA) / ((1 : ℂ) + (α : ℂ) * zA))) =
      ((1 - 2 * α * θ / (γ + α) : ℝ) : ℂ) := by
    rw [mul_comm ((((1 : ℂ) - (α : ℂ) * zB) / ((1 : ℂ) + (α : ℂ) * zB)))]; exact hz_eq
  refine ⟨⟨hA_mono, hA_inv⟩, ⟨hB_mono, hB_lip⟩, ?_, ?_⟩
  · rw [drsSetOp_complexMulOpULift h1A h1B, hz_eq]
  · rw [drsSetOp_complexMulOpULift h1B h1A, hz_eq']

/-- Explicit rational counterexample in the regime `γ < α`: at `γ = 1`, `L = 1 / 20`, `α = 2`,
and `θ = 1 / 10`, we have `0 < L < 1 / γ` and `θ ∈ Set.Ioo 0 1`, yet neither
`drsClass 2 (1 / 10) (monotoneClass ∩ classInv (lipschitzClass 1))
  (monotoneClass ∩ lipschitzClass (1 / 20))` nor the swapped class is contained in
`lipschitzClass (drsSubregRate 1 (1 / 20) 2 (1 / 10))`. -/
theorem erratum_drsSubreg_rational_disproof :
    (1 / 20 : ℝ) < 1 / 1 ∧ (1 / 10 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
    ¬ drsClass 2 (1 / 10) (monotoneClass.{u} ∩ classInv (lipschitzClass.{u} 1))
        (monotoneClass.{u} ∩ lipschitzClass.{u} (1 / 20)) ⊆
        lipschitzClass.{u} (drsSubregRate 1 (1 / 20) 2 (1 / 10)) ∧
    ¬ drsClass 2 (1 / 10) (monotoneClass.{u} ∩ lipschitzClass.{u} (1 / 20))
        (monotoneClass.{u} ∩ classInv (lipschitzClass.{u} 1)) ⊆
        lipschitzClass.{u} (drsSubregRate 1 (1 / 20) 2 (1 / 10)) := by
  have hγ : (0 : ℝ) < 1 := by norm_num
  have hL_pos : (0 : ℝ) < 1 / 20 := by norm_num
  have hα : (0 : ℝ) < 2 := by norm_num
  have hL_lt : (1 / 20 : ℝ) < 1 / 1 := by norm_num
  have hθ : (1 / 10 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hR_sq : drsSubregRate 1 (1 / 20) 2 (1 / 10) ^ 2 = 9376 / 12625 := by
    rw [drsSubregRate_sq hγ hL_pos hα hL_lt hθ]; norm_num
  have hnot_le : ¬ (‖((1 - 2 * 2 * (1 / 10) / (1 + 2) : ℝ) : ℂ)‖ ≤
      drsSubregRate 1 (1 / 20) 2 (1 / 10)) := by
    intro hle
    have hsq : (13 / 15 : ℝ) ^ 2 ≤ drsSubregRate 1 (1 / 20) 2 (1 / 10) ^ 2 := by
      have hn : ‖((1 - 2 * 2 * (1 / 10) / (1 + 2) : ℝ) : ℂ)‖ = 13 / 15 := by
        rw [Complex.norm_real]; norm_num
      rw [← hn]
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [hR_sq] at hsq
    norm_num at hsq
  obtain ⟨hA, hB, hdrs1, hdrs2⟩ := scalar_inv_lip_witness.{u} (θ := 1 / 10) hγ hL_pos.le hα
  refine ⟨hL_lt, hθ, ?_, ?_⟩
  · intro hsub
    have hmem : HilbertOperator.of (complexMulOpULift.{u}
        (((1 - 2 * 2 * (1 / 10) / (1 + 2) : ℝ) : ℂ))) ∈
        drsClass 2 (1 / 10) (monotoneClass.{u} ∩ classInv (lipschitzClass.{u} 1))
          (monotoneClass.{u} ∩ lipschitzClass.{u} (1 / 20)) :=
      ⟨_, inferInstance, inferInstance, inferInstance, _, _, hA, hB, by rw [hdrs1]⟩
    exact hnot_le (isSetLipschitz_complexMulOpULift_iff.mp (hsub hmem))
  · intro hsub
    have hmem : HilbertOperator.of (complexMulOpULift.{u}
        (((1 - 2 * 2 * (1 / 10) / (1 + 2) : ℝ) : ℂ))) ∈
        drsClass 2 (1 / 10) (monotoneClass.{u} ∩ lipschitzClass.{u} (1 / 20))
          (monotoneClass.{u} ∩ classInv (lipschitzClass.{u} 1)) :=
      ⟨_, inferInstance, inferInstance, inferInstance, _, _, hB, hA, by rw [hdrs2]⟩
    exact hnot_le (isSetLipschitz_complexMulOpULift_iff.mp (hsub hmem))

private lemma erratum_drsSubreg_rate_le {γ L α θ : ℝ} (hγ : 0 < γ) (hL_pos : 0 < L)
    (hα : 0 < α) (hL_lt : L < 1 / γ) (hαL_le1 : α * L ≤ 1) :
    1 - 4 * θ * (1 - θ) * (1 - γ * L) ^ 2 / ((1 + γ ^ 2 / α ^ 2) * (1 + α ^ 2 * L ^ 2)) ≤
      (1 - 4 * θ * (1 - θ) / (1 + γ ^ 2 / α ^ 2)) + (2 * γ + α) * L := by
  have hγL_pos : 0 < γ * L := mul_pos hγ hL_pos
  have hγL_lt1 : γ * L < 1 := (lt_div_iff₀' hγ).mp hL_lt
  have hden1 : 1 ≤ 1 + α ^ 2 * L ^ 2 := le_add_of_nonneg_right (by positivity)
  have h0 : 0 < 1 + γ ^ 2 / α ^ 2 := by positivity
  have h4θ_le1 : 4 * θ * (1 - θ) / (1 + γ ^ 2 / α ^ 2) ≤ 1 := by
    rw [div_le_one h0]
    have h1 : 4 * θ * (1 - θ) ≤ 1 := by nlinarith [sq_nonneg (2 * θ - 1)]
    linarith [show (0 : ℝ) ≤ γ ^ 2 / α ^ 2 by positivity]
  have hrem :
      1 - 4 * θ * (1 - θ) * (1 - γ * L) ^ 2 / ((1 + γ ^ 2 / α ^ 2) * (1 + α ^ 2 * L ^ 2)) -
        (1 - 4 * θ * (1 - θ) / (1 + γ ^ 2 / α ^ 2)) =
      (4 * θ * (1 - θ) / (1 + γ ^ 2 / α ^ 2)) *
        (1 - (1 - γ * L) ^ 2 / (1 + α ^ 2 * L ^ 2)) := by
    field_simp [h0.ne', (by positivity : 0 < 1 + α ^ 2 * L ^ 2).ne']; ring
  have hbracket : 1 - (1 - γ * L) ^ 2 / (1 + α ^ 2 * L ^ 2) ≤ (2 * γ + α) * L := by
    have hid : 1 - (1 - γ * L) ^ 2 / (1 + α ^ 2 * L ^ 2) =
        (2 * γ * L - γ ^ 2 * L ^ 2 + α ^ 2 * L ^ 2) / (1 + α ^ 2 * L ^ 2) := by
      field_simp [(by positivity : 0 < 1 + α ^ 2 * L ^ 2).ne']; ring
    rw [hid]
    have hnum : 2 * γ * L - γ ^ 2 * L ^ 2 + α ^ 2 * L ^ 2 ≤ (2 * γ + α) * L := by
      have ha_sq : α ^ 2 * L ^ 2 ≤ α * L := by
        have : α ^ 2 * L ^ 2 = (α * L) * (α * L) := by ring
        rw [this]
        exact mul_le_of_le_one_left (by positivity) hαL_le1
      have hgl2 : 0 ≤ (γ * L) ^ 2 := sq_nonneg (γ * L)
      linarith [show γ ^ 2 * L ^ 2 = (γ * L) ^ 2 by ring,
        show (2 * γ + α) * L = 2 * γ * L + α * L by ring]
    exact (div_le_self (by nlinarith [sq_nonneg (γ * L), sq_nonneg (α * L)]) hden1).trans hnum
  have hprod_le : (4 * θ * (1 - θ) / (1 + γ ^ 2 / α ^ 2)) *
      (1 - (1 - γ * L) ^ 2 / (1 + α ^ 2 * L ^ 2)) ≤ 1 * ((2 * γ + α) * L) := by
    refine mul_le_mul h4θ_le1 hbracket ?_ zero_le_one
    rw [sub_nonneg, div_le_one (by positivity)]
    have hsq1 : (1 - γ * L) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (γ * L)]
    have ha2l2 : 0 ≤ α ^ 2 * L ^ 2 := by positivity
    linarith
  linarith

/-- Necessity of `α ≤ γ` for contraction at rate `drsSubregRate γ L α θ`: for every `0 < γ` and
`γ < α`, there exist `0 < L < 1 / γ` and `θ ∈ Set.Ioo 0 1` such that neither
`drsClass α θ (monotoneClass ∩ classInv (lipschitzClass γ)) (monotoneClass ∩ lipschitzClass L)`
nor the swapped class is contained in `lipschitzClass (drsSubregRate γ L α θ)`. -/
theorem erratum_drsSubreg_exists_not_subset_of_gt {γ α : ℝ} (hγ : 0 < γ) (hgt : γ < α) :
    ∃ L θ : ℝ, 0 < L ∧ L < 1 / γ ∧ θ ∈ Set.Ioo 0 1 ∧
      ¬ drsClass α θ (monotoneClass.{u} ∩ classInv (lipschitzClass.{u} γ))
          (monotoneClass.{u} ∩ lipschitzClass.{u} L) ⊆
          lipschitzClass.{u} (drsSubregRate γ L α θ) ∧
      ¬ drsClass α θ (monotoneClass.{u} ∩ lipschitzClass.{u} L)
          (monotoneClass.{u} ∩ classInv (lipschitzClass.{u} γ)) ⊆
          lipschitzClass.{u} (drsSubregRate γ L α θ) := by
  have hα : 0 < α := hγ.trans hgt
  let d : ℝ := α * γ * (α - γ) / ((α ^ 2 + γ ^ 2) * (α + γ))
  have hd_pos : 0 < d := by
    have h1 : 0 < α - γ := sub_pos.mpr hgt
    positivity
  let c₁ : ℝ := α ^ 2 / (α + γ) ^ 2 + α ^ 2 / (α ^ 2 + γ ^ 2)
  have hc1_pos : 0 < c₁ := by positivity
  let θ : ℝ := min (1 / 2 : ℝ) (d / (2 * c₁))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hd_pos (by positivity))
  have hθ_lt : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hθ_mem : θ ∈ Set.Ioo 0 1 := ⟨hθ_pos, hθ_lt⟩
  have hθ_le : θ ≤ d / (2 * c₁) := min_le_right _ _
  have hc1θ_lt : c₁ * θ < d := by
    calc c₁ * θ ≤ c₁ * (d / (2 * c₁)) := mul_le_mul_of_nonneg_left hθ_le hc1_pos.le
      _ = d / 2 := by field_simp [hc1_pos.ne']
      _ < d := half_lt_self hd_pos
  have hK0_gt : 1 - 4 * θ * (1 - θ) / (1 + γ ^ 2 / α ^ 2) <
      (1 - 2 * α * θ / (γ + α)) ^ 2 := by
    have hdiff : (1 - 2 * α * θ / (γ + α)) ^ 2 -
        (1 - 4 * θ * (1 - θ) / (1 + γ ^ 2 / α ^ 2)) =
        4 * θ * (α * γ * (α - γ) / ((α ^ 2 + γ ^ 2) * (α + γ)) -
          (α ^ 2 / (α + γ) ^ 2 + α ^ 2 / (α ^ 2 + γ ^ 2)) * θ) +
        8 * θ ^ 2 * α ^ 2 / (α + γ) ^ 2 := by
      have hga : γ + α ≠ 0 := (add_pos hγ hα).ne'
      have ha2g2 : α ^ 2 + γ ^ 2 ≠ 0 := by positivity
      have h1ga : 1 + γ ^ 2 / α ^ 2 ≠ 0 := by positivity
      have hexp1 : 4 * θ * (1 - θ) / (1 + γ ^ 2 / α ^ 2) =
          4 * θ * (α ^ 2 / (α ^ 2 + γ ^ 2) - (α ^ 2 / (α ^ 2 + γ ^ 2)) * θ) := by
        field_simp [hα.ne', h1ga, ha2g2]
      have hexp2 : (1 - 2 * α * θ / (γ + α)) ^ 2 - 1 =
          -4 * θ * (α / (γ + α) - (α ^ 2 / (γ + α) ^ 2) * θ) := by
        field_simp [hga]; ring
      have hexp3 : α ^ 2 / (α ^ 2 + γ ^ 2) - α / (α + γ) =
          α * γ * (α - γ) / ((α ^ 2 + γ ^ 2) * (α + γ)) := by
        field_simp [ha2g2, hga]; ring
      have hexp4 : -4 * θ * (α / (α + γ) - α ^ 2 / (α + γ) ^ 2 * θ) +
            4 * θ * (α ^ 2 / (α ^ 2 + γ ^ 2) - α ^ 2 / (α ^ 2 + γ ^ 2) * θ) =
          4 * θ * ((α ^ 2 / (α ^ 2 + γ ^ 2) - α / (α + γ)) -
            (α ^ 2 / (α + γ) ^ 2 + α ^ 2 / (α ^ 2 + γ ^ 2)) * θ) +
          8 * θ ^ 2 * α ^ 2 / (α + γ) ^ 2 := by ring
      have hexp0 : (1 - 2 * α * θ / (γ + α)) ^ 2 - (1 - 4 * θ * (1 - θ) / (1 + γ ^ 2 / α ^ 2)) =
          ((1 - 2 * α * θ / (γ + α)) ^ 2 - 1) + 4 * θ * (1 - θ) / (1 + γ ^ 2 / α ^ 2) := by
        ring
      rw [hexp0, hexp2, hexp1, add_comm γ α, hexp4, hexp3]
    have hpos_rhs : 0 < 4 * θ * (d - c₁ * θ) :=
      mul_pos (by positivity) (sub_pos.mpr hc1θ_lt)
    dsimp only [d, c₁] at hpos_rhs
    linarith [show 0 ≤ 8 * θ ^ 2 * α ^ 2 / (α + γ) ^ 2 by positivity]
  let Δ : ℝ := (1 - 2 * α * θ / (γ + α)) ^ 2 - (1 - 4 * θ * (1 - θ) / (1 + γ ^ 2 / α ^ 2))
  have hΔ_pos : 0 < Δ := sub_pos.mpr hK0_gt
  let L : ℝ := min (1 / (2 * γ)) (min (1 / α) (Δ / (8 * γ + 4 * α)))
  have hL_pos : 0 < L :=
    lt_min (by positivity) (lt_min (by positivity) (div_pos hΔ_pos (by positivity)))
  have hL_lt : L < 1 / γ := by
    have h1 : L ≤ 1 / (2 * γ) := min_le_left _ _
    have h2 : 1 / (2 * γ) < 1 / γ := one_div_lt_one_div_of_lt hγ (by linarith)
    exact h1.trans_lt h2
  have hL_le1 : L ≤ 1 / α := (min_le_right _ _).trans (min_le_left _ _)
  have hL_le2 : L ≤ Δ / (8 * γ + 4 * α) := (min_le_right _ _).trans (min_le_right _ _)
  have hαL_le1 : α * L ≤ 1 := by
    calc α * L ≤ α * (1 / α) := mul_le_mul_of_nonneg_left hL_le1 hα.le
      _ = 1 := mul_one_div_cancel hα.ne'
  have hrate_bound := erratum_drsSubreg_rate_le (θ := θ) hγ hL_pos hα hL_lt hαL_le1
  have h2γ_lt : (2 * γ + α) * L < Δ := by
    have h1 : (2 * γ + α) * L ≤ (2 * γ + α) * (Δ / (8 * γ + 4 * α)) :=
      mul_le_mul_of_nonneg_left hL_le2 (by positivity)
    have h2 : (2 * γ + α) * (Δ / (8 * γ + 4 * α)) = Δ / 4 := by
      have hne : 8 * γ + 4 * α ≠ 0 := by positivity
      field_simp [hne]; ring
    linarith [show Δ / 4 < Δ by linarith]
  have hnot_le : ¬ (‖((1 - 2 * α * θ / (γ + α) : ℝ) : ℂ)‖ ≤ drsSubregRate γ L α θ) := by
    intro hle
    have hsq : (1 - 2 * α * θ / (γ + α)) ^ 2 ≤ drsSubregRate γ L α θ ^ 2 := by
      have hn : ‖((1 - 2 * α * θ / (γ + α) : ℝ) : ℂ)‖ = |1 - 2 * α * θ / (γ + α)| :=
        Complex.norm_real _
      have hpow := pow_le_pow_left₀ (norm_nonneg _) hle 2
      rwa [hn, sq_abs] at hpow
    rw [drsSubregRate_sq hγ hL_pos hα hL_lt hθ_mem] at hsq
    dsimp only [Δ] at h2γ_lt
    linarith
  obtain ⟨hA, hB, hdrs1, hdrs2⟩ := scalar_inv_lip_witness.{u} (θ := θ) hγ hL_pos.le hα
  refine ⟨L, θ, hL_pos, hL_lt, hθ_mem, ?_, ?_⟩
  · intro hsub
    have hmem : HilbertOperator.of (complexMulOpULift.{u}
        (((1 - 2 * α * θ / (γ + α) : ℝ) : ℂ))) ∈
        drsClass α θ (monotoneClass.{u} ∩ classInv (lipschitzClass.{u} γ))
          (monotoneClass.{u} ∩ lipschitzClass.{u} L) :=
      ⟨_, inferInstance, inferInstance, inferInstance, _, _, hA, hB, by rw [hdrs1]⟩
    exact hnot_le (isSetLipschitz_complexMulOpULift_iff.mp (hsub hmem))
  · intro hsub
    have hmem : HilbertOperator.of (complexMulOpULift.{u}
        (((1 - 2 * α * θ / (γ + α) : ℝ) : ℂ))) ∈
        drsClass α θ (monotoneClass.{u} ∩ lipschitzClass.{u} L)
          (monotoneClass.{u} ∩ classInv (lipschitzClass.{u} γ)) :=
      ⟨_, inferInstance, inferInstance, inferInstance, _, _, hB, hA, by rw [hdrs2]⟩
    exact hnot_le (isSetLipschitz_complexMulOpULift_iff.mp (hsub hmem))

/-! #### Tightness for All `0 < α` and Repaired Contraction (`α ≤ γ`) -/

private lemma one_add_mul_I_ne_zero {α s : ℝ} :
    (1 : ℂ) + (α : ℂ) * ((s : ℂ) * Complex.I) ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  simp at hre

private lemma cayley_imag_norm_sq_and_eq (t : ℝ) :
    ‖((1 : ℂ) - (t : ℂ) * Complex.I) / ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 = 1 ∧
    ((1 : ℂ) - (t : ℂ) * Complex.I) / ((1 : ℂ) + (t : ℂ) * Complex.I) =
      (((1 - t ^ 2) / (1 + t ^ 2) : ℝ) : ℂ) +
        (((-2 * t / (1 + t ^ 2) : ℝ) : ℂ) * Complex.I) := by
  have hnum_re : ((1 : ℂ) - (t : ℂ) * Complex.I).re = 1 := by simp
  have hnum_im : ((1 : ℂ) - (t : ℂ) * Complex.I).im = -t := by simp
  have hden_re : ((1 : ℂ) + (t : ℂ) * Complex.I).re = 1 := by simp
  have hden_im : ((1 : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
  have hnum_sq : ‖(1 : ℂ) - (t : ℂ) * Complex.I‖ ^ 2 = 1 + t ^ 2 := by
    rw [norm_sq_complex_eq', hnum_re, hnum_im]; ring
  have hden_sq : ‖(1 : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 = 1 + t ^ 2 := by
    rw [norm_sq_complex_eq', hden_re, hden_im]; ring
  have hnsq : Complex.normSq ((1 : ℂ) + (t : ℂ) * Complex.I) = 1 + t ^ 2 := by
    rw [Complex.normSq_apply, hden_re, hden_im]; ring
  refine ⟨?_, ?_⟩
  · rw [norm_div, div_pow, hnum_sq, hden_sq, div_self (by positivity)]
  · apply Complex.ext
    · rw [Complex.div_re, hnum_re, hnum_im, hden_re, hden_im, hnsq]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, sub_zero, zero_mul, add_zero]
      ring
    · rw [Complex.div_im, hnum_re, hnum_im, hden_re, hden_im, hnsq]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      ring

/-- Exact modulus `drsSubregRate γ L α θ` attained by the complex Douglas–Rachford combination at
the extremal imaginary pair `zA = i / γ` and `zB = -L i`. -/
theorem norm_drs_imag_extremal_eq {γ L α θ : ℝ} (hγ : 0 < γ) (hL_pos : 0 < L)
    (hα : 0 < α) (hL_lt : L < 1 / γ) (hθ : θ ∈ Set.Ioo 0 1) :
    ‖(1 - (θ : ℂ)) + (θ : ℂ) *
      ((((1 : ℂ) - (α : ℂ) * (Complex.I / (γ : ℂ))) /
        ((1 : ℂ) + (α : ℂ) * (Complex.I / (γ : ℂ)))) *
       (((1 : ℂ) - (α : ℂ) * (-(((L : ℝ) : ℂ) * Complex.I))) /
        ((1 : ℂ) + (α : ℂ) * (-(((L : ℝ) : ℂ) * Complex.I)))))‖ =
      drsSubregRate γ L α θ := by
  let zA : ℂ := Complex.I / (γ : ℂ)
  let zB : ℂ := -(((L : ℝ) : ℂ) * Complex.I)
  let uA : ℂ := ((1 : ℂ) - (α : ℂ) * zA) / ((1 : ℂ) + (α : ℂ) * zA)
  let uB : ℂ := ((1 : ℂ) - (α : ℂ) * zB) / ((1 : ℂ) + (α : ℂ) * zB)
  let z : ℂ := (1 - (θ : ℂ)) + (θ : ℂ) * (uA * uB)
  have huA_form : uA = ((1 : ℂ) - ((α / γ : ℝ) : ℂ) * Complex.I) /
      ((1 : ℂ) + ((α / γ : ℝ) : ℂ) * Complex.I) := by
    dsimp [uA, zA]; push_cast; ring
  have huB_form : uB = ((1 : ℂ) - ((-(α * L) : ℝ) : ℂ) * Complex.I) /
      ((1 : ℂ) + ((-(α * L) : ℝ) : ℂ) * Complex.I) := by
    dsimp [uB, zB]; push_cast; ring
  obtain ⟨ha_sq, huA_eq⟩ := cayley_imag_norm_sq_and_eq (α / γ)
  obtain ⟨hb_sq, huB_eq⟩ := cayley_imag_norm_sq_and_eq (-(α * L))
  rw [← huA_form] at ha_sq huA_eq
  rw [← huB_form] at hb_sq huB_eq
  have huv_norm : ‖uA * uB‖ ^ 2 = 1 := by rw [norm_mul, mul_pow, ha_sq, hb_sq, mul_one]
  have huv_re : (uA * uB).re =
      1 - 2 * (α / γ - α * L) ^ 2 / ((1 + (α / γ) ^ 2) * (1 + (α * L) ^ 2)) := by
    rw [huA_eq, huB_eq, Complex.mul_re]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
      add_zero, mul_one, neg_sq]
    field_simp [(by positivity : 0 < 1 + (α / γ) ^ 2).ne',
      (by positivity : 0 < 1 + (α * L) ^ 2).ne']
    ring
  have hz_sq : ‖z‖ ^ 2 = drsSubregRate γ L α θ ^ 2 := by
    have hnorm_z : ‖z‖ ^ 2 =
        (1 - θ) ^ 2 + 2 * θ * (1 - θ) * (uA * uB).re + θ ^ 2 * ‖uA * uB‖ ^ 2 := by
      have h := norm_sq_complex_eq' z
      have hre_z : z.re = (1 - θ) + θ * (uA * uB).re := by dsimp [z]; simp [Complex.mul_re]
      have him_z : z.im = θ * (uA * uB).im := by dsimp [z]; simp [Complex.mul_im]
      rw [h, hre_z, him_z, norm_sq_complex_eq' (uA * uB)]; ring
    rw [hnorm_z, huv_norm, mul_one, huv_re, drsSubregRate_sq hγ hL_pos hα hL_lt hθ,
      drsSubregRate_radicand_eq hγ.ne' hα.ne']
  exact (sq_eq_sq₀ (norm_nonneg _)
    (drsSubregRate_pos_and_lt_one hγ hL_pos hα hL_lt hθ).1.le).mp hz_sq

private lemma drs_tightness_witness {γ L α θ : ℝ} (hγ : 0 < γ) (hL_pos : 0 < L)
    (hα : 0 < α) (hL_lt : L < 1 / γ) (hθ : θ ∈ Set.Ioo 0 1) :
    ∃ z : ℂ, ‖z‖ = drsSubregRate γ L α θ ∧
      HilbertOperator.of (complexMulOpULift.{u} z) ∈
        drsClass α θ (monotoneClass.{u} ∩ classInv (lipschitzClass.{u} γ))
          (monotoneClass.{u} ∩ lipschitzClass.{u} L) ∧
      HilbertOperator.of (complexMulOpULift.{u} z) ∈
        drsClass α θ (monotoneClass.{u} ∩ lipschitzClass.{u} L)
          (monotoneClass.{u} ∩ classInv (lipschitzClass.{u} γ)) := by
  let zA : ℂ := Complex.I / (γ : ℂ)
  let zB : ℂ := -(((L : ℝ) : ℂ) * Complex.I)
  have h1A : (1 : ℂ) + (α : ℂ) * zA ≠ 0 := by
    dsimp [zA]; rw [show Complex.I / (γ : ℂ) = ((1 / γ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact one_add_mul_I_ne_zero
  have h1B : (1 : ℂ) + (α : ℂ) * zB ≠ 0 := by
    dsimp [zB]
    rw [show -(((L : ℝ) : ℂ) * Complex.I) = ((-L : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact one_add_mul_I_ne_zero
  let uA : ℂ := ((1 : ℂ) - (α : ℂ) * zA) / ((1 : ℂ) + (α : ℂ) * zA)
  let uB : ℂ := ((1 : ℂ) - (α : ℂ) * zB) / ((1 : ℂ) + (α : ℂ) * zB)
  let z : ℂ := (1 - (θ : ℂ)) + (θ : ℂ) * (uA * uB)
  have hA_mono : HilbertOperator.of (complexMulOpULift.{u} zA) ∈ monotoneClass.{u} :=
    isSetMonotone_complexMulOpULift (by simp [zA])
  have hnA : ‖zA‖ = 1 / γ := by
    dsimp [zA]; rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hγ.le]
  have hA_inv : HilbertOperator.of (complexMulOpULift.{u} zA) ∈
      classInv (lipschitzClass.{u} γ) := by
    change complexMulOpULift.{u} zA ∈ onSpace _ (classInv (lipschitzClass.{u} γ))
    rw [mem_onSpace_classInv_lipschitzClass_iff]
    intro x y u v hu hv
    have hsq := norm_sub_sq_of_mem_complexMulOpULift hu hv
    rw [hnA] at hsq
    have hmul : ‖x - y‖ ^ 2 = (γ * ‖u - v‖) ^ 2 := by
      rw [mul_pow, hsq]; field_simp [hγ.ne']
    exact ((sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hγ.le (norm_nonneg _))).mp hmul).le
  have hB_mono : HilbertOperator.of (complexMulOpULift.{u} zB) ∈ monotoneClass.{u} :=
    isSetMonotone_complexMulOpULift (by simp [zB])
  have hnB : ‖zB‖ = L := by
    dsimp [zB]; rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL_pos.le,
      Complex.norm_I, mul_one]
  have hB_lip : HilbertOperator.of (complexMulOpULift.{u} zB) ∈ lipschitzClass.{u} L :=
    isSetLipschitz_complexMulOpULift_iff.mpr (le_of_eq hnB)
  have hnorm_eq : ‖z‖ = drsSubregRate γ L α θ :=
    norm_drs_imag_extremal_eq hγ hL_pos hα hL_lt hθ
  have hdrs1 : drsSetOp α θ (complexMulOpULift.{u} zA) (complexMulOpULift.{u} zB) =
      complexMulOpULift.{u} z := by
    rw [drsSetOp_complexMulOpULift h1A h1B]
  have hdrs2 : drsSetOp α θ (complexMulOpULift.{u} zB) (complexMulOpULift.{u} zA) =
      complexMulOpULift.{u} z := by
    rw [drsSetOp_complexMulOpULift h1B h1A, mul_comm uB uA]
  refine ⟨z, hnorm_eq, ?_, ?_⟩
  · exact ⟨_, inferInstance, inferInstance, inferInstance, _, _, ⟨hA_mono, hA_inv⟩,
      ⟨hB_mono, hB_lip⟩, by rw [hdrs1]⟩
  · exact ⟨_, inferInstance, inferInstance, inferInstance, _, _, ⟨hB_mono, hB_lip⟩,
      ⟨hA_mono, hA_inv⟩, by rw [hdrs2]⟩

/-- Tightness of `drsSubregRate`: for every `0 < γ`, `0 < L < 1 / γ`, `0 < α`, `θ ∈ Set.Ioo 0 1`,
and `R' < drsSubregRate γ L α θ`, the class
`drsClass α θ (monotoneClass ∩ classInv (lipschitzClass γ)) (monotoneClass ∩ lipschitzClass L)`
is not contained in `lipschitzClass R'`. -/
theorem drs_subreg_contraction_tight {γ L α θ R' : ℝ} (hγ : 0 < γ) (hL_pos : 0 < L)
    (hα : 0 < α) (hL_lt : L < 1 / γ) (hθ : θ ∈ Set.Ioo 0 1)
    (hR' : R' < drsSubregRate γ L α θ) :
    ¬ drsClass α θ (monotoneClass.{u} ∩ classInv (lipschitzClass.{u} γ))
        (monotoneClass.{u} ∩ lipschitzClass.{u} L) ⊆ lipschitzClass.{u} R' := by
  intro hsub
  obtain ⟨z, hz_norm, hz_mem, _⟩ := drs_tightness_witness.{u} hγ hL_pos hα hL_lt hθ
  have hle : ‖z‖ ≤ R' := isSetLipschitz_complexMulOpULift_iff.mp (hsub hz_mem)
  linarith

/-- Swapped tightness of `drsSubregRate`: for every `0 < γ`, `0 < L < 1 / γ`, `0 < α`,
`θ ∈ Set.Ioo 0 1`, and `R' < drsSubregRate γ L α θ`, the class
`drsClass α θ (monotoneClass ∩ lipschitzClass L) (monotoneClass ∩ classInv (lipschitzClass γ))`
is not contained in `lipschitzClass R'`. -/
theorem drs_subreg_contraction_swapped_tight {γ L α θ R' : ℝ} (hγ : 0 < γ) (hL_pos : 0 < L)
    (hα : 0 < α) (hL_lt : L < 1 / γ) (hθ : θ ∈ Set.Ioo 0 1)
    (hR' : R' < drsSubregRate γ L α θ) :
    ¬ drsClass α θ (monotoneClass.{u} ∩ lipschitzClass.{u} L)
        (monotoneClass.{u} ∩ classInv (lipschitzClass.{u} γ)) ⊆ lipschitzClass.{u} R' := by
  intro hsub
  obtain ⟨z, hz_norm, _, hz_mem⟩ := drs_tightness_witness.{u} hγ hL_pos hα hL_lt hθ
  have hle : ‖z‖ ≤ R' := isSetLipschitz_complexMulOpULift_iff.mp (hsub hz_mem)
  linarith

/-! #### Repaired Sharp Contraction Theorem (`α ≤ γ`) -/

private lemma classInv_lipschitzClass_isSRGFull {γ : ℝ} (hγ : 0 < γ) :
    IsSRGFull (classInv (lipschitzClass.{u} γ)) :=
  (isSRGFull_lipschitzClass hγ.le).classInv

private lemma isSRGFull_reflectedResolventClass {α : ℝ} (hα : α ≠ 0) {𝒜 : Set HilbertOperator.{u}}
    (h𝒜 : IsSRGFull 𝒜) : IsSRGFull (reflectedResolventClass α 𝒜) :=
  ((h𝒜.classResolvent hα).classSmul (by norm_num)).classShiftId (-1)

private lemma mem_finiteClassSRG_reflectedResolventClass_iff {α : ℝ} (hα : α ≠ 0)
    {𝒜 : Set HilbertOperator.{u}} {u : ℂ} :
    u ∈ finiteClassSRG (reflectedResolventClass α 𝒜) ↔
      ((u + 1 : ℂ) ≠ 0 ∧ ((2 / (u + 1) - 1) / (α : ℂ)) ∈ finiteClassSRG 𝒜) ∨
      (u = -1 ∧ OnePoint.infty ∈ classSRG 𝒜) := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  rw [reflectedResolventClass_def, finiteClassSRG_classShiftId, finiteClassSRG_classSmul h2,
    finiteClassSRG_def, classSRG_classResolvent hα]
  simp only [Set.mem_image, OnePoint.mem_finitePart_iff, OnePoint.mem_invSet_iff]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, hu⟩
    have hu_eq : w = (u + 1) / 2 := by
      have h1 : (-1 : ℂ) + (2 : ℝ) • w = u := by simpa using hu
      rw [Complex.real_smul] at h1; push_cast at h1
      linear_combination h1 / 2
    rw [hu_eq] at hw
    rcases eq_or_ne (u + 1) 0 with hu1 | hu1
    · right
      refine ⟨eq_neg_of_add_eq_zero_left hu1, ?_⟩
      simpa [hu1, OnePoint.extInv_zero, OnePoint.infty_mem_addComplexSet_iff,
        OnePoint.infty_mem_smulRealSet_iff] using hw
    · left
      refine ⟨hu1, ?_⟩
      have hw_ne : (u + 1) / 2 ≠ 0 := div_ne_zero hu1 (by norm_num)
      rw [OnePoint.extInv_coe_of_ne_zero hw_ne, OnePoint.coe_mem_addComplexSet_iff,
        OnePoint.coe_mem_smulRealSet_iff hα] at hw
      have heq : (α⁻¹ • (((u + 1) / 2)⁻¹ - 1) : ℂ) = (2 / (u + 1) - 1) / (α : ℂ) := by
        rw [Complex.real_smul]; push_cast
        have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
        field_simp [hαc, hu1]
      change (α⁻¹ • (((u + 1) / 2)⁻¹ - 1) : ℂ) ∈ OnePoint.finitePart (classSRG 𝒜) at hw
      rw [heq] at hw; exact hw
  · rintro (⟨hu1, hz⟩ | ⟨rfl, hinf⟩)
    · refine ⟨u + 1, ⟨(u + 1) / 2, ?_, ?_⟩, ?_⟩
      · have hw_ne : (u + 1) / 2 ≠ 0 := div_ne_zero hu1 (by norm_num)
        rw [OnePoint.extInv_coe_of_ne_zero hw_ne, OnePoint.coe_mem_addComplexSet_iff,
          OnePoint.coe_mem_smulRealSet_iff hα]
        have heq : (α⁻¹ • (((u + 1) / 2)⁻¹ - 1) : ℂ) = (2 / (u + 1) - 1) / (α : ℂ) := by
          rw [Complex.real_smul]; push_cast
          have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
          field_simp [hαc, hu1]
        change (α⁻¹ • (((u + 1) / 2)⁻¹ - 1) : ℂ) ∈ OnePoint.finitePart (classSRG 𝒜)
        rw [heq]; exact hz
      · rw [Complex.real_smul]; push_cast; ring
      · push_cast; ring
    · refine ⟨0, ⟨0, ?_, by simp⟩, by simp⟩
      simpa [OnePoint.extInv_zero, OnePoint.infty_mem_addComplexSet_iff,
        OnePoint.infty_mem_smulRealSet_iff] using hinf

private lemma drsRefl_re_div_alpha {α : ℝ} (hα : α ≠ 0) {u : ℂ} (hu1 : u + 1 ≠ 0) :
    ((2 / (u + 1) - 1) / (α : ℂ)).re = (1 - ‖u‖ ^ 2) / (α * ‖u + 1‖ ^ 2) := by
  have h1 : 2 / (u + 1) - 1 = (1 - u) / (u + 1) := by field_simp [hu1]; ring
  have hnsq : ‖u + 1‖ ^ 2 = Complex.normSq (u + 1) := (Complex.normSq_eq_norm_sq (u + 1)).symm
  have hsq1 := norm_sq_complex_eq' u
  have hsq2 := norm_sq_complex_eq' (u + 1)
  have hadd_re : (u + 1).re = u.re + 1 := by simp
  have hadd_im : (u + 1).im = u.im := by simp
  have hsub_re : (1 - u).re = 1 - u.re := by simp
  have hsub_im : (1 - u).im = -u.im := by simp
  have hpos : ‖u + 1‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu1)
  rw [h1, div_div, Complex.div_re]
  have hden_re : ((u + 1) * (α : ℂ)).re = (u.re + 1) * α := by simp
  have hden_im : ((u + 1) * (α : ℂ)).im = u.im * α := by simp
  have hden_nsq : Complex.normSq ((u + 1) * (α : ℂ)) = α ^ 2 * ‖u + 1‖ ^ 2 := by
    rw [Complex.normSq_mul, Complex.normSq_ofReal, ← hnsq]; ring
  rw [hsub_re, hsub_im, hden_re, hden_im, hden_nsq]
  rw [hadd_re, hadd_im] at hsq2
  field_simp [hpos, hα]
  rw [hsq1]; ring

private lemma norm_le_one_of_mem_drsRefl_mono {α : ℝ} (hα : 0 < α)
    {𝒜 : Set HilbertOperator.{u}} (h𝒜 : 𝒜 ⊆ monotoneClass.{u})
    {u : ℂ} (hu : u ∈ finiteClassSRG (reflectedResolventClass α 𝒜)) : ‖u‖ ≤ 1 := by
  have hu_mono : u ∈ finiteClassSRG (reflectedResolventClass α monotoneClass.{u}) := by
    rw [mem_finiteClassSRG_iff] at hu ⊢
    obtain ⟨T, hT, huT⟩ := hu
    rw [reflectedResolventClass_def, mem_classShiftId_iff] at hT
    obtain ⟨_, ⟨_, ⟨A, hA, rfl⟩, rfl⟩, rfl⟩ := hT
    exact ⟨_, ⟨_, ⟨_, ⟨A, h𝒜 hA, rfl⟩, rfl⟩, rfl⟩, huT⟩
  rw [mem_finiteClassSRG_reflectedResolventClass_iff hα.ne', finiteClassSRG_monotoneClass,
    classSRG_monotoneClass] at hu_mono
  rcases hu_mono with ⟨hu1, hz⟩ | ⟨rfl, _⟩
  · rw [Set.mem_ofPred_eq, drsRefl_re_div_alpha hα.ne' hu1] at hz
    have hden : 0 < α * ‖u + 1‖ ^ 2 := mul_pos hα (sq_pos_of_pos (norm_pos_iff.mpr hu1))
    have h1_le : ‖u‖ ^ 2 ≤ 1 := by
      have := (div_nonneg_iff.mp hz).resolve_right (fun ⟨_, h⟩ ↦ by linarith)
      linarith [this.1]
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h1_le)
  · norm_num

private lemma mem_finiteClassSRG_drsRefl_mono_inv_lip_iff {γ α : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    {u : ℂ} :
    u ∈ finiteClassSRG
        (reflectedResolventClass α (monotoneClass.{u} ∩ classInv (lipschitzClass.{u} γ))) ↔
      ‖u‖ ≤ 1 ∧ 2 * (1 + (α / γ) ^ 2) * u.re ≤ (1 - (α / γ) ^ 2) * (1 + ‖u‖ ^ 2) := by
  constructor
  · intro hu
    have hu_norm : ‖u‖ ≤ 1 := norm_le_one_of_mem_drsRefl_mono hα Set.inter_subset_left hu
    refine ⟨hu_norm, ?_⟩
    rw [mem_finiteClassSRG_reflectedResolventClass_iff hα.ne',
      finiteClassSRG_inter_of_isSRGFull isSRGFull_monotoneClass
        (classInv_lipschitzClass_isSRGFull hγ),
      finiteClassSRG_classInv_lipschitzClass_eq hγ,
      classSRG_inter_of_isSRGFull isSRGFull_monotoneClass
        (classInv_lipschitzClass_isSRGFull hγ)] at hu
    rcases hu with ⟨hu1, _, hinv⟩ | ⟨rfl, _⟩
    · rw [Set.mem_ofPred_eq] at hinv
      have hnum_sq : (1 / γ) ^ 2 ≤ ‖(2 / (u + 1) - 1) / (α : ℂ)‖ ^ 2 := hinv
      have h2_eq : 2 / (u + 1) - 1 = (1 - u) / (u + 1) := by field_simp [hu1]; ring
      rw [h2_eq, norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hα.le, div_pow,
        div_pow] at hnum_sq
      have h1u_sq : ‖1 - u‖ ^ 2 = 1 - 2 * u.re + ‖u‖ ^ 2 := by
        have h1 := norm_sq_complex_eq' (1 - u); have h2 := norm_sq_complex_eq' u
        simp at h1; linarith
      have hu1_sq : ‖u + 1‖ ^ 2 = 1 + 2 * u.re + ‖u‖ ^ 2 := by
        have h1 := norm_sq_complex_eq' (u + 1); have h2 := norm_sq_complex_eq' u
        simp at h1; linarith
      have hu1_pos : 0 < ‖u + 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu1)
      have hcross : (α / γ) ^ 2 * (1 + 2 * u.re + ‖u‖ ^ 2) ≤ 1 - 2 * u.re + ‖u‖ ^ 2 := by
        rw [← hu1_sq, ← h1u_sq]
        have h1 : (1 / γ) ^ 2 * α ^ 2 * ‖u + 1‖ ^ 2 ≤ ‖1 - u‖ ^ 2 := by
          have hnum' : (1 / γ) ^ 2 ≤ (‖1 - u‖ ^ 2 / ‖u + 1‖ ^ 2) / α ^ 2 := by
            simpa [div_pow] using hnum_sq
          have hstep : (1 / γ) ^ 2 * α ^ 2 ≤ ‖1 - u‖ ^ 2 / ‖u + 1‖ ^ 2 :=
            (le_div_iff₀ (by positivity : 0 < α ^ 2)).mp hnum'
          exact (le_div_iff₀ hu1_pos).mp hstep
        have h2 : (α / γ) ^ 2 = (1 / γ) ^ 2 * α ^ 2 := by ring
        rw [h2]; exact h1
      nlinarith
    · simp only [Complex.neg_re, Complex.one_re, norm_neg, norm_one, one_pow]; ring_nf
      linarith [sq_nonneg (α / γ)]
  · rintro ⟨hu_norm, hineq⟩
    rw [mem_finiteClassSRG_reflectedResolventClass_iff hα.ne',
      finiteClassSRG_inter_of_isSRGFull isSRGFull_monotoneClass
        (classInv_lipschitzClass_isSRGFull hγ),
      finiteClassSRG_monotoneClass, finiteClassSRG_classInv_lipschitzClass_eq hγ,
      classSRG_inter_of_isSRGFull isSRGFull_monotoneClass
        (classInv_lipschitzClass_isSRGFull hγ),
      classSRG_monotoneClass, classSRG_classInv_lipschitzClass_eq hγ]
    rcases eq_or_ne (u + 1) 0 with hu1 | hu1
    · right; exact ⟨eq_neg_of_add_eq_zero_left hu1, Or.inr rfl, Or.inr rfl⟩
    · left
      refine ⟨hu1, ?_, ?_⟩
      · rw [Set.mem_ofPred_eq, drsRefl_re_div_alpha hα.ne' hu1]
        exact div_nonneg (sub_nonneg.mpr (by nlinarith [norm_nonneg u]))
          (mul_nonneg hα.le (sq_nonneg _))
      · rw [Set.mem_ofPred_eq]
        have h2_eq : 2 / (u + 1) - 1 = (1 - u) / (u + 1) := by field_simp [hu1]; ring
        rw [h2_eq, norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hα.le, div_pow,
          div_pow]
        have h1u_sq : ‖1 - u‖ ^ 2 = 1 - 2 * u.re + ‖u‖ ^ 2 := by
          have h1 := norm_sq_complex_eq' (1 - u); have h2 := norm_sq_complex_eq' u
          simp at h1; linarith
        have hu1_sq : ‖u + 1‖ ^ 2 = 1 + 2 * u.re + ‖u‖ ^ 2 := by
          have h1 := norm_sq_complex_eq' (u + 1); have h2 := norm_sq_complex_eq' u
          simp at h1; linarith
        have hu1_pos : 0 < ‖u + 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu1)
        rw [le_div_iff₀ (by positivity : 0 < α ^ 2)]
        have hmul_le : (1 / γ) ^ 2 * α ^ 2 * ‖u + 1‖ ^ 2 ≤ ‖1 - u‖ ^ 2 := by
          rw [h1u_sq, hu1_sq]
          have h3 : (1 / γ) ^ 2 * α ^ 2 = (α / γ) ^ 2 := by ring
          rw [h3]; nlinarith
        have hstep : (1 / γ) ^ 2 * α ^ 2 ≤ ‖1 - u‖ ^ 2 / ‖u + 1‖ ^ 2 :=
          (le_div_iff₀ hu1_pos).mpr hmul_le
        simpa [div_pow] using hstep

private lemma mem_finiteClassSRG_drsRefl_mono_lip_iff {L α : ℝ} (hL : 0 < L) (hα : 0 < α)
    {v : ℂ} :
    v ∈ finiteClassSRG (reflectedResolventClass α (monotoneClass.{u} ∩ lipschitzClass.{u} L)) ↔
      ‖v‖ ≤ 1 ∧ (1 - (α * L) ^ 2) * (1 + ‖v‖ ^ 2) ≤ 2 * (1 + (α * L) ^ 2) * v.re := by
  constructor
  · intro hv
    have hv_norm : ‖v‖ ≤ 1 := norm_le_one_of_mem_drsRefl_mono hα Set.inter_subset_left hv
    refine ⟨hv_norm, ?_⟩
    rw [mem_finiteClassSRG_reflectedResolventClass_iff hα.ne',
      finiteClassSRG_inter_of_isSRGFull isSRGFull_monotoneClass (isSRGFull_lipschitzClass hL.le),
      finiteClassSRG_lipschitzClass hL.le,
      classSRG_inter_of_isSRGFull isSRGFull_monotoneClass (isSRGFull_lipschitzClass hL.le),
      classSRG_lipschitzClass hL.le] at hv
    rcases hv with ⟨hv1, _, hlip⟩ | ⟨rfl, _, hinf⟩
    · rw [Metric.mem_closedBall, dist_zero_right] at hlip
      have hnum_sq : ‖(2 / (v + 1) - 1) / (α : ℂ)‖ ^ 2 ≤ L ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) hlip 2
      have h2_eq : 2 / (v + 1) - 1 = (1 - v) / (v + 1) := by field_simp [hv1]; ring
      rw [h2_eq, norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hα.le, div_pow,
        div_pow] at hnum_sq
      have h1v_sq : ‖1 - v‖ ^ 2 = 1 - 2 * v.re + ‖v‖ ^ 2 := by
        have h1 := norm_sq_complex_eq' (1 - v); have h2 := norm_sq_complex_eq' v
        simp at h1; linarith
      have hv1_sq : ‖v + 1‖ ^ 2 = 1 + 2 * v.re + ‖v‖ ^ 2 := by
        have h1 := norm_sq_complex_eq' (v + 1); have h2 := norm_sq_complex_eq' v
        simp at h1; linarith
      have hv1_pos : 0 < ‖v + 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv1)
      have hcross : 1 - 2 * v.re + ‖v‖ ^ 2 ≤ (α * L) ^ 2 * (1 + 2 * v.re + ‖v‖ ^ 2) := by
        rw [← hv1_sq, ← h1v_sq]
        have h1 : ‖1 - v‖ ^ 2 ≤ α ^ 2 * L ^ 2 * ‖v + 1‖ ^ 2 := by
          rw [div_le_iff₀ (by positivity : 0 < α ^ 2), div_le_iff₀ hv1_pos] at hnum_sq
          nlinarith
        linarith [show α ^ 2 * L ^ 2 = (α * L) ^ 2 by ring]
      nlinarith
    · simp at hinf
  · rintro ⟨hv_norm, hineq⟩
    rw [mem_finiteClassSRG_reflectedResolventClass_iff hα.ne',
      finiteClassSRG_inter_of_isSRGFull isSRGFull_monotoneClass (isSRGFull_lipschitzClass hL.le),
      finiteClassSRG_monotoneClass, finiteClassSRG_lipschitzClass hL.le,
      classSRG_inter_of_isSRGFull isSRGFull_monotoneClass (isSRGFull_lipschitzClass hL.le)]
    have hv1 : v + 1 ≠ 0 := by
      intro h0
      have hv_eq : v = -1 := eq_neg_of_add_eq_zero_left h0
      rw [hv_eq] at hineq
      simp only [Complex.neg_re, Complex.one_re, norm_neg, norm_one, one_pow] at hineq
      linarith [sq_nonneg (α * L)]
    left
    refine ⟨hv1, ?_, ?_⟩
    · rw [Set.mem_ofPred_eq, drsRefl_re_div_alpha hα.ne' hv1]
      exact div_nonneg (sub_nonneg.mpr (by nlinarith [norm_nonneg v]))
        (mul_nonneg hα.le (sq_nonneg _))
    · rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖(2 / (v + 1) - 1) / (α : ℂ)‖ ^ 2 ≤ L ^ 2 := by
        have h2_eq : 2 / (v + 1) - 1 = (1 - v) / (v + 1) := by field_simp [hv1]; ring
        rw [h2_eq, norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hα.le, div_pow,
          div_pow]
        have h1v_sq : ‖1 - v‖ ^ 2 = 1 - 2 * v.re + ‖v‖ ^ 2 := by
          have h1 := norm_sq_complex_eq' (1 - v); have h2 := norm_sq_complex_eq' v
          simp at h1; linarith
        have hv1_sq : ‖v + 1‖ ^ 2 = 1 + 2 * v.re + ‖v‖ ^ 2 := by
          have h1 := norm_sq_complex_eq' (v + 1); have h2 := norm_sq_complex_eq' v
          simp at h1; linarith
        have hv1_pos : 0 < ‖v + 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv1)
        rw [div_le_iff₀ (by positivity : 0 < α ^ 2), div_le_iff₀ hv1_pos, h1v_sq, hv1_sq]
        nlinarith [show L ^ 2 * α ^ 2 = (α * L) ^ 2 by ring]
      exact (sq_le_sq₀ (norm_nonneg _) hL.le).mp hsq

private lemma hasLeftArcProperty_drsRefl_mono_inv_lip {γ α : ℝ} (hγ : 0 < γ) (hα : 0 < α) :
    HasLeftArcProperty
      (reflectedResolventClass α (monotoneClass.{u} ∩ classInv (lipschitzClass.{u} γ))) := by
  refine ⟨isSRGFull_reflectedResolventClass hα.ne'
      (isSRGFull_inter isSRGFull_monotoneClass (classInv_lipschitzClass_isSRGFull hγ)),
    fun z hz w hw ↦ ?_⟩
  rw [mem_finiteClassSRG_drsRefl_mono_inv_lip_iff hγ hα] at hz ⊢
  have hw_norm : ‖w‖ = ‖z‖ := Complex.norm_eq_of_mem_leftArc hw
  have hw_re : w.re ≤ z.re := Complex.re_le_of_mem_leftArc hw
  refine ⟨hw_norm.symm ▸ hz.1, ?_⟩
  rw [hw_norm]
  have hpos : 0 < 2 * (1 + (α / γ) ^ 2) := by positivity
  nlinarith [hz.2, mul_le_mul_of_nonneg_left hw_re hpos.le]

private lemma drsRefl_unit_pair_le {cA sA cB sB u_re u_im v_re v_im v_norm : ℝ}
    (hcA_nn : 0 ≤ cA) (hsA_pos : 0 < sA) (hcB_pos : 0 < cB) (hsB_pos : 0 < sB)
    (hcAsA : cA ^ 2 + sA ^ 2 = 1) (hcBsB : cB ^ 2 + sB ^ 2 = 1)
    (hu_pos : 0 < u_re) (hu_re_le : u_re ≤ cA) (hu_sq : u_re ^ 2 + u_im ^ 2 ≤ 1)
    (hv_pos : 0 < v_norm) (hv_norm_le : v_norm ≤ 1)
    (hv_sq : v_re ^ 2 + v_im ^ 2 = v_norm ^ 2)
    (hv_re_ge : cB * v_norm ≤ v_re) (hv_im_abs : |v_im| ≤ sB * v_norm)
    (hpos_det : 0 < sA * cB - cA * sB) :
    u_re * v_re - u_im * v_im ≤ cA * cB + sA * sB := by
  have h1_u : 0 ≤ 1 - u_re ^ 2 := by nlinarith [sq_nonneg u_im]
  let y1 : ℝ := Real.sqrt (1 - u_re ^ 2)
  let x2 : ℝ := v_re / v_norm
  let y2 : ℝ := |v_im| / v_norm
  have hy1_sq : u_re ^ 2 + y1 ^ 2 = 1 := by
    have h := Real.sq_sqrt h1_u
    change u_re ^ 2 + Real.sqrt (1 - u_re ^ 2) ^ 2 = 1
    rw [h]; ring
  have hy1_ge : sA ≤ y1 := by
    refine (sq_le_sq₀ hsA_pos.le (Real.sqrt_nonneg _)).mp ?_
    have h := Real.sq_sqrt h1_u
    change sA ^ 2 ≤ Real.sqrt (1 - u_re ^ 2) ^ 2
    rw [h]
    have hu_re_sq : u_re ^ 2 ≤ cA ^ 2 := pow_le_pow_left₀ hu_pos.le hu_re_le 2
    linarith [hcAsA]
  have hx2y2_sq : x2 ^ 2 + y2 ^ 2 = 1 := by
    change (v_re / v_norm) ^ 2 + (|v_im| / v_norm) ^ 2 = 1
    rw [div_pow, div_pow, sq_abs, ← add_div, hv_sq, div_self (pow_ne_zero 2 hv_pos.ne')]
  have hx2_ge : cB ≤ x2 := (le_div_iff₀ hv_pos).mpr hv_re_ge
  have hy2_le : y2 ≤ sB := (div_le_iff₀ hv_pos).mpr hv_im_abs
  have him_le_y1 : |u_im| ≤ y1 := by
    refine (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    have h := Real.sq_sqrt h1_u
    change |u_im| ^ 2 ≤ Real.sqrt (1 - u_re ^ 2) ^ 2
    rw [h, sq_abs]; exact le_sub_iff_add_le'.mpr hu_sq
  have huv_re1 : u_re * v_re - u_im * v_im ≤ v_norm * (u_re * x2 + y1 * y2) := by
    have hmul_x2 : u_re * v_re = v_norm * (u_re * x2) := by
      have hx2_eq : x2 * v_norm = v_re := div_mul_cancel₀ v_re hv_pos.ne'
      calc u_re * v_re = u_re * (x2 * v_norm) := by rw [hx2_eq]
        _ = v_norm * (u_re * x2) := by ring
    have hmul_y2 : -(u_im * v_im) ≤ v_norm * (y1 * y2) := by
      have h1 : -(u_im * v_im) ≤ |u_im| * |v_im| := by rw [← abs_mul]; exact neg_le_abs _
      have h2 : |u_im| * |v_im| ≤ y1 * |v_im| :=
        mul_le_mul_of_nonneg_right him_le_y1 (abs_nonneg _)
      have h3 : y1 * |v_im| = v_norm * (y1 * y2) := by
        have hy2_eq : y2 * v_norm = |v_im| := div_mul_cancel₀ |v_im| hv_pos.ne'
        calc y1 * |v_im| = y1 * (y2 * v_norm) := by rw [hy2_eq]
          _ = v_norm * (y1 * y2) := by ring
      exact h1.trans (h2.trans_eq h3)
    calc u_re * v_re - u_im * v_im
        = u_re * v_re + -(u_im * v_im) := sub_eq_add_neg _ _
      _ ≤ v_norm * (u_re * x2) + v_norm * (y1 * y2) := add_le_add hmul_x2.le hmul_y2
      _ = v_norm * (u_re * x2 + y1 * y2) := by ring
  have hdet_ge : sA * cB - cA * sB ≤ y1 * x2 - u_re * y2 := by
    have h1 : sA * cB ≤ y1 * x2 := mul_le_mul hy1_ge hx2_ge hcB_pos.le (Real.sqrt_nonneg _)
    have h2 : u_re * y2 ≤ cA * sB := mul_le_mul hu_re_le hy2_le (by positivity) hcA_nn
    linarith
  have hlag1 : (u_re * x2 + y1 * y2) ^ 2 = 1 - (y1 * x2 - u_re * y2) ^ 2 := by
    calc (u_re * x2 + y1 * y2) ^ 2
        = (u_re ^ 2 + y1 ^ 2) * (x2 ^ 2 + y2 ^ 2) - (y1 * x2 - u_re * y2) ^ 2 := by ring
      _ = 1 - (y1 * x2 - u_re * y2) ^ 2 := by rw [hy1_sq, hx2y2_sq, mul_one]
  have hlag2 : (cA * cB + sA * sB) ^ 2 = 1 - (sA * cB - cA * sB) ^ 2 := by
    calc (cA * cB + sA * sB) ^ 2
        = (cA ^ 2 + sA ^ 2) * (cB ^ 2 + sB ^ 2) - (sA * cB - cA * sB) ^ 2 := by ring
      _ = 1 - (sA * cB - cA * sB) ^ 2 := by rw [hcAsA, hcBsB, mul_one]
  have hdet_sq : (sA * cB - cA * sB) ^ 2 ≤ (y1 * x2 - u_re * y2) ^ 2 :=
    pow_le_pow_left₀ hpos_det.le hdet_ge 2
  have hcos_sq : (u_re * x2 + y1 * y2) ^ 2 ≤ (cA * cB + sA * sB) ^ 2 := by linarith [hlag1, hlag2]
  have hcos_nn : 0 ≤ u_re * x2 + y1 * y2 := by
    have hx2_nn : 0 ≤ x2 := le_trans hcB_pos.le hx2_ge
    have hy2_nn : 0 ≤ y2 := by positivity
    exact add_nonneg (mul_nonneg hu_pos.le hx2_nn) (mul_nonneg (Real.sqrt_nonneg _) hy2_nn)
  have hcos_le : u_re * x2 + y1 * y2 ≤ cA * cB + sA * sB := by
    have hrhs_nn : 0 ≤ cA * cB + sA * sB :=
      add_nonneg (mul_nonneg hcA_nn hcB_pos.le) (mul_nonneg hsA_pos.le hsB_pos.le)
    exact (sq_le_sq₀ hcos_nn hrhs_nn).mp hcos_sq
  calc u_re * v_re - u_im * v_im
      ≤ v_norm * (u_re * x2 + y1 * y2) := huv_re1
    _ ≤ 1 * (cA * cB + sA * sB) := mul_le_mul hv_norm_le hcos_le hcos_nn zero_le_one
    _ = cA * cB + sA * sB := one_mul _

private lemma drsRefl_finite_prod_re_le {a b : ℝ} (hb_pos : 0 < b) (hba : b < a) (ha1 : a ≤ 1)
    {u v : ℂ} (hu_norm : ‖u‖ ≤ 1) (hv_norm : ‖v‖ ≤ 1)
    (hu_ineq : 2 * (1 + a ^ 2) * u.re ≤ (1 - a ^ 2) * (1 + ‖u‖ ^ 2))
    (hv_ineq : (1 - b ^ 2) * (1 + ‖v‖ ^ 2) ≤ 2 * (1 + b ^ 2) * v.re) :
    (u * v).re ≤ 1 - 2 * (a - b) ^ 2 / ((1 + a ^ 2) * (1 + b ^ 2)) := by
  have ha_pos : 0 < a := hb_pos.trans hba
  let cA : ℝ := (1 - a ^ 2) / (1 + a ^ 2)
  let sA : ℝ := 2 * a / (1 + a ^ 2)
  let cB : ℝ := (1 - b ^ 2) / (1 + b ^ 2)
  let sB : ℝ := 2 * b / (1 + b ^ 2)
  have hb1 : b < 1 := hba.trans_le ha1
  have hcA_nn : 0 ≤ cA := div_nonneg (sub_nonneg.mpr (by nlinarith)) (by positivity)
  have hsA_pos : 0 < sA := div_pos (by linarith) (by positivity)
  have hcB_pos : 0 < cB := div_pos (sub_pos.mpr (by nlinarith)) (by positivity)
  have hsB_pos : 0 < sB := div_pos (by linarith) (by positivity)
  have hcAsA : cA ^ 2 + sA ^ 2 = 1 := by
    dsimp [cA, sA]; field_simp [(by positivity : 0 < 1 + a ^ 2).ne']; ring
  have hcBsB : cB ^ 2 + sB ^ 2 = 1 := by
    dsimp [cB, sB]; field_simp [(by positivity : 0 < 1 + b ^ 2).ne']; ring
  have htarget_eq : cA * cB + sA * sB = 1 - 2 * (a - b) ^ 2 / ((1 + a ^ 2) * (1 + b ^ 2)) := by
    dsimp [cA, sA, cB, sB]
    field_simp [(by positivity : 0 < 1 + a ^ 2).ne', (by positivity : 0 < 1 + b ^ 2).ne']
    ring
  rw [← htarget_eq]
  have hu_re_le : u.re ≤ cA := by
    dsimp [cA]; rw [le_div_iff₀ (by positivity)]
    have h1u : 1 + ‖u‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg u]
    have ha_nn : 0 ≤ 1 - a ^ 2 := sub_nonneg.mpr (by nlinarith)
    nlinarith
  have hv_re_ge : cB * ‖v‖ ≤ v.re := by
    dsimp [cB]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h2v : 2 * ‖v‖ ≤ 1 + ‖v‖ ^ 2 := by nlinarith [sq_nonneg (1 - ‖v‖)]
    have hb_pos' : 0 < 1 - b ^ 2 := sub_pos.mpr (by nlinarith)
    nlinarith
  have hv_re_nn : 0 ≤ v.re := (mul_nonneg hcB_pos.le (norm_nonneg v)).trans hv_re_ge
  have hv_im_abs : |v.im| ≤ sB * ‖v‖ := by
    refine (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hsB_pos.le (norm_nonneg _))).mp ?_
    have hv_sq := norm_sq_complex_eq' v
    have hre_sq : cB ^ 2 * ‖v‖ ^ 2 ≤ v.re ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hcB_pos.le (norm_nonneg v)) hv_re_ge 2
    rw [sq_abs, mul_pow]
    have hcs := congrArg (· * ‖v‖ ^ 2) hcBsB
    linarith
  have hu_im_abs : |u.im| ≤ 1 := (Complex.abs_im_le_norm u).trans hu_norm
  rcases le_or_gt u.re 0 with hu_le | hu_pos
  · have hmul_re : (u * v).re ≤ |u.im| * |v.im| := by
      rw [Complex.mul_re]
      have h1 : u.re * v.re ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hu_le hv_re_nn
      have h2 : - (u.im * v.im) ≤ |u.im| * |v.im| := by
        rw [← abs_mul]; exact neg_le_abs _
      linarith
    have h_sB : |u.im| * |v.im| ≤ sB := by
      calc |u.im| * |v.im| ≤ 1 * (sB * ‖v‖) :=
            mul_le_mul hu_im_abs hv_im_abs (abs_nonneg _) zero_le_one
        _ = sB * ‖v‖ := one_mul _
        _ ≤ sB * 1 := mul_le_mul_of_nonneg_left hv_norm hsB_pos.le
        _ = sB := mul_one _
    have hsB_le : sB ≤ cA * cB + sA * sB := by
      rw [← sub_nonneg]
      have hnum : (cA * cB + sA * sB) - sB =
          (1 - a) * ((1 - b) * (1 + b ^ 2) + (a - b) * (1 + 2 * b - b ^ 2)) /
            ((1 + a ^ 2) * (1 + b ^ 2)) := by
        dsimp [cA, sA, cB, sB]
        field_simp [(by positivity : 0 < 1 + a ^ 2).ne', (by positivity : 0 < 1 + b ^ 2).ne']
        ring
      rw [hnum]
      have hpoly : 0 ≤ 1 + 2 * b - b ^ 2 := by nlinarith
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr ha1)
        (add_nonneg (mul_nonneg (sub_nonneg.mpr hb1.le) (by positivity))
          (mul_nonneg (sub_nonneg.mpr hba.le) hpoly))) (by positivity)
    linarith
  · rcases eq_or_lt_of_le (norm_nonneg v) with hv0 | hv_pos
    · have hvz : v = 0 := norm_eq_zero.mp hv0.symm
      rw [hvz, mul_zero, Complex.zero_re]
      exact add_nonneg (mul_nonneg hcA_nn hcB_pos.le) (mul_nonneg hsA_pos.le hsB_pos.le)
    · have hu_sq : u.re ^ 2 + u.im ^ 2 ≤ 1 := by
        have h := norm_sq_complex_eq' u
        have h1 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
        linarith
      have hpos_det : 0 < sA * cB - cA * sB := by
        have hca : cA * sB = ((1 - a ^ 2) * (2 * b)) / ((1 + a ^ 2) * (1 + b ^ 2)) := by
          dsimp only [cA, sB]; rw [div_mul_div_comm]
        have hsa : sA * cB = ((2 * a) * (1 - b ^ 2)) / ((1 + a ^ 2) * (1 + b ^ 2)) := by
          dsimp only [sA, cB]; rw [div_mul_div_comm]
        rw [hsa, hca, ← sub_div, show 2 * a * (1 - b ^ 2) - (1 - a ^ 2) * (2 * b) =
            2 * (a - b) * (1 + a * b) by ring]
        exact div_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hba)) (by positivity))
          (by positivity)
      rw [Complex.mul_re]
      exact drsRefl_unit_pair_le hcA_nn hsA_pos hcB_pos hsB_pos hcAsA hcBsB hu_pos hu_re_le hu_sq
        hv_pos hv_norm (norm_sq_complex_eq' v).symm hv_re_ge hv_im_abs hpos_det

private lemma drs_contraction_classSRG_aux {γ L α θ : ℝ} (hγ : 0 < γ) (hL_pos : 0 < L)
    (hα : 0 < α) (hαγ : α ≤ γ) (hL_lt : L < 1 / γ) (hθ : θ ∈ Set.Ioo 0 1) :
    classSRG (drsClass α θ (monotoneClass.{u} ∩ classInv (lipschitzClass.{u} γ))
      (monotoneClass.{u} ∩ lipschitzClass.{u} L)) ⊆
      classSRG (lipschitzClass.{u} (drsSubregRate γ L α θ)) ∧
    classSRG (drsClass α θ (monotoneClass.{u} ∩ lipschitzClass.{u} L)
      (monotoneClass.{u} ∩ classInv (lipschitzClass.{u} γ))) ⊆
      classSRG (lipschitzClass.{u} (drsSubregRate γ L α θ)) := by
  let 𝒜₁ : Set HilbertOperator.{u} := monotoneClass.{u} ∩ classInv (lipschitzClass.{u} γ)
  let ℬ₁ : Set HilbertOperator.{u} := monotoneClass.{u} ∩ lipschitzClass.{u} L
  let ℛA : Set HilbertOperator.{u} := reflectedResolventClass α 𝒜₁
  let ℛB : Set HilbertOperator.{u} := reflectedResolventClass α ℬ₁
  have h𝒜₁_full : IsSRGFull 𝒜₁ :=
    isSRGFull_inter isSRGFull_monotoneClass (classInv_lipschitzClass_isSRGFull hγ)
  have hℬ₁_full : IsSRGFull ℬ₁ :=
    isSRGFull_inter isSRGFull_monotoneClass (isSRGFull_lipschitzClass hL_pos.le)
  have hℛA_full : IsSRGFull ℛA := isSRGFull_reflectedResolventClass hα.ne' h𝒜₁_full
  have hℛB_full : IsSRGFull ℛB := isSRGFull_reflectedResolventClass hα.ne' hℬ₁_full
  have infty_not_mem_refl_of_mono : ∀ 𝒞 : Set HilbertOperator.{u},
      𝒞 ⊆ monotoneClass.{u} → OnePoint.infty ∉ classSRG (reflectedResolventClass α 𝒞) := by
    intro 𝒞 h𝒞 hinf
    have hsub : reflectedResolventClass α 𝒞 ⊆ reflectedResolventClass α monotoneClass.{u} := by
      rintro X ⟨Y, ⟨Z, ⟨W, hW, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨W, h𝒞 hW, rfl⟩, rfl⟩, rfl⟩
    have hmem := classSRG_mono hsub hinf
    rw [classSRG_reflectedResolventClass_monotoneClass hα] at hmem
    rcases hmem with ⟨c, _, hc⟩
    exact OnePoint.coe_ne_infty c hc
  have hinfℛA : OnePoint.infty ∉ classSRG ℛA :=
    infty_not_mem_refl_of_mono 𝒜₁ Set.inter_subset_left
  have hinfℛB : OnePoint.infty ∉ classSRG ℛB :=
    infty_not_mem_refl_of_mono ℬ₁ Set.inter_subset_left
  have hneℛA : (classSRG ℛA).Nonempty := by
    refine ⟨((-1 : ℝ) : ℂ), ?_⟩
    change ((-1 : ℝ) : ℂ) ∈ finiteClassSRG ℛA
    rw [mem_finiteClassSRG_drsRefl_mono_inv_lip_iff hγ hα]
    norm_num; linarith [sq_nonneg (α / γ)]
  have hneℛB : (classSRG ℛB).Nonempty := by
    refine ⟨(1 : ℂ), ?_⟩
    change (1 : ℂ) ∈ finiteClassSRG ℛB
    rw [mem_finiteClassSRG_drsRefl_mono_lip_iff hL_pos hα]
    norm_num; linarith [sq_nonneg (α * L)]
  have hℛA_arc : HasArcProperty ℛA :=
    (hasLeftArcProperty_drsRefl_mono_inv_lip hγ hα).hasArcProperty
  have hcomp_srg :
      classSRG (classComp ℛA ℛB) =
        ((↑) : ℂ → OnePoint ℂ) '' (finiteClassSRG ℛA * finiteClassSRG ℛB) :=
    classSRG_classComp_eq hℛA_full hℛB_full hneℛA hneℛB hinfℛA hinfℛB (Or.inl hℛA_arc)
  have hcomp_comm : classSRG (classComp ℛA ℛB) = classSRG (classComp ℛB ℛA) :=
    classSRG_classComp_comm hℛA_full hℛB_full hneℛA hneℛB hinfℛA hinfℛB (Or.inl hℛA_arc)
  have hR_pos := (drsSubregRate_pos_and_lt_one hγ hL_pos hα hL_lt hθ).1
  have hsub_fin : ∀ z ∈ finiteClassSRG ℛA * finiteClassSRG ℛB,
      (1 - (θ : ℂ)) + (θ : ℂ) * z ∈ Metric.closedBall (0 : ℂ) (drsSubregRate γ L α θ) := by
    rintro _ ⟨u, hu, v, hv, rfl⟩
    rw [mem_finiteClassSRG_drsRefl_mono_inv_lip_iff hγ hα] at hu
    rw [mem_finiteClassSRG_drsRefl_mono_lip_iff hL_pos hα] at hv
    have hb_pos : 0 < α * L := mul_pos hα hL_pos
    have hba : α * L < α / γ := by
      calc α * L < α * (1 / γ) := mul_lt_mul_of_pos_left hL_lt hα
        _ = α / γ := by ring
    have ha1 : α / γ ≤ 1 := (div_le_one hγ).mpr hαγ
    have hre := drsRefl_finite_prod_re_le hb_pos hba ha1 hu.1 hv.1 hu.2 hv.2
    have huv_norm : ‖u * v‖ ≤ 1 := by
      rw [norm_mul]; exact (mul_le_mul hu.1 hv.1 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hnorm_sq : ‖(1 - (θ : ℂ)) + (θ : ℂ) * (u * v)‖ ^ 2 ≤ drsSubregRate γ L α θ ^ 2 := by
      have h1 : ‖(1 - (θ : ℂ)) + (θ : ℂ) * (u * v)‖ ^ 2 =
          (1 - θ) ^ 2 + 2 * θ * (1 - θ) * (u * v).re + θ ^ 2 * ‖u * v‖ ^ 2 := by
        have h := norm_sq_complex_eq' ((1 - (θ : ℂ)) + (θ : ℂ) * (u * v))
        have hre : ((1 - (θ : ℂ)) + (θ : ℂ) * (u * v)).re = (1 - θ) + θ * (u * v).re := by
          simp [Complex.mul_re]
        have him : ((1 - (θ : ℂ)) + (θ : ℂ) * (u * v)).im = θ * (u * v).im := by
          simp [Complex.mul_im]
        rw [h, hre, him, norm_sq_complex_eq' (u * v)]; ring
      rw [h1, drsSubregRate_sq hγ hL_pos hα hL_lt hθ,
        ← drsSubregRate_radicand_eq hγ.ne' hα.ne']
      have hth_nn : 0 ≤ 2 * θ * (1 - θ) := by nlinarith [hθ.1, hθ.2]
      have hth2_nn : 0 ≤ θ ^ 2 := sq_nonneg _
      have huv_sq : ‖u * v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (u * v)]
      nlinarith
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (sq_le_sq₀ (norm_nonneg _) hR_pos.le).mp hnorm_sq
  have hmain : classSRG (drsClass α θ 𝒜₁ ℬ₁) ⊆
      classSRG (lipschitzClass.{u} (drsSubregRate γ L α θ)) := by
    rw [drsClass_eq, classSRG_classShiftId, classSRG_classSmul hθ.1.ne', hcomp_srg,
      classSRG_lipschitzClass hR_pos.le]
    rintro z ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
    change (((1 - θ : ℝ) : ℂ) + (θ • w : ℂ) : OnePoint ℂ) ∈ _
    rw [Complex.real_smul]
    exact ⟨_, hsub_fin w hw, by push_cast; rfl⟩
  have hswapped : classSRG (drsClass α θ ℬ₁ 𝒜₁) = classSRG (drsClass α θ 𝒜₁ ℬ₁) := by
    rw [drsClass_eq, drsClass_eq, classSRG_classShiftId, classSRG_classShiftId,
      classSRG_classSmul hθ.1.ne', classSRG_classSmul hθ.1.ne', hcomp_comm]
  exact ⟨hmain, hswapped.symm ▸ hmain⟩

/-- Sharp Douglas–Rachford contraction bound when `α ≤ γ`: for `0 < γ`, `0 < L < 1 / γ`,
`0 < α`, `α ≤ γ`, and `θ ∈ Set.Ioo 0 1`,
`drsClass α θ (monotoneClass ∩ classInv (lipschitzClass γ)) (monotoneClass ∩ lipschitzClass L)`
is contained in `lipschitzClass (drsSubregRate γ L α θ)`. -/
theorem drs_subreg_contraction_subset_of_le {γ L α θ : ℝ} (hγ : 0 < γ) (hL_pos : 0 < L)
    (hα : 0 < α) (hαγ : α ≤ γ) (hL_lt : L < 1 / γ) (hθ : θ ∈ Set.Ioo 0 1) :
    drsClass α θ (monotoneClass.{u} ∩ classInv (lipschitzClass.{u} γ))
      (monotoneClass.{u} ∩ lipschitzClass.{u} L) ⊆
      lipschitzClass.{u} (drsSubregRate γ L α θ) := by
  have hR_pos := (drsSubregRate_pos_and_lt_one hγ hL_pos hα hL_lt hθ).1
  have hsrg := (drs_contraction_classSRG_aux.{u} hγ hL_pos hα hαγ hL_lt hθ).1
  intro T hT
  exact (isSRGFull_lipschitzClass hR_pos.le T).mpr ((srg_subset_classSRG hT).trans hsrg)

/-- Swapped sharp Douglas–Rachford contraction bound when `α ≤ γ`: for `0 < γ`, `0 < L < 1 / γ`,
`0 < α`, `α ≤ γ`, and `θ ∈ Set.Ioo 0 1`,
`drsClass α θ (monotoneClass ∩ lipschitzClass L) (monotoneClass ∩ classInv (lipschitzClass γ))`
is contained in `lipschitzClass (drsSubregRate γ L α θ)`. -/
theorem drs_subreg_contraction_swapped_subset_of_le {γ L α θ : ℝ} (hγ : 0 < γ) (hL_pos : 0 < L)
    (hα : 0 < α) (hαγ : α ≤ γ) (hL_lt : L < 1 / γ) (hθ : θ ∈ Set.Ioo 0 1) :
    drsClass α θ (monotoneClass.{u} ∩ lipschitzClass.{u} L)
      (monotoneClass.{u} ∩ classInv (lipschitzClass.{u} γ)) ⊆
      lipschitzClass.{u} (drsSubregRate γ L α θ) := by
  have hR_pos := (drsSubregRate_pos_and_lt_one hγ hL_pos hα hL_lt hθ).1
  have hsrg := (drs_contraction_classSRG_aux.{u} hγ hL_pos hα hαγ hL_lt hθ).2
  intro T hT
  exact (isSRGFull_lipschitzClass hR_pos.le T).mpr ((srg_subset_classSRG hT).trans hsrg)

end Papers.arxiv_1902_09788
