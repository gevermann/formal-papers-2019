module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vishesh Jain, "Quantitative invertibility of random matrices: a combinatorial perspective",
arXiv:1908.11255v3 (2021-09-03), https://arxiv.org/abs/1908.11255, published in Discrete Analysis
2021:10 (doi:10.19086/da.27994, published 2021-09-06). Original paper copyright (c) 2019-2021
Vishesh Jain, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.GroupTheory.Perm.Fin
public import PaperLib.Probability.Concentration.MatrixBernstein.HoeffdingComparison

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.Perm
import PaperLib.Probability.Concentration.UniformSubset

/-!
# Concentration for Linear Forms on the Symmetric Group

Sub-Gaussian concentration inequalities for linear forms
`π ↦ ∑ j : Fin n, v (π j) * y j` on the symmetric group `Equiv.Perm (Fin n)` with respect to the
uniform distribution, proved directly via an inductive Maurey-type martingale moment generating
function bound using `Equiv.Perm.decomposeFin'` and `ProbabilityTheory.finset_exp_mul_sub_mean_le`.

## Main declarations

* `permLinearForm`, `permLinearForm_def`,
  `permLinearForm_symm`
* `permLinearFormMean`, `permLinearFormMean_def`,
  `permLinearFormMean_eq`, `norm_permLinearFormMean_le`
* `permLinearForm_re_mgf_le`
* `perm_linearForm_concentration_complex_sixteen`,
  `perm_linearForm_concentration_complex`,
  `perm_linearForm_concentration_complex_uniform`
* `perm_linearForm_concentration`,
  `perm_linearForm_concentration_uniform`
* `perm_linearForm_tail_le_sixteen`,
  `perm_linearForm_tail_le`,
  `perm_linearForm_swapped_tail_le`,
  `perm_linearForm_tail_le_uniform`

## Source correspondence

* `main.tex` (`arXiv:1908.11255v3`):
  - Lemma 4.2: `perm_linearForm_concentration`,
    `perm_linearForm_concentration_uniform` (and complex generalizations
    `perm_linearForm_concentration_complex`,
    `perm_linearForm_concentration_complex_uniform`).
  - Lemma 4.4: `perm_linearForm_tail_le`,
    `perm_linearForm_swapped_tail_le`,
    `perm_linearForm_tail_le_uniform`.

-/

public section

noncomputable section

open Finset MeasureTheory

namespace Papers.arxiv_1908_11255

open ProbabilityTheory

/-! ### 1. Permutation Linear Forms and Uniform Means -/

/-- The complex linear form `π ↦ ∑ j : Fin n, v (π j) * y j` on the symmetric group
`Equiv.Perm (Fin n)`. -/
def permLinearForm {n : ℕ} (v y : Fin n → ℂ) (π : Equiv.Perm (Fin n)) : ℂ :=
  ∑ j : Fin n, v (π j) * y j

/-- Definitional unfolding of `permLinearForm`. -/
lemma permLinearForm_def {n : ℕ} (v y : Fin n → ℂ) (π : Equiv.Perm (Fin n)) :
    permLinearForm v y π = ∑ j : Fin n, v (π j) * y j := by
  rfl

/-- The uniform average of `permLinearForm v y` over `Equiv.Perm (Fin n)`. -/
def permLinearFormMean {n : ℕ} (v y : Fin n → ℂ) : ℂ :=
  (∑ π : Equiv.Perm (Fin n), permLinearForm v y π) / (Nat.factorial n : ℂ)

/-- Definitional unfolding of `permLinearFormMean`. -/
lemma permLinearFormMean_def {n : ℕ} (v y : Fin n → ℂ) :
    permLinearFormMean v y =
      (∑ π : Equiv.Perm (Fin n), permLinearForm v y π) / (Nat.factorial n : ℂ) := by
  rfl

/-- Reindexing a permutation linear form by `π⁻¹` swaps the roles of `v` and `y`. -/
lemma permLinearForm_symm {n : ℕ} (v y : Fin n → ℂ) (π : Equiv.Perm (Fin n)) :
    ∑ j : Fin n, v j * y (π j) = permLinearForm v y π⁻¹ := by
  rw [permLinearForm_def]
  calc
    ∑ j : Fin n, v j * y (π j)
        = ∑ j : Fin n, v (π⁻¹ (π j)) * y (π j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp
    _ = ∑ i : Fin n, v (π⁻¹ i) * y i :=
          Equiv.sum_comp π (fun i ↦ v (π⁻¹ i) * y i)

private lemma permLinearForm_smul_left {n : ℕ} (c : ℂ) (v y : Fin n → ℂ)
    (π : Equiv.Perm (Fin n)) :
    permLinearForm (c • v) y π = c * permLinearForm v y π := by
  simp only [permLinearForm_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

private lemma permLinearForm_smul_right {n : ℕ} (c : ℂ) (v y : Fin n → ℂ)
    (π : Equiv.Perm (Fin n)) :
    permLinearForm v (c • y) π = c * permLinearForm v y π := by
  simp only [permLinearForm_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma permLinearFormMean_smul_left {n : ℕ} (c : ℂ) (v y : Fin n → ℂ) :
    permLinearFormMean (c • v) y = c * permLinearFormMean v y := by
  simp only [permLinearFormMean_def, permLinearForm_smul_left, ← Finset.mul_sum, mul_div_assoc]

private lemma permLinearFormMean_smul_right {n : ℕ} (c : ℂ) (v y : Fin n → ℂ) :
    permLinearFormMean v (c • y) = c * permLinearFormMean v y := by
  simp only [permLinearFormMean_def, permLinearForm_smul_right, ← Finset.mul_sum, mul_div_assoc]

private lemma sum_perm_apply_eq {n : ℕ} (hn : 1 ≤ n) (v : Fin n → ℂ) (j : Fin n) :
    ∑ π : Equiv.Perm (Fin n), v (π j) = ((n - 1).factorial : ℂ) * ∑ i : Fin n, v i := by
  classical
  have h1 : ∀ i : Fin n,
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π j = i).card = (n - 1).factorial := by
    intro i
    have hbij : (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π j = i).card =
        (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π j = j).card := by
      refine Finset.card_bij (fun π _ ↦ Equiv.swap i j * π) ?_ ?_ ?_
      · intro π hπ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
        simp [Equiv.Perm.mul_apply, hπ]
      · intro π₁ _ π₂ _ h
        exact mul_left_cancel h
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        refine ⟨Equiv.swap i j * σ, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simp [Equiv.Perm.mul_apply, hσ]
        · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
    rw [hbij]
    have htot : ∑ i' : Fin n,
        (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π j = i').card = n.factorial := by
      have hcard := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
        (t := (Finset.univ : Finset (Fin n))) (f := fun π ↦ π j) (fun _ _ ↦ Finset.mem_univ _)
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hcard
      exact hcard.symm
    have hsame : ∀ i' : Fin n,
        (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π j = i').card =
          (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π j = j).card := by
      intro i'
      refine Finset.card_bij (fun π _ ↦ Equiv.swap i' j * π) ?_ ?_ ?_
      · intro π hπ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
        simp [Equiv.Perm.mul_apply, hπ]
      · intro π₁ _ π₂ _ h
        exact mul_left_cancel h
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        refine ⟨Equiv.swap i' j * σ, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simp [Equiv.Perm.mul_apply, hσ]
        · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
    rw [Finset.sum_congr rfl (fun i' _ ↦ hsame i'), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at htot
    have hfac : n.factorial = n * (n - 1).factorial := by
      cases n with
      | zero => omega
      | succ k => simp [Nat.factorial_succ]
    rw [hfac] at htot
    exact Nat.eq_of_mul_eq_mul_left (by omega) htot
  calc
    ∑ π : Equiv.Perm (Fin n), v (π j)
        = ∑ i : Fin n, ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ π j = i),
            v (π j) := by
          exact (Finset.sum_fiberwise_of_maps_to
            (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
            (t := (Finset.univ : Finset (Fin n))) (g := fun π ↦ π j)
            (fun _ _ ↦ Finset.mem_univ _) (fun π ↦ v (π j))).symm
    _ = ∑ i : Fin n, ((n - 1).factorial : ℂ) * v i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_congr rfl (fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2])]
          rw [Finset.sum_const, nsmul_eq_mul, h1 i]
    _ = ((n - 1).factorial : ℂ) * ∑ i : Fin n, v i := by
          rw [← Finset.mul_sum]

/-- For `1 ≤ n`, the uniform mean of `permLinearForm v y` over `Equiv.Perm (Fin n)` equals
`((∑ i, v i) * (∑ j, y j)) / n`. -/
lemma permLinearFormMean_eq {n : ℕ} (hn : 1 ≤ n) (v y : Fin n → ℂ) :
    permLinearFormMean v y = ((∑ i : Fin n, v i) * (∑ j : Fin n, y j)) / (n : ℂ) := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac_ne : ((n - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac : (n.factorial : ℂ) = (n : ℂ) * ((n - 1).factorial : ℂ) := by
    cases n with
    | zero => omega
    | succ k => simp [Nat.factorial_succ]
  rw [permLinearFormMean_def]
  have hsum : ∑ π : Equiv.Perm (Fin n), permLinearForm v y π =
      ((n - 1).factorial : ℂ) * ((∑ i : Fin n, v i) * (∑ j : Fin n, y j)) := by
    simp only [permLinearForm_def]
    rw [Finset.sum_comm]
    calc
      ∑ j : Fin n, ∑ π : Equiv.Perm (Fin n), v (π j) * y j
          = ∑ j : Fin n, (∑ π : Equiv.Perm (Fin n), v (π j)) * y j := by
            refine Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
      _ = ∑ j : Fin n, (((n - 1).factorial : ℂ) * ∑ i : Fin n, v i) * y j := by
            refine Finset.sum_congr rfl fun j _ ↦ by rw [sum_perm_apply_eq hn v j]
      _ = ((n - 1).factorial : ℂ) * ((∑ i : Fin n, v i) * (∑ j : Fin n, y j)) := by
            rw [← Finset.mul_sum, mul_assoc]
  rw [hsum, hfac]
  field_simp [hn_ne, hfac_ne]

/-- The uniform mean satisfies `‖permLinearFormMean v y‖ ≤ ‖v‖ * ‖∑ j, y j‖`, where `‖v‖` is the
`ℓ∞` norm on `Fin n → ℂ`. -/
lemma norm_permLinearFormMean_le {n : ℕ} (v y : Fin n → ℂ) :
    ‖permLinearFormMean v y‖ ≤ ‖v‖ * ‖∑ j : Fin n, y j‖ := by
  by_cases hn : n = 0
  · subst hn
    simp [permLinearFormMean_def, permLinearForm_def]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    rw [permLinearFormMean_eq hn1, norm_div, norm_mul, Complex.norm_natCast]
    have hsum_v : ‖∑ i : Fin n, v i‖ ≤ (n : ℝ) * ‖v‖ := by
      calc
        ‖∑ i : Fin n, v i‖ ≤ ∑ i : Fin n, ‖v i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin n, ‖v‖ := Finset.sum_le_sum fun i _ ↦ norm_le_pi_norm v i
        _ = (n : ℝ) * ‖v‖ := by simp
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hn_pos]
    calc
      ‖∑ i : Fin n, v i‖ * ‖∑ j : Fin n, y j‖
          ≤ ((n : ℝ) * ‖v‖) * ‖∑ j : Fin n, y j‖ :=
            mul_le_mul_of_nonneg_right hsum_v (norm_nonneg _)
      _ = ‖v‖ * ‖∑ j : Fin n, y j‖ * (n : ℝ) := by ring

private lemma permLinearFormMean_re {n : ℕ} (v y : Fin n → ℂ) :
    (permLinearFormMean v y).re =
      (∑ π : Equiv.Perm (Fin n), (permLinearForm v y π).re) / (Nat.factorial n : ℝ) := by
  rw [permLinearFormMean_def, ← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.re_sum]

/-! ### 2. Inductive Maurey Martingale MGF Bound on `Equiv.Perm (Fin n)` -/

private lemma permLinearForm_decomposeFin'Symm {n : ℕ} (v y : Fin (n + 2) → ℂ)
    (u : Fin (n + 2)) (σ : Equiv.Perm (Fin (n + 1))) :
    permLinearForm v y (Equiv.Perm.decomposeFin'Symm u σ) =
      v u * y 0 + permLinearForm (fun i ↦ v (u.succAbove i)) (fun j ↦ y j.succ) σ := by
  rw [permLinearForm_def, Fin.sum_univ_succ, permLinearForm_def]
  simp only [Equiv.Perm.decomposeFin'Symm_zero, Equiv.Perm.decomposeFin'Symm_succ]

private lemma permLinearForm_re_mgf_step {n : ℕ}
    (ih : ∀ (v' y' : Fin (n + 1) → ℂ), (∀ i, ‖v' i‖ ≤ 1) → ∀ lam : ℝ,
      (∑ σ : Equiv.Perm (Fin (n + 1)),
          Real.exp (lam * ((permLinearForm v' y' σ).re - (permLinearFormMean v' y').re))) /
        ((n + 1).factorial : ℝ) ≤
        Real.exp (2 * lam ^ 2 * ∑ j : Fin (n + 1), ‖y' j‖ ^ 2))
    (v y : Fin (n + 2) → ℂ) (hv : ∀ i, ‖v i‖ ≤ 1) (hy0 : ∀ j, ‖y j‖ ≤ ‖y 0‖) (lam : ℝ) :
    (∑ π : Equiv.Perm (Fin (n + 2)),
        Real.exp (lam * ((permLinearForm v y π).re - (permLinearFormMean v y).re))) /
      ((n + 2).factorial : ℝ) ≤
      Real.exp (2 * lam ^ 2 * ∑ j : Fin (n + 2), ‖y j‖ ^ 2) := by
  let v_u : Fin (n + 2) → Fin (n + 1) → ℂ := fun u i ↦ v (u.succAbove i)
  let y' : Fin (n + 1) → ℂ := fun j ↦ y j.succ
  let M : Fin (n + 2) → ℝ := fun u ↦ (v u * y 0).re + (permLinearFormMean (v_u u) y').re
  let μ : ℝ := (permLinearFormMean v y).re
  have hfac_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hn2_pos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
  have hfac_split : (((n + 2).factorial : ℕ) : ℝ) = (n + 2 : ℝ) * ((n + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hsum_decomp : ∀ f : Equiv.Perm (Fin (n + 2)) → ℝ,
      ∑ π : Equiv.Perm (Fin (n + 2)), f π =
        ∑ u : Fin (n + 2), ∑ σ : Equiv.Perm (Fin (n + 1)),
          f (Equiv.Perm.decomposeFin'Symm u σ) := by
    intro f
    rw [← Equiv.sum_comp Equiv.Perm.decomposeFin'.symm f, Fintype.sum_prod_type]
    rfl
  have hμ_eq : μ = (∑ u : Fin (n + 2), M u) / (n + 2 : ℝ) := by
    change (permLinearFormMean v y).re = _
    rw [permLinearFormMean_re, hsum_decomp, hfac_split, mul_comm (n + 2 : ℝ), ← div_div]
    congr 1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hinner_sum :
        ∑ σ : Equiv.Perm (Fin (n + 1)),
            (permLinearForm v y (Equiv.Perm.decomposeFin'Symm u σ)).re =
          ((n + 1).factorial : ℝ) * (v u * y 0).re +
            ∑ σ : Equiv.Perm (Fin (n + 1)), (permLinearForm (v_u u) y' σ).re := by
      calc
        ∑ σ : Equiv.Perm (Fin (n + 1)),
            (permLinearForm v y (Equiv.Perm.decomposeFin'Symm u σ)).re
            = ∑ σ : Equiv.Perm (Fin (n + 1)),
                ((v u * y 0).re + (permLinearForm (v_u u) y' σ).re) := by
              refine Finset.sum_congr rfl fun σ _ ↦ ?_
              rw [permLinearForm_decomposeFin'Symm, Complex.add_re]
        _ = ∑ _σ : Equiv.Perm (Fin (n + 1)), (v u * y 0).re +
              ∑ σ : Equiv.Perm (Fin (n + 1)), (permLinearForm (v_u u) y' σ).re :=
            Finset.sum_add_distrib
        _ = ((n + 1).factorial : ℝ) * (v u * y 0).re +
              ∑ σ : Equiv.Perm (Fin (n + 1)), (permLinearForm (v_u u) y' σ).re := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul]
    rw [hinner_sum, add_div, mul_div_cancel_left₀ _ hfac_pos.ne', ← permLinearFormMean_re]
  have hosc : ∀ u ∈ (Finset.univ : Finset (Fin (n + 2))),
      ∀ u' ∈ (Finset.univ : Finset (Fin (n + 2))), |M u - M u'| ≤ 4 * ‖y 0‖ := by
    intro u _ u' _
    let S : ℂ := ∑ i : Fin (n + 2), v i
    let Ybar : ℂ := (∑ j : Fin (n + 1), y' j) / ((n + 1 : ℕ) : ℂ)
    have hsum_vu : ∀ w : Fin (n + 2), ∑ i : Fin (n + 1), v_u w i = S - v w := by
      intro w
      have hinsert := Fin.sum_univ_succAbove (fun i : Fin (n + 2) ↦ v i) w
      change ∑ i : Fin (n + 1), v (w.succAbove i) = S - v w
      exact eq_sub_of_add_eq' hinsert.symm
    have hM_expr : ∀ w : Fin (n + 2),
        M w = (v w * (y 0 - Ybar)).re + (S * Ybar).re := by
      intro w
      dsimp only [M]
      rw [permLinearFormMean_eq (Nat.succ_pos n), hsum_vu w, mul_div_assoc]
      change (v w * y 0).re + ((S - v w) * Ybar).re = (v w * (y 0 - Ybar)).re + (S * Ybar).re
      have halg : v w * y 0 + (S - v w) * Ybar = v w * (y 0 - Ybar) + S * Ybar := by ring
      simpa only [Complex.add_re] using congrArg Complex.re halg
    rw [hM_expr u, hM_expr u']
    have hdiff : ((v u * (y 0 - Ybar)).re + (S * Ybar).re) -
        ((v u' * (y 0 - Ybar)).re + (S * Ybar).re) = ((v u - v u') * (y 0 - Ybar)).re := by
      have halg : (v u - v u') * (y 0 - Ybar) = v u * (y 0 - Ybar) - v u' * (y 0 - Ybar) := by
        ring
      rw [halg, Complex.sub_re]
      ring
    rw [hdiff]
    have hv_diff : ‖v u - v u'‖ ≤ 2 := by
      calc
        ‖v u - v u'‖ ≤ ‖v u‖ + ‖v u'‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (hv u) (hv u')
        _ = 2 := by norm_num
    have hYbar_le : ‖Ybar‖ ≤ ‖y 0‖ := by
      dsimp only [Ybar]
      rw [norm_div, Complex.norm_natCast]
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_iff₀ hn1_pos]
      calc
        ‖∑ j : Fin (n + 1), y' j‖ ≤ ∑ j : Fin (n + 1), ‖y' j‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin (n + 1), ‖y 0‖ := Finset.sum_le_sum fun j _ ↦ hy0 j.succ
        _ = ‖y 0‖ * ((n + 1 : ℕ) : ℝ) := by simp [mul_comm]
    have hy_diff : ‖y 0 - Ybar‖ ≤ 2 * ‖y 0‖ := by
      calc
        ‖y 0 - Ybar‖ ≤ ‖y 0‖ + ‖Ybar‖ := norm_sub_le _ _
        _ ≤ ‖y 0‖ + ‖y 0‖ := add_le_add le_rfl hYbar_le
        _ = 2 * ‖y 0‖ := by ring
    calc
      |((v u - v u') * (y 0 - Ybar)).re|
          ≤ ‖(v u - v u') * (y 0 - Ybar)‖ := Complex.abs_re_le_norm _
      _ = ‖v u - v u'‖ * ‖y 0 - Ybar‖ := norm_mul _ _
      _ ≤ 2 * (2 * ‖y 0‖) :=
          mul_le_mul hv_diff hy_diff (norm_nonneg _) (by positivity)
      _ = 4 * ‖y 0‖ := by ring
  have hinner : ∀ u : Fin (n + 2),
      (∑ σ : Equiv.Perm (Fin (n + 1)),
          Real.exp (lam * ((permLinearForm v y (Equiv.Perm.decomposeFin'Symm u σ)).re - μ))) /
        ((n + 1).factorial : ℝ) ≤
        Real.exp (lam * (M u - μ)) * Real.exp (2 * lam ^ 2 * ∑ j : Fin (n + 1), ‖y' j‖ ^ 2) := by
    intro u
    have hsplit : ∀ σ : Equiv.Perm (Fin (n + 1)),
        Real.exp (lam * ((permLinearForm v y (Equiv.Perm.decomposeFin'Symm u σ)).re - μ)) =
          Real.exp (lam * (M u - μ)) *
            Real.exp (lam * ((permLinearForm (v_u u) y' σ).re -
              (permLinearFormMean (v_u u) y').re)) := by
      intro σ
      rw [← Real.exp_add]
      congr 1
      rw [permLinearForm_decomposeFin'Symm, Complex.add_re]
      dsimp only [M]
      ring
    simp_rw [hsplit, ← Finset.mul_sum, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (ih (v_u u) y' (fun i ↦ hv (u.succAbove i)) lam) (Real.exp_pos _).le
  have houter :
      (∑ u : Fin (n + 2), Real.exp (lam * (M u - μ))) / (n + 2 : ℝ) ≤
        Real.exp (2 * lam ^ 2 * ‖y 0‖ ^ 2) := by
    have hcard : (#(Finset.univ : Finset (Fin (n + 2))) : ℝ) = (n + 2 : ℝ) := by
      simp
    have hhoeff := finset_exp_mul_sub_mean_le
      (T := (Finset.univ : Finset (Fin (n + 2)))) Finset.univ_nonempty
      (c := 4 * ‖y 0‖) (by positivity) hosc lam
    rw [hcard, ← hμ_eq] at hhoeff
    refine hhoeff.trans (Real.exp_le_exp.mpr ?_)
    ring_nf
    exact le_rfl
  calc
    (∑ π : Equiv.Perm (Fin (n + 2)),
        Real.exp (lam * ((permLinearForm v y π).re - μ))) / ((n + 2).factorial : ℝ)
        = (∑ u : Fin (n + 2),
            (∑ σ : Equiv.Perm (Fin (n + 1)),
              Real.exp (lam * ((permLinearForm v y (Equiv.Perm.decomposeFin'Symm u σ)).re - μ))) /
              ((n + 1).factorial : ℝ)) / (n + 2 : ℝ) := by
          rw [hsum_decomp, hfac_split, mul_comm (n + 2 : ℝ), ← div_div, Finset.sum_div]
    _ ≤ (∑ u : Fin (n + 2),
          Real.exp (lam * (M u - μ)) *
            Real.exp (2 * lam ^ 2 * ∑ j : Fin (n + 1), ‖y' j‖ ^ 2)) / (n + 2 : ℝ) := by
          exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ ↦ hinner u) hn2_pos.le
    _ = ((∑ u : Fin (n + 2), Real.exp (lam * (M u - μ))) / (n + 2 : ℝ)) *
          Real.exp (2 * lam ^ 2 * ∑ j : Fin (n + 1), ‖y' j‖ ^ 2) := by
          rw [← Finset.sum_mul, div_mul_eq_mul_div]
    _ ≤ Real.exp (2 * lam ^ 2 * ‖y 0‖ ^ 2) *
          Real.exp (2 * lam ^ 2 * ∑ j : Fin (n + 1), ‖y' j‖ ^ 2) := by
          exact mul_le_mul_of_nonneg_right houter (Real.exp_pos _).le
    _ = Real.exp (2 * lam ^ 2 * ∑ j : Fin (n + 2), ‖y j‖ ^ 2) := by
          rw [← Real.exp_add]
          congr 1
          have hsum_y : ∑ j : Fin (n + 2), ‖y j‖ ^ 2 =
              ‖y 0‖ ^ 2 + ∑ j : Fin (n + 1), ‖y' j‖ ^ 2 :=
            Fin.sum_univ_succ (fun j : Fin (n + 2) ↦ ‖y j‖ ^ 2)
          rw [hsum_y]
          ring

/-- **Sub-Gaussian MGF bound for permutation linear forms**: for every `n : ℕ`, vectors
`v y : Fin n → ℂ` with `∀ i, ‖v i‖ ≤ 1`, and `lam : ℝ`, the centered real-part exponential average
over `Equiv.Perm (Fin n)` is bounded by `exp (2 * lam ^ 2 * ∑ j, ‖y j‖ ^ 2)`. -/
theorem permLinearForm_re_mgf_le : ∀ {n : ℕ} (v y : Fin n → ℂ), (∀ i, ‖v i‖ ≤ 1) → ∀ lam : ℝ,
    (∑ π : Equiv.Perm (Fin n),
        Real.exp (lam * ((permLinearForm v y π).re - (permLinearFormMean v y).re))) /
      (Nat.factorial n : ℝ) ≤
      Real.exp (2 * lam ^ 2 * ∑ j : Fin n, ‖y j‖ ^ 2)
  | 0, v, y, _, lam => by
    simp [permLinearFormMean_def, permLinearForm_def]
  | 1, v, y, _, lam => by
    have h1 : ∀ π : Equiv.Perm (Fin 1), π = 1 := fun π ↦ Subsingleton.elim π 1
    have hmean : (permLinearFormMean v y).re = (permLinearForm v y 1).re := by
      rw [permLinearFormMean_re, Finset.sum_eq_single (1 : Equiv.Perm (Fin 1))]
      · simp
      · intro π _ hne; exact absurd (h1 π) hne
      · intro h; exact absurd (Finset.mem_univ 1) h
    have hsum : ∑ π : Equiv.Perm (Fin 1),
        Real.exp (lam * ((permLinearForm v y π).re - (permLinearFormMean v y).re)) = 1 := by
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 1))]
      · rw [hmean, sub_self, mul_zero, Real.exp_zero]
      · intro π _ hne; exact absurd (h1 π) hne
      · intro h; exact absurd (Finset.mem_univ 1) h
    rw [hsum, Nat.factorial_one, Nat.cast_one, div_one, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by positivity)
  | n + 2, v, y, hv, lam => by
    have ih := fun v' y' hv' lam' ↦ permLinearForm_re_mgf_le (n := n + 1) v' y' hv' lam'
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (n + 2)))
      (fun j ↦ ‖y j‖) Finset.univ_nonempty
    let τ : Equiv.Perm (Fin (n + 2)) := Equiv.swap 0 j₀
    let y₁ : Fin (n + 2) → ℂ := fun j ↦ y (τ j)
    have hy₁_max : ∀ j, ‖y₁ j‖ ≤ ‖y₁ 0‖ := fun j ↦ by
      dsimp only [y₁, τ]
      simpa [Equiv.swap_apply_left] using hj₀ (Equiv.swap 0 j₀ j) (Finset.mem_univ _)
    have hcomp : ∀ π : Equiv.Perm (Fin (n + 2)),
        permLinearForm v y₁ π = permLinearForm v y (π * τ) := by
      intro π
      rw [permLinearForm_def, permLinearForm_def]
      calc
        ∑ j : Fin (n + 2), v (π j) * y₁ j
            = ∑ j : Fin (n + 2), v ((π * τ) (τ j)) * y (τ j) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [y₁, Equiv.Perm.mul_apply, τ, Equiv.swap_apply_self]
        _ = ∑ j : Fin (n + 2), v ((π * τ) j) * y j :=
              Equiv.sum_comp τ (fun j ↦ v ((π * τ) j) * y j)
    have hmean_eq : permLinearFormMean v y₁ = permLinearFormMean v y := by
      rw [permLinearFormMean_def, permLinearFormMean_def]
      congr 1
      simp_rw [hcomp]
      exact Equiv.sum_comp (Equiv.mulRight τ) (fun π ↦ permLinearForm v y π)
    have hsum_eq :
        ∑ π : Equiv.Perm (Fin (n + 2)),
          Real.exp (lam * ((permLinearForm v y₁ π).re - (permLinearFormMean v y₁).re)) =
        ∑ π : Equiv.Perm (Fin (n + 2)),
          Real.exp (lam * ((permLinearForm v y π).re - (permLinearFormMean v y).re)) := by
      simp_rw [hcomp, hmean_eq]
      exact Equiv.sum_comp (Equiv.mulRight τ)
        (fun π ↦ Real.exp (lam * ((permLinearForm v y π).re - (permLinearFormMean v y).re)))
    have hnorm_eq : ∑ j : Fin (n + 2), ‖y₁ j‖ ^ 2 = ∑ j : Fin (n + 2), ‖y j‖ ^ 2 :=
      Equiv.sum_comp τ (fun j ↦ ‖y j‖ ^ 2)
    rw [← hsum_eq, ← hnorm_eq]
    exact permLinearForm_re_mgf_step ih v y₁ hv hy₁_max lam

/-! ### 3. Tail Bounds via Chernoff Optimization and Real/Imaginary Splitting -/

private lemma permLinearForm_re_upper_tail {n : ℕ} (v y : Fin n → ℂ)
    (hv : ∀ i, ‖v i‖ ≤ 1) (hy : y ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (#(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        t ≤ (permLinearForm v y π).re - (permLinearFormMean v y).re) : ℝ) /
      (Nat.factorial n : ℝ) ≤
      Real.exp (-t ^ 2 / (8 * ∑ j : Fin n, ‖y j‖ ^ 2)) := by
  classical
  set S : ℝ := ∑ j : Fin n, ‖y j‖ ^ 2
  have hS_pos : 0 < S := by
    obtain ⟨j₀, hj₀⟩ : ∃ j : Fin n, y j ≠ 0 := by
      by_contra h
      push Not at h
      exact hy (funext h)
    have hterm : 0 < ‖y j₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hj₀)
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖y j‖) (Finset.mem_univ j₀))
  set lam : ℝ := t / (4 * S)
  have hlam : 0 ≤ lam := div_nonneg ht (by positivity)
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  let A : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun π ↦ t ≤ (permLinearForm v y π).re - (permLinearFormMean v y).re
  have hmarkov : (#A : ℝ) * Real.exp (lam * t) ≤
      ∑ π : Equiv.Perm (Fin n),
        Real.exp (lam * ((permLinearForm v y π).re - (permLinearFormMean v y).re)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact (Finset.sum_le_sum fun π hπ ↦ Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hπ).2 hlam)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ (Real.exp_pos _).le)
  have hmgf := permLinearForm_re_mgf_le v y hv lam
  have hdiv : (#A : ℝ) / (Nat.factorial n : ℝ) ≤
      Real.exp (2 * lam ^ 2 * S - lam * t) := by
    rw [Real.exp_sub, div_le_iff₀ hfac_pos]
    have hmul : (#A : ℝ) * Real.exp (lam * t) ≤
        Real.exp (2 * lam ^ 2 * S) * (Nat.factorial n : ℝ) :=
      hmarkov.trans ((div_le_iff₀ hfac_pos).mp hmgf)
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos _)]
    exact hmul
  refine hdiv.trans (Real.exp_le_exp.mpr ?_)
  have hne : S ≠ 0 := hS_pos.ne'
  dsimp only [lam]
  field_simp [hne]
  linarith

private lemma permLinearForm_re_abs_tail {n : ℕ} (v y : Fin n → ℂ)
    (hv : ∀ i, ‖v i‖ ≤ 1) (hy : y ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (#(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        t ≤ |(permLinearForm v y π).re - (permLinearFormMean v y).re|) : ℝ) /
      (Nat.factorial n : ℝ) ≤
      2 * Real.exp (-t ^ 2 / (8 * ∑ j : Fin n, ‖y j‖ ^ 2)) := by
  classical
  let Apos : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun π ↦ t ≤ (permLinearForm v y π).re - (permLinearFormMean v y).re
  let Aneg : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun π ↦ t ≤ (permLinearForm (-v) y π).re - (permLinearFormMean (-v) y).re
  let Aabs : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun π ↦ t ≤ |(permLinearForm v y π).re - (permLinearFormMean v y).re|
  have hneg_v : ∀ i, ‖(-v) i‖ ≤ 1 := fun i ↦ by simpa using hv i
  have hneg_form : ∀ π : Equiv.Perm (Fin n),
      (permLinearForm (-v) y π).re - (permLinearFormMean (-v) y).re =
        -((permLinearForm v y π).re - (permLinearFormMean v y).re) := by
    intro π
    have h1 : permLinearForm (-v) y π = -permLinearForm v y π := by
      simpa using permLinearForm_smul_left (-1 : ℂ) v y π
    have h2 : permLinearFormMean (-v) y = -permLinearFormMean v y := by
      simpa using permLinearFormMean_smul_left (-1 : ℂ) v y
    rw [h1, h2, Complex.neg_re, Complex.neg_re]
    ring
  have hsub : Aabs ⊆ Apos ∪ Aneg := by
    intro π hπ
    rw [Finset.mem_union]
    have h := (Finset.mem_filter.mp hπ).2
    rw [le_abs] at h
    rcases h with h1 | h2
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      rw [hneg_form]
      exact h2
  have hcard : (#Aabs : ℝ) ≤ (#Apos : ℝ) + (#Aneg : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le Apos Aneg)
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  calc
    (#Aabs : ℝ) / (Nat.factorial n : ℝ)
        ≤ ((#Apos : ℝ) + (#Aneg : ℝ)) / (Nat.factorial n : ℝ) :=
          div_le_div_of_nonneg_right hcard hfac_pos.le
    _ = (#Apos : ℝ) / (Nat.factorial n : ℝ) + (#Aneg : ℝ) / (Nat.factorial n : ℝ) :=
          add_div _ _ _
    _ ≤ Real.exp (-t ^ 2 / (8 * ∑ j : Fin n, ‖y j‖ ^ 2)) +
          Real.exp (-t ^ 2 / (8 * ∑ j : Fin n, ‖y j‖ ^ 2)) :=
          add_le_add (permLinearForm_re_upper_tail v y hv hy ht)
            (permLinearForm_re_upper_tail (-v) y hneg_v hy ht)
    _ = 2 * Real.exp (-t ^ 2 / (8 * ∑ j : Fin n, ‖y j‖ ^ 2)) := by ring

/-- **Complex permutation concentration (sharp constant `16`)**: for any `v y : Fin n → ℂ` with
`∀ i, ‖v i‖ ≤ 1`, `y ≠ 0`, and `0 ≤ t`, the fraction of permutations `π : Equiv.Perm (Fin n)` with
`‖permLinearForm v y π - permLinearFormMean v y‖ ≥ t` is at most
`4 * exp (-t ^ 2 / (16 * ∑ j, ‖y j‖ ^ 2))`. -/
theorem perm_linearForm_concentration_complex_sixteen {n : ℕ} (v y : Fin n → ℂ)
    (hv : ∀ i, ‖v i‖ ≤ 1) (hy : y ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (#(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        t ≤ ‖permLinearForm v y π - permLinearFormMean v y‖) : ℝ) / (Nat.factorial n : ℝ) ≤
      4 * Real.exp (-t ^ 2 / (16 * ∑ j : Fin n, ‖y j‖ ^ 2)) := by
  classical
  set s : ℝ := t / Real.sqrt 2
  have hs : 0 ≤ s := div_nonneg ht (Real.sqrt_nonneg 2)
  let yIm : Fin n → ℂ := (-Complex.I) • y
  have hyIm_ne : yIm ≠ 0 := by
    intro h
    apply hy
    ext j
    have hj := congrFun h j
    simp only [yIm, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero, neg_eq_zero,
      Complex.I_ne_zero, false_or] at hj
    exact hj
  have hyIm_norm : ∑ j : Fin n, ‖yIm j‖ ^ 2 = ∑ j : Fin n, ‖y j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [yIm]
  have him_eq : ∀ π : Equiv.Perm (Fin n),
      (permLinearForm v yIm π).re - (permLinearFormMean v yIm).re =
        (permLinearForm v y π - permLinearFormMean v y).im := by
    intro π
    rw [permLinearForm_smul_right, permLinearFormMean_smul_right]
    simp [Complex.mul_re, Complex.sub_im]
  let A : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun π ↦ t ≤ ‖permLinearForm v y π - permLinearFormMean v y‖
  let Are : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun π ↦ s ≤ |(permLinearForm v y π).re - (permLinearFormMean v y).re|
  let Aim : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun π ↦ s ≤ |(permLinearForm v yIm π).re - (permLinearFormMean v yIm).re|
  have hsub : A ⊆ Are ∪ Aim := by
    intro π hπ
    rw [Finset.mem_union]
    set z : ℂ := permLinearForm v y π - permLinearFormMean v y
    have hz : t ≤ ‖z‖ := (Finset.mem_filter.mp hπ).2
    by_contra hnot
    push Not at hnot
    have hre_lt : |z.re| < s := by
      have h1 : π ∉ Are := hnot.1
      simp only [Are, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at h1
      simpa [z, Complex.sub_re] using h1
    have him_lt : |z.im| < s := by
      have h2 : π ∉ Aim := hnot.2
      simp only [Aim, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at h2
      simpa [z, him_eq π] using h2
    have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hre_sq : z.re ^ 2 < s ^ 2 := by
      have := mul_self_lt_mul_self (abs_nonneg z.re) hre_lt
      simpa [sq, sq_abs] using this
    have him_sq : z.im ^ 2 < s ^ 2 := by
      have := mul_self_lt_mul_self (abs_nonneg z.im) him_lt
      simpa [sq, sq_abs] using this
    have hs_sq : s ^ 2 = t ^ 2 / 2 := by
      dsimp only [s]
      rw [div_pow, Real.sq_sqrt (by norm_num)]
    have htz : t ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith
    linarith
  have hcard : (#A : ℝ) ≤ (#Are : ℝ) + (#Aim : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le Are Aim)
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hexp_eq : -s ^ 2 / (8 * ∑ j : Fin n, ‖y j‖ ^ 2) =
      -t ^ 2 / (16 * ∑ j : Fin n, ‖y j‖ ^ 2) := by
    have hs_sq : s ^ 2 = t ^ 2 / 2 := by
      dsimp only [s]
      rw [div_pow, Real.sq_sqrt (by norm_num)]
    rw [hs_sq]
    ring
  calc
    (#A : ℝ) / (Nat.factorial n : ℝ)
        ≤ ((#Are : ℝ) + (#Aim : ℝ)) / (Nat.factorial n : ℝ) :=
          div_le_div_of_nonneg_right hcard hfac_pos.le
    _ = (#Are : ℝ) / (Nat.factorial n : ℝ) + (#Aim : ℝ) / (Nat.factorial n : ℝ) :=
          add_div _ _ _
    _ ≤ 2 * Real.exp (-s ^ 2 / (8 * ∑ j : Fin n, ‖y j‖ ^ 2)) +
          2 * Real.exp (-s ^ 2 / (8 * ∑ j : Fin n, ‖yIm j‖ ^ 2)) :=
          add_le_add (permLinearForm_re_abs_tail v y hv hy hs)
            (permLinearForm_re_abs_tail v yIm hv hyIm_ne hs)
    _ = 4 * Real.exp (-t ^ 2 / (16 * ∑ j : Fin n, ‖y j‖ ^ 2)) := by
          rw [hyIm_norm, hexp_eq]
          ring

private lemma exp_div_sixteen_le_exp_div_128 {t S : ℝ} (hS : 0 ≤ S) :
    Real.exp (-t ^ 2 / (16 * S)) ≤ Real.exp (-t ^ 2 / (128 * S)) := by
  refine Real.exp_le_exp.mpr ?_
  rcases hS.eq_or_lt with rfl | hS_pos
  · simp
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    nlinarith

/-- **Complex permutation concentration (constant `128`)**: for any `v y : Fin n → ℂ` with
`∀ i, ‖v i‖ ≤ 1`, `y ≠ 0`, and `0 ≤ t`, the fraction of permutations `π : Equiv.Perm (Fin n)` with
`‖permLinearForm v y π - permLinearFormMean v y‖ ≥ t` is at most
`4 * exp (-t ^ 2 / (128 * ∑ j, ‖y j‖ ^ 2))`. -/
theorem perm_linearForm_concentration_complex {n : ℕ} (v y : Fin n → ℂ)
    (hv : ∀ i, ‖v i‖ ≤ 1) (hy : y ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (#(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        t ≤ ‖permLinearForm v y π - permLinearFormMean v y‖) : ℝ) / (Nat.factorial n : ℝ) ≤
      4 * Real.exp (-t ^ 2 / (128 * ∑ j : Fin n, ‖y j‖ ^ 2)) :=
  (perm_linearForm_concentration_complex_sixteen v y hv hy ht).trans
    (mul_le_mul_of_nonneg_left
      (exp_div_sixteen_le_exp_div_128 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (by norm_num))

/-- Uniform-measure form of complex permutation concentration: for any uniform random permutation
`π : Ω → Equiv.Perm (Fin n)` under `μ`, complex vectors `v y : Fin n → ℂ` with `∀ i, ‖v i‖ ≤ 1`
and `y ≠ 0`, and `0 ≤ t`,
`μ.real {ω | t ≤ ‖permLinearForm v y (π ω) - ∫ ω', permLinearForm v y (π ω') ∂μ‖}` is at most
`4 * exp (-t ^ 2 / (128 * ∑ j, ‖y j‖ ^ 2))`. -/
theorem perm_linearForm_concentration_complex_uniform
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} {π : Ω → Equiv.Perm (Fin n)}
    (hπ : IsUniformFintype π μ) (v y : Fin n → ℂ) (hv : ∀ i, ‖v i‖ ≤ 1) (hy : y ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖permLinearForm v y (π ω) - ∫ ω', permLinearForm v y (π ω') ∂μ‖} ≤
      4 * Real.exp (-t ^ 2 / (128 * ∑ j : Fin n, ‖y j‖ ^ 2)) := by
  classical
  have hint : ∫ ω', permLinearForm v y (π ω') ∂μ = permLinearFormMean v y := by
    rw [hπ.integral_comp (permLinearForm v y), Fintype.card_perm, Fintype.card_fin,
      permLinearFormMean_def, Complex.real_smul, div_eq_inv_mul]
    simp
  simp_rw [hint]
  let S : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun σ ↦ t ≤ ‖permLinearForm v y σ - permLinearFormMean v y‖
  have hset : {ω | t ≤ ‖permLinearForm v y (π ω) - permLinearFormMean v y‖} =
      π ⁻¹' (S : Set (Equiv.Perm (Fin n))) := by
    ext ω
    simp [S]
  rw [hset, hπ.measureReal_preimage_finset S, Fintype.card_perm, Fintype.card_fin]
  exact perm_linearForm_concentration_complex v y hv hy ht

/-! ### 4. Concentration for Real Bounded Weights and Uncentered Tail Bounds -/

/-- **Permutation concentration for real weights in `[-1, 1]`** (counting form): for any nonzero
`y : Fin n → ℂ`, `v : Fin n → ℝ` with `∀ i, v i ∈ Set.Icc (-1) 1`, and `0 < t`, the fraction of
permutations `π : Equiv.Perm (Fin n)` where
`‖permLinearForm (fun i ↦ (v i : ℂ)) y π - permLinearFormMean (fun i ↦ (v i : ℂ)) y‖ ≥ t`
is at most `4 * exp (-t ^ 2 / (128 * ∑ j, ‖y j‖ ^ 2))`. -/
theorem perm_linearForm_concentration {n : ℕ} (v : Fin n → ℝ) (y : Fin n → ℂ)
    (hv : ∀ i, v i ∈ Set.Icc (-1 : ℝ) 1) (hy : y ≠ 0) {t : ℝ} (ht : 0 < t) :
    (#(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        t ≤ ‖permLinearForm (fun i ↦ (v i : ℂ)) y π -
          permLinearFormMean (fun i ↦ (v i : ℂ)) y‖) : ℝ) / (Nat.factorial n : ℝ) ≤
      4 * Real.exp (-t ^ 2 / (128 * ∑ j : Fin n, ‖y j‖ ^ 2)) := by
  refine perm_linearForm_concentration_complex (fun i ↦ (v i : ℂ)) y ?_ hy ht.le
  intro i
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  exact hv i

/-- **Permutation concentration for real weights in `[-1, 1]`** (uniform-measure form): for any
uniform random permutation `π : Ω → Equiv.Perm (Fin n)` under `μ`, nonzero `y : Fin n → ℂ`,
`v : Fin n → ℝ` with `∀ i, v i ∈ Set.Icc (-1) 1`, and `0 < t`,
`μ.real {ω | t ≤ ‖permLinearForm (fun i ↦ (v i : ℂ)) y (π ω) - ∫ ω', ... ∂μ‖}` is at most
`4 * exp (-t ^ 2 / (128 * ∑ j, ‖y j‖ ^ 2))`. -/
theorem perm_linearForm_concentration_uniform
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} {π : Ω → Equiv.Perm (Fin n)}
    (hπ : IsUniformFintype π μ) (v : Fin n → ℝ) (y : Fin n → ℂ)
    (hv : ∀ i, v i ∈ Set.Icc (-1 : ℝ) 1) (hy : y ≠ 0) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ ‖permLinearForm (fun i ↦ (v i : ℂ)) y (π ω) -
        ∫ ω', permLinearForm (fun i ↦ (v i : ℂ)) y (π ω') ∂μ‖} ≤
      4 * Real.exp (-t ^ 2 / (128 * ∑ j : Fin n, ‖y j‖ ^ 2)) := by
  refine perm_linearForm_concentration_complex_uniform hπ (fun i ↦ (v i : ℂ)) y ?_ hy ht.le
  intro i
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  exact hv i

/-- **Uncentered permutation tail bound (sharp constant `16`)**: for nonzero complex vectors
`v w : Fin n → ℂ` and `t ≥ ‖∑ j, w j‖`, the fraction of permutations `π : Equiv.Perm (Fin n)` with
`‖permLinearForm v w π‖ ≥ 2 * t * ‖v‖` is at most
`4 * exp (-t ^ 2 / (16 * ∑ j, ‖w j‖ ^ 2))`. -/
theorem perm_linearForm_tail_le_sixteen {n : ℕ} (v w : Fin n → ℂ)
    (hv : v ≠ 0) (hw : w ≠ 0) {t : ℝ} (ht : ‖∑ j : Fin n, w j‖ ≤ t) :
    (#(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        2 * t * ‖v‖ ≤ ‖permLinearForm v w π‖) : ℝ) / (Nat.factorial n : ℝ) ≤
      4 * Real.exp (-t ^ 2 / (16 * ∑ j : Fin n, ‖w j‖ ^ 2)) := by
  classical
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have ht_nonneg : 0 ≤ t := (norm_nonneg _).trans ht
  let v' : Fin n → ℂ := ((‖v‖ : ℂ)⁻¹) • v
  have hv'_norm : ∀ i, ‖v' i‖ ≤ 1 := fun i ↦ by
    dsimp only [v']
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg
      hv_pos.le, inv_mul_le_iff₀ hv_pos, mul_one]
    exact norm_le_pi_norm v i
  have hmean_le : ‖permLinearFormMean v w‖ ≤ t * ‖v‖ := by
    calc
      ‖permLinearFormMean v w‖ ≤ ‖v‖ * ‖∑ j : Fin n, w j‖ := norm_permLinearFormMean_le v w
      _ ≤ ‖v‖ * t := mul_le_mul_of_nonneg_left ht hv_pos.le
      _ = t * ‖v‖ := mul_comm _ _
  have hsub :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ 2 * t * ‖v‖ ≤ ‖permLinearForm v w π‖) ⊆
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        t ≤ ‖permLinearForm v' w π - permLinearFormMean v' w‖) := by
    intro π hπ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hnorm : 2 * t * ‖v‖ ≤ ‖permLinearForm v w π‖ := (Finset.mem_filter.mp hπ).2
    have htri : t * ‖v‖ ≤ ‖permLinearForm v w π - permLinearFormMean v w‖ := by
      have h1 : ‖permLinearForm v w π‖ ≤
          ‖permLinearForm v w π - permLinearFormMean v w‖ + ‖permLinearFormMean v w‖ := by
        simpa [sub_add_cancel] using
          norm_add_le (permLinearForm v w π - permLinearFormMean v w) (permLinearFormMean v w)
      linarith
    have hscale : permLinearForm v' w π - permLinearFormMean v' w =
        (‖v‖ : ℂ)⁻¹ * (permLinearForm v w π - permLinearFormMean v w) := by
      dsimp only [v']
      rw [permLinearForm_smul_left, permLinearFormMean_smul_left, mul_sub]
    rw [hscale, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv_pos.le,
      le_inv_mul_iff₀ hv_pos, mul_comm]
    exact htri
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hcard :
      (#(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
          2 * t * ‖v‖ ≤ ‖permLinearForm v w π‖) : ℝ) / (Nat.factorial n : ℝ) ≤
      (#(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
          t ≤ ‖permLinearForm v' w π - permLinearFormMean v' w‖) : ℝ) / (Nat.factorial n : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hfac_pos.le
  exact hcard.trans (perm_linearForm_concentration_complex_sixteen v' w hv'_norm hw ht_nonneg)

/-- **Uncentered permutation tail bound (constant `128`)**: for nonzero complex vectors
`v w : Fin n → ℂ` and `t ≥ ‖∑ j, w j‖`, the fraction of permutations `π : Equiv.Perm (Fin n)` with
`‖permLinearForm v w π‖ ≥ 2 * t * ‖v‖` is at most
`4 * exp (-t ^ 2 / (128 * ∑ j, ‖w j‖ ^ 2))`. -/
theorem perm_linearForm_tail_le {n : ℕ} (v w : Fin n → ℂ)
    (hv : v ≠ 0) (hw : w ≠ 0) {t : ℝ} (ht : ‖∑ j : Fin n, w j‖ ≤ t) :
    (#(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        2 * t * ‖v‖ ≤ ‖permLinearForm v w π‖) : ℝ) / (Nat.factorial n : ℝ) ≤
      4 * Real.exp (-t ^ 2 / (128 * ∑ j : Fin n, ‖w j‖ ^ 2)) :=
  (perm_linearForm_tail_le_sixteen v w hv hw ht).trans
    (mul_le_mul_of_nonneg_left
      (exp_div_sixteen_le_exp_div_128 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (by norm_num))

/-- **Swapped-index uncentered permutation tail bound**: for nonzero complex vectors
`v w : Fin n → ℂ` and `t ≥ ‖∑ j, w j‖`, the fraction of permutations `π : Equiv.Perm (Fin n)` with
`‖∑ i, v i * w (π i)‖ ≥ 2 * t * ‖v‖` is at most
`4 * exp (-t ^ 2 / (128 * ∑ j, ‖w j‖ ^ 2))`. -/
theorem perm_linearForm_swapped_tail_le {n : ℕ} (v w : Fin n → ℂ)
    (hv : v ≠ 0) (hw : w ≠ 0) {t : ℝ} (ht : ‖∑ j : Fin n, w j‖ ≤ t) :
    (#(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        2 * t * ‖v‖ ≤ ‖∑ i : Fin n, v i * w (π i)‖) : ℝ) / (Nat.factorial n : ℝ) ≤
      4 * Real.exp (-t ^ 2 / (128 * ∑ j : Fin n, ‖w j‖ ^ 2)) := by
  classical
  have hcard :
      #(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
          2 * t * ‖v‖ ≤ ‖∑ i : Fin n, v i * w (π i)‖) =
      #(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
          2 * t * ‖v‖ ≤ ‖permLinearForm v w π‖) := by
    refine Finset.card_bij (fun π _ ↦ π⁻¹) ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      rwa [permLinearForm_symm] at hπ
    · intro π₁ _ π₂ _ h
      exact inv_injective h
    · intro σ hσ
      refine ⟨σ⁻¹, ?_, inv_inv σ⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [permLinearForm_symm, inv_inv]
      exact hσ
  rw [hcard]
  exact perm_linearForm_tail_le v w hv hw ht

/-- **Uncentered permutation tail bound (uniform-measure form)**: for any uniform random permutation
`π : Ω → Equiv.Perm (Fin n)` under `μ`, nonzero complex vectors `v w : Fin n → ℂ`, and
`t ≥ ‖∑ j, w j‖`, `μ.real {ω | 2 * t * ‖v‖ ≤ ‖permLinearForm v w (π ω)‖}` is at most
`4 * exp (-t ^ 2 / (128 * ∑ j, ‖w j‖ ^ 2))`. -/
theorem perm_linearForm_tail_le_uniform
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} {π : Ω → Equiv.Perm (Fin n)}
    (hπ : IsUniformFintype π μ) (v w : Fin n → ℂ) (hv : v ≠ 0) (hw : w ≠ 0)
    {t : ℝ} (ht : ‖∑ j : Fin n, w j‖ ≤ t) :
    μ.real {ω | 2 * t * ‖v‖ ≤ ‖permLinearForm v w (π ω)‖} ≤
      4 * Real.exp (-t ^ 2 / (128 * ∑ j : Fin n, ‖w j‖ ^ 2)) := by
  classical
  let S : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun σ ↦ 2 * t * ‖v‖ ≤ ‖permLinearForm v w σ‖
  have hset : {ω | 2 * t * ‖v‖ ≤ ‖permLinearForm v w (π ω)‖} =
      π ⁻¹' (S : Set (Equiv.Perm (Fin n))) := by
    ext ω
    simp [S]
  rw [hset, hπ.measureReal_preimage_finset S, Fintype.card_perm, Fintype.card_fin]
  exact perm_linearForm_tail_le v w hv hw ht

end Papers.arxiv_1908_11255

end
