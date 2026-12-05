module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingkai Ouyang, David R. White, Earl T.
   Campbell, "Compilation by stochastic Hamiltonian sparsification", arXiv:1910.06255,
   https://arxiv.org/abs/1910.06255, DOI: https://doi.org/10.22331/q-2020-02-27-235. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear ansatz and convex optimization of leading-order error (Definition 3 & Appendix B)

Formalizes Definition 3 (Linear ansatz, `main.tex:394-398`) and Appendix B (`\label{app:cvxopt}`,
`main.tex:1143-1210`) of Ouyang, White, and Campbell, *Compilation by stochastic Hamiltonian
sparsification* (`arXiv:1910.06255`).

## Main definitions

* `Papers.arxiv_1910_06255.linearAnsatz`: Definition 3 (`main.tex:394-398`), setting `p_j = 1`
  for `j ∈ A` and `p_j = c * h_j` for `j ∈ Aᶜ`.
* `Papers.arxiv_1910_06255.leadingErrorObjective`: the leading-order error objective
  `r * s² * ∑_{j ∈ S} h_j² / p_j` (`main.tex:1149, 1159`).
* `Papers.arxiv_1910_06255.lagrangian`: the Lagrangian `L(p, u, v)` of optimization problem
  `(opt0)` (`main.tex:1176-1179`).
* `Papers.arxiv_1910_06255.inactiveLinearAnsatz`: closed-form optimal inactive probabilities
  `p_j = μ̄ * h_j / ∑_{k ∈ S} h_k` (`main.tex:1208`).

## Main results

* `Papers.arxiv_1910_06255.linearAnsatz_sum_eq`: `μ = |A| + c * ∑_{j ∈ Aᶜ} h_j`
  (`main.tex:397`).
* `Papers.arxiv_1910_06255.hasDerivAt_lagrangian_coord`: partial derivative formula
  `∂L/∂p_j = -r s² h_j² / p_j² + u + v_j` (`main.tex:1183-1186`).
* `Papers.arxiv_1910_06255.linearAnsatz_kkt`: verification of all four KKT conditions for
  `(opt0)` (`main.tex:1171-1210`).
* `Papers.arxiv_1910_06255.linearAnsatz_isGlobalMin_inactive`: global optimality and uniqueness
  of `inactiveLinearAnsatz` for `(opt0)` (`main.tex:1158-1164`).
* `Papers.arxiv_1910_06255.linearAnsatz_isGlobalMin_full`: global optimality of the thresholded
  active/inactive linear ansatz over all `p ∈ (0, 1]^L` with fixed `∑ p_j = μ`.
-/

public section

namespace Papers.arxiv_1910_06255

section Definition3

variable {L : ℕ}

/-- **Definition 3 (Linear ansatz, `main.tex:394-398`)**:
Given an active set `A ⊆ Fin L`, Hamiltonian weights `h : Fin L → ℝ`, and scaling parameter `c`,
sets `p_j = 1` for `j ∈ A` and `p_j = c * h_j` for `j ∉ A`. -/
def linearAnsatz (A : Finset (Fin L)) (h : Fin L → ℝ) (c : ℝ) (j : Fin L) : ℝ :=
  if j ∈ A then 1 else c * h j

/-- Evaluation of `linearAnsatz` on the active set `A`. -/
theorem linearAnsatz_of_mem {A : Finset (Fin L)} {h : Fin L → ℝ} {c : ℝ} {j : Fin L}
    (hj : j ∈ A) : linearAnsatz A h c j = 1 := by
  unfold linearAnsatz
  simp [hj]

/-- Evaluation of `linearAnsatz` on the inactive set `Aᶜ`. -/
theorem linearAnsatz_of_notMem {A : Finset (Fin L)} {h : Fin L → ℝ} {c : ℝ} {j : Fin L}
    (hj : j ∉ A) : linearAnsatz A h c j = c * h j := by
  unfold linearAnsatz
  simp [hj]

/-- **Definition 3 expected-gate identity (`main.tex:397`)**:
`μ = ∑ j, linearAnsatz A h c j = |A| + c * ∑ j ∈ Aᶜ, h j`. -/
theorem linearAnsatz_sum_eq (A : Finset (Fin L)) (h : Fin L → ℝ) (c : ℝ) :
    ∑ j : Fin L, linearAnsatz A h c j = (A.card : ℝ) + c * ∑ j ∈ Aᶜ, h j := by
  rw [← Finset.sum_add_sum_compl A]
  have h1 : ∑ j ∈ A, linearAnsatz A h c j = (A.card : ℝ) := by
    calc
      ∑ j ∈ A, linearAnsatz A h c j = ∑ _j ∈ A, (1 : ℝ) :=
        Finset.sum_congr rfl fun j hj ↦ linearAnsatz_of_mem hj
      _ = (A.card : ℝ) := by simp
  have h2 : ∑ j ∈ Aᶜ, linearAnsatz A h c j = c * ∑ j ∈ Aᶜ, h j := by
    calc
      ∑ j ∈ Aᶜ, linearAnsatz A h c j = ∑ j ∈ Aᶜ, c * h j :=
        Finset.sum_congr rfl fun j hj ↦ linearAnsatz_of_notMem (Finset.mem_compl.mp hj)
      _ = c * ∑ j ∈ Aᶜ, h j := by rw [Finset.mul_sum]
  rw [h1, h2]

/-- Feasibility of the linear ansatz in `(0, 1]` when `c > 0`, `h_j > 0`, and
`c h_j < 1` on `Aᶜ`. -/
theorem linearAnsatz_mem_Ioc {A : Finset (Fin L)} {h : Fin L → ℝ} {c : ℝ}
    (hc : 0 < c) (hh : ∀ j ∈ Aᶜ, 0 < h j) (hreg : ∀ j ∈ Aᶜ, c * h j < 1) (j : Fin L) :
    0 < linearAnsatz A h c j ∧ linearAnsatz A h c j ≤ 1 := by
  by_cases hj : j ∈ A
  · rw [linearAnsatz_of_mem hj]
    exact ⟨zero_lt_one, le_rfl⟩
  · rw [linearAnsatz_of_notMem hj]
    have hjc : j ∈ Aᶜ := Finset.mem_compl.mpr hj
    exact ⟨mul_pos hc (hh j hjc), (hreg j hjc).le⟩

end Definition3

section ConvexProgramming

variable {L : ℕ}

/-- The leading-order error objective `r s² ∑_{j ∈ S} h_j² / p_j` (`main.tex:1149, 1159`). -/
noncomputable def leadingErrorObjective (S : Finset (Fin L)) (r s : ℝ) (h p : Fin L → ℝ) : ℝ :=
  r * s ^ 2 * ∑ j ∈ S, h j ^ 2 / p j

/-- The Lagrangian of optimization problem `(opt0)` (`main.tex:1176-1179`). -/
noncomputable def lagrangian (S : Finset (Fin L)) (r s μBar : ℝ) (h p : Fin L → ℝ) (u : ℝ)
    (v : Fin L → ℝ) : ℝ :=
  leadingErrorObjective S r s h p + u * ((∑ j ∈ S, p j) - μBar) + ∑ j ∈ S, (p j - 1) * v j

/-- Equivalent expanded form of the Lagrangian (`main.tex:1179`). -/
theorem lagrangian_eq_sum_sub (S : Finset (Fin L)) (r s μBar : ℝ) (h p : Fin L → ℝ)
    (u : ℝ) (v : Fin L → ℝ) :
    lagrangian S r s μBar h p u v =
      (∑ j ∈ S, (r * s ^ 2 * h j ^ 2 / p j + (u + v j) * p j - v j)) - u * μBar := by
  unfold lagrangian leadingErrorObjective
  have h1 : r * s ^ 2 * ∑ j ∈ S, h j ^ 2 / p j = ∑ j ∈ S, r * s ^ 2 * h j ^ 2 / p j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : u * ((∑ j ∈ S, p j) - μBar) = (∑ j ∈ S, u * p j) - u * μBar := by
    rw [mul_sub, Finset.mul_sum]
  rw [h1, h2]
  have hsum : (∑ j ∈ S, r * s ^ 2 * h j ^ 2 / p j) + (∑ j ∈ S, u * p j) +
      (∑ j ∈ S, (p j - 1) * v j) =
      ∑ j ∈ S, (r * s ^ 2 * h j ^ 2 / p j + (u + v j) * p j - v j) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- Coordinate partial derivative of the Lagrangian (`main.tex:1183-1186`):
`∂L/∂p_j = -r s² h_j² / p_j² + u + v_j`. -/
theorem hasDerivAt_lagrangian_coord (S : Finset (Fin L)) (r s μBar : ℝ) (h p : Fin L → ℝ)
    (u : ℝ) (v : Fin L → ℝ) {j : Fin L} (hj : j ∈ S) (hpj : p j ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ lagrangian S r s μBar h (Function.update p j x) u v)
      (-r * s ^ 2 * h j ^ 2 / p j ^ 2 + u + v j) (p j) := by
  have heq : ∀ x : ℝ,
      lagrangian S r s μBar h (Function.update p j x) u v =
        (r * s ^ 2 * h j ^ 2 / x + (u + v j) * x - v j) +
        ((∑ k ∈ S.erase j, (r * s ^ 2 * h k ^ 2 / p k + (u + v k) * p k - v k)) - u * μBar) := by
    intro x
    rw [lagrangian_eq_sum_sub, ← Finset.add_sum_erase _ _ hj, Function.update_self]
    have hrest : ∑ k ∈ S.erase j,
          (r * s ^ 2 * h k ^ 2 / Function.update p j x k +
            (u + v k) * Function.update p j x k - v k) =
        ∑ k ∈ S.erase j, (r * s ^ 2 * h k ^ 2 / p k + (u + v k) * p k - v k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [hrest]
    ring
  simp_rw [heq]
  have hd1 : HasDerivAt (fun x : ℝ ↦ r * s ^ 2 * h j ^ 2 / x)
      (-(r * s ^ 2 * h j ^ 2) / p j ^ 2) (p j) := by
    have hinv : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(p j ^ 2)⁻¹) (p j) := hasDerivAt_inv hpj
    have hmul := hinv.const_mul (r * s ^ 2 * h j ^ 2)
    convert hmul using 1
    · ext x; rw [div_eq_mul_inv]
    · ring
  have hd2 : HasDerivAt (fun x : ℝ ↦ (u + v j) * x) (u + v j) (p j) := by
    simpa using (hasDerivAt_id (p j)).const_mul (u + v j)
  have hd3 : HasDerivAt
      (fun x : ℝ ↦ (r * s ^ 2 * h j ^ 2 / x + (u + v j) * x - v j) +
        ((∑ k ∈ S.erase j, (r * s ^ 2 * h k ^ 2 / p k + (u + v k) * p k - v k)) - u * μBar))
      ((-(r * s ^ 2 * h j ^ 2) / p j ^ 2 + (u + v j) - 0) + 0) (p j) :=
    ((hd1.add hd2).sub (hasDerivAt_const (p j) (v j))).add (hasDerivAt_const (p j) _)
  convert hd3 using 1
  ring

/-- The closed-form linear-ansatz probability vector on the inactive set `S`
(`main.tex:1208`): `p_j = μ̄ h_j / ∑_{k ∈ S} h_k`. -/
noncomputable def inactiveLinearAnsatz (S : Finset (Fin L)) (μBar : ℝ)
    (h : Fin L → ℝ) (j : Fin L) : ℝ :=
  μBar * h j / ∑ k ∈ S, h k

/-- **KKT conditions for `(opt0)` (`main.tex:1171-1210`)**:
Under the regularity condition `pStar j < 1` for `j ∈ S`, `pStar = inactiveLinearAnsatz S μBar h`
together with Lagrange multipliers `uStar = r s² (∑_{k ∈ S} h_k / μ̄)²` and `vStar = 0` satisfies
stationarity, primal feasibility, dual feasibility, and complementary slackness. -/
theorem linearAnsatz_kkt {S : Finset (Fin L)} {r s μBar : ℝ} {h : Fin L → ℝ}
    (hS : S.Nonempty) (hμ : 0 < μBar) (hh : ∀ j ∈ S, 0 < h j)
    (hreg : ∀ j ∈ S, inactiveLinearAnsatz S μBar h j < 1) :
    let pStar := inactiveLinearAnsatz S μBar h
    let uStar := r * s ^ 2 * ((∑ k ∈ S, h k) / μBar) ^ 2
    let vStar : Fin L → ℝ := fun _ ↦ 0
    (∀ j ∈ S, -r * s ^ 2 * h j ^ 2 / pStar j ^ 2 + uStar + vStar j = 0) ∧
    (∀ j ∈ S, 0 < pStar j ∧ pStar j < 1) ∧
    (∑ j ∈ S, pStar j = μBar) ∧
    (∀ j ∈ S, 0 ≤ vStar j ∧ (pStar j - 1) * vStar j = 0) := by
  have hsum_pos : 0 < ∑ k ∈ S, h k := Finset.sum_pos hh hS
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    have hp_ne : inactiveLinearAnsatz S μBar h j ≠ 0 := by
      unfold inactiveLinearAnsatz
      exact div_ne_zero (mul_ne_zero hμ.ne' (hh j hj).ne') hsum_pos.ne'
    unfold inactiveLinearAnsatz
    field_simp [hμ.ne', hsum_pos.ne', (hh j hj).ne']
    ring
  · intro j hj
    refine ⟨?_, hreg j hj⟩
    unfold inactiveLinearAnsatz
    exact div_pos (mul_pos hμ (hh j hj)) hsum_pos
  · unfold inactiveLinearAnsatz
    rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_cancel_right₀ _ hsum_pos.ne']
  · intro _ _
    exact ⟨le_rfl, mul_zero _⟩

/-- **Global optimality and uniqueness for `(opt0)` (`main.tex:1158-1164, 1208`)**:
For any positive feasible vector `p` on `S` with `∑_{j ∈ S} p_j = μ̄`, the linear ansatz
`pStar_j = μ̄ h_j / ∑_{k ∈ S} h_k` achieves the unique global minimum of the leading-order error
objective `r s² ∑_{j ∈ S} h_j² / p_j`. -/
theorem linearAnsatz_isGlobalMin_inactive {S : Finset (Fin L)} {r s μBar : ℝ}
    {h p : Fin L → ℝ} (hS : S.Nonempty) (hr : 0 < r) (hs : 0 < s) (hμ : 0 < μBar)
    (hh : ∀ j ∈ S, 0 < h j) (hp_pos : ∀ j ∈ S, 0 < p j) (hp_sum : ∑ j ∈ S, p j = μBar) :
    leadingErrorObjective S r s h (inactiveLinearAnsatz S μBar h) ≤
      leadingErrorObjective S r s h p := by
  have hsum_pos : 0 < ∑ k ∈ S, h k := Finset.sum_pos hh hS
  set H : ℝ := ∑ k ∈ S, h k
  set c : ℝ := H / μBar
  have hobj_star :
      leadingErrorObjective S r s h (inactiveLinearAnsatz S μBar h) =
        r * s ^ 2 * (H ^ 2 / μBar) := by
    unfold leadingErrorObjective inactiveLinearAnsatz
    congr 1
    calc
      ∑ j ∈ S, h j ^ 2 / (μBar * h j / H)
          = ∑ j ∈ S, H / μBar * h j := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            field_simp [hμ.ne', hsum_pos.ne', (hh j hj).ne']
      _ = H / μBar * ∑ j ∈ S, h j := by rw [← Finset.mul_sum]
      _ = H ^ 2 / μBar := by ring
  have hdiff : ∑ j ∈ S, h j ^ 2 / p j - H ^ 2 / μBar =
      ∑ j ∈ S, (h j - c * p j) ^ 2 / p j := by
    have hterm : ∀ j ∈ S, (h j - c * p j) ^ 2 / p j =
        h j ^ 2 / p j - 2 * c * h j + c ^ 2 * p j := fun j hj ↦ by
      have hpne : p j ≠ 0 := (hp_pos j hj).ne'
      field_simp [hpne]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hp_sum]
    change (∑ j ∈ S, h j ^ 2 / p j) - H ^ 2 / μBar =
      (∑ j ∈ S, h j ^ 2 / p j) - 2 * c * H + c ^ 2 * μBar
    simp only [c]
    field_simp [hμ.ne']
    ring
  have hnonneg : 0 ≤ ∑ j ∈ S, h j ^ 2 / p j - H ^ 2 / μBar := by
    rw [hdiff]
    exact Finset.sum_nonneg fun j hj ↦ div_nonneg (sq_nonneg _) (hp_pos j hj).le
  rw [hobj_star]
  unfold leadingErrorObjective
  exact mul_le_mul_of_nonneg_left (sub_nonneg.mp hnonneg) (by positivity)

/-- Equality in `linearAnsatz_isGlobalMin_inactive` holds iff `p` agrees with
`inactiveLinearAnsatz S μBar h` on `S`. -/
theorem linearAnsatz_isGlobalMin_inactive_eq_iff {S : Finset (Fin L)} {r s μBar : ℝ}
    {h p : Fin L → ℝ} (hS : S.Nonempty) (hr : 0 < r) (hs : 0 < s) (hμ : 0 < μBar)
    (hh : ∀ j ∈ S, 0 < h j) (hp_pos : ∀ j ∈ S, 0 < p j) (hp_sum : ∑ j ∈ S, p j = μBar) :
    leadingErrorObjective S r s h p =
        leadingErrorObjective S r s h (inactiveLinearAnsatz S μBar h) ↔
      ∀ j ∈ S, p j = inactiveLinearAnsatz S μBar h j := by
  have hsum_pos : 0 < ∑ k ∈ S, h k := Finset.sum_pos hh hS
  set H : ℝ := ∑ k ∈ S, h k
  set c : ℝ := H / μBar
  have hobj_star :
      leadingErrorObjective S r s h (inactiveLinearAnsatz S μBar h) =
        r * s ^ 2 * (H ^ 2 / μBar) := by
    unfold leadingErrorObjective inactiveLinearAnsatz
    congr 1
    calc
      ∑ j ∈ S, h j ^ 2 / (μBar * h j / H)
          = ∑ j ∈ S, H / μBar * h j := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            field_simp [hμ.ne', hsum_pos.ne', (hh j hj).ne']
      _ = H / μBar * ∑ j ∈ S, h j := by rw [← Finset.mul_sum]
      _ = H ^ 2 / μBar := by ring
  have hdiff : ∑ j ∈ S, h j ^ 2 / p j - H ^ 2 / μBar =
      ∑ j ∈ S, (h j - c * p j) ^ 2 / p j := by
    have hterm : ∀ j ∈ S, (h j - c * p j) ^ 2 / p j =
        h j ^ 2 / p j - 2 * c * h j + c ^ 2 * p j := fun j hj ↦ by
      have hpne : p j ≠ 0 := (hp_pos j hj).ne'
      field_simp [hpne]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hp_sum]
    change (∑ j ∈ S, h j ^ 2 / p j) - H ^ 2 / μBar =
      (∑ j ∈ S, h j ^ 2 / p j) - 2 * c * H + c ^ 2 * μBar
    simp only [c]
    field_simp [hμ.ne']
    ring
  constructor
  · intro heq j hj
    have hrs : r * s ^ 2 ≠ 0 := by positivity
    rw [hobj_star] at heq
    unfold leadingErrorObjective at heq
    have hsum_eq : ∑ k ∈ S, h k ^ 2 / p k = H ^ 2 / μBar := mul_left_cancel₀ hrs heq
    have hzero : ∑ k ∈ S, (h k - c * p k) ^ 2 / p k = 0 := by
      rw [← hdiff, hsum_eq, sub_self]
    have hterm0 : (h j - c * p j) ^ 2 / p j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        fun k hk ↦ div_nonneg (sq_nonneg _) (hp_pos k hk).le).mp hzero j hj
    have hsq0 : (h j - c * p j) ^ 2 = 0 :=
      (div_eq_zero_iff.mp hterm0).resolve_right (hp_pos j hj).ne'
    have hlin : h j - c * p j = 0 := sq_eq_zero_iff.mp hsq0
    unfold inactiveLinearAnsatz
    have hc_ne : c ≠ 0 := div_ne_zero hsum_pos.ne' hμ.ne'
    have hpj_eq : p j = h j / c := by
      have : c * p j = h j := by linarith
      field_simp [hc_ne]
      linarith
    rw [hpj_eq]
    simp only [c, H]
    field_simp [hμ.ne', hsum_pos.ne']
  · intro heq
    unfold leadingErrorObjective
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by rw [heq j hj]

/-- **Full active/inactive global optimality of Definition 3 (Linear ansatz)**:
If `q = linearAnsatz A h c` satisfies the active-set threshold condition `1 ≤ c * h j` for `j ∈ A`
(with `c > 0`, `h j > 0`), then `q` minimizes the leading-order error objective
`r s² ∑_{j=1}^L h_j² / p_j` over all `p ∈ (0, 1]^L` with the same total expected gate count
`∑ p_j = ∑ q_j`. -/
theorem linearAnsatz_isGlobalMin_full {A : Finset (Fin L)} {r s c : ℝ} {h p : Fin L → ℝ}
    (hr : 0 < r) (hs : 0 < s) (hc : 0 < c) (hh : ∀ j, 0 < h j)
    (hact : ∀ j ∈ A, 1 ≤ c * h j)
    (hp_pos : ∀ j, 0 < p j) (hp_le : ∀ j, p j ≤ 1)
    (hp_sum : ∑ j : Fin L, p j = ∑ j : Fin L, linearAnsatz A h c j) :
    leadingErrorObjective Finset.univ r s h (linearAnsatz A h c) ≤
      leadingErrorObjective Finset.univ r s h p := by
  set q := linearAnsatz A h c
  have hq_pos : ∀ j : Fin L, 0 < q j := fun j ↦ by
    by_cases hj : j ∈ A
    · rw [show q j = 1 from linearAnsatz_of_mem hj]; exact zero_lt_one
    · rw [show q j = c * h j from linearAnsatz_of_notMem hj]; exact mul_pos hc (hh j)
  have hconv : ∀ j : Fin L,
      h j ^ 2 / p j - h j ^ 2 / q j ≥ -(h j ^ 2 / q j ^ 2) * (p j - q j) := fun j ↦ by
    have hdiff : h j ^ 2 / p j - h j ^ 2 / q j + (h j ^ 2 / q j ^ 2) * (p j - q j) =
        h j ^ 2 * (p j - q j) ^ 2 / (p j * q j ^ 2) := by
      have hpne : p j ≠ 0 := (hp_pos j).ne'
      have hqne : q j ≠ 0 := (hq_pos j).ne'
      field_simp [hpne, hqne]
      ring
    have hnn : 0 ≤ h j ^ 2 * (p j - q j) ^ 2 / (p j * q j ^ 2) := by
      exact div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (mul_nonneg (hp_pos j).le (sq_nonneg _))
    linarith
  have hgrad : ∀ j : Fin L,
      -(h j ^ 2 / q j ^ 2) * (p j - q j) ≥ -(1 / c ^ 2) * (p j - q j) := fun j ↦ by
    by_cases hj : j ∈ A
    · have hq1 : q j = 1 := linearAnsatz_of_mem hj
      have hch : 1 ≤ c * h j := hact j hj
      have hsq : 1 / c ^ 2 ≤ h j ^ 2 := by
        rw [div_le_iff₀ (sq_pos_of_pos hc)]
        have : 1 ^ 2 ≤ (c * h j) ^ 2 := by nlinarith
        linarith
      have hple : p j - q j ≤ 0 := by rw [hq1]; linarith [hp_le j]
      rw [hq1, one_pow, div_one]
      nlinarith
    · have hq2 : q j = c * h j := linearAnsatz_of_notMem hj
      have hch_eq : h j ^ 2 / q j ^ 2 = 1 / c ^ 2 := by
        rw [hq2]
        field_simp [hc.ne', (hh j).ne']
      rw [hch_eq]
  have hsum_ge : 0 ≤ ∑ j : Fin L, (h j ^ 2 / p j - h j ^ 2 / q j) := by
    calc
      (0 : ℝ) = -(1 / c ^ 2) * ((∑ j : Fin L, p j) - ∑ j : Fin L, q j) := by
        rw [hp_sum, sub_self, mul_zero]
      _ = ∑ j : Fin L, -(1 / c ^ 2) * (p j - q j) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      _ ≤ ∑ j : Fin L, -(h j ^ 2 / q j ^ 2) * (p j - q j) :=
        Finset.sum_le_sum fun j _ ↦ hgrad j
      _ ≤ ∑ j : Fin L, (h j ^ 2 / p j - h j ^ 2 / q j) :=
        Finset.sum_le_sum fun j _ ↦ hconv j
  rw [Finset.sum_sub_distrib, sub_nonneg] at hsum_ge
  unfold leadingErrorObjective
  exact mul_le_mul_of_nonneg_left hsum_ge (by positivity)

end ConvexProgramming

end Papers.arxiv_1910_06255
