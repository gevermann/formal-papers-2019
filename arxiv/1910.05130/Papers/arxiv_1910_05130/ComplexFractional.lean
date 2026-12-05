module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinfa Cheng, "On the Definitions of
   Fractional Sum and Difference on Non-uniform Lattices", arXiv:1910.05130 (v1),
   https://arxiv.org/abs/1910.05130. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import TauCeti.Analysis.Contour.Cycle.Circle
public import TauCeti.Analysis.Contour.Cycle.Residue
public import TauCeti.Analysis.Contour.Residue.Quotient
public import Papers.arxiv_1910_05130.Lattices
public import Papers.arxiv_1910_05130.ModQGamma
public import Papers.arxiv_1910_05130.GenPower
public import Papers.arxiv_1910_05130.IntroDifferences
public import Papers.arxiv_1910_05130.NablaFractional

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import TauCeti.Analysis.Contour.Residue.ChangeOfVariables

/-!
# Complex Variable Approach for Riemann–Liouville Fractional Differences

Formalization of Section 7 (`\ref{compexdef}`, `\ref{complexdef1}`, `\ref{complexdef2}`,
`\ref{equa}`, `\ref{cor34}`, `\ref{rem35}`, `\ref{cauchybeta}`, `\ref{lem37}`) of Jinfa Cheng,
*On the Definitions of Fractional Sum and Difference on Non-uniform Lattices*
(`arXiv:1910.05130v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1910.05130».latticeDerivFactor`, `Papers.«arxiv-1910.05130».hasDerivAt_shift`,
  `Papers.«arxiv-1910.05130».differentiable_inv_latticeGamma`,
  `Papers.«arxiv-1910.05130».residue_analyticAt_mul_latticeGamma_sub`: Derivative-to-step factor
  `x_γ'(s) = latticeDerivFactor L * ∇ x_{γ+1}(s)`, entire reciprocal Gamma, and simple-pole residue.
* `Papers.«arxiv-1910.05130».contourIterNablaDiff`,
  `Papers.«arxiv-1910.05130».iterNablaDiff_eq_contourIterNablaDiff`: Contour integral representation
  of `n`-th order nabla differences (Theorem `\ref{compexdef}`).
* `Papers.«arxiv-1910.05130».contourFracDiff`, `Papers.«arxiv-1910.05130».contourFracDiffSum`,
  `Papers.«arxiv-1910.05130».contourFracDiff_eq_sum_of_not_int`,
  `Papers.«arxiv-1910.05130».contourFracDiff_quadratic_eq`,
  `Papers.«arxiv-1910.05130».contourFracDiff_qQuadratic_eq`: Complex fractional difference
  (`\ref{complexdef1}`) and Cauchy residue series evaluation (`\ref{complexdef2}`).
* `Papers.«arxiv-1910.05130».contourFracDiff_eq_nablaRLDiffIntegral`,
  `Papers.«arxiv-1910.05130».contourFracDiff_eq_nablaRLDiff`,
  `Papers.«arxiv-1910.05130».contourFracDiff_self_shift_eq`,
  `Papers.«arxiv-1910.05130».contourIterNablaDiff_self_shift_eq_nus`: Consistency with the
  Riemann–Liouville fractional difference (`\ref{equa}`, `\ref{cor34}`, `\ref{rem35}`).
* `Papers.«arxiv-1910.05130».cauchyBetaAux`, `Papers.«arxiv-1910.05130».cauchyBetaIntegral`,
  `Papers.«arxiv-1910.05130».cauchyBeta_step_relation`,
  `Papers.«arxiv-1910.05130».cauchyBeta_one`, `Papers.«arxiv-1910.05130».cauchyBeta_nat_succ`:
  Complex contour Cauchy Beta recurrence and closed-form evaluation (Theorem `\ref{cauchybeta}`).

## Formalization notes

* Theorem 34 (`\ref{complexdef2}`, L2027, L2037) and Corollary 36 (`\ref{cor34}`, L2215): omit
  `((latticeScale L) ^ (α + 1))⁻¹` and `latticeAsym L` (and L2151, L2233 write `k!` for `[k]_q!`),
  whereas Theorem 35 (`\ref{equa}`) holds verbatim once both are retained from `genPower`.
* Theorem 38 (`\ref{cauchybeta}`, L2244–2514): L2252 writes `[x_β(z) - x_β(t)]^{(β)}` for
  `[x_β(z) - x_β(t - 1)]^{(β)}` (used at L2343), and L2263 writes `Δ y_{-1}(t)` for `Δ x_{-1}(t)`.
  Furthermore, the compact contour shift step `∮_C Δ_t(σ·ρ) = 0` holds for positive integers
  `α = m + 1` (proved in `cauchyBeta_nat_succ`), whereas for non-integer `α` the integrand has
  infinitely many poles `{a - k}` so no compact contour makes the shift integral vanish.
-/

public section

namespace Papers.arxiv_1910_05130

open Complex Finset Set

/-! ## Lattice Derivative Factor, Entire Reciprocal Gamma, and Unified Residue Formula -/

section LatticeAnalytic

private lemma cpow_ofReal_eq_exp' {q : ℝ} (hq0 : 0 < q) (w : ℂ) :
    (q : ℂ) ^ w = Complex.exp ((Real.log q : ℂ) * w) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq0.ne'), Complex.ofReal_log hq0.le]

private lemma differentiable_cpow_ofReal' {q : ℝ} (hq0 : 0 < q) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) : Differentiable ℂ (fun z : ℂ ↦ (q : ℂ) ^ (f z)) := by
  rw [show (fun z : ℂ ↦ (q : ℂ) ^ (f z)) = fun z ↦ Complex.exp ((Real.log q : ℂ) * f z) from
    funext fun z ↦ cpow_ofReal_eq_exp' hq0 (f z)]
  exact ((differentiable_const (Real.log q : ℂ)).mul hf).cexp

private lemma differentiable_finset_prod {ι : Type*} (S : Finset ι) (g : ι → ℂ → ℂ)
    (hg : ∀ i ∈ S, Differentiable ℂ (g i)) :
    Differentiable ℂ (fun w ↦ ∏ i ∈ S, g i w) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [differentiable_const]
  | insert a S ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hg a (Finset.mem_insert_self a S)).mul
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Unified derivative factor relating `x_γ'(s)` to `∇ x_{γ+1}(s)`:
equals `1` on quadratic lattices and `(log q) / (q^{1/2} - q^{-1/2})` on `q`-quadratic lattices. -/
noncomputable def latticeDerivFactor (L : NonuniformLattice) : ℂ :=
  match L with
  | .quadratic _ _ _ _ => 1
  | .qQuadratic q _ _ _ _ _ _ _ =>
      (Real.log q : ℂ) / ((q : ℂ) ^ (1 / 2 : ℂ) - (q : ℂ) ^ (-(1 / 2 : ℂ)))

@[simp]
theorem latticeDerivFactor_quadratic (c₁ c₂ c₃ : ℂ) (hc₁ : c₁ ≠ 0) :
    latticeDerivFactor (.quadratic c₁ c₂ c₃ hc₁) = 1 := by rw [latticeDerivFactor]

@[simp]
theorem latticeDerivFactor_qQuadratic (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (c₁ c₂ c₃ : ℂ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    latticeDerivFactor (.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂) =
      (Real.log q : ℂ) / ((q : ℂ) ^ (1 / 2 : ℂ) - (q : ℂ) ^ (-(1 / 2 : ℂ))) := by
  rw [latticeDerivFactor]

theorem latticeDerivFactor_ne_zero (L : NonuniformLattice) : latticeDerivFactor L ≠ 0 := by
  cases L with
  | quadratic => exact one_ne_zero
  | qQuadratic q hq0 hq1 =>
      exact div_ne_zero
        (Complex.ofReal_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one hq0 hq1.ne))
        (symQNum_denom_ne_zero hq0 hq1.ne)

/-- Exact complex derivative identity `x_γ'(s) = latticeDerivFactor L * ∇ x_{γ+1}(s)` (L1975). -/
theorem hasDerivAt_shift (L : NonuniformLattice) (γ s : ℂ) :
    HasDerivAt (L.shift γ) (latticeDerivFactor L * bwdDiff (L.shift (γ + 1)) s) s := by
  cases L with
  | quadratic c₁ c₂ c₃ hc₁ =>
      have hd1 : HasDerivAt (fun w : ℂ ↦ w + γ / 2) 1 s := (hasDerivAt_id s).add_const (γ / 2)
      have hd : HasDerivAt (fun w : ℂ ↦ c₁ * (w + γ / 2) ^ 2 + c₂ * (w + γ / 2) + c₃)
          (c₁ * ((2 : ℕ) * (s + γ / 2) ^ (2 - 1) * 1) + c₂ * 1) s :=
        (((hd1.pow 2).const_mul c₁).add (hd1.const_mul c₂)).add_const c₃
      rw [latticeDerivFactor_quadratic, bwdDiff_shift_quadratic]
      refine hd.congr_deriv ?_
      rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one]
      push_cast; ring
  | qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ =>
      have hfn : (NonuniformLattice.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂).shift γ =
          fun w : ℂ ↦ c₁ * Complex.exp ((Real.log q : ℂ) * (w + γ / 2)) +
            c₂ * Complex.exp (-(Real.log q : ℂ) * (w + γ / 2)) + c₃ := by
        funext w
        simp only [NonuniformLattice.shift_def, NonuniformLattice.eval_qQuadratic,
          cpow_ofReal_eq_exp' hq0, mul_neg, neg_mul]
      rw [hfn, latticeDerivFactor_qQuadratic, bwdDiff_shift_qQuadratic]
      have hu1 : HasDerivAt (fun w : ℂ ↦ (Real.log q : ℂ) * (w + γ / 2)) (Real.log q : ℂ) s := by
        simpa using ((hasDerivAt_id s).add_const (γ / 2)).const_mul (Real.log q : ℂ)
      have hu2 : HasDerivAt (fun w : ℂ ↦ -(Real.log q : ℂ) * (w + γ / 2))
          (-(Real.log q : ℂ)) s := by
        simpa using ((hasDerivAt_id s).add_const (γ / 2)).const_mul (-(Real.log q : ℂ))
      have hd := (((hu1.cexp).const_mul c₁).add ((hu2.cexp).const_mul c₂)).add_const c₃
      refine hd.congr_deriv ?_
      have hd_ne := symQNum_denom_ne_zero hq0 hq1.ne
      rw [show s + (γ + 1) / 2 - 1 / 2 = s + γ / 2 by ring,
        cpow_ofReal_eq_exp' hq0 (s + γ / 2), cpow_ofReal_eq_exp' hq0 (-(s + γ / 2)),
        show (Real.log q : ℂ) * -(s + γ / 2) = -(Real.log q : ℂ) * (s + γ / 2) by ring]
      field_simp [hd_ne]
      ring

theorem deriv_shift (L : NonuniformLattice) (γ s : ℂ) :
    deriv (L.shift γ) s = latticeDerivFactor L * bwdDiff (L.shift (γ + 1)) s :=
  (hasDerivAt_shift L γ s).deriv

theorem differentiable_shift (L : NonuniformLattice) (γ : ℂ) :
    Differentiable ℂ (L.shift γ) :=
  fun s ↦ (hasDerivAt_shift L γ s).differentiableAt

theorem analyticAt_shift (L : NonuniformLattice) (γ s : ℂ) :
    AnalyticAt ℂ (L.shift γ) s :=
  (differentiable_shift L γ).analyticAt s

theorem differentiable_bwdDiff_shift (L : NonuniformLattice) (γ : ℂ) :
    Differentiable ℂ (bwdDiff (L.shift γ)) :=
  (differentiable_shift L γ).sub
    ((differentiable_shift L γ).comp (differentiable_id.sub_const (1 : ℂ)))

theorem analyticAt_bwdDiff_shift (L : NonuniformLattice) (γ s : ℂ) :
    AnalyticAt ℂ (bwdDiff (L.shift γ)) s :=
  (differentiable_bwdDiff_shift L γ).analyticAt s

/-- Global entire differentiability of `w ↦ (latticeGamma L w)⁻¹` on all of `ℂ`. -/
theorem differentiable_inv_latticeGamma (L : NonuniformLattice) :
    Differentiable ℂ (fun w : ℂ ↦ (latticeGamma L w)⁻¹) := by
  cases L with
  | quadratic =>
      have heq : (fun w : ℂ ↦ (Complex.Gamma w)⁻¹) = fun w ↦ 1 / Complex.Gamma w :=
        funext fun _ ↦ inv_eq_one_div _
      exact heq ▸ Complex.differentiable_one_div_Gamma
  | qQuadratic q hq0 hq1 =>
      have hq_norm : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hq0.le]; exact hq1
      have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
      have heq : (fun w : ℂ ↦ (modQGamma q w)⁻¹) =
          fun w : ℂ ↦ (q : ℂ) ^ ((w - 1) * (w - 2) / 4) * ((1 - q : ℝ) : ℂ) ^ (w - 1) *
            (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ))⁻¹ *
            TauCeti.qPochhammerInf ((q : ℂ) ^ w) (q : ℂ) := by
        funext w
        have hp1 : ((q : ℂ) ^ (-(w - 1) * (w - 2) / 4))⁻¹ =
            (q : ℂ) ^ ((w - 1) * (w - 2) / 4) := by
          rw [← Complex.cpow_neg]; congr 1; ring
        have hp2 : (((1 - q : ℝ) : ℂ) ^ (1 - w))⁻¹ = ((1 - q : ℝ) : ℂ) ^ (w - 1) := by
          rw [← Complex.cpow_neg]; congr 1; ring
        have hqdiv : TauCeti.qPochhammerInf ((q : ℂ) ^ w) (q : ℂ) /
            (((1 - q : ℝ) : ℂ) ^ (1 - w) * TauCeti.qPochhammerInf (q : ℂ) (q : ℂ)) =
            ((1 - q : ℝ) : ℂ) ^ (w - 1) * (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ))⁻¹ *
              TauCeti.qPochhammerInf ((q : ℂ) ^ w) (q : ℂ) := by
          rw [div_eq_mul_inv, mul_inv, hp2]; ring
        rw [modQGamma_def, QCalculus.qGamma_def, mul_inv, inv_div, hp1, hqdiv]
        ring
      change Differentiable ℂ (fun w : ℂ ↦ (modQGamma q w)⁻¹)
      rw [heq]
      refine (((differentiable_cpow_ofReal' hq0
        (((differentiable_id.sub_const 1).mul (differentiable_id.sub_const 2)).div_const 4)).mul
        (differentiable_cpow_ofReal' h1q_pos (differentiable_id.sub_const 1))).mul_const _).mul ?_
      exact (TauCeti.differentiable_qPochhammerInf_left hq_norm).comp
        (differentiable_cpow_ofReal' hq0 differentiable_id)

theorem analyticAt_inv_latticeGamma (L : NonuniformLattice) (w : ℂ) :
    AnalyticAt ℂ (fun s : ℂ ↦ (latticeGamma L s)⁻¹) w :=
  (differentiable_inv_latticeGamma L).analyticAt w

theorem analyticAt_latticeGamma {L : NonuniformLattice} {w : ℂ} (hw : latticeNonPole L w) :
    AnalyticAt ℂ (latticeGamma L) w := by
  have hinv := (analyticAt_inv_latticeGamma L w).inv (inv_ne_zero (latticeGamma_ne_zero hw))
  exact hinv.congr (Filter.Eventually.of_forall fun s ↦ inv_inv (latticeGamma L s))

theorem meromorphicAt_latticeGamma (L : NonuniformLattice) (w : ℂ) :
    MeromorphicAt (latticeGamma L) w := by
  cases L with
  | quadratic => exact meromorphicAt_Gamma w
  | qQuadratic q hq0 hq1 => exact meromorphicAt_modQGamma hq0 hq1 w

/-- Unified residue formula at simple poles `s = z - k` (`k ∈ ℕ`) of `s ↦ g(s) [Γ(s - z)]_L`:
`Res_{s = z - k} (g(s) [Γ(s - z)]_L) = (latticeDerivFactor L)⁻¹ * g(z - k) * (-1)^k / [k]_L!`. -/
theorem residue_analyticAt_mul_latticeGamma_sub (L : NonuniformLattice) {g : ℂ → ℂ} {z : ℂ}
    (k : ℕ) (hg : AnalyticAt ℂ g (z - k)) :
    TauCeti.Contour.residue (fun s ↦ g s * latticeGamma L (s - z)) (z - k) =
      (latticeDerivFactor L)⁻¹ * g (z - k) * ((-1 : ℂ) ^ k / latticeFactorial L k) := by
  cases L with
  | quadratic c₁ c₂ c₃ hc₁ =>
      have hfac : latticeFactorial (.quadratic c₁ c₂ c₃ hc₁) k = (k.factorial : ℂ) := by
        rw [← latticeGamma_natCast_add_one, latticeGamma_quadratic]
        push_cast; exact Complex.Gamma_nat_eq_factorial k
      rw [latticeDerivFactor_quadratic, inv_one, one_mul, hfac]
      exact residue_analyticAt_mul_Gamma_sub k hg
  | qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂ =>
      have hfac : latticeFactorial (.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂) k =
          symQFactorial q k := rfl
      simp_rw [latticeDerivFactor_qQuadratic, inv_div, hfac, latticeGamma_qQuadratic]
      rw [residue_analyticAt_mul_modQGamma_sub hq0 hq1 k hg]
      ring

/-- Generalized Cauchy integral formula along a shifted non-uniform lattice `x_γ`
(Section 7, eqs. `(1889)`–`(1905)`). -/
theorem generalized_cauchy_shift (L : NonuniformLattice) (γ : ℂ) {f : ℂ → ℂ} {U : Set ℂ}
    {C : TauCeti.Contour.Cycle} {w : ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hCU : TauCeti.Contour.Cycle.IsIn C U)
    (hnull : TauCeti.Contour.Cycle.IsNullHomologous C U)
    (hwU : w ∈ U) (hoff : w ∉ TauCeti.Contour.Cycle.trace C)
    (hwind : TauCeti.Contour.Cycle.windingNumber w C = 1)
    (hroot : ∀ s ∈ U, L.shift γ s = L.shift γ w → s = w)
    (hstep : bwdDiff (L.shift (γ + 1)) w ≠ 0) :
    TauCeti.Contour.Cycle.integral
        (fun s ↦ f s * deriv (L.shift γ) s / (L.shift γ s - L.shift γ w)) C =
      2 * (Real.pi : ℂ) * Complex.I * f w := by
  let num : ℂ → ℂ := fun s ↦ f s * deriv (L.shift γ) s
  let den : ℂ → ℂ := fun s ↦ L.shift γ s - L.shift γ w
  have hnum_diff : DifferentiableOn ℂ num U := by
    refine hf.mul fun s _ ↦ ?_
    have hd : Differentiable ℂ (deriv (L.shift γ)) := by
      rw [funext (deriv_shift L γ)]
      exact (differentiable_bwdDiff_shift L (γ + 1)).const_mul _
    exact (hd s).differentiableWithinAt
  have hden_diff : Differentiable ℂ den := (differentiable_shift L γ).sub_const _
  have hderiv_w : deriv den w = deriv (L.shift γ) w := by
    rw [show den = fun s ↦ L.shift γ s - L.shift γ w from rfl,
      ((hasDerivAt_shift L γ w).sub_const (L.shift γ w)).deriv, deriv_shift]
  have hdw_ne : deriv (L.shift γ) w ≠ 0 := by
    rw [deriv_shift]
    exact mul_ne_zero (latticeDerivFactor_ne_zero L) hstep
  have hden_w_ne : deriv den w ≠ 0 := hderiv_w ▸ hdw_ne
  have hres_thm := TauCeti.Contour.Cycle.classicalResidueTheorem_nullHomologous
    (f := fun s ↦ num s / den s) (S := ({w} : Finset ℂ)) hU
    (by
      rw [Finset.coe_singleton]
      intro s hs
      exact ((hnum_diff.mono Set.sdiff_subset) s hs).fun_div (hden_diff s).differentiableWithinAt
        (sub_ne_zero.mpr fun heq ↦ hs.2 (hroot s hs.1 heq)))
    (fun s hs _ ↦ by
      rw [Finset.mem_singleton.mp hs]
      exact (hnum_diff.analyticOnNhd hU w hwU).meromorphicAt.div
        (hden_diff.analyticAt w).meromorphicAt)
    hCU (fun s hs ↦ Finset.mem_singleton.mp hs ▸ hoff) hnull
  rw [Finset.sum_singleton, hwind, one_mul,
    TauCeti.Contour.residue_div_of_zero_deriv_ne_zero
      (hnum_diff.analyticOnNhd hU w hwU) (hden_diff.analyticAt w) (by simp [den]) hden_w_ne,
    hderiv_w] at hres_thm
  dsimp [num] at hres_thm
  rw [mul_div_cancel_right₀ _ hdw_ne] at hres_thm
  exact hres_thm

end LatticeAnalytic

/-! ## Section 7: Contour Representations of Integer and Fractional Nabla Differences -/

section ContourDefinitionsAndIntegerOrder

/-- Complex contour integral representation of `∇_{γ-n+1}^n f(z)`
(Theorem `\ref{compexdef}`, eq. `\ref{diff}`, L1873–1989). -/
noncomputable def contourIterNablaDiff (L : NonuniformLattice) (γ : ℂ) (n : ℕ)
    (f : ℂ → ℂ) (C : TauCeti.Contour.Cycle) (z : ℂ) : ℂ :=
  (latticeFactorial L n / (2 * (Real.pi : ℂ) * Complex.I)) * latticeDerivFactor L *
    TauCeti.Contour.Cycle.integral
      (fun s ↦ f s * bwdDiff (L.shift (γ + 1)) s / genPower L γ s z ((n + 1 : ℕ) : ℂ)) C

/-- Complex contour fractional difference `∇_{γ-α+1}^α f(z)` of order `α ∈ ℂ`
(Definition `\ref{complexdef1}`, eq. `\ref{comd}`, L2004–2011). -/
noncomputable def contourFracDiff (L : NonuniformLattice) (γ α : ℂ)
    (f : ℂ → ℂ) (C : TauCeti.Contour.Cycle) (z : ℂ) : ℂ :=
  (latticeGamma L (α + 1) / (2 * (Real.pi : ℂ) * Complex.I)) * latticeDerivFactor L *
    TauCeti.Contour.Cycle.integral
      (fun s ↦ f s * bwdDiff (L.shift (γ + 1)) s / genPower L γ s z (α + 1)) C

@[simp]
theorem contourFracDiff_natCast (L : NonuniformLattice) (γ : ℂ) (n : ℕ)
    (f : ℂ → ℂ) (C : TauCeti.Contour.Cycle) (z : ℂ) :
    contourFracDiff L γ (n : ℂ) f C z = contourIterNablaDiff L γ n f C z := by
  simp only [contourFracDiff, contourIterNablaDiff,
    show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring, latticeGamma_natCast_add_one]

/-- Theorem `\ref{compexdef}` (L1868–1991): for any `n ∈ ℕ` and analytic `f` on `U` containing a
null-homologous cycle `C` winding once around `{z - j : j ≤ n}` with no other roots in `U`,
`∇_{γ-n+1}^n f(z)` equals `contourIterNablaDiff L γ n f C z`. -/
theorem iterNablaDiff_eq_contourIterNablaDiff (L : NonuniformLattice) (γ : ℂ) (n : ℕ)
    {f : ℂ → ℂ} {U : Set ℂ} {C : TauCeti.Contour.Cycle} {z : ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hCU : TauCeti.Contour.Cycle.IsIn C U)
    (hnull : TauCeti.Contour.Cycle.IsNullHomologous C U)
    (hpoles : ∀ j ≤ n, z - j ∈ U ∧ z - j ∉ TauCeti.Contour.Cycle.trace C ∧
      TauCeti.Contour.Cycle.windingNumber (z - j) C = 1 ∧
      ∀ s ∈ U, L.shift γ s = L.shift γ (z - j) → s = z - j)
    (hsteps : ∀ k ≤ n, ∀ j ≤ n - k, bwdDiff (L.shift (γ + 1 - k)) (z - j) ≠ 0) :
    L.iterNablaDiff (γ - n + 1) n f z = contourIterNablaDiff L γ n f C z := by
  have htrace_ne : ∀ j ≤ n, ∀ s ∈ TauCeti.Contour.Cycle.trace C,
      L.shift γ s - L.shift γ (z - j) ≠ 0 := fun j hj s hs heq ↦
    (hpoles j hj).2.1
      (((hpoles j hj).2.2.2 s (TauCeti.Contour.Cycle.isIn_iff.mp hCU hs) (sub_eq_zero.mp heq)) ▸ hs)
  have hind : ∀ k ≤ n, ∀ j ≤ n - k,
      L.iterNablaDiff (γ - k + 1) k f (z - j) =
        contourIterNablaDiff L γ k f C (z - j) := by
    intro k hk
    induction k with
    | zero =>
        intro j hj
        obtain ⟨hjU, hjoff, hjwind, hjroot⟩ := hpoles j (by omega)
        have hst := hsteps 0 (Nat.zero_le n) j (by omega)
        rw [Nat.cast_zero, sub_zero, NonuniformLattice.iterNablaDiff_zero,
          contourIterNablaDiff, latticeFactorial_zero, Nat.zero_add, Nat.cast_one]
        have hcongr : TauCeti.Contour.Cycle.integral
            (fun s ↦ f s * deriv (L.shift γ) s / (L.shift γ s - L.shift γ (z - j))) C =
            latticeDerivFactor L * TauCeti.Contour.Cycle.integral
              (fun s ↦ f s * bwdDiff (L.shift (γ + 1)) s / genPower L γ s (z - j) 1) C := by
          rw [← smul_eq_mul, ← TauCeti.Contour.Cycle.integral_smul]
          refine TauCeti.Contour.Cycle.integral_congr fun s _ ↦ ?_
          rw [genPower_one, deriv_shift, smul_eq_mul]; ring
        have hcauchy := generalized_cauchy_shift L γ hU hf hCU hnull hjU hjoff hjwind hjroot
          (by simpa using hst)
        rw [hcongr] at hcauchy
        have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := Complex.two_pi_I_ne_zero
        calc f (z - j)
            = (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
                (2 * (Real.pi : ℂ) * Complex.I * f (z - j)) := by field_simp [h2pi]
          _ = _ := by rw [← hcauchy]; ring
    | succ k ih =>
        intro j hj
        have hsh_succ : γ - ((k + 1 : ℕ) : ℂ) + 1 + 1 = γ - (k : ℂ) + 1 := by push_cast; ring
        rw [NonuniformLattice.iterNablaDiff_succ_left, hsh_succ,
          NonuniformLattice.nablaDiff_def, bwdDiff_def,
          show z - (j : ℂ) - 1 = z - ((j + 1 : ℕ) : ℂ) by push_cast; ring,
          ih (by omega) j (by omega), ih (by omega) (j + 1) (by omega)]
        set w := z - (j : ℂ)
        rw [show z - ((j + 1 : ℕ) : ℂ) = w - 1 by dsimp [w]; push_cast; ring]
        have hgp_ne1 : ∀ s ∈ TauCeti.Contour.Cycle.trace C,
            genPower L γ s w ((k + 1 : ℕ) : ℂ) ≠ 0 := fun s hs ↦ by
          rw [genPower_natCast]
          refine Finset.prod_ne_zero_iff.mpr fun r hr ↦ ?_
          have hr_le : j + r ≤ n := by have := Finset.mem_range.mp hr; omega
          simpa [w, sub_sub, ← Nat.cast_add] using htrace_ne (j + r) hr_le s hs
        have hgp_ne2 : ∀ s ∈ TauCeti.Contour.Cycle.trace C,
            genPower L γ s (w - 1) ((k + 1 : ℕ) : ℂ) ≠ 0 := fun s hs ↦ by
          rw [genPower_natCast]
          refine Finset.prod_ne_zero_iff.mpr fun r hr ↦ ?_
          have hr_le : j + 1 + r ≤ n := by have := Finset.mem_range.mp hr; omega
          simpa [w, sub_sub, Nat.cast_add, Nat.cast_one, add_assoc] using
            htrace_ne (j + 1 + r) hr_le s hs
        have hcont_num : ContinuousOn (fun s ↦ f s * bwdDiff (L.shift (γ + 1)) s)
            (TauCeti.Contour.Cycle.trace C) :=
          (hf.continuousOn.mono (TauCeti.Contour.Cycle.isIn_iff.mp hCU)).mul
            (differentiable_bwdDiff_shift L (γ + 1)).continuous.continuousOn
        have hcont_gp : ∀ u : ℂ, ∀ m : ℕ, Continuous (fun s ↦ genPower L γ s u (m : ℂ)) := by
          intro u m; simp_rw [genPower_natCast]
          exact (differentiable_finset_prod _ _ fun r _ ↦
            (differentiable_shift L γ).sub_const _).continuous
        have hcont1 : ContinuousOn
            (fun s ↦ f s * bwdDiff (L.shift (γ + 1)) s / genPower L γ s w ((k + 1 : ℕ) : ℂ))
            (TauCeti.Contour.Cycle.trace C) :=
          hcont_num.div (hcont_gp w (k + 1)).continuousOn hgp_ne1
        have hcont2 : ContinuousOn
            (fun s ↦ f s * bwdDiff (L.shift (γ + 1)) s /
              genPower L γ s (w - 1) ((k + 1 : ℕ) : ℂ))
            (TauCeti.Contour.Cycle.trace C) :=
          hcont_num.div (hcont_gp (w - 1) (k + 1)).continuousOn hgp_ne2
        have hint_diff :
            TauCeti.Contour.Cycle.integral
                (fun s ↦ f s * bwdDiff (L.shift (γ + 1)) s /
                  genPower L γ s w ((k + 1 : ℕ) : ℂ)) C -
              TauCeti.Contour.Cycle.integral
                (fun s ↦ f s * bwdDiff (L.shift (γ + 1)) s /
                  genPower L γ s (w - 1) ((k + 1 : ℕ) : ℂ)) C =
              (L.shift γ w - L.shift γ (w - ((k + 1 : ℕ) : ℂ))) *
                TauCeti.Contour.Cycle.integral
                  (fun s ↦ f s * bwdDiff (L.shift (γ + 1)) s /
                    genPower L γ s w ((k + 1 + 1 : ℕ) : ℂ)) C := by
          rw [← TauCeti.Contour.Cycle.integral_sub hcont1 hcont2,
            ← smul_eq_mul, ← TauCeti.Contour.Cycle.integral_smul]
          refine TauCeti.Contour.Cycle.integral_congr fun s hs ↦ ?_
          have hm1 := genPower_natCast_mul_left L γ s w k
          have hm2 := genPower_natCast_mul_right L γ s w (k + 1)
          have hne_w : L.shift γ s - L.shift γ w ≠ 0 := by
            simpa [w] using htrace_ne j (by omega) s hs
          have hne_wk : L.shift γ s - L.shift γ (w - ((k + 1 : ℕ) : ℂ)) ≠ 0 := by
            simpa [w, sub_sub, ← Nat.cast_add] using htrace_ne (j + (k + 1)) (by omega) s hs
          have hne_mid : genPower L γ s (w - 1) (k : ℂ) ≠ 0 :=
            fun h0 ↦ hgp_ne1 s hs (by rw [← hm1, h0, mul_zero])
          have hsub_eq : genPower L γ s (w - 1) ((k + 1 : ℕ) : ℂ) =
              genPower L γ s (w - 1) (k : ℂ) *
                (L.shift γ s - L.shift γ (w - ((k + 1 : ℕ) : ℂ))) := by
            have hr := (genPower_natCast_mul_right L γ s (w - 1) k).symm
            rwa [show w - 1 - (k : ℂ) = w - ((k + 1 : ℕ) : ℂ) by push_cast; ring] at hr
          rw [smul_eq_mul, ← hm2, ← hm1, hsub_eq]
          field_simp [hne_w, hne_wk, hne_mid]; ring
        have hstep_fac : L.shift γ w - L.shift γ (w - ((k + 1 : ℕ) : ℂ)) =
            latticeNum L ((k + 1 : ℕ) : ℂ) *
              bwdDiff (L.shift (γ - ((k + 1 : ℕ) : ℂ) + 1)) w := by
          rw [latticeDiff_factor, bwdDiff_shift_eq_latticeScale_mul,
            show w - (w - ((k + 1 : ℕ) : ℂ)) = ((k + 1 : ℕ) : ℂ) by ring,
            show w + (w - ((k + 1 : ℕ) : ℂ)) + γ + latticeAsym L =
              2 * w + (γ - ((k + 1 : ℕ) : ℂ) + 1) - 1 + latticeAsym L by ring_nf]
          ring
        have hstep_ne : bwdDiff (L.shift (γ - ((k + 1 : ℕ) : ℂ) + 1)) w ≠ 0 := by
          dsimp [w]
          convert hsteps (k + 1) hk j hj using 3
          ring_nf
        simp only [contourIterNablaDiff]
        rw [← mul_sub, hint_diff, hstep_fac, latticeFactorial_succ]
        field_simp [hstep_ne]
  simpa using hind n le_rfl 0 (Nat.zero_le _)

end ContourDefinitionsAndIntegerOrder

/-! ## Section 7: Residue Series Expansion and Equivalence with Riemann–Liouville -/

section ResidueExpansionAndRLEquivalence

/-- Unified finite residue series for `contourFracDiff L γ α f C z` over `{a + 1, ..., z}` with
`z = a + (N + 1)` (Theorem `\ref{complexdef2}`). -/
noncomputable def contourFracDiffSum (L : NonuniformLattice) (γ α : ℂ)
    (f : ℂ → ℂ) (z : ℂ) (N : ℕ) : ℂ :=
  ((latticeScale L) ^ (α + 1))⁻¹ *
    ∑ k ∈ Finset.range (N + 1),
      f (z - k) *
        (latticeGamma L (2 * z - k + γ - α + latticeAsym L) *
          bwdDiff (L.shift (γ + 1)) (z - k) /
          latticeGamma L (2 * z + γ + 1 - k + latticeAsym L)) *
        (latticePochhammer L (-α) k / latticeFactorial L k)

/-- Exact pointwise factorization of the `contourFracDiff` integrand for non-integer `α`. -/
private lemma contourFracDiff_integrand_eq_of_not_int (L : NonuniformLattice) (γ α : ℂ)
    (hnotint : ∀ m : ℤ, α ≠ m) (f : ℂ → ℂ) (z s : ℂ) :
    f s * bwdDiff (L.shift (γ + 1)) s / genPower L γ s z (α + 1) =
      (((latticeScale L) ^ (α + 1))⁻¹ * f s * bwdDiff (L.shift (γ + 1)) s *
        (latticeGamma L (s - z + α + 1))⁻¹ *
        (latticeGamma L (s + z + γ + latticeAsym L + 1))⁻¹ *
        latticeGamma L (s + z + γ - α + latticeAsym L)) *
        latticeGamma L (s - z) := by
  have hnotint1 : ∀ m : ℤ, α + 1 ≠ m := fun m hm ↦
    hnotint (m - 1) (by push_cast; linear_combination hm)
  rw [genPower_of_not_int L γ s z hnotint1,
    show s + z + γ - (α + 1) + latticeAsym L + 1 = s + z + γ - α + latticeAsym L by ring]
  set G1 := latticeGamma L (s - z + (α + 1))
  set G2 := latticeGamma L (s + z + γ + latticeAsym L + 1)
  set G3 := latticeGamma L (s - z)
  set G4 := latticeGamma L (s + z + γ - α + latticeAsym L)
  rw [show latticeGamma L (s - z + α + 1) = G1 by dsimp [G1]; congr 1; ring]
  by_cases h1 : G1 = 0
  · simp [h1]
  · by_cases h2 : G2 = 0
    · simp [h2]
    · by_cases h3 : G3 = 0
      · simp [h3]
      · by_cases h4 : G4 = 0
        · simp [h4]
        · field_simp [latticeScale_cpow_ne_zero L (α + 1), h1, h2, h3, h4]

/-- Unified Theorem `\ref{complexdef2}` (L2019–2154): Cauchy residue evaluation of
`contourFracDiff L γ α f C z` over the enclosed poles `{z, z - 1, ..., z - N}`. -/
theorem contourFracDiff_eq_sum_of_not_int (L : NonuniformLattice) (γ α : ℂ)
    (hnotint : ∀ m : ℤ, α ≠ m) {f : ℂ → ℂ} {U : Set ℂ} {C : TauCeti.Contour.Cycle}
    {z : ℂ} (N : ℕ)
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hCU : TauCeti.Contour.Cycle.IsIn C U)
    (hnull : TauCeti.Contour.Cycle.IsNullHomologous C U)
    (hpoles : ∀ k ≤ N, z - k ∈ U ∧ z - k ∉ TauCeti.Contour.Cycle.trace C ∧
      TauCeti.Contour.Cycle.windingNumber (z - k) C = 1)
    (hno_other_z : ∀ s ∈ U, (∀ k ≤ N, s ≠ z - k) → latticeNonPole L (s - z))
    (hno_mirror : ∀ s ∈ U, latticeNonPole L (s + z + γ - α + latticeAsym L))
    (hα_poch : ∀ k ≤ N, latticeNonPole L (α + 1 - k)) :
    contourFracDiff L γ α f C z = contourFracDiffSum L γ α f z N := by
  classical
  let g : ℂ → ℂ := fun s ↦
    ((latticeScale L) ^ (α + 1))⁻¹ * f s * bwdDiff (L.shift (γ + 1)) s *
      (latticeGamma L (s - z + α + 1))⁻¹ *
      (latticeGamma L (s + z + γ + latticeAsym L + 1))⁻¹ *
      latticeGamma L (s + z + γ - α + latticeAsym L)
  let S : Finset ℂ := (Finset.range (N + 1)).image (fun k : ℕ ↦ z - (k : ℂ))
  have hg_analytic : ∀ s ∈ U, AnalyticAt ℂ g s := by
    intro s hs
    have hi1 : AnalyticAt ℂ (fun w ↦ (latticeGamma L (w - z + α + 1))⁻¹) s :=
      ((differentiable_inv_latticeGamma L).comp
        (((differentiable_id.sub_const z).add_const α).add_const 1)).analyticAt s
    have hi2 : AnalyticAt ℂ (fun w ↦ (latticeGamma L (w + z + γ + latticeAsym L + 1))⁻¹) s :=
      ((differentiable_inv_latticeGamma L).comp
        ((((differentiable_id.add_const z).add_const γ).add_const (latticeAsym L)).add_const
          1)).analyticAt s
    have hm_an : AnalyticAt ℂ (fun w ↦ latticeGamma L (w + z + γ - α + latticeAsym L)) s :=
      (analyticAt_latticeGamma (hno_mirror s hs)).fun_comp_of_eq
        (((((differentiable_id.add_const z).add_const γ).sub_const α).add_const
          (latticeAsym L)).analyticAt s) rfl
    exact (((((analyticAt_const.mul (hf.analyticOnNhd hU s hs)).mul
      (analyticAt_bwdDiff_shift L (γ + 1) s)).mul hi1).mul hi2).mul hm_an)
  have hF_eq : (fun s ↦ f s * bwdDiff (L.shift (γ + 1)) s / genPower L γ s z (α + 1)) =
      fun s ↦ g s * latticeGamma L (s - z) :=
    funext fun s ↦ contourFracDiff_integrand_eq_of_not_int L γ α hnotint f z s
  have hdiff_off : DifferentiableOn ℂ (fun s ↦ g s * latticeGamma L (s - z))
      (U \ (↑S : Set ℂ)) := by
    intro s hs
    have hs_not : ∀ k ≤ N, s ≠ z - k := fun k hk heq ↦
      hs.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨k, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk), heq.symm⟩))
    have hgam_an : AnalyticAt ℂ (fun w ↦ latticeGamma L (w - z)) s :=
      (analyticAt_latticeGamma (hno_other_z s hs.1 hs_not)).fun_comp_of_eq
        ((differentiable_id.sub_const z).analyticAt s) rfl
    exact ((hg_analytic s hs.1).mul hgam_an).differentiableAt.differentiableWithinAt
  have hmero_S : ∀ s ∈ S, s ∈ U → MeromorphicAt (fun w ↦ g w * latticeGamma L (w - z)) s :=
    fun s _ hsU ↦ (hg_analytic s hsU).meromorphicAt.mul
      ((meromorphicAt_fun_comp_sub_const_iff_meromorphicAt).mpr
        (meromorphicAt_latticeGamma L (s - z)))
  have hoff_S : ∀ s ∈ S, s ∉ TauCeti.Contour.Cycle.trace C := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨k, hk, rfl⟩
    exact (hpoles k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).2.1
  have hinj : Set.InjOn (fun k : ℕ ↦ z - (k : ℂ)) (Finset.range (N + 1)) :=
    fun _ _ _ _ heq ↦ Nat.cast_injective (by linear_combination -heq)
  have hres := TauCeti.Contour.Cycle.classicalResidueTheorem_nullHomologous
    hU hdiff_off hmero_S hCU hoff_S hnull
  rw [contourFracDiff, hF_eq, hres, Finset.sum_image hinj]
  have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := Complex.two_pi_I_ne_zero
  have hcancel :
      (latticeGamma L (α + 1) / (2 * (Real.pi : ℂ) * Complex.I)) * latticeDerivFactor L *
        (2 * (Real.pi : ℂ) * Complex.I *
          ∑ k ∈ Finset.range (N + 1),
            TauCeti.Contour.Cycle.windingNumber (z - k) C *
              TauCeti.Contour.residue (fun s ↦ g s * latticeGamma L (s - z)) (z - k)) =
      ∑ k ∈ Finset.range (N + 1),
        latticeGamma L (α + 1) * latticeDerivFactor L *
          (TauCeti.Contour.Cycle.windingNumber (z - k) C *
            TauCeti.Contour.residue (fun s ↦ g s * latticeGamma L (s - z)) (z - k)) := by
    rw [← Finset.mul_sum]; field_simp [h2pi]
  rw [hcancel, contourFracDiffSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  obtain ⟨hkU, _, hkwind⟩ := hpoles k hkN
  rw [hkwind, one_mul, residue_analyticAt_mul_latticeGamma_sub L k (hg_analytic (z - k) hkU)]
  dsimp [g]
  have hpoch := latticeGamma_add_one_div_latticeGamma_sub_nat (L := L) (α := α) (k := k)
    (Or.inl (hα_poch k hkN))
  have hdf_ne := latticeDerivFactor_ne_zero L
  rw [show z - (k : ℂ) - z + α + 1 = α + 1 - (k : ℂ) by ring,
    show z - (k : ℂ) + z + γ + latticeAsym L + 1 = 2 * z + γ + 1 - (k : ℂ) + latticeAsym L by ring,
    show z - (k : ℂ) + z + γ - α + latticeAsym L = 2 * z - (k : ℂ) + γ - α + latticeAsym L by ring,
    ← hpoch]
  simp only [div_eq_mul_inv]
  calc latticeGamma L (α + 1) * latticeDerivFactor L *
        ((latticeDerivFactor L)⁻¹ *
          ((latticeScale L ^ (α + 1))⁻¹ * f (z - k) * bwdDiff (L.shift (γ + 1)) (z - k) *
            (latticeGamma L (α + 1 - k))⁻¹ *
            (latticeGamma L (2 * z + γ + 1 - k + latticeAsym L))⁻¹ *
            latticeGamma L (2 * z - k + γ - α + latticeAsym L)) *
          ((-1 : ℂ) ^ k * (latticeFactorial L k)⁻¹))
      = (latticeDerivFactor L * (latticeDerivFactor L)⁻¹) *
          ((latticeScale L ^ (α + 1))⁻¹ *
            (f (z - k) *
              (latticeGamma L (2 * z - k + γ - α + latticeAsym L) *
                bwdDiff (L.shift (γ + 1)) (z - k) *
                (latticeGamma L (2 * z + γ + 1 - k + latticeAsym L))⁻¹) *
              (latticeGamma L (α + 1) * (latticeGamma L (α + 1 - k))⁻¹ * (-1 : ℂ) ^ k *
                (latticeFactorial L k)⁻¹))) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hdf_ne, one_mul]

/-- Specialization of Theorem `\ref{complexdef2}` (1) (eq. `\ref{sumd1}`) to quadratic lattices. -/
theorem contourFracDiff_quadratic_eq (c₁ c₂ c₃ : ℂ) (hc₁ : c₁ ≠ 0) (γ α : ℂ)
    (hnotint : ∀ m : ℤ, α ≠ m) {f : ℂ → ℂ} {U : Set ℂ} {C : TauCeti.Contour.Cycle}
    {z : ℂ} (N : ℕ)
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hCU : TauCeti.Contour.Cycle.IsIn C U)
    (hnull : TauCeti.Contour.Cycle.IsNullHomologous C U)
    (hpoles : ∀ k ≤ N, z - k ∈ U ∧ z - k ∉ TauCeti.Contour.Cycle.trace C ∧
      TauCeti.Contour.Cycle.windingNumber (z - k) C = 1)
    (hno_other_z : ∀ s ∈ U, (∀ k ≤ N, s ≠ z - k) →
      latticeNonPole (.quadratic c₁ c₂ c₃ hc₁) (s - z))
    (hno_mirror : ∀ s ∈ U,
      latticeNonPole (.quadratic c₁ c₂ c₃ hc₁) (s + z + γ - α + c₂ / c₁))
    (hα_poch : ∀ k ≤ N, latticeNonPole (.quadratic c₁ c₂ c₃ hc₁) (α + 1 - k)) :
    let L := NonuniformLattice.quadratic c₁ c₂ c₃ hc₁
    contourFracDiff L γ α f C z =
      (c₁ ^ (α + 1))⁻¹ *
        ∑ k ∈ Finset.range (N + 1),
          f (z - k) *
            (Complex.Gamma (2 * z - k + γ - α + c₂ / c₁) *
              bwdDiff (L.shift (γ + 1)) (z - k) /
              Complex.Gamma (2 * z + γ + 1 - k + c₂ / c₁)) *
            ((ascPochhammer ℂ k).eval (-α) / (k.factorial : ℂ)) := by
  intro L
  rw [contourFracDiff_eq_sum_of_not_int L γ α hnotint N hU hf hCU hnull hpoles
    hno_other_z (by simpa [L, latticeAsym_quadratic] using hno_mirror) hα_poch, contourFracDiffSum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfac : latticeFactorial L k = (k.factorial : ℂ) := by
    dsimp [L]; rw [← latticeGamma_natCast_add_one, latticeGamma_quadratic]
    push_cast; exact Complex.Gamma_nat_eq_factorial k
  rw [hfac]; rfl

/-- Specialization of Theorem `\ref{complexdef2}` (2) (eq. `\ref{sumd2}`) to `q`-quadratic
lattices. -/
theorem contourFracDiff_qQuadratic_eq (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (c₁ c₂ c₃ : ℂ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (γ α : ℂ)
    (hnotint : ∀ m : ℤ, α ≠ m) {f : ℂ → ℂ} {U : Set ℂ} {C : TauCeti.Contour.Cycle}
    {z : ℂ} (N : ℕ)
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hCU : TauCeti.Contour.Cycle.IsIn C U)
    (hnull : TauCeti.Contour.Cycle.IsNullHomologous C U)
    (hpoles : ∀ k ≤ N, z - k ∈ U ∧ z - k ∉ TauCeti.Contour.Cycle.trace C ∧
      TauCeti.Contour.Cycle.windingNumber (z - k) C = 1)
    (hno_other_z : ∀ s ∈ U, (∀ k ≤ N, s ≠ z - k) →
      latticeNonPole (.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂) (s - z))
    (hno_mirror : ∀ s ∈ U,
      latticeNonPole (.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂)
        (s + z + γ - α + Complex.log (c₁ / c₂) / (Real.log q : ℂ)))
    (hα_poch : ∀ k ≤ N, latticeNonPole (.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂) (α + 1 - k)) :
    let L := NonuniformLattice.qQuadratic q hq0 hq1 c₁ c₂ c₃ hc₁ hc₂
    let cp := Complex.log (c₁ / c₂) / (Real.log q : ℂ)
    contourFracDiff L γ α f C z =
      ((latticeScale L) ^ (α + 1))⁻¹ *
        ∑ k ∈ Finset.range (N + 1),
          f (z - k) *
            (modQGamma q (2 * z - k + γ - α + cp) *
              bwdDiff (L.shift (γ + 1)) (z - k) /
              modQGamma q (2 * z + γ + 1 - k + cp)) *
            (symQPochhammer q (-α) k / symQFactorial q k) := by
  intro L cp
  exact contourFracDiff_eq_sum_of_not_int L γ α hnotint N hU hf hCU hnull hpoles
    hno_other_z (by simpa [L, cp, latticeAsym_qQuadratic] using hno_mirror) hα_poch

/-- Algebraic equivalence between `contourFracDiffSum` and `nablaRLDiffIntegral`. -/
theorem contourFracDiffSum_eq_nablaRLDiffIntegral (L : NonuniformLattice) (γ α : ℂ)
    (hnotint : ∀ m : ℤ, α ≠ m) (hnegα : latticeNonPole L (-α))
    (f : ℂ → ℂ) (a : ℂ) (N : ℕ) :
    let z := a + (N + 1 : ℕ)
    contourFracDiffSum L γ α f z N = nablaRLDiffIntegral L (γ + 1 - α) α f a z := by
  intro z
  have hnotint_neg : ∀ m : ℤ, -α - 1 ≠ m := fun m hm ↦
    hnotint (-m - 1) (by push_cast; linear_combination -hm)
  have hg_negα_ne : latticeGamma L (-α) ≠ 0 := latticeGamma_ne_zero hnegα
  rw [nablaRLDiffIntegral_def, show γ + 1 - α + α = γ + 1 by ring,
    show γ + 1 - α - 1 = γ - α by ring, nablaInt_add_nat,
    ← Finset.sum_range_reflect
      (fun j ↦ genPower L (γ - α) z (a + 1 + j - 1) (-α - 1) * f (a + 1 + j) *
        bwdDiff (L.shift (γ + 1)) (a + 1 + j)) (N + 1),
    Finset.mul_sum, contourFracDiffSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hidx : a + 1 + ((N + 1 - 1 - k : ℕ) : ℂ) = z - (k : ℂ) := by
    dsimp [z]; rw [Nat.cast_sub hkN]; push_cast; ring
  rw [hidx, genPower_of_not_int L (γ - α) z (z - k - 1) hnotint_neg]
  have hsc : (latticeScale L) ^ (-α - 1) = ((latticeScale L) ^ (α + 1))⁻¹ := by
    rw [show -α - 1 = -(α + 1) by ring, Complex.cpow_neg]
  have hgam_poch : latticeGamma L (-α + k) = latticePochhammer L (-α) k * latticeGamma L (-α) :=
    latticeGamma_add_nat k fun j _ ↦ hnegα j
  have hfac_ne : latticeFactorial L k ≠ 0 := latticeFactorial_ne_zero L k
  rw [hsc, show z - (z - (k : ℂ) - 1) + (-α - 1) = -α + (k : ℂ) by ring,
    show z + (z - (k : ℂ) - 1) + (γ - α) + latticeAsym L + 1 =
      2 * z - (k : ℂ) + γ - α + latticeAsym L by ring,
    show z - (z - (k : ℂ) - 1) = ((k + 1 : ℕ) : ℂ) by push_cast; ring,
    show z + (z - (k : ℂ) - 1) + (γ - α) - (-α - 1) + latticeAsym L + 1 =
      2 * z + γ + 1 - (k : ℂ) + latticeAsym L by ring,
    latticeGamma_natCast_add_one, hgam_poch]
  by_cases hden : latticeGamma L (2 * z + γ + 1 - k + latticeAsym L) = 0
  · simp [hden]
  · field_simp [hg_negα_ne, hfac_ne, hden]

/-- Theorem `\ref{equa}` (kernel form, L2167–2199): `contourFracDiff` equals `nablaRLDiffIntegral`
across all non-uniform lattices. -/
theorem contourFracDiff_eq_nablaRLDiffIntegral (L : NonuniformLattice) (γ α : ℂ)
    (hnotint : ∀ m : ℤ, α ≠ m) (hnegα : latticeNonPole L (-α))
    {f : ℂ → ℂ} {U : Set ℂ} {C : TauCeti.Contour.Cycle} (a : ℂ) (N : ℕ)
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hCU : TauCeti.Contour.Cycle.IsIn C U)
    (hnull : TauCeti.Contour.Cycle.IsNullHomologous C U)
    (hpoles : ∀ k ≤ N, a + (N + 1 : ℕ) - k ∈ U ∧
      a + (N + 1 : ℕ) - k ∉ TauCeti.Contour.Cycle.trace C ∧
      TauCeti.Contour.Cycle.windingNumber (a + (N + 1 : ℕ) - k) C = 1)
    (hno_other_z : ∀ s ∈ U, (∀ k ≤ N, s ≠ a + (N + 1 : ℕ) - k) →
      latticeNonPole L (s - (a + (N + 1 : ℕ))))
    (hno_mirror : ∀ s ∈ U, latticeNonPole L (s + (a + (N + 1 : ℕ)) + γ - α + latticeAsym L))
    (hα_poch : ∀ k ≤ N, latticeNonPole L (α + 1 - k)) :
    contourFracDiff L γ α f C (a + (N + 1 : ℕ)) =
      nablaRLDiffIntegral L (γ + 1 - α) α f a (a + (N + 1 : ℕ)) :=
  (contourFracDiff_eq_sum_of_not_int L γ α hnotint N hU hf hCU hnull hpoles
    hno_other_z hno_mirror hα_poch).trans
    (contourFracDiffSum_eq_nablaRLDiffIntegral L γ α hnotint hnegα f a N)

/-- Theorem `\ref{equa}` (Riemann–Liouville form, L2167–2199): for `0 < α.re` and `α ∉ ℤ`,
`contourFracDiff L γ α f C (a + (N + 1)) = nablaRLDiff L (γ + 1 - α) α f a (a + (N + 1))`. -/
theorem contourFracDiff_eq_nablaRLDiff (L : NonuniformLattice) (γ α : ℂ)
    (hα : 0 < α.re) (hnotint : ∀ m : ℤ, α ≠ m) (hnegα : latticeNonPole L (-α))
    {f : ℂ → ℂ} {U : Set ℂ} {C : TauCeti.Contour.Cycle} (a : ℂ) (N : ℕ)
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hCU : TauCeti.Contour.Cycle.IsIn C U)
    (hnull : TauCeti.Contour.Cycle.IsNullHomologous C U)
    (hpoles : ∀ k ≤ N, a + (N + 1 : ℕ) - k ∈ U ∧
      a + (N + 1 : ℕ) - k ∉ TauCeti.Contour.Cycle.trace C ∧
      TauCeti.Contour.Cycle.windingNumber (a + (N + 1 : ℕ) - k) C = 1)
    (hno_other_z : ∀ s ∈ U, (∀ k ≤ N, s ≠ a + (N + 1 : ℕ) - k) →
      latticeNonPole L (s - (a + (N + 1 : ℕ))))
    (hno_mirror : ∀ s ∈ U, latticeNonPole L (s + (a + (N + 1 : ℕ)) + γ - α + latticeAsym L))
    (hα_poch : ∀ k ≤ N, latticeNonPole L (α + 1 - k))
    (hu : latticeNonPole L (2 * a + (γ + 1 - α) + 1 + latticeAsym L)) :
    contourFracDiff L γ α f C (a + (N + 1 : ℕ)) =
      nablaRLDiff L (γ + 1 - α) α f a (a + (N + 1 : ℕ)) :=
  (contourFracDiff_eq_nablaRLDiffIntegral L γ α hnotint hnegα a N hU hf hCU hnull
    hpoles hno_other_z hno_mirror hα_poch).trans
    (nablaRLDiff_eq_nablaRLDiffIntegral L (γ + 1 - α) α f a N hα hnotint hnegα hu).symm

/-- Corollary `\ref{cor34}` (L2203–2220): setting `α = γ` yields both the residue series and the
Riemann–Liouville operator `∇_1^γ f(z)`. -/
theorem contourFracDiff_self_shift_eq (L : NonuniformLattice) (γ : ℂ)
    (hγ : 0 < γ.re) (hnotint : ∀ m : ℤ, γ ≠ m) (hnegγ : latticeNonPole L (-γ))
    {f : ℂ → ℂ} {U : Set ℂ} {C : TauCeti.Contour.Cycle} (a : ℂ) (N : ℕ)
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hCU : TauCeti.Contour.Cycle.IsIn C U)
    (hnull : TauCeti.Contour.Cycle.IsNullHomologous C U)
    (hpoles : ∀ k ≤ N, a + (N + 1 : ℕ) - k ∈ U ∧
      a + (N + 1 : ℕ) - k ∉ TauCeti.Contour.Cycle.trace C ∧
      TauCeti.Contour.Cycle.windingNumber (a + (N + 1 : ℕ) - k) C = 1)
    (hno_other_z : ∀ s ∈ U, (∀ k ≤ N, s ≠ a + (N + 1 : ℕ) - k) →
      latticeNonPole L (s - (a + (N + 1 : ℕ))))
    (hno_mirror : ∀ s ∈ U, latticeNonPole L (s + (a + (N + 1 : ℕ)) + latticeAsym L))
    (hγ_poch : ∀ k ≤ N, latticeNonPole L (γ + 1 - k))
    (hu : latticeNonPole L (2 * a + 2 + latticeAsym L)) :
    let z := a + (N + 1 : ℕ)
    contourFracDiff L γ γ f C z = contourFracDiffSum L γ γ f z N ∧
      contourFracDiff L γ γ f C z = nablaRLDiff L 1 γ f a z := by
  intro z
  have hm : ∀ s ∈ U, latticeNonPole L (s + z + γ - γ + latticeAsym L) := by
    intro s hs; dsimp [z]; simpa [add_sub_cancel_right] using hno_mirror s hs
  refine ⟨contourFracDiff_eq_sum_of_not_int L γ γ hnotint N hU hf hCU hnull hpoles
    hno_other_z hm hγ_poch, ?_⟩
  have heq := contourFracDiff_eq_nablaRLDiff L γ γ hγ hnotint hnegγ a N hU hf hCU hnull
    hpoles hno_other_z hm hγ_poch (by convert hu using 1; ring)
  rwa [show γ + 1 - γ = 1 by ring] at heq

/-- Remark `\ref{rem35}` (L2222–2239): at integer order `γ = n ∈ ℕ`, `contourIterNablaDiff L n n`
recovers both `L.iterNablaDiff 1 n f z` and `nusIterNablaDiffGamma L 1 n f z` (`\ref{def8}`). -/
theorem contourIterNablaDiff_self_shift_eq_nus (L : NonuniformLattice) (n : ℕ)
    {f : ℂ → ℂ} {U : Set ℂ} {C : TauCeti.Contour.Cycle} {z : ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hCU : TauCeti.Contour.Cycle.IsIn C U)
    (hnull : TauCeti.Contour.Cycle.IsNullHomologous C U)
    (hpoles : ∀ j ≤ n, z - j ∈ U ∧ z - j ∉ TauCeti.Contour.Cycle.trace C ∧
      TauCeti.Contour.Cycle.windingNumber (z - j) C = 1 ∧
      ∀ s ∈ U, L.shift n s = L.shift n (z - j) → s = z - j)
    (hnp : latticeNonPole L (2 * z - n + latticeAsym L)) :
    contourIterNablaDiff L n n f C z = L.iterNablaDiff 1 n f z ∧
      contourIterNablaDiff L n n f C z = nusIterNablaDiffGamma L 1 n f z := by
  have hsteps : ∀ k ≤ n, ∀ j ≤ n - k, bwdDiff (L.shift ((n : ℂ) + 1 - k)) (z - j) ≠ 0 := by
    intro k hk j hj
    rw [bwdDiff_shift_ne_zero_iff_latticeNum,
      show 2 * (z - (j : ℂ)) + ((n : ℂ) + 1 - (k : ℂ)) - 1 + latticeAsym L =
        (2 * z - (n : ℂ) + latticeAsym L) + ((2 * n - 2 * j - k : ℕ) : ℂ) by
        rw [Nat.sub_sub, Nat.cast_sub (by omega : 2 * j + k ≤ 2 * n)]; push_cast; ring]
    exact hnp (2 * n - 2 * j - k)
  have h1 := iterNablaDiff_eq_contourIterNablaDiff L n n hU hf hCU hnull hpoles hsteps
  rw [sub_self, zero_add] at h1
  exact ⟨h1.symm, h1.symm.trans (nusIterNablaDiffGamma_one_eq L n f z hnp)⟩

end ResidueExpansionAndRLEquivalence

/-! ## Section 7: Complex Contour Cauchy Beta Formula (`\ref{cauchybeta}`) -/

section CauchyBeta

/-- Auxiliary product `H(t) = ([x_β(z) - x_β(t - 1)]^{(β)} [x_{-1}(t) - x_{-1}(a)]^{(α - 1)})⁻¹`
in the proof of Theorem `\ref{cauchybeta}` (`\sigma(t)\rho(t)` at L2343). -/
noncomputable def cauchyBetaAux (L : NonuniformLattice) (α β z a t : ℂ) : ℂ :=
  (genPower L β z (t - 1) β)⁻¹ * (genPower L (-1) t a (α - 1))⁻¹

/-- Complex contour Cauchy Beta integral `I(α)` (eq. `\ref{ie}`, L2406). -/
noncomputable def cauchyBetaIntegral (L : NonuniformLattice) (α β z a : ℂ)
    (C : TauCeti.Contour.Cycle) : ℂ :=
  (latticeDerivFactor L / (2 * (Real.pi : ℂ) * Complex.I)) *
    TauCeti.Contour.Cycle.integral
      (fun t ↦ bwdDiff (L.shift 1) t / (genPower L β z t (β + 1) * genPower L 0 t a α)) C

/-- Pointwise forward-difference identity for `cauchyBetaAux` (eq. `\ref{ieq4}`, L2397–2401). -/
theorem fwdDiff_cauchyBetaAux (L : NonuniformLattice) (α β z a t : ℂ)
    (hstep : bwdDiff (L.shift 1) t ≠ 0)
    (hg0 : genPower L β z t β ≠ 0) (hg1 : genPower L β z (t - 1) β ≠ 0)
    (hgp : genPower L β z t (β + 1) ≠ 0)
    (hf0 : genPower L (-1) t a (α - 1) ≠ 0) (hf1 : genPower L (-1) (t + 1) a (α - 1) ≠ 0)
    (hfp : genPower L 0 t a α ≠ 0)
    (hβ1 : (∃ n : ℕ, β = n) ∨ latticeNum L (z + t + β + latticeAsym L) ≠ 0)
    (hβ2 : (∃ n : ℕ, β = n) ∨ latticeNum L (z - t + β) ≠ 0)
    (hβ_neg1 : (∀ n : ℕ, β ≠ -((n + 1 : ℕ) : ℂ)) ∨ L.shift β z - L.shift β t ≠ 0)
    (hβ_neg2 : (∀ n : ℕ, β ≠ -((n + 1 : ℕ) : ℂ)) ∨ L.shift β z - L.shift β (t - β) ≠ 0)
    (hα1 : (∃ n : ℕ, α - 1 = n) ∨
      (latticeNum L (t - a + (α - 1)) ≠ 0 ∧ latticeNum L (t + a + latticeAsym L) ≠ 0))
    (hα_neg1 : (∀ n : ℕ, α - 1 ≠ -((n + 1 : ℕ) : ℂ)) ∨
      L.shift (1 - α) t - L.shift (1 - α) a ≠ 0)
    (hα_neg2 : (∀ n : ℕ, α - 1 ≠ -((n + 1 : ℕ) : ℂ)) ∨
      L.shift (1 - α) (t + α - 1) - L.shift (1 - α) a ≠ 0)
    (hα_neg3 : (∀ n : ℕ, α - 1 ≠ -((n + 1 : ℕ) : ℂ)) ∨
      L.eval t - L.eval (a + 1 - α) ≠ 0) :
    fwdDiff (cauchyBetaAux L α β z a) t =
      (latticeNum L (1 - α) * (L.shift β z - L.shift β (a + 1 - α - β)) *
          (bwdDiff (L.shift 1) t / (genPower L β z t (β + 1) * genPower L 0 t a α))) +
        (latticeNum L (α + β - 1) *
          (bwdDiff (L.shift 1) t /
            (genPower L β z t (β + 1) * genPower L 0 t a (α - 1)))) := by
  have hstep_fwd : fwdDiff (L.shift (-1)) t ≠ 0 := by
    rwa [fwdDiff_shift_eq_bwdDiff_shift, show (-1 : ℂ) + 2 = 1 by ring]
  have hdf := deltaDiff_inv_genPower L 0 t a (α - 1) (by simpa using hstep_fwd)
    (by simpa using hf0) (by simpa using hf1) (by simpa using hfp)
    (by simpa using hα1) (by simpa [sub_eq_add_neg] using hα_neg1)
    (by simpa [show (0 : ℂ) - (α - 1) = 1 - α by ring,
      show t + (α - 1) = t + α - 1 by ring] using hα_neg2)
  rw [show (0 : ℂ) - 1 = -1 by ring, sub_add_cancel] at hdf
  have hdf' : L.deltaDiff (-1) (fun w ↦ (genPower L (-1) w a (α - 1))⁻¹) t =
      latticeNum L (1 - α) / genPower L 0 t a α := by
    rw [show (1 : ℂ) - α = -(α - 1) by ring, latticeNum_neg, neg_div]
    linear_combination -hdf
  have hdg_nab := nablaDiff_inv_genPower L β z t β
    (by simpa [sub_self, zero_add] using hstep) hg0 hg1 hgp hβ1 hβ2 hβ_neg1 hβ_neg2
  have hdg : L.deltaDiff (-1) (fun w ↦ (genPower L β z (w - 1) β)⁻¹) t =
      latticeNum L β / genPower L β z t (β + 1) := by
    rw [NonuniformLattice.deltaDiff_def, fwdDiff_shift_eq_bwdDiff_shift,
      show (-1 : ℂ) + 2 = β - β + 1 by ring,
      show fwdDiff (fun w ↦ (genPower L β z (w - 1) β)⁻¹) t =
        bwdDiff (fun w ↦ (genPower L β z w β)⁻¹) t by simp [fwdDiff_def, bwdDiff_def]]
    exact hdg_nab
  have hprod := L.deltaDiff_mul_left (-1) (fun w ↦ (genPower L β z (w - 1) β)⁻¹)
    (fun w ↦ (genPower L (-1) w a (α - 1))⁻¹) t
  change L.deltaDiff (-1) (cauchyBetaAux L α β z a) t = _ at hprod
  rw [add_sub_cancel_right, hdf', hdg, NonuniformLattice.deltaDiff_def,
    fwdDiff_shift_eq_bwdDiff_shift, show (-1 : ℂ) + 2 = 1 by ring, div_eq_iff hstep] at hprod
  have hrel_g := genPower_mul_right L β z t β hβ2 hβ_neg2
  have hrel_f := genPower_shift_mul_right L 0 t a (α - 1) (by simpa using hα1)
    (by simpa [show (0 : ℂ) - (α - 1) = 1 - α by ring,
      show t + (α - 1) = t + α - 1 by ring] using hα_neg2)
  rw [show (0 : ℂ) - (α - 1) = 1 - α by ring, show t + (α - 1) = t + α - 1 by ring,
    show (0 : ℂ) - 1 = -1 by ring, sub_add_cancel] at hrel_f
  have hrel_a : genPower L 0 t a (α - 1) * (L.eval t - L.eval (a + 1 - α)) =
      genPower L 0 t a α := by
    simpa [L.shift_zero, show a - (α - 1) = a + 1 - α by ring] using
      genPower_mul_right L 0 t a (α - 1) (hα1.imp id And.left)
        (by simpa [L.shift_zero, show a - (α - 1) = a + 1 - α by ring] using hα_neg3)
  have hf0_prev : genPower L 0 t a (α - 1) ≠ 0 :=
    fun h0 ↦ hfp (by rw [← hrel_a, h0, zero_mul])
  have hne_a : L.eval t - L.eval (a + 1 - α) ≠ 0 :=
    fun h0 ↦ hfp (by rw [← hrel_a, h0, mul_zero])
  have hne_g : L.shift β z - L.shift β (t - β) ≠ 0 :=
    fun h0 ↦ hgp (by rw [← hrel_g, h0, mul_zero])
  have hne_f : L.shift (1 - α) (t + α - 1) - L.shift (1 - α) a ≠ 0 :=
    fun h0 ↦ hfp (by rw [← hrel_f, h0, zero_mul])
  have hinv_g : (genPower L β z t β)⁻¹ =
      (L.shift β z - L.shift β (t - β)) / genPower L β z t (β + 1) := by
    rw [← hrel_g]; field_simp [hg0, hne_g]
  have hinv_f : (genPower L (-1) t a (α - 1))⁻¹ =
      (L.shift (1 - α) (t + α - 1) - L.shift (1 - α) a) / genPower L 0 t a α := by
    rw [← hrel_f]; field_simp [hf0, hne_f]
  have hcomb :
      ((L.shift β z - L.shift β (t - β)) / genPower L β z t (β + 1) *
          (latticeNum L (1 - α) / genPower L 0 t a α) +
        (L.shift (1 - α) (t + α - 1) - L.shift (1 - α) a) / genPower L 0 t a α *
          (latticeNum L β / genPower L β z t (β + 1))) * bwdDiff (L.shift 1) t =
      (latticeNum L (1 - α) * (L.shift β z - L.shift β (t - β)) +
          latticeNum L β * (L.shift (1 - α) (t + α - 1) - L.shift (1 - α) a)) *
        bwdDiff (L.shift 1) t / (genPower L β z t (β + 1) * genPower L 0 t a α) := by
    field_simp [hgp, hfp]
  rw [hprod, hinv_g, hinv_f, hcomb, latticeNum_shift_id_cauchy L α β t z a, ← hrel_a]
  field_simp [hgp, hf0_prev, hne_a]

/-- Contour-integral step relation for the Cauchy Beta integral `I(α)` (L2441–2462). -/
theorem cauchyBeta_step_relation (L : NonuniformLattice) (α β z a : ℂ)
    (C : TauCeti.Contour.Cycle)
    (hcont1 : ContinuousOn
      (fun t ↦ bwdDiff (L.shift 1) t / (genPower L β z t (β + 1) * genPower L 0 t a α))
      (TauCeti.Contour.Cycle.trace C))
    (hcont2 : ContinuousOn
      (fun t ↦ bwdDiff (L.shift 1) t / (genPower L β z t (β + 1) * genPower L 0 t a (α - 1)))
      (TauCeti.Contour.Cycle.trace C))
    (hpt : ∀ t ∈ TauCeti.Contour.Cycle.trace C,
      fwdDiff (cauchyBetaAux L α β z a) t =
        (latticeNum L (1 - α) * (L.shift β z - L.shift β (a + 1 - α - β)) *
            (bwdDiff (L.shift 1) t / (genPower L β z t (β + 1) * genPower L 0 t a α))) +
          (latticeNum L (α + β - 1) *
            (bwdDiff (L.shift 1) t /
              (genPower L β z t (β + 1) * genPower L 0 t a (α - 1)))))
    (hzero : TauCeti.Contour.Cycle.integral (fwdDiff (cauchyBetaAux L α β z a)) C = 0) :
    latticeNum L (α - 1) * (L.shift β z - L.shift β (a + 1 - α - β)) *
        cauchyBetaIntegral L α β z a C =
      latticeNum L (α + β - 1) * cauchyBetaIntegral L (α - 1) β z a C := by
  let c1 := latticeNum L (1 - α) * (L.shift β z - L.shift β (a + 1 - α - β))
  let c2 := latticeNum L (α + β - 1)
  have hc : TauCeti.Contour.Cycle.integral (fwdDiff (cauchyBetaAux L α β z a)) C =
      c1 * TauCeti.Contour.Cycle.integral
          (fun t ↦ bwdDiff (L.shift 1) t / (genPower L β z t (β + 1) * genPower L 0 t a α)) C +
        c2 * TauCeti.Contour.Cycle.integral
          (fun t ↦ bwdDiff (L.shift 1) t /
            (genPower L β z t (β + 1) * genPower L 0 t a (α - 1))) C := by
    rw [TauCeti.Contour.Cycle.integral_congr hpt,
      TauCeti.Contour.Cycle.integral_add (hcont1.const_mul c1) (hcont2.const_mul c2),
      ← smul_eq_mul, ← TauCeti.Contour.Cycle.integral_smul,
      ← smul_eq_mul, ← TauCeti.Contour.Cycle.integral_smul]
    rfl
  rw [hzero] at hc
  have hmul := congrArg (fun w ↦ (latticeDerivFactor L / (2 * (Real.pi : ℂ) * Complex.I)) * w)
    hc.symm
  simp only [mul_zero] at hmul
  dsimp [c1, c2] at hmul
  rw [show (1 : ℂ) - α = -(α - 1) by ring, latticeNum_neg] at hmul
  simp only [cauchyBetaIntegral]
  linear_combination -hmul

private lemma analyticAt_genPower_right_of_nonPole (L : NonuniformLattice) (ν z μ t : ℂ)
    (h1 : latticeNonPole L (z - t))
    (h2 : latticeNonPole L (z - t + μ))
    (h3 : latticeNonPole L (z + t + ν + latticeAsym L + 1))
    (h4 : latticeNonPole L (z + t + ν - μ + latticeAsym L + 1)) :
    AnalyticAt ℂ (fun w ↦ genPower L ν z w μ) t ∧ genPower L ν z t μ ≠ 0 := by
  have hn1 := latticeGamma_ne_zero h1
  have hn2 := latticeGamma_ne_zero h2
  have hn3 := latticeGamma_ne_zero h3
  have hn4 := latticeGamma_ne_zero h4
  let R : ℂ → ℂ := fun w ↦
    (latticeScale L) ^ μ *
      (latticeGamma L (z - w + μ) * latticeGamma L (z + w + ν + latticeAsym L + 1)) /
      (latticeGamma L (z - w) * latticeGamma L (z + w + ν - μ + latticeAsym L + 1))
  have hR_an : AnalyticAt ℂ R t :=
    ((analyticAt_const.mul
      (((analyticAt_latticeGamma h2).fun_comp_of_eq
          ((((differentiable_const z).sub differentiable_id).add_const μ).analyticAt t) rfl).mul
        ((analyticAt_latticeGamma h3).fun_comp_of_eq
          ((((((differentiable_const z).add differentiable_id).add_const ν).add_const
            (latticeAsym L)).add_const 1).analyticAt t) rfl))).div
      (((analyticAt_latticeGamma h1).fun_comp_of_eq
          (((differentiable_const z).sub differentiable_id).analyticAt t) rfl).mul
        ((analyticAt_latticeGamma h4).fun_comp_of_eq
          (((((((differentiable_const z).add differentiable_id).add_const ν).sub_const μ).add_const
            (latticeAsym L)).add_const 1).analyticAt t) rfl))
      (mul_ne_zero hn1 hn4))
  have hR_ne : R t ≠ 0 :=
    div_ne_zero (mul_ne_zero (latticeScale_cpow_ne_zero L μ) (mul_ne_zero hn2 hn3))
      (mul_ne_zero hn1 hn4)
  have hgp_ne : genPower L ν z t μ ≠ 0 := by
    rw [genPower_eq_gammaRatio L ν z t μ (Or.inr ⟨h1, h2, h3, h4⟩)]
    exact hR_ne
  by_cases hint : ∀ k : ℤ, μ ≠ k
  · have heq : (fun w ↦ genPower L ν z w μ) = R :=
      funext fun w ↦ genPower_of_not_int L ν z w hint
    exact ⟨heq ▸ hR_an, hgp_ne⟩
  · push Not at hint; obtain ⟨k, rfl⟩ := hint
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · simp only [Int.cast_natCast] at hgp_ne ⊢
      refine ⟨?_, hgp_ne⟩
      simp_rw [genPower_natCast]
      exact (differentiable_finset_prod _ _ fun j _ ↦
        (differentiable_const _).sub
          ((differentiable_shift L ν).comp (differentiable_id.sub_const _))).analyticAt t
    · simp only [Int.cast_neg, Int.cast_natCast] at hgp_ne ⊢
      have hprod_ne :
          (∏ j ∈ Finset.range n, (L.shift ν z - L.shift ν (t + (j + 1 : ℕ)))) ≠ 0 :=
        fun hp0 ↦ hgp_ne (by rw [genPower_neg_natCast, hp0, inv_zero])
      refine ⟨?_, hgp_ne⟩
      simp_rw [genPower_neg_natCast]
      exact ((differentiable_finset_prod _ _ fun j _ ↦
        (differentiable_const _).sub
          ((differentiable_shift L ν).comp (differentiable_id.add_const _))).analyticAt t).inv
        hprod_ne

/-- Base case `α = 1` of the Cauchy Beta formula (eq. `\ref{i4}`, L2486–2502):
`I(1) = ([x_β(z) - x_β(a)]^{(β + 1)})⁻¹`. -/
theorem cauchyBeta_one (L : NonuniformLattice) (β z a : ℂ)
    {U : Set ℂ} {C : TauCeti.Contour.Cycle}
    (hU : IsOpen U) (hCU : TauCeti.Contour.Cycle.IsIn C U)
    (hnull : TauCeti.Contour.Cycle.IsNullHomologous C U)
    (haU : a ∈ U) (ha_off : a ∉ TauCeti.Contour.Cycle.trace C)
    (hwind : TauCeti.Contour.Cycle.windingNumber a C = 1)
    (hroot : ∀ t ∈ U, L.eval t = L.eval a → t = a)
    (hstep_a : bwdDiff (L.shift 1) a ≠ 0)
    (hβ_pole : ∀ t ∈ U, latticeNonPole L (z - t) ∧ latticeNonPole L (z - t + β + 1) ∧
      latticeNonPole L (z + t + β + latticeAsym L + 1) ∧
      latticeNonPole L (z + t + latticeAsym L)) :
    cauchyBetaIntegral L 1 β z a C = (genPower L β z a (β + 1))⁻¹ := by
  have hf_diff : DifferentiableOn ℂ (fun w ↦ (genPower L β z w (β + 1))⁻¹) U := fun t ht ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := hβ_pole t ht
    obtain ⟨han, hne⟩ := analyticAt_genPower_right_of_nonPole L β z (β + 1) t h1
      (by convert h2 using 1; ring) h3 (by convert h4 using 1; ring)
    exact (han.inv hne).differentiableAt.differentiableWithinAt
  have hcauchy := generalized_cauchy_shift L 0 hU hf_diff hCU hnull haU ha_off hwind
    (fun t ht heq ↦ hroot t ht (by simpa [L.shift_zero] using heq))
    (by simpa [zero_add] using hstep_a)
  have hcongr : TauCeti.Contour.Cycle.integral
      (fun s ↦ (genPower L β z s (β + 1))⁻¹ * deriv (L.shift 0) s /
        (L.shift 0 s - L.shift 0 a)) C =
      latticeDerivFactor L * TauCeti.Contour.Cycle.integral
        (fun t ↦ bwdDiff (L.shift 1) t / (genPower L β z t (β + 1) * genPower L 0 t a 1)) C := by
    rw [← smul_eq_mul, ← TauCeti.Contour.Cycle.integral_smul]
    refine TauCeti.Contour.Cycle.integral_congr fun t _ ↦ ?_
    rw [deriv_shift, zero_add, genPower_one, smul_eq_mul]
    simp only [div_eq_mul_inv, mul_inv]; ring
  rw [hcongr] at hcauchy
  rw [cauchyBetaIntegral]
  have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := Complex.two_pi_I_ne_zero
  calc (latticeDerivFactor L / (2 * (Real.pi : ℂ) * Complex.I)) *
        TauCeti.Contour.Cycle.integral
          (fun t ↦ bwdDiff (L.shift 1) t / (genPower L β z t (β + 1) * genPower L 0 t a 1)) C
      = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (latticeDerivFactor L * TauCeti.Contour.Cycle.integral
            (fun t ↦ bwdDiff (L.shift 1) t /
              (genPower L β z t (β + 1) * genPower L 0 t a 1)) C) := by
        simp only [div_eq_mul_inv]; ring
    _ = (genPower L β z a (β + 1))⁻¹ := by
        rw [← hcauchy.symm, inv_mul_cancel_left₀ h2pi]

/-- Full Complex Contour Cauchy Beta Formula (Theorem `\ref{cauchybeta}`, L2244–2514) for all
positive integer orders `α = m + 1` (`m ∈ ℕ`) and arbitrary `β ∈ ℂ` on any null-homologous cycle
`C` enclosing `{a, a - 1, ..., a - m}`, discharging `∮_C Δ_t H(t) dt = 0` via residue shifts. -/
theorem cauchyBeta_nat_succ (L : NonuniformLattice) (m : ℕ) (β z a : ℂ)
    {U V : Set ℂ} {C : TauCeti.Contour.Cycle}
    (hU : IsOpen U)
    (hUV : ∀ t ∈ U, t ∈ V ∧ t + 1 ∈ V)
    (hCU : TauCeti.Contour.Cycle.IsIn C U)
    (hnull : TauCeti.Contour.Cycle.IsNullHomologous C U)
    (hpoles_a : ∀ j ≤ m, a - j ∈ U ∧ a - j ∉ TauCeti.Contour.Cycle.trace C ∧
      TauCeti.Contour.Cycle.windingNumber (a - j) C = 1)
    (hroots_eval : ∀ j ≤ m, ∀ w ∈ V, L.eval w = L.eval (a - j) → w = a - j)
    (hroots_m1 : ∀ j < m, ∀ w ∈ V, L.shift (-1) w = L.shift (-1) (a - j) → w = a - j)
    (hstep_trace : ∀ t ∈ TauCeti.Contour.Cycle.trace C, bwdDiff (L.shift 1) t ≠ 0)
    (hstep_a : bwdDiff (L.shift 1) a ≠ 0)
    (hβ_V : ∀ w ∈ V, latticeNonPole L (z - w) ∧ latticeNonPole L (z - w + β) ∧
      latticeNonPole L (z + w + β + latticeAsym L) ∧
      latticeNonPole L (z + w + latticeAsym L))
    (hαβ_pole : ∀ k < m, latticeNum L (((k + 1 : ℕ) : ℂ) + β) ≠ 0)
    (hza_pole : ∀ k < m, (∃ r : ℕ, ((k + 1 : ℕ) : ℂ) + β = r) ∨
      latticeNum L (z - a + (((k + 1 : ℕ) : ℂ) + β)) ≠ 0)
    (hza_ne : ∀ k < m, L.shift β z - L.shift β (a - (((k + 1 : ℕ) : ℂ) + β)) ≠ 0) :
    latticeGamma L (β + 1) * latticeGamma L ((m + 1 : ℕ) : ℂ) *
        cauchyBetaIntegral L ((m + 1 : ℕ) : ℂ) β z a C =
      latticeGamma L (((m + 1 : ℕ) : ℂ) + β) /
        genPower L β z a (((m + 1 : ℕ) : ℂ) + β) := by
  induction m with
  | zero =>
      obtain ⟨haU, haoff, hawind⟩ := hpoles_a 0 (Nat.zero_le _)
      simp only [Nat.cast_zero, sub_zero] at haU haoff hawind
      have h1 := cauchyBeta_one L β z a hU hCU hnull haU haoff hawind
        (fun t ht heq ↦ by simpa using hroots_eval 0 le_rfl t (hUV t ht).1 (by simpa using heq))
        hstep_a fun t ht ↦ by
          obtain ⟨p1, p2, p3, p4⟩ := hβ_V t (hUV t ht).1
          exact ⟨p1, by simpa [add_assoc] using p2.shift_nat 1,
            by simpa [add_assoc] using p3.shift_nat 1, p4⟩
      simp only [zero_add, Nat.cast_one, latticeGamma_one, mul_one, h1]
      rw [add_comm (1 : ℂ) β, div_eq_mul_inv]
  | succ m ih =>
      have h_prev := ih (fun j hj ↦ hpoles_a j (by omega)) (fun j hj ↦ hroots_eval j (by omega))
        (fun j hj ↦ hroots_m1 j (by omega)) (fun k hk ↦ hαβ_pole k (by omega))
        (fun k hk ↦ hza_pole k (by omega)) (fun k hk ↦ hza_ne k (by omega))
      set α : ℂ := ((m + 2 : ℕ) : ℂ)
      have hα_sub1 : α - 1 = ((m + 1 : ℕ) : ℂ) := by dsimp [α]; push_cast; ring
      have hg_prev_an : ∀ w ∈ V,
          AnalyticAt ℂ (fun u ↦ (genPower L β z (u - 1) β)⁻¹) w ∧
            genPower L β z (w - 1) β ≠ 0 := by
        intro w hw
        obtain ⟨p1, p2, p3, p4⟩ := hβ_V w hw
        obtain ⟨han, hne⟩ := analyticAt_genPower_right_of_nonPole L β z β (w - 1)
          (by convert p1.shift_nat 1 using 1; push_cast; ring)
          (by convert p2.shift_nat 1 using 1; push_cast; ring)
          (by convert p3 using 1; ring) (by convert p4 using 1; ring)
        exact ⟨(han.fun_comp_of_eq ((differentiable_id.sub_const 1).analyticAt w) rfl).inv hne, hne⟩
      have hg_curr_an : ∀ w ∈ V,
          AnalyticAt ℂ (fun u ↦ (genPower L β z u (β + 1))⁻¹) w ∧
            genPower L β z w (β + 1) ≠ 0 ∧ genPower L β z w β ≠ 0 := by
        intro w hw
        obtain ⟨p1, p2, p3, p4⟩ := hβ_V w hw
        obtain ⟨han1, hne1⟩ := analyticAt_genPower_right_of_nonPole L β z (β + 1) w
          p1 (by convert p2.shift_nat 1 using 1; push_cast; ring)
          (by convert p3.shift_nat 1 using 1; push_cast; ring) (by convert p4 using 1; ring)
        obtain ⟨_, hne0⟩ := analyticAt_genPower_right_of_nonPole L β z β w
          p1 p2 (by convert p3.shift_nat 1 using 1; push_cast; ring)
          (by convert p4.shift_nat 1 using 1; push_cast; ring)
        exact ⟨han1.inv hne1, hne1, hne0⟩
      let H : ℂ → ℂ := cauchyBetaAux L α β z a
      have hH_def : ∀ w, H w = (genPower L β z (w - 1) β)⁻¹ *
          (∏ k ∈ Finset.range (m + 1), (L.shift (-1) w - L.shift (-1) (a - k)))⁻¹ := fun w ↦ by
        dsimp [H, cauchyBetaAux]; rw [hα_sub1, genPower_natCast]
      have hH_an_off : ∀ w ∈ V, (∀ k ≤ m, w ≠ a - k) → AnalyticAt ℂ H w := by
        intro w hw hne_a
        have hp_ne : (∏ k ∈ Finset.range (m + 1),
            (L.shift (-1) w - L.shift (-1) (a - k))) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun k hk ↦ sub_ne_zero.mpr fun heq ↦
            hne_a k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
              (hroots_m1 k (Finset.mem_range.mp hk) w hw heq)
        have hp_an := ((differentiable_finset_prod _ _ fun k _ ↦
          (differentiable_shift L (-1)).sub_const _).analyticAt w).inv hp_ne
        exact (((hg_prev_an w hw).1).mul hp_an).congr
          (Filter.Eventually.of_forall fun u ↦ (hH_def u).symm)
      have hH_mero : ∀ w ∈ V, MeromorphicAt H w := fun w hw ↦
        (((hg_prev_an w hw).1).meromorphicAt.mul
          ((differentiable_finset_prod _ _ fun k _ ↦
            (differentiable_shift L (-1)).sub_const _).analyticAt w).meromorphicAt.inv).congr
          (Filter.Eventually.of_forall fun u ↦ (hH_def u).symm)
      let S0 : Finset ℂ := (Finset.range (m + 1)).image (fun k : ℕ ↦ a - (k : ℂ))
      let S1 : Finset ℂ := (Finset.range (m + 1)).image (fun k : ℕ ↦ a - ((k + 1 : ℕ) : ℂ))
      have hinj0 : Set.InjOn (fun k : ℕ ↦ a - (k : ℂ)) (Finset.range (m + 1)) :=
        fun _ _ _ _ heq ↦ Nat.cast_injective (by linear_combination -heq)
      have hinj1 : Set.InjOn (fun k : ℕ ↦ a - ((k + 1 : ℕ) : ℂ)) (Finset.range (m + 1)) :=
        fun _ _ _ _ heq ↦ Nat.succ_injective (Nat.cast_injective (by linear_combination -heq))
      have hres0 := TauCeti.Contour.Cycle.classicalResidueTheorem_nullHomologous
        (f := H) (S := S0) hU
        (fun t ht ↦ (hH_an_off t (hUV t ht.1).1 fun k hk heq ↦
          ht.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨k, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk), heq.symm⟩))
          ).differentiableAt.differentiableWithinAt)
        (fun s _ hsU ↦ hH_mero s (hUV s hsU).1) hCU
        (fun s hs ↦ by
          rcases Finset.mem_image.mp hs with ⟨k, hk, rfl⟩
          exact (hpoles_a k (by have := Finset.mem_range.mp hk; omega)).2.1) hnull
      have hres1 := TauCeti.Contour.Cycle.classicalResidueTheorem_nullHomologous
        (f := fun t ↦ H (t + 1)) (S := S1) hU
        (fun t ht ↦ ((hH_an_off (t + 1) (hUV t ht.1).2 fun k hk heq ↦
          ht.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨k, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk), by
              push_cast; linear_combination -heq⟩))).fun_comp_of_eq
          ((differentiable_id.add_const (1 : ℂ)).analyticAt t) rfl
          ).differentiableAt.differentiableWithinAt)
        (fun s _ hsU ↦ (meromorphicAt_fun_comp_add_const_iff_meromorphicAt).mpr
          (hH_mero (s + 1) (hUV s hsU).2)) hCU
        (fun s hs ↦ by
          rcases Finset.mem_image.mp hs with ⟨k, hk, rfl⟩
          exact (hpoles_a (k + 1) (Finset.mem_range.mp hk)).2.1) hnull
      have hcont_H0 : ContinuousOn H (TauCeti.Contour.Cycle.trace C) := fun t ht ↦
        (hH_an_off t (hUV t (TauCeti.Contour.Cycle.isIn_iff.mp hCU ht)).1 fun k hk heq ↦
          (hpoles_a k (by omega)).2.1 (heq ▸ ht)).continuousAt.continuousWithinAt
      have hcont_H1 : ContinuousOn (fun t ↦ H (t + 1)) (TauCeti.Contour.Cycle.trace C) :=
        fun t ht ↦ ((hH_an_off (t + 1) (hUV t (TauCeti.Contour.Cycle.isIn_iff.mp hCU ht)).2
          fun k hk heq ↦ (hpoles_a (k + 1) (by omega)).2.1
            (by convert ht using 1; push_cast; linear_combination -heq)).fun_comp_of_eq
          ((differentiable_id.add_const (1 : ℂ)).analyticAt t) rfl).continuousAt.continuousWithinAt
      have hint_zero : TauCeti.Contour.Cycle.integral (fwdDiff H) C = 0 := by
        have hsub : TauCeti.Contour.Cycle.integral (fwdDiff H) C =
            TauCeti.Contour.Cycle.integral (fun t ↦ H (t + 1)) C -
              TauCeti.Contour.Cycle.integral H C :=
          TauCeti.Contour.Cycle.integral_sub hcont_H1 hcont_H0
        rw [hsub, hres1, hres0,
          Finset.sum_image hinj1, Finset.sum_image hinj0]
        have hsum_eq :
            (∑ k ∈ Finset.range (m + 1),
              TauCeti.Contour.Cycle.windingNumber (a - ((k + 1 : ℕ) : ℂ)) C *
                TauCeti.Contour.residue (fun t ↦ H (t + 1)) (a - ((k + 1 : ℕ) : ℂ))) =
            ∑ k ∈ Finset.range (m + 1),
              TauCeti.Contour.Cycle.windingNumber (a - (k : ℂ)) C *
                TauCeti.Contour.residue H (a - (k : ℂ)) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [(hpoles_a (k + 1) (by omega)).2.2, (hpoles_a k (by omega)).2.2,
            TauCeti.Contour.residue_comp_add_const H 1 (a - ((k + 1 : ℕ) : ℂ)),
            show a - ((k + 1 : ℕ) : ℂ) + 1 = a - (k : ℂ) by push_cast; ring]
        rw [hsum_eq, sub_self]
      have hgp0_ne : ∀ r ≤ m + 1, ∀ t ∈ TauCeti.Contour.Cycle.trace C,
          genPower L 0 t a ((r + 1 : ℕ) : ℂ) ≠ 0 := by
        intro r hr t ht
        have htV := (hUV t (TauCeti.Contour.Cycle.isIn_iff.mp hCU ht)).1
        rw [genPower_natCast]
        refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr fun heq ↦ ?_
        have hj_le : j ≤ m + 1 := by have := Finset.mem_range.mp hj; omega
        rw [L.shift_zero, L.shift_zero] at heq
        exact (hpoles_a j hj_le).2.1 ((hroots_eval j hj_le t htV heq) ▸ ht)
      have hcont_int : ∀ r ≤ m + 1, ContinuousOn
          (fun t ↦ bwdDiff (L.shift 1) t /
            (genPower L β z t (β + 1) * genPower L 0 t a ((r + 1 : ℕ) : ℂ)))
          (TauCeti.Contour.Cycle.trace C) := by
        intro r hr t ht
        have htV := (hUV t (TauCeti.Contour.Cycle.isIn_iff.mp hCU ht)).1
        have hgp_an : AnalyticAt ℂ (fun u ↦ (genPower L 0 u a ((r + 1 : ℕ) : ℂ))⁻¹) t := by
          simp_rw [genPower_natCast]
          exact ((differentiable_finset_prod _ _ fun j _ ↦
            (differentiable_shift L 0).sub_const _).analyticAt t).inv
            (by have h := hgp0_ne r hr t ht; rwa [genPower_natCast] at h)
        have han := ((analyticAt_bwdDiff_shift L 1 t).mul ((hg_curr_an t htV).1.mul hgp_an))
        refine (han.continuousAt.continuousWithinAt).congr (fun u _ ↦ ?_) ?_
        · simp only [Pi.mul_apply, mul_inv, div_eq_mul_inv]
        · simp only [Pi.mul_apply, mul_inv, div_eq_mul_inv]
      have hnotneg_m : ∀ n : ℕ, α - 1 ≠ -((n + 1 : ℕ) : ℂ) := fun n hn ↦ by
        rw [hα_sub1] at hn
        have h2 : (m + 1 : ℝ) = -(n + 1 : ℝ) := by
          have hre := congrArg Complex.re hn; push_cast at hre; simpa using hre
        linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
      have hstep_rel := cauchyBeta_step_relation L α β z a C
        (hcont_int (m + 1) le_rfl)
        (by rw [hα_sub1]; exact hcont_int m (by omega))
        (fun t ht ↦ by
          obtain ⟨htV0, htV1⟩ := hUV t (TauCeti.Contour.Cycle.isIn_iff.mp hCU ht)
          obtain ⟨_, hgp_ne, hg0_ne⟩ := hg_curr_an t htV0
          obtain ⟨_, hg1_ne⟩ := hg_prev_an t htV0
          obtain ⟨p1, p2, p3, p4⟩ := hβ_V t htV0
          have hf0_ne : genPower L (-1) t a (α - 1) ≠ 0 := by
            rw [hα_sub1, genPower_natCast]
            exact Finset.prod_ne_zero_iff.mpr fun k hk ↦ sub_ne_zero.mpr fun heq ↦
              (hpoles_a k (by have := Finset.mem_range.mp hk; omega)).2.1
                ((hroots_m1 k (Finset.mem_range.mp hk) t htV0 heq) ▸ ht)
          have hf1_ne : genPower L (-1) (t + 1) a (α - 1) ≠ 0 := by
            rw [hα_sub1, genPower_natCast]
            exact Finset.prod_ne_zero_iff.mpr fun k hk ↦ sub_ne_zero.mpr fun heq ↦
              (hpoles_a (k + 1) (Finset.mem_range.mp hk)).2.1 (by
                have hw := hroots_m1 k (Finset.mem_range.mp hk) (t + 1) htV1 heq
                convert ht using 1; push_cast; linear_combination -hw)
          exact fwdDiff_cauchyBetaAux L α β z a t (hstep_trace t ht) hg0_ne hg1_ne hgp_ne
            hf0_ne hf1_ne (hgp0_ne (m + 1) le_rfl t ht)
            (Or.inr (by simpa using p3 0)) (Or.inr (by simpa using p2 0))
            (Or.inr fun h0 ↦ by
              rw [latticeDiff_factor] at h0
              rcases mul_eq_zero.mp h0 with h0' | hv0
              · rcases mul_eq_zero.mp h0' with hsc | hu0
                · exact latticeScale_ne_zero L hsc
                · exact p1 0 (by simpa using hu0)
              · exact p3 0 (by simpa using hv0))
            (Or.inr fun h0 ↦ by
              rw [latticeDiff_factor] at h0
              rcases mul_eq_zero.mp h0 with h0' | hv0
              · rcases mul_eq_zero.mp h0' with hsc | hu0
                · exact latticeScale_ne_zero L hsc
                · exact p2 0 (by simpa [show z - (t - β) = z - t + β by ring] using hu0)
              · exact p4 0 (by
                  simpa [show z + (t - β) + β + latticeAsym L =
                    z + t + latticeAsym L by ring] using hv0))
            (Or.inl ⟨m + 1, hα_sub1⟩)
            (Or.inl hnotneg_m) (Or.inl hnotneg_m) (Or.inl hnotneg_m))
        hint_zero
      rw [hα_sub1, show α + β - 1 = ((m + 1 : ℕ) : ℂ) + β by dsimp [α]; push_cast; ring,
        show a + 1 - α - β = a - (((m + 1 : ℕ) : ℂ) + β) by dsimp [α]; push_cast; ring]
          at hstep_rel
      have hdiff_ne := hza_ne m (Nat.lt_succ_self m)
      have hgam_m2 : latticeGamma L ((m + 1 + 1 : ℕ) : ℂ) =
          latticeNum L ((m + 1 : ℕ) : ℂ) * latticeGamma L ((m + 1 : ℕ) : ℂ) := by
        rw [show ((m + 1 + 1 : ℕ) : ℂ) = ((m + 1 : ℕ) : ℂ) + 1 by push_cast; ring]
        exact latticeGamma_add_one (latticeNum_natCast_succ_ne_zero L m)
      have hgam_αβ : latticeGamma L (((m + 1 + 1 : ℕ) : ℂ) + β) =
          latticeNum L (((m + 1 : ℕ) : ℂ) + β) * latticeGamma L (((m + 1 : ℕ) : ℂ) + β) := by
        rw [show ((m + 1 + 1 : ℕ) : ℂ) + β = (((m + 1 : ℕ) : ℂ) + β) + 1 by push_cast; ring]
        exact latticeGamma_add_one (hαβ_pole m (Nat.lt_succ_self m))
      have hgp_step : genPower L β z a (((m + 1 : ℕ) : ℂ) + β) *
          (L.shift β z - L.shift β (a - (((m + 1 : ℕ) : ℂ) + β))) =
          genPower L β z a (((m + 1 + 1 : ℕ) : ℂ) + β) := by
        have hr := genPower_mul_right L β z a (((m + 1 : ℕ) : ℂ) + β)
          (hza_pole m (Nat.lt_succ_self m)) (Or.inr hdiff_ne)
        rwa [show (((m + 1 : ℕ) : ℂ) + β) + 1 = ((m + 1 + 1 : ℕ) : ℂ) + β by push_cast; ring]
          at hr
      have hstep_mul := congrArg
        (fun w ↦ latticeGamma L (β + 1) * latticeGamma L ((m + 1 : ℕ) : ℂ) * w) hstep_rel
      have hrew_lhs : latticeGamma L (β + 1) * latticeGamma L ((m + 1 : ℕ) : ℂ) *
          (latticeNum L ((m + 1 : ℕ) : ℂ) *
            (L.shift β z - L.shift β (a - (((m + 1 : ℕ) : ℂ) + β))) *
            cauchyBetaIntegral L α β z a C) =
          (L.shift β z - L.shift β (a - (((m + 1 : ℕ) : ℂ) + β))) *
            (latticeGamma L (β + 1) * latticeGamma L ((m + 1 + 1 : ℕ) : ℂ) *
              cauchyBetaIntegral L ((m + 1 + 1 : ℕ) : ℂ) β z a C) := by
        rw [hgam_m2]; dsimp only [α]; ring
      have hrew_rhs : latticeGamma L (β + 1) * latticeGamma L ((m + 1 : ℕ) : ℂ) *
          (latticeNum L (((m + 1 : ℕ) : ℂ) + β) *
            cauchyBetaIntegral L ((m + 1 : ℕ) : ℂ) β z a C) =
          latticeNum L (((m + 1 : ℕ) : ℂ) + β) *
            (latticeGamma L (β + 1) * latticeGamma L ((m + 1 : ℕ) : ℂ) *
              cauchyBetaIntegral L ((m + 1 : ℕ) : ℂ) β z a C) := by ring
      rw [hrew_lhs, hrew_rhs, h_prev] at hstep_mul
      change latticeGamma L (β + 1) * latticeGamma L ((m + 1 + 1 : ℕ) : ℂ) *
          cauchyBetaIntegral L ((m + 1 + 1 : ℕ) : ℂ) β z a C =
        latticeGamma L (((m + 1 + 1 : ℕ) : ℂ) + β) /
          genPower L β z a (((m + 1 + 1 : ℕ) : ℂ) + β)
      rw [hgam_αβ, ← hgp_step]
      by_cases hgp_prev0 : genPower L β z a (((m + 1 : ℕ) : ℂ) + β) = 0
      · rw [hgp_prev0] at hstep_mul ⊢
        simp only [zero_mul, div_zero, mul_zero] at hstep_mul ⊢
        exact (mul_eq_zero.mp hstep_mul).resolve_left hdiff_ne
      · apply mul_left_cancel₀ hdiff_ne
        rw [hstep_mul]
        field_simp [hdiff_ne, hgp_prev0]

end CauchyBeta

/-! ## Concrete circle-contour non-vacuity witnesses -/

section Witnesses

/-- Concrete Section 7 witness on `standardQuadratic` (`x(s) = s²`) over `circleCycle 4 (3 / 2)`
(`z = 5, a = 2, N = 2, α = 1 / 2, γ = 2`). -/
theorem complexFractional_witness_standardQuadratic {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (4 : ℂ) (7 / 4))) :
    let L := standardQuadratic
    let C := TauCeti.Contour.circleCycle 4 (3 / 2)
    contourFracDiff L 2 (1 / 2) f C (2 + (2 + 1 : ℕ)) =
        contourFracDiffSum L 2 (1 / 2) f (2 + (2 + 1 : ℕ)) 2 ∧
      contourFracDiff L 2 (1 / 2) f C (2 + (2 + 1 : ℕ)) =
        nablaRLDiff L (2 + 1 - (1 / 2 : ℂ)) (1 / 2) f 2 (2 + (2 + 1 : ℕ)) := by
  intro L C
  let U : Set ℂ := Metric.ball (4 : ℂ) (7 / 4)
  have hasym : latticeAsym L = 0 := by
    dsimp [L]; rw [standardQuadratic_def, latticeAsym_quadratic, zero_div]
  have hnotint : ∀ m : ℤ, (1 / 2 : ℂ) ≠ m := fun m hm ↦ by
    have h2 : (2 : ℤ) * m = 1 := by
      exact_mod_cast (show (2 : ℝ) * m = 1 by
        have hre := congrArg Complex.re hm
        simp only [Complex.div_ofNat, Complex.one_re, Complex.intCast_re] at hre
        linarith)
    omega
  have hnegα : latticeNonPole L (-(1 / 2 : ℂ)) := fun m hm ↦
    hnotint m (by
      dsimp [L] at hm; rw [standardQuadratic_def, latticeNum_quadratic] at hm
      exact_mod_cast (by linear_combination -hm : (1 / 2 : ℂ) = (m : ℂ)))
  have hCU : TauCeti.Contour.Cycle.IsIn C U := by
    rw [TauCeti.Contour.Cycle.isIn_iff, TauCeti.Contour.Cycle.trace_circleCycle]
    intro s hs
    rw [Metric.mem_sphere, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at hs
    exact Metric.mem_ball.mpr (by linarith)
  have hnull : TauCeti.Contour.Cycle.IsNullHomologous C U :=
    TauCeti.Contour.Cycle.isNullHomologous_iff.mpr fun s hs ↦
      TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist (by norm_num)
        (lt_of_lt_of_le (by norm_num : (3 / 2 : ℝ) < 7 / 4) (not_lt.mp (Metric.mem_ball.not.mp hs)))
  have hpoles : ∀ (k : ℕ), k ≤ 2 → (2 : ℂ) + (2 + 1 : ℕ) - k ∈ U ∧
      (2 : ℂ) + (2 + 1 : ℕ) - k ∉ TauCeti.Contour.Cycle.trace C ∧
      TauCeti.Contour.Cycle.windingNumber ((2 : ℂ) + (2 + 1 : ℕ) - k) C = 1 := by
    intro k hk
    have hdist : dist ((2 : ℂ) + (2 + 1 : ℕ) - k) 4 < 3 / 2 := by
      rw [Complex.dist_eq]
      interval_cases k
      · rw [show (2 : ℂ) + (2 + 1 : ℕ) - ((0 : ℕ) : ℂ) - 4 = 1 by norm_num, norm_one]; norm_num
      · rw [show (2 : ℂ) + (2 + 1 : ℕ) - ((1 : ℕ) : ℂ) - 4 = 0 by norm_num, norm_zero]; norm_num
      · rw [show (2 : ℂ) + (2 + 1 : ℕ) - ((2 : ℕ) : ℂ) - 4 = -1 by norm_num, norm_neg, norm_one]
        norm_num
    refine ⟨Metric.mem_ball.mpr (by linarith), ?_,
      TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt hdist⟩
    rw [TauCeti.Contour.Cycle.trace_circleCycle, Metric.mem_sphere,
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    linarith
  have hs_re : ∀ s ∈ U, (9 / 4 : ℝ) < s.re := fun s hs ↦ by
    have hn : ‖s - 4‖ < 7 / 4 := by rwa [Metric.mem_ball, Complex.dist_eq] at hs
    have hle := Complex.abs_re_le_norm (s - 4)
    simp only [Complex.sub_re, Complex.re_ofNat] at hle
    linarith [(abs_lt.mp (lt_of_le_of_lt hle hn)).1]
  have hno_other_z : ∀ s ∈ U, (∀ (k : ℕ), k ≤ 2 → s ≠ (2 : ℂ) + (2 + 1 : ℕ) - k) →
      latticeNonPole L (s - ((2 : ℂ) + (2 + 1 : ℕ))) := by
    intro s hs hne m hm
    dsimp [L] at hm; rw [standardQuadratic_def, latticeNum_quadratic] at hm
    by_cases hm2 : m ≤ 2
    · exact hne m hm2 (by linear_combination hm)
    · have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast (by omega : 3 ≤ m)
      have hre := congrArg Complex.re hm
      simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re, Complex.re_ofNat,
        Complex.zero_re] at hre
      linarith [hs_re s hs]
  have hno_mirror : ∀ s ∈ U,
      latticeNonPole L (s + ((2 : ℂ) + (2 + 1 : ℕ)) + 2 - (1 / 2 : ℂ) + latticeAsym L) :=
    fun s hs ↦ latticeNonPole_of_re_pos L (by
      rw [hasym]; push_cast
      simp only [Complex.add_re, Complex.sub_re, Complex.re_ofNat,
        Complex.one_re, Complex.div_ofNat, Complex.zero_re]
      linarith [hs_re s hs])
  have hα_poch : ∀ (k : ℕ), k ≤ 2 → latticeNonPole L ((1 / 2 : ℂ) + 1 - k) := fun k _ m hm ↦ by
    dsimp [L] at hm; rw [standardQuadratic_def, latticeNum_quadratic] at hm
    exact hnotint ((k : ℤ) - m - 1) (by push_cast; linear_combination hm)
  have hu : latticeNonPole L (2 * 2 + (2 + 1 - (1 / 2 : ℂ)) + 1 + latticeAsym L) :=
    latticeNonPole_of_re_pos L (by rw [hasym]; norm_num)
  exact ⟨contourFracDiff_eq_sum_of_not_int L 2 (1 / 2) hnotint 2 Metric.isOpen_ball hf
      hCU hnull hpoles hno_other_z hno_mirror hα_poch,
    contourFracDiff_eq_nablaRLDiff L 2 (1 / 2) (by norm_num) hnotint hnegα 2 2
      Metric.isOpen_ball hf hCU hnull hpoles hno_other_z hno_mirror hα_poch hu⟩

end Witnesses

end Papers.arxiv_1910_05130
