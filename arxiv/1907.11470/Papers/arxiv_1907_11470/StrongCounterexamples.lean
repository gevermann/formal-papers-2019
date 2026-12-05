module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anjali Jaiswal, D. Bahuguna, "Study of
   fractional evolution equations involving Hilfer fractional derivative of order $1<\gamma<2$
   and type $0 \leq \delta \leq 1$", arXiv:1907.11470, https://arxiv.org/abs/1907.11470.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Papers.arxiv_1907_11470.CosineOperator

import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

/-!
# Critical-Ray Counterexample for Fractional Cosine Trajectories at Type $\delta = 1$

Counterexample on $C_0(\mathbb{N}, \mathbb{C})$ at $(\gamma, \delta) = (3/2, 1)$ for
`arXiv:1907.11470` (Anjali Jaiswal and D. Bahuguna), proved under standard Lean axioms: a
fractional cosine family `boundaryCosineCLM` and `boundaryDomainVec` in $D(\mathcal{A})$ whose
trajectory $t \mapsto C(t)x$ has nowhere-differentiable first derivative on $(0, \infty)$.

## Main declarations
- `boundaryCosineCLM`, `boundaryCosineCLM_of_nonpos`, `boundaryCosineCLM_apply_of_pos`,
  `isFractionalCosineFamily_boundaryCosineCLM`, `boundaryDomainVec`, `boundaryDomainVec_apply`,
  `boundaryDomainVec_mem_domain`, `not_differentiableAt_deriv_boundaryCosineCLM`,
  `not_isHomogeneousStrongSolution_boundaryCosineCLM`, `hilferDerivTwo_boundaryCosineCLM_eq_zero`,
  `exists_hilferDerivTwo_ne_generator_boundaryCosineCLM`,
  `not_isInhomogeneousCaratheodorySolution_boundaryCosineCLM`,
  `not_isInhomogeneousStrongSolution_boundaryCosineCLM`.

## Source correspondence

`main.tex` (`arXiv:1907.11470`): Sections 4 (405–435), 5 (565–597).

## Formalization notes

Statement note for `arXiv:1907.11470` (lines 405–407, 565–568): at $\delta = 1$, a fractional
cosine trajectory $C(t)x$ ($x \in D(\mathcal{A})$) need not have differentiable first derivative.
-/

public section
namespace Papers.arxiv_1907_11470
open Filter MeasureTheory Set
open scoped Topology ZeroAtInfty

private noncomputable abbrev ml := Complex.mittagLeffler
private noncomputable abbrev cRpow (t p : ℝ) : ℂ := ((t ^ p : ℝ) : ℂ)
private abbrev natScale (n : ℕ) (t : ℝ) : ℝ := ((n + 1 : ℕ) : ℝ) * t
private noncomputable abbrev c0Eval := ZeroAtInftyContinuousMap.evalCLM ℝ (α := ℕ) (β := ℂ)
private noncomputable abbrev cExpI (u : ℝ) : ℂ := Complex.exp (Complex.I * (u : ℂ))
private noncomputable abbrev rlKer (t τ : ℝ) : ℝ := (t - τ) ^ ((3 : ℝ) / 2 - 1) / Real.Gamma (3 / 2)
private noncomputable def ζ₃ : ℂ := Complex.exp (Complex.I * (2 * (Real.pi : ℂ) / 3))
private noncomputable abbrev eQuarter : ℂ := Complex.exp (Complex.I * ((Real.pi : ℂ) / 4))
private noncomputable abbrev rayBranch (c : ℂ) (s : ℝ) : ℂ := ml (1 / 2) 1 (c * cRpow s (1 / 2))
private lemma norm_cExpI (u : ℝ) : ‖cExpI u‖ = 1 := by
  dsimp only [cExpI]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
private lemma ζ₃_cubed : ζ₃ ^ 3 = 1 := by
  rw [ζ₃, ← Complex.exp_nat_mul, show ((3 : ℕ) : ℂ) * (Complex.I * (2 * (Real.pi : ℂ) / 3)) =
    2 * (Real.pi : ℂ) * Complex.I by push_cast; ring, Complex.exp_two_pi_mul_I]
private lemma ζ₃_sum : 1 + ζ₃ + ζ₃ ^ 2 = 0 := by
  refine (mul_eq_zero.mp (by linear_combination ζ₃_cubed :
    (ζ₃ - 1) * (1 + ζ₃ + ζ₃ ^ 2) = 0)).resolve_left fun heq ↦ ?_
  have him := congrArg Complex.im (sub_eq_zero.mp heq)
  rw [ζ₃, show Complex.I * (2 * (Real.pi : ℂ) / 3) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
  linarith [Real.sin_pos_of_pos_of_lt_pi (x := 2 * Real.pi / 3) (by positivity)
    (by linarith [Real.pi_pos])]
private lemma trisect_coeff (m : ℕ) :
    (if m % 2 = 0 then (2 / 3 : ℂ) else 0) +
      (1 / 3 : ℂ) * ((-1 : ℂ) ^ (m + 1) + ζ₃ ^ m + (ζ₃ ^ 2) ^ m) =
      if m % 3 = 0 then 1 else 0 := by
  have hneg : (-1 : ℂ) ^ (m + 1) = (-1 : ℂ) ^ (m % 2 + 1) := by
    conv_lhs => rw [← Nat.div_add_mod m 2, add_assoc, pow_add, pow_mul, neg_one_sq, one_pow,
      one_mul]
  have hpar : (if m % 2 = 0 then (2 / 3 : ℂ) else 0) + (1 / 3 : ℂ) * (-1 : ℂ) ^ (m + 1) =
      1 / 3 := by
    rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with h2 | h2 <;> rw [hneg, h2] <;> norm_num
  have hζ3 := ζ₃_cubed; let r := m % 3; have hr : r < 3 := Nat.mod_lt m (by decide)
  have hp1 : ζ₃ ^ m = ζ₃ ^ r := by
    rw [← Nat.div_add_mod m 3, pow_add, pow_mul, hζ3, one_pow, one_mul]
  have hp2 : (ζ₃ ^ 2) ^ m = (ζ₃ ^ 2) ^ r := by
    rw [← pow_mul, mul_comm 2 m, pow_mul, hp1, ← pow_mul, mul_comm r 2, pow_mul]
  rw [show (if m % 2 = 0 then (2 / 3 : ℂ) else 0) + (1 / 3 : ℂ) *
      ((-1 : ℂ) ^ (m + 1) + ζ₃ ^ m + (ζ₃ ^ 2) ^ m) = (1 / 3 : ℂ) * (1 + ζ₃ ^ r + (ζ₃ ^ 2) ^ r) by
    rw [hp1, hp2]; linear_combination hpar]
  change (1 / 3 : ℂ) * (1 + ζ₃ ^ r + (ζ₃ ^ 2) ^ r) = if r = 0 then 1 else 0
  interval_cases r
  · norm_num
  · simp only [pow_one, ζ₃_sum, mul_zero]; norm_num
  · rw [← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_add, pow_one, hζ3, one_mul]; norm_num
    linear_combination ζ₃_sum
private lemma ml_cubed (v : ℂ) :
    ml (3 / 2) 1 (v ^ 3) = (2 / 3 : ℂ) * Complex.exp (v ^ 2) +
      (1 / 3 : ℂ) * (-ml (1 / 2) 1 (-v) + ml (1 / 2) 1 (ζ₃ * v) + ml (1 / 2) 1 (ζ₃ ^ 2 * v)) := by
  let mlTerm (z : ℂ) (m : ℕ) : ℂ := z ^ m / Complex.Gamma ((1 / 2 : ℂ) * m + 1)
  have hα : 0 < ((1 / 2 : ℂ)).re := by norm_num
  have hs_term (z : ℂ) := (Complex.summable_norm_mittagLeffler_term hα 1 z).of_norm
  let f₀ (m : ℕ) : ℂ := if m % 2 = 0 then mlTerm v m else 0
  have hf₀_sum : Summable f₀ := .of_norm <| (show Summable fun m ↦ ‖mlTerm v m‖ by
    simpa only [mlTerm, norm_div, norm_pow] using Complex.summable_norm_mittagLeffler_term hα 1 v
    ).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ by dsimp only [f₀]; split_ifs <;> simp
  have heven : ∑' m : ℕ, f₀ m = Complex.exp (v ^ 2) := by
    rw [← (mul_right_injective₀ (by decide : 2 ≠ 0)).tsum_eq fun m hm ↦ ⟨m / 2, by
      by_contra h; dsimp only at h; exact hm (ite_eq_right_iff.mpr fun _ ↦ (h (by omega)).elim)⟩,
      ← Complex.mittagLeffler_one_one (v ^ 2), Complex.mittagLeffler_def]
    congr 1; ext k; dsimp only [f₀, mlTerm]
    rw [ite_eq_left_iff.mpr fun h ↦ (h (Nat.mul_mod_right 2 k)).elim, pow_mul,
      show (1 / 2 : ℂ) * ((2 * k : ℕ) : ℂ) + 1 = 1 * (k : ℂ) + 1 by push_cast; ring]
  have hcomb : ((2 / 3 : ℂ) * ∑' m, f₀ m) + (1 / 3 : ℂ) *
      (-∑' m, mlTerm (-v) m + ∑' m, mlTerm (ζ₃ * v) m + ∑' m, mlTerm (ζ₃ ^ 2 * v) m) =
      ∑' m : ℕ, (if m % 3 = 0 then (1 : ℂ) else 0) * mlTerm v m := by
    rw [← tsum_neg, ← (hs_term (-v)).neg.tsum_add (hs_term (ζ₃ * v)),
      ← ((hs_term (-v)).neg.add (hs_term (ζ₃ * v))).tsum_add (hs_term (ζ₃ ^ 2 * v)),
      ← tsum_mul_left, ← tsum_mul_left, ← (hf₀_sum.mul_left _).tsum_add
        ((((hs_term (-v)).neg.add (hs_term (ζ₃ * v))).add (hs_term (ζ₃ ^ 2 * v))).mul_left _)]
    congr 1; ext m; rw [← trisect_coeff m]; dsimp only [f₀, mlTerm]
    rw [show (-v) ^ m = (-1 : ℂ) ^ m * v ^ m from neg_eq_neg_one_mul v ▸ mul_pow (-1) v m,
      mul_pow, mul_pow, pow_succ]; split_ifs <;> ring
  have htri : ∑' m : ℕ, (if m % 3 = 0 then (1 : ℂ) else 0) * mlTerm v m = ml (3 / 2) 1 (v ^ 3) := by
    dsimp only [ml]; rw [← (mul_right_injective₀ (by decide : 3 ≠ 0)).tsum_eq fun m hm ↦ ⟨m / 3, by
      by_contra h; dsimp only at h
      exact hm (mul_eq_zero_of_left (ite_eq_right_iff.mpr fun _ ↦ (h (by omega)).elim) _)⟩,
      Complex.mittagLeffler_def]; congr 1; ext n; dsimp only [mlTerm]
    rw [ite_eq_left_iff.mpr fun h ↦ (h (Nat.mul_mod_right 3 n)).elim, one_mul, pow_mul,
      show (1 / 2 : ℂ) * ((3 * n : ℕ) : ℂ) + 1 = (3 / 2 : ℂ) * (n : ℂ) + 1 by push_cast; ring]
  rw [← htri, ← hcomb, heven]; simp only [ml, Complex.mittagLeffler_def, mlTerm]
private lemma ascPoch_two (n : ℕ) : (ascPochhammer ℂ n).eval 2 = ((n + 1).factorial : ℂ) := by
  induction n with | zero => simp | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (k + 1)]; push_cast; ring
private lemma hasDerivAt_ml_half (w : ℂ) :
    HasDerivAt (ml (1 / 2) 1) (2 * ml (1 / 2) (1 / 2) w) w := by
  refine (Complex.hasDerivAt_mittagLeffler (α := 1 / 2) (by norm_num) 1 w).congr_deriv ?_
  dsimp only [ml]; rw [Complex.prabhakar_def, Complex.mittagLeffler_def, ← tsum_mul_left]
  congr 1; ext n; have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  let sr : ℝ := (1 / 2 : ℝ) * n + 1 / 2; have h0 : 0 < sr := by dsimp [sr]; positivity
  have hs_ne : (sr : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hGs_ne := Complex.Gamma_ofReal sr ▸ Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos h0).ne'
  rw [ascPoch_two, Nat.factorial_succ, Nat.cast_mul,
    show (1 / 2 : ℂ) * n + (1 / 2 + 1) = (sr : ℂ) + 1 by dsimp [sr]; push_cast; ring,
    show (1 / 2 : ℂ) * n + 1 / 2 = (sr : ℂ) by dsimp [sr]; push_cast; ring,
    show ((n + 1 : ℕ) : ℂ) = 2 * (sr : ℂ) by dsimp [sr]; push_cast; ring,
    Complex.Gamma_add_one (sr : ℂ) hs_ne]; field_simp [hfac, hs_ne, hGs_ne]
private lemma hasDerivAt_cRpow (p : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun s : ℝ ↦ cRpow s p) ((((p * u ^ (p - 1)) : ℝ) : ℂ)) u :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u (Real.hasDerivAt_rpow_const (Or.inl hu.ne'))
private lemma hasDerivAt_rayBranch (c : ℂ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (rayBranch c)
      (c * cRpow u (-(1 / 2 : ℝ)) * ml (1 / 2) (1 / 2) (c * cRpow u (1 / 2))) u :=
  ((hasDerivAt_ml_half _).scomp u ((hasDerivAt_cRpow (1 / 2) hu).const_mul c)).congr_deriv
    (by rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, smul_eq_mul]; push_cast; ring)
private lemma deriv_rayBranch_eq (c : ℂ) {u : ℝ} (hu : 0 < u) :
    deriv (rayBranch c) u =
      c * (Complex.Gamma (1 / 2))⁻¹ * cRpow u (-(1 / 2 : ℝ)) + c ^ 2 * rayBranch c u := by
  rw [(hasDerivAt_rayBranch c hu).deriv]; let w : ℂ := c * cRpow u (1 / 2)
  have hshift := Complex.mittagLeffler_sub_inv_Gamma (α := 1 / 2) (by norm_num) (1 / 2) w
  have hpow : cRpow u (-(1 / 2 : ℝ)) * cRpow u (1 / 2) = 1 := by
    rw [cRpow, cRpow, ← Complex.ofReal_mul, ← Real.rpow_add hu, neg_add_cancel, Real.rpow_zero]
    exact Complex.ofReal_one
  rw [show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num] at hshift
  change c * cRpow u (-(1 / 2 : ℝ)) * ml (1 / 2) (1 / 2) w = _; rw [show ml (1 / 2) (1 / 2) w =
    (Complex.Gamma (1 / 2))⁻¹ + w * ml (1 / 2) 1 w by linear_combination hshift]
  dsimp only [w]; linear_combination c ^ 2 * rayBranch c u * hpow
private lemma hasDerivAt_deriv_rayBranch (c : ℂ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (deriv (rayBranch c))
      (-(1 / 2 : ℂ) * c * (Complex.Gamma (1 / 2))⁻¹ * cRpow u (-(3 / 2 : ℝ)) +
        c ^ 3 * cRpow u (-(1 / 2 : ℝ)) * ml (1 / 2) (1 / 2) (c * cRpow u (1 / 2))) u :=
  ((((hasDerivAt_cRpow (-(1 / 2 : ℝ)) hu).const_mul (c * (Complex.Gamma (1 / 2))⁻¹)).add
    ((hasDerivAt_rayBranch c hu).const_mul (c ^ 2))).congr_deriv
    (by rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by ring]; push_cast; ring)).congr_of_eventuallyEq
    (eventuallyEq_of_mem (Ioi_mem_nhds hu) fun _ hs ↦ deriv_rayBranch_eq c hs)
private lemma tendsto_deriv_two_rayBranch {c : ℂ} (hc_arg : 3 * Real.pi / 8 ≤ |c.arg|) :
    Tendsto (fun u : ℝ ↦ deriv (deriv (rayBranch c)) u) atTop (𝓝 0) := by
  have hπ := Real.pi_pos
  obtain ⟨C₁, hC₁, hbd⟩ := Complex.exists_norm_mittagLeffler_le_div_one_add_norm (α := 1 / 2)
    (by norm_num) (1 / 2) (r := 3 * Real.pi / 8) (by linarith) (lt_min (by linarith) (by linarith))
  push_cast at hbd; let K₁ := ‖-(1 / 2 : ℂ) * c * (Complex.Gamma (1 / 2))⁻¹‖; let K₂ := ‖c‖ ^ 3 * C₁
  have hlim : Tendsto (fun u : ℝ ↦ K₁ * u ^ (-(3 / 2 : ℝ)) + K₂ * u ^ (-(1 / 2 : ℝ)))
      atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).const_mul K₁).add
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul K₂)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim)
  filter_upwards [eventually_gt_atTop 0] with u hu
  rw [sub_zero, (hasDerivAt_deriv_rayBranch c hu).deriv]
  have hml_le : ‖ml (1 / 2) (1 / 2) (c * cRpow u (1 / 2))‖ ≤ C₁ :=
    (hbd _ (by dsimp only [cRpow]; rw [mul_comm c, Complex.arg_real_mul c
      (Real.rpow_pos_of_pos hu _)]; exact hc_arg)).trans
      (div_le_self hC₁.le (le_add_of_nonneg_right (norm_nonneg _)))
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [cRpow, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu.le _)]
  · rw [cRpow, norm_mul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hu.le _), mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hml_le (pow_nonneg (norm_nonneg c) 3)) (Real.rpow_nonneg hu.le _)
private noncomputable def rayArg (u : ℝ) : ℂ :=
  cRpow u (3 / 2) * Complex.exp (Complex.I * (3 * (Real.pi : ℂ) / 4))
private lemma norm_rayArg {u : ℝ} (hu : 0 ≤ u) : ‖rayArg u‖ = u ^ (3 / 2 : ℝ) := by
  rw [rayArg, cRpow, norm_mul, show Complex.exp (Complex.I * (3 * (Real.pi : ℂ) / 4)) =
    cExpI (3 * Real.pi / 4) by dsimp [cExpI]; push_cast; rfl, norm_cExpI, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu _)]
private noncomputable def rayProfile (u : ℝ) : ℂ := ml (3 / 2) 1 (rayArg u)
private lemma rayProfile_zero : rayProfile 0 = 1 := by
  dsimp only [rayProfile, rayArg, cRpow, ml]; rw [Real.zero_rpow (by norm_num), Complex.ofReal_zero,
    zero_mul, Complex.mittagLeffler_zero, Complex.Gamma_one, inv_one]
private lemma rayBranchAngles :
    3 * Real.pi / 8 ≤ |(-eQuarter).arg| ∧ 3 * Real.pi / 8 ≤ |(ζ₃ * eQuarter).arg| ∧
      3 * Real.pi / 8 ≤ |(ζ₃ ^ 2 * eQuarter).arg| := by
  have hπ := Real.pi_pos
  have harg (θ : ℝ) (hlo : -Real.pi < θ) (hhi : θ ≤ Real.pi) (h : 3 * Real.pi / 8 ≤ |θ|) :
      3 * Real.pi / 8 ≤ |(Complex.exp ((θ : ℂ) * Complex.I)).arg| := by
    rw [Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I ⟨hlo, hhi⟩]; exact h
  have hc₀ : -eQuarter = Complex.exp (((-3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    rw [show ((-3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I =
      Complex.I * ((Real.pi : ℂ) / 4) - (Real.pi : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_sub, Complex.exp_pi_mul_I]; ring
  have hc₁ : ζ₃ * eQuarter = Complex.exp (((11 * Real.pi / 12 : ℝ) : ℂ) * Complex.I) := by
    dsimp only [ζ₃, eQuarter]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hc₂ : ζ₃ ^ 2 * eQuarter = Complex.exp (((-5 * Real.pi / 12 : ℝ) : ℂ) * Complex.I) := by
    dsimp only [ζ₃, eQuarter]; rw [← Complex.exp_nat_mul, ← Complex.exp_add,
      show (2 : ℕ) * (Complex.I * (2 * (Real.pi : ℂ) / 3)) + Complex.I * ((Real.pi : ℂ) / 4) =
      ((-5 * Real.pi / 12 : ℝ) : ℂ) * Complex.I + 2 * (Real.pi : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  exact ⟨hc₀ ▸ harg _ (by linarith) (by linarith) (by rw [abs_of_neg (by linarith)]; linarith),
    hc₁ ▸ harg _ (by linarith) (by linarith) (by rw [abs_of_pos (by positivity)]; linarith),
    hc₂ ▸ harg _ (by linarith) (by linarith) (by rw [abs_of_neg (by linarith)]; linarith)⟩
private lemma rayProfile_eq_trisection {u : ℝ} (hu : 0 ≤ u) :
    rayProfile u = (2 / 3 : ℂ) * cExpI u +
      (1 / 3 : ℂ) * (-rayBranch (-eQuarter) u + rayBranch (ζ₃ * eQuarter) u +
        rayBranch (ζ₃ ^ 2 * eQuarter) u) := by
  let v : ℂ := cRpow u (1 / 2) * eQuarter
  have hv2 : v ^ 2 = Complex.I * (u : ℂ) := by
    dsimp only [v, eQuarter, cRpow]; rw [mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul hu, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one,
      ← Complex.exp_nat_mul, show (2 : ℕ) * (Complex.I * ((Real.pi : ℂ) / 4)) =
        (Real.pi : ℂ) / 2 * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I, mul_comm]
  have hv3 : v ^ 3 = rayArg u := by
    dsimp only [v, eQuarter, rayArg, cRpow]; rw [mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul hu, show (1 / 2 : ℝ) * (3 : ℕ) = 3 / 2 by norm_num, ← Complex.exp_nat_mul,
      show (3 : ℕ) * (Complex.I * ((Real.pi : ℂ) / 4)) = Complex.I * (3 * (Real.pi : ℂ) / 4) by
        push_cast; ring]
  dsimp [rayProfile, rayBranch, cExpI]; rw [← hv3, ml_cubed v, hv2]; dsimp [v]; congr 2; ring_nf
private lemma rayProfile_bdd : ∃ M > 0, ∀ u : ℝ, 0 ≤ u → ‖rayProfile u‖ ≤ M := by
  have hπ := Real.pi_pos
  obtain ⟨C, hC, hbd⟩ := Complex.exists_norm_mittagLeffler_le_div_one_add_norm (α := 1 / 2)
    (by norm_num) 1 (r := 3 * Real.pi / 8) (by linarith) (lt_min (by linarith) (by linarith))
  push_cast at hbd; obtain ⟨h0, h1, h2⟩ := rayBranchAngles
  refine ⟨1 + C, by linarith, fun u hu ↦ ?_⟩; rcases hu.eq_or_lt with rfl | hu_pos
  · rw [rayProfile_zero, norm_one]; linarith
  · rw [rayProfile_eq_trisection hu]
    have hterm (c : ℂ) (hc : 3 * Real.pi / 8 ≤ |c.arg|) : ‖rayBranch c u‖ ≤ C :=
      (hbd _ (by dsimp only [cRpow]; rw [mul_comm c, Complex.arg_real_mul c
        (Real.rpow_pos_of_pos hu_pos _)]; exact hc)).trans
        (div_le_self hC.le (le_add_of_nonneg_right (norm_nonneg _)))
    have hexp : ‖(2 / 3 : ℂ) * cExpI u‖ ≤ 1 := by rw [norm_mul, norm_cExpI, mul_one]; norm_num
    let m₀ := rayBranch (-eQuarter) u; let m₁ := rayBranch (ζ₃ * eQuarter) u
    refine (norm_add_le _ _).trans (add_le_add hexp ?_)
    rw [norm_mul, show ‖(1 / 3 : ℂ)‖ = 1 / 3 by norm_num]
    linarith [norm_add_le (-m₀ + m₁) (rayBranch (ζ₃ ^ 2 * eQuarter) u), norm_add_le (-m₀) m₁,
      norm_neg m₀, hterm _ h0, hterm _ h1, hterm _ h2]
private noncomputable def rayBound : ℝ := rayProfile_bdd.choose
private lemma rayBound_pos : 0 < rayBound := rayProfile_bdd.choose_spec.1
private lemma norm_rayProfile_le {u : ℝ} (hu : 0 ≤ u) : ‖rayProfile u‖ ≤ rayBound :=
  rayProfile_bdd.choose_spec.2 u hu
private lemma hasDerivAt_rayProfile_two {u : ℝ} (hu : 0 < u) :
    DifferentiableAt ℝ rayProfile u ∧
      HasDerivAt (deriv rayProfile) (-(2 / 3 : ℂ) * cExpI u +
        (1 / 3 : ℂ) * (-deriv (deriv (rayBranch (-eQuarter))) u +
          deriv (deriv (rayBranch (ζ₃ * eQuarter))) u +
          deriv (deriv (rayBranch (ζ₃ ^ 2 * eQuarter))) u)) u := by
  let c₀ := -eQuarter; let c₁ := ζ₃ * eQuarter; let c₂ := ζ₃ ^ 2 * eQuarter
  let R₀ (r : ℝ) : ℂ := (2 / 3 : ℂ) * cExpI r +
    (1 / 3 : ℂ) * (-rayBranch c₀ r + rayBranch c₁ r + rayBranch c₂ r)
  let R₁ (s : ℝ) : ℂ := (2 / 3 : ℂ) * Complex.I * cExpI s +
    (1 / 3 : ℂ) * (-deriv (rayBranch c₀) s + deriv (rayBranch c₁) s + deriv (rayBranch c₂) s)
  have hexp (s : ℝ) : HasDerivAt cExpI (Complex.I * cExpI s) s :=
    ((Complex.hasDerivAt_exp (Complex.I * (s : ℂ))).scomp s
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id s)).const_mul
        Complex.I)).congr_deriv (by simp [smul_eq_mul])
  have hd1_rhs (s : ℝ) (hs : 0 < s) : HasDerivAt R₀ (R₁ s) s := by
    have hd (c : ℂ) := hasDerivAt_rayBranch c hs
    refine (((hexp s).const_mul (2 / 3 : ℂ)).add
      ((((hd c₀).neg.add (hd c₁)).add (hd c₂)).const_mul (1 / 3 : ℂ))).congr_deriv ?_
    dsimp only [R₁]; rw [(hd c₀).deriv, (hd c₁).deriv, (hd c₂).deriv]; ring
  have hev_ray (s : ℝ) (hs : 0 < s) : rayProfile =ᶠ[𝓝 s] R₀ :=
    eventuallyEq_of_mem (Ioi_mem_nhds hs) fun _ hr ↦ rayProfile_eq_trisection hr.le
  refine ⟨((hd1_rhs u hu).congr_of_eventuallyEq (hev_ray u hu)).differentiableAt, ?_⟩
  have hev_d1 : deriv rayProfile =ᶠ[𝓝 u] R₁ := eventuallyEq_of_mem (Ioi_mem_nhds hu) fun s hs ↦
    ((hd1_rhs s hs).congr_of_eventuallyEq (hev_ray s hs)).deriv
  have hd2 (c : ℂ) := hasDerivAt_deriv_rayBranch c hu
  refine (((((hexp u).const_mul ((2 / 3 : ℂ) * Complex.I)).congr_deriv
      (g' := -(2 / 3 : ℂ) * cExpI u) (by linear_combination (2 / 3 : ℂ) * cExpI u * Complex.I_sq)
      ).add ((((hd2 c₀).neg.add (hd2 c₁)).add (hd2 c₂)).const_mul (1 / 3 : ℂ))).congr_deriv
    ?_).congr_of_eventuallyEq hev_d1
  rw [(hd2 c₀).deriv, (hd2 c₁).deriv, (hd2 c₂).deriv]
private lemma norm_deriv_two_ge :
    ∃ U₀ > 0, ∀ u : ℝ, U₀ ≤ u → 1 / 2 ≤ ‖deriv (deriv rayProfile) u‖ := by
  obtain ⟨h0, h1, h2⟩ := rayBranchAngles
  let d (c : ℂ) := deriv (deriv (rayBranch c))
  have hrem_lim : Tendsto (fun u : ℝ ↦ (1 / 3 : ℂ) *
      (-d (-eQuarter) u + d (ζ₃ * eQuarter) u + d (ζ₃ ^ 2 * eQuarter) u)) atTop (𝓝 0) := by
    simpa only [neg_zero, add_zero, mul_zero] using
      ((((tendsto_deriv_two_rayBranch h0).neg.add (tendsto_deriv_two_rayBranch h1)).add
        (tendsto_deriv_two_rayBranch h2)).const_mul (1 / 3 : ℂ))
  obtain ⟨U₁, hU₁⟩ := Metric.tendsto_atTop.mp hrem_lim (1 / 6) (by norm_num)
  refine ⟨max U₁ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun u hu ↦ ?_⟩
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one ((le_max_right U₁ 1).trans hu)
  rw [(hasDerivAt_rayProfile_two hu0).2.deriv]
  have hrem : ‖(1 / 3 : ℂ) * (-d (-eQuarter) u + d (ζ₃ * eQuarter) u +
      d (ζ₃ ^ 2 * eQuarter) u)‖ < 1 / 6 := by
    simpa [dist_zero_right] using hU₁ u ((le_max_left U₁ 1).trans hu)
  have htri := norm_sub_norm_le (-(2 / 3 : ℂ) * cExpI u)
    (-((1 / 3 : ℂ) * (-d (-eQuarter) u + d (ζ₃ * eQuarter) u + d (ζ₃ ^ 2 * eQuarter) u)))
  rw [sub_neg_eq_add, norm_neg, norm_mul, norm_cExpI, mul_one,
    show ‖-(2 / 3 : ℂ)‖ = 2 / 3 by norm_num] at htri; linarith
private lemma rlKer_le {t τ : ℝ} (hτ : τ ∈ Ioo 0 t) :
    0 ≤ rlKer t τ ∧ rlKer t τ ≤ t ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2) := by
  have hG := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2)).le
  refine ⟨div_nonneg (Real.rpow_nonneg (sub_pos.mpr hτ.2).le _) hG, ?_⟩
  dsimp only [rlKer]; rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num]
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_rpow (sub_pos.mpr hτ.2).le (by linarith [hτ.1]) (by norm_num)) hG
private lemma mul_rlIntegral_ml (w : ℂ) {t : ℝ} (ht : 0 < t) :
    w * riemannLiouvilleIntegral (3 / 2) 0 (fun τ : ℝ ↦ ml (3 / 2) 1 (w * cRpow τ (3 / 2))) t =
      ml (3 / 2) 1 (w * cRpow t (3 / 2)) - 1 := by
  let c (k : ℕ) : ℂ := w ^ k / Complex.Gamma ((3 / 2 : ℂ) * (k : ℂ) + 1)
  let g (k : ℕ) (τ : ℝ) : ℂ := (rlKer t τ : ℂ) * (c k * cRpow τ ((3 : ℝ) / 2 * (k : ℝ)))
  let K : ℝ := t ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2)
  have hK_nn : 0 ≤ K :=
    div_nonneg (Real.rpow_nonneg ht.le _) (Real.Gamma_pos_of_pos (by norm_num)).le
  let B (k : ℕ) : ℝ :=
    K * ((‖w‖ * t ^ (3 / 2 : ℝ)) ^ k / ‖Complex.Gamma ((3 / 2 : ℂ) * (k : ℂ) + 1)‖)
  have hterm_bd (k : ℕ) (τ : ℝ) (hτ : τ ∈ Ioo 0 t) : ‖g k τ‖ ≤ B k := by
    dsimp only [g, c, K, B, cRpow]; obtain ⟨hker_nn, hker_le⟩ := rlKer_le hτ
    have hτ_le : τ ^ ((3 : ℝ) / 2 * (k : ℝ)) ≤ (t ^ (3 / 2 : ℝ)) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
      exact Real.rpow_le_rpow hτ.1.le hτ.2.le (by positivity)
    rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hker_nn,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hτ.1.le _)]
    exact mul_le_mul hker_le (by
      rw [div_mul_eq_mul_div, mul_pow]; exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hτ_le (pow_nonneg (norm_nonneg w) k)) (norm_nonneg _))
      (mul_nonneg (div_nonneg (pow_nonneg (norm_nonneg w) k) (norm_nonneg _))
        (Real.rpow_nonneg hτ.1.le _)) hK_nn
  have hsum_bd : Summable B := (Complex.summable_pow_div_norm_Gamma (by norm_num) 1
    (mul_nonneg (norm_nonneg w) (Real.rpow_nonneg ht.le _))).mul_left K
  have hg_int (k : ℕ) : IntegrableOn (g k) (Ioo 0 t) := by
    have hcont : ContinuousOn (g k) (Ioo 0 t) :=
      (Complex.continuous_ofReal.comp_continuousOn (((continuousOn_const.sub
        continuousOn_id).rpow_const fun _ (hs : _ ∈ Ioo 0 t) ↦ Or.inl (sub_pos.mpr hs.2).ne'
        ).div_const _)).mul (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_id.rpow_const fun _ (hs : _ ∈ Ioo 0 t) ↦ Or.inl hs.1.ne')))
    refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := B k)).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ using hterm_bd k τ hτ
  have hsum_int : Summable fun k : ℕ ↦ ∫ τ in Ioo 0 t, ‖g k τ‖ :=
    .of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ (setIntegral_mono_on (hg_int k).norm
        (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo (hterm_bd k)).trans_eq
        (by simp [ht.le])) (hsum_bd.mul_left t)
  have hrl_eq : riemannLiouvilleIntegral (3 / 2) 0
      (fun τ : ℝ ↦ ml (3 / 2) 1 (w * cRpow τ (3 / 2))) t = ∑' k : ℕ, ∫ τ in Ioo 0 t, g k τ := by
    rw [riemannLiouvilleIntegral_def,
      (hasSum_integral_of_summable_integral_norm hg_int hsum_int).tsum_eq]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_; dsimp only [ml, g, c, cRpow]
    rw [Complex.real_smul, Complex.mittagLeffler_def, ← tsum_mul_left]; congr 1; ext k
    rw [mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hτ.1.le,
      mul_div_right_comm]
  rw [hrl_eq, ← tsum_mul_left]
  have hk_int (k : ℕ) : w * ∫ τ in Ioo 0 t, g k τ =
      (w * cRpow t (3 / 2)) ^ (k + 1) / Complex.Gamma ((3 / 2 : ℂ) * ((k + 1 : ℕ) : ℂ) + 1) := by
    have hpull : (∫ τ in Ioo 0 t, g k τ) = c k * ((riemannLiouvilleIntegral (3 / 2) 0
        (fun τ : ℝ ↦ (τ - 0) ^ ((3 : ℝ) / 2 * (k : ℝ))) t : ℝ) : ℂ) := by
      rw [← Complex.ofRealLI_apply, riemannLiouvilleIntegral_def,
        ← Complex.ofRealLI.integral_comp_comm, setIntegral_congr_fun measurableSet_Ioo
          (g := fun τ ↦ c k * Complex.ofRealLI (rlKer t τ • (τ - 0) ^ ((3 : ℝ) / 2 * (k : ℝ))))
          fun τ _ ↦ by
            dsimp only [g, cRpow, Complex.ofRealLI_apply]
            rw [sub_zero, smul_eq_mul, Complex.ofReal_mul]; ring, integral_const_mul]
    rw [hpull, riemannLiouvilleIntegral_sub_rpow (by norm_num : (0 : ℝ) < 3 / 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) k] : -1 < (3 : ℝ) / 2 * (k : ℝ)) ht, sub_zero,
      Complex.ofReal_mul, Complex.ofReal_div, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal]
    have hG0 : Complex.Gamma ((3 / 2 : ℂ) * (k : ℂ) + 1) ≠ 0 := by
      rw [show (3 / 2 : ℂ) * (k : ℂ) + 1 = (((3 : ℝ) / 2 * k + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.Gamma_ofReal]
      exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by positivity)).ne'
    dsimp only [c, cRpow]; rw [show ((t ^ ((3 : ℝ) / 2 + (3 : ℝ) / 2 * k) : ℝ) : ℂ) =
        ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) ^ (k + 1) by
        rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]; congr 2
        push_cast; ring,
      show (((3 : ℝ) / 2 * k + 1 : ℝ) : ℂ) = (3 / 2 : ℂ) * k + 1 by push_cast; ring,
      show (((3 : ℝ) / 2 + (3 : ℝ) / 2 * k + 1 : ℝ) : ℂ) = (3 / 2 : ℂ) * (k + 1 : ℕ) + 1 by
        push_cast; ring]
    set G₁ := Complex.Gamma ((3 / 2 : ℂ) * (k + 1 : ℕ) + 1)
    rw [div_eq_mul_inv (w ^ k), div_eq_mul_inv _ G₁, mul_pow, pow_succ']
    linear_combination w * w ^ k * G₁⁻¹ * ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) ^ (k + 1) *
      inv_mul_cancel₀ hG0
  simp_rw [hk_int]; dsimp only [ml]
  rw [Complex.mittagLeffler_def, ((Complex.summable_norm_mittagLeffler_term (α := 3 / 2)
    (by norm_num) 1 (w * cRpow t (3 / 2))).of_norm).tsum_eq_zero_add]; simp [Complex.Gamma_one]
private noncomputable def eigVal (n : ℕ) : ℂ := rayArg ((n + 1 : ℕ) : ℝ)
private lemma eigVal_ne_zero (n : ℕ) : eigVal n ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne')
    (Complex.exp_ne_zero _)
private lemma rayProfile_natScale (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    rayProfile (natScale n t) = ml (3 / 2) 1 (eigVal n * cRpow t (3 / 2)) := by
  dsimp only [rayProfile, rayArg, eigVal, natScale, cRpow]
  rw [Real.mul_rpow (by positivity) ht, Complex.ofReal_mul]; congr 1; ring
private lemma tendsto_rayProfile_cofinite {t : ℝ} (ht : 0 < t) (x : C₀(ℕ, ℂ)) :
    Tendsto (fun n : ℕ ↦ rayProfile (natScale n t) * x n) cofinite (𝓝 0) := by
  rw [Nat.cofinite_eq_atTop]; have h1 := x.tendsto_cofinite.norm
  rw [Nat.cofinite_eq_atTop, norm_zero] at h1
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa using h1.const_mul rayBound))
  rw [sub_zero, norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_rayProfile_le (by positivity)) (norm_nonneg _)
/-- Diagonal operator family on $C_0(\mathbb{N}, \mathbb{C})$ equal to $0$ for $t \le 0$ and
$x_n \mapsto E_{3/2, 1}((n + 1)^{3/2}\mathrm{e}^{3\pi\mathrm{i}/4} t^{3/2}) x_n$ for $t > 0$. -/
noncomputable def boundaryCosineCLM (t : ℝ) : C₀(ℕ, ℂ) →L[ℝ] C₀(ℕ, ℂ) := by
  classical
  exact if ht : 0 < t then
    LinearMap.mkContinuous
      { toFun := fun x ↦ ZeroAtInftyContinuousMap.mkOfDiscrete
          (fun n ↦ rayProfile (natScale n t) * x n) (tendsto_rayProfile_cofinite ht x)
        map_add' := fun x y ↦ by ext n; simp [mul_add]
        map_smul' := fun c x ↦ by ext n; simp [Complex.real_smul, mul_left_comm] }
      rayBound fun x ↦ (ZeroAtInftyContinuousMap.norm_le
        (mul_nonneg rayBound_pos.le (norm_nonneg x))).mpr fun n ↦ by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete, norm_mul]
          exact mul_le_mul (norm_rayProfile_le (by positivity))
            (ZeroAtInftyContinuousMap.norm_coe_le_norm x n) (norm_nonneg _) rayBound_pos.le
  else 0
@[simp, grind =]
theorem boundaryCosineCLM_of_nonpos {t : ℝ} (ht : t ≤ 0) : boundaryCosineCLM t = 0 := by
  classical simp [boundaryCosineCLM, ht.not_gt]
private lemma boundaryCosine_apply {t : ℝ} (ht : 0 < t) (x : C₀(ℕ, ℂ)) (n : ℕ) :
    boundaryCosineCLM t x n = rayProfile (natScale n t) * x n := by
  classical simp [boundaryCosineCLM, ht]
/-- Coordinate evaluation of `boundaryCosineCLM t` for $t > 0$. -/
theorem boundaryCosineCLM_apply_of_pos {t : ℝ} (ht : 0 < t) (x : C₀(ℕ, ℂ)) (n : ℕ) :
    boundaryCosineCLM t x n = Complex.mittagLeffler (3 / 2) 1
      (((((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (3 * (Real.pi : ℂ) / 4)) * ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ)) * x n := by
  rw [boundaryCosine_apply ht, rayProfile_natScale n ht.le]; rfl
private lemma norm_boundaryCosine_le (t : ℝ) (x : C₀(ℕ, ℂ)) :
    ‖boundaryCosineCLM t x‖ ≤ rayBound * ‖x‖ := by
  rcases le_or_gt t 0 with ht | ht
  · simp [boundaryCosineCLM_of_nonpos ht, mul_nonneg rayBound_pos.le (norm_nonneg x)]
  · refine (ZeroAtInftyContinuousMap.norm_le (mul_nonneg rayBound_pos.le (norm_nonneg x))).mpr
      fun n ↦ ?_; rw [boundaryCosine_apply ht, norm_mul]
    exact mul_le_mul (norm_rayProfile_le (by positivity))
      (ZeroAtInftyContinuousMap.norm_coe_le_norm x n) (norm_nonneg _) rayBound_pos.le
private lemma continuous_rayArg : Continuous rayArg :=
  (Complex.continuous_ofReal.comp (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num))).mul
    continuous_const
private lemma continuous_rayProfile : Continuous rayProfile :=
  (Complex.differentiable_mittagLeffler (by norm_num) 1).continuous.comp continuous_rayArg
private lemma tendsto_c0_diag {φ : ℝ → ℂ} (hφ_cont : Continuous φ) {C : ℝ} (hC_pos : 0 < C)
    (hφ_bd : ∀ u ≥ 0, ‖φ u‖ ≤ C) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {l : Filter ℝ} (hl : l ≤ 𝓝 t₀)
    (hl_nn : ∀ᶠ t in l, 0 ≤ t) {F : ℝ → C₀(ℕ, ℂ)} {x y : C₀(ℕ, ℂ)}
    (hy : ∀ n, y n = φ (natScale n t₀) * x n)
    (hF : ∀ᶠ t in l, ∀ n, F t n = φ (natScale n t) * x n) : Tendsto F l (𝓝 y) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have hx0 := x.tendsto_cofinite.norm; rw [Nat.cofinite_eq_atTop, norm_zero] at hx0
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx0 (ε / (4 * C)) (by positivity)
  have hB : ∀ᶠ t in l, ∀ n : ℕ, ‖F t n - y n‖ ≤ (2 * C) * ‖x n‖ := by
    filter_upwards [hl_nn, hF] with t ht0 htF n; rw [htF n, hy n, ← sub_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    linarith [norm_sub_le (φ (natScale n t)) (φ (natScale n t₀)),
      hφ_bd (natScale n t) (mul_nonneg (by positivity) ht0),
      hφ_bd (natScale n t₀) (mul_nonneg (by positivity) ht₀)]
  have hfin : ∀ᶠ t in l, ∀ n ∈ (Finset.range N : Set ℕ), ‖F t n - y n‖ ≤ ε / 2 :=
    (Finset.finite_toSet (Finset.range N)).eventually_all.mpr fun n _ ↦ by
      have hc : ContinuousAt (fun t : ℝ ↦ φ (natScale n t)) t₀ :=
        (hφ_cont.comp (continuous_const.mul continuous_id)).continuousAt
      have hpt : Tendsto (fun t ↦ F t n) l (𝓝 (y n)) := by
        rw [hy n]; exact ((hc.tendsto.mono_left hl).mul_const (x n)).congr'
          (by filter_upwards [hF] with t ht using (ht n).symm)
      filter_upwards [(Metric.tendsto_nhds.mp hpt) (ε / 2) (half_pos hε)] with t ht
      exact (dist_eq_norm (F t n) (y n) ▸ ht).le
  filter_upwards [hB, hfin] with t ht_bd ht_fin; rw [dist_eq_norm]
  refine ((ZeroAtInftyContinuousMap.norm_le (half_pos hε).le).mpr fun n ↦ ?_).trans_lt
    (half_lt_self hε)
  change ‖F t n - y n‖ ≤ ε / 2; rcases lt_or_ge n N with hlt | hge
  · exact ht_fin n (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt))
  · exact (ht_bd n).trans ((mul_le_mul_of_nonneg_left
      (by simpa [Real.dist_eq, abs_norm] using (hN n hge).le : ‖x n‖ ≤ ε / (4 * C))
      (by positivity)).trans_eq (by field_simp [hC_pos.ne']; ring))
private lemma continuousOn_boundaryCosine (x : C₀(ℕ, ℂ)) :
    ContinuousOn (fun t ↦ boundaryCosineCLM t x) (Ioi 0) :=
  fun t₀ (ht₀ : 0 < t₀) ↦ ContinuousAt.continuousWithinAt <|
    tendsto_c0_diag (x := x) (t₀ := t₀) continuous_rayProfile rayBound_pos
      (fun _ hu ↦ norm_rayProfile_le hu) ht₀.le le_rfl
      (eventually_of_mem (Ioi_mem_nhds ht₀) fun _ ht ↦ ht.le) (boundaryCosine_apply ht₀ x)
      (eventually_of_mem (Ioi_mem_nhds ht₀) fun _ ht n ↦ boundaryCosine_apply ht x n)
private lemma opRL_boundaryCosine_apply {t : ℝ} (ht : 0 < t) (x : C₀(ℕ, ℂ)) (n : ℕ) :
    opRLIntegralVal (3 / 2) boundaryCosineCLM t x n =
      (eigVal n)⁻¹ * (rayProfile (natScale n t) - 1) * x n := by
  have hint : IntegrableOn (fun τ : ℝ ↦ rlKer t τ • boundaryCosineCLM τ x) (Ioo 0 t) := by
    have hcont : ContinuousOn (fun τ : ℝ ↦ rlKer t τ • boundaryCosineCLM τ x) (Ioo 0 t) :=
      (((continuousOn_const.sub continuousOn_id).rpow_const fun _ (hτ : _ ∈ Ioo 0 t) ↦
        Or.inl (sub_pos.mpr hτ.2).ne').div_const _).smul
        ((continuousOn_boundaryCosine x).mono fun _ (hτ : _ ∈ Ioo 0 t) ↦ hτ.1)
    refine (integrableOn_const (hs := measure_Ioo_lt_top.ne)
      (C := (t ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2)) * (rayBound * ‖x‖))).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    obtain ⟨hker_nn, hker_le⟩ := rlKer_le hτ; rw [norm_smul, Real.norm_of_nonneg hker_nn]
    exact mul_le_mul hker_le (norm_boundaryCosine_le τ x) (norm_nonneg _)
      (div_nonneg (Real.rpow_nonneg ht.le _) (Real.Gamma_pos_of_pos (by norm_num)).le)
  rw [opRLIntegralVal_def, riemannLiouvilleIntegral_def,
    ← ZeroAtInftyContinuousMap.evalCLM_apply ℝ (α := ℕ) (β := ℂ) n,
    ← (c0Eval n).integral_comp_comm hint]
  have hcongr : (∫ τ in Ioo 0 t, c0Eval n (rlKer t τ • boundaryCosineCLM τ x)) =
      (riemannLiouvilleIntegral (3 / 2) 0 (fun τ : ℝ ↦ ml (3 / 2) 1 (eigVal n * cRpow τ (3 / 2)))
        t) * x n := by
    rw [riemannLiouvilleIntegral_def, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_; dsimp only [c0Eval]
    rw [ZeroAtInftyContinuousMap.evalCLM_apply, smul_apply, boundaryCosine_apply hτ.1,
      rayProfile_natScale n hτ.1.le, Complex.real_smul, Complex.real_smul, mul_assoc]
  rw [hcongr, rayProfile_natScale n ht.le, ← mul_rlIntegral_ml (eigVal n) ht,
    inv_mul_cancel_left₀ (eigVal_ne_zero n)]
/-- `boundaryCosineCLM` is a general fractional cosine operator family of order $\gamma = 3/2$ and
type $\delta = 1$ on $C_0(\mathbb{N}, \mathbb{C})$. -/
theorem isFractionalCosineFamily_boundaryCosineCLM :
    IsFractionalCosineFamily (3 / 2) 1 boundaryCosineCLM := by
  refine ⟨continuousOn_boundaryCosine, fun x ↦ ?_, fun t s ht hs ↦ ?_, fun t s ht hs x ↦ ?_⟩
  · rw [show (2 : ℝ) - 3 / 2 - 1 * (2 - 3 / 2) = 0 by norm_num,
      show (3 : ℝ) / 2 + 1 * (2 - 3 / 2) - 1 = 1 by norm_num, Real.Gamma_one, inv_one, one_smul]
    simp_rw [Real.rpow_zero, one_smul]
    exact tendsto_c0_diag (x := x) (t₀ := 0) continuous_rayProfile rayBound_pos
      (fun _ hu ↦ norm_rayProfile_le hu) le_rfl nhdsWithin_le_nhds
      (eventually_of_mem self_mem_nhdsWithin fun _ (ht : 0 < _) ↦ ht.le)
      (fun n ↦ by rw [natScale, mul_zero, rayProfile_zero, one_mul])
      (eventually_of_mem self_mem_nhdsWithin fun _ ht n ↦ boundaryCosine_apply ht x n)
  · ext x n; simp only [ContinuousLinearMap.comp_apply, boundaryCosine_apply ht,
      boundaryCosine_apply hs]; ring
  · ext n; rw [show (3 : ℝ) / 2 + 1 * (2 - 3 / 2) - 1 = 1 by norm_num]
    simp only [rlKernel_one, one_smul, sub_apply, boundaryCosine_apply hs,
      opRL_boundaryCosine_apply ht, opRL_boundaryCosine_apply hs, boundaryCosine_apply ht]; ring
private lemma tendsto_succ_rpow {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-p)) atTop (𝓝 0) :=
  ((tendsto_rpow_neg_atTop hp).comp
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).congr
    fun _ ↦ by dsimp only [Function.comp_apply]; push_cast; rfl
/-- Power-decaying sequence $x_n = (n + 1)^{-7/4}$ in $C_0(\mathbb{N}, \mathbb{C})$ belonging to
$D(\mathcal{A})$ for `boundaryCosineCLM`. -/
noncomputable def boundaryDomainVec : C₀(ℕ, ℂ) :=
  ZeroAtInftyContinuousMap.mkOfDiscrete (fun n ↦ cRpow ((n + 1 : ℕ) : ℝ) (-(7 / 4 : ℝ)))
    (by rw [Nat.cofinite_eq_atTop]
        exact ((Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).comp
          (tendsto_succ_rpow (by norm_num : (0 : ℝ) < 7 / 4))).congr fun _ ↦ rfl)
@[simp, grind =]
theorem boundaryDomainVec_apply (n : ℕ) :
    boundaryDomainVec n = ((((n + 1 : ℕ) : ℝ) ^ (-(7 / 4 : ℝ)) : ℝ) : ℂ) := by
  simp [boundaryDomainVec, cRpow]
private noncomputable def boundaryGenVec : C₀(ℕ, ℂ) :=
  ZeroAtInftyContinuousMap.mkOfDiscrete (fun n ↦ eigVal n * boundaryDomainVec n) (by
    rw [Nat.cofinite_eq_atTop]
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (tendsto_succ_rpow (by norm_num : (0 : ℝ) < 1 / 4)))
    rw [sub_zero, norm_mul, boundaryDomainVec_apply, eigVal, norm_rayArg (by positivity),
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_add (by positivity), show (3 / 2 : ℝ) + -(7 / 4 : ℝ) = -(1 / 4 : ℝ) by norm_num])
@[simp] private lemma boundaryGenVec_apply (n : ℕ) :
    boundaryGenVec n = eigVal n * boundaryDomainVec n := by simp [boundaryGenVec]
private lemma hasGenLimit_domainVec :
    HasFractionalCosineGenLimit (3 / 2) 1 boundaryCosineCLM boundaryDomainVec boundaryGenVec := by
  rw [hasFractionalCosineGenLimit_iff, show (2 : ℝ) * (3 / 2) + 1 * (2 - 3 / 2) - 1 = 5 / 2 by
      norm_num, show (2 : ℝ) - 2 * (3 / 2) - 1 * (2 - 3 / 2) = -(3 / 2 : ℝ) by norm_num,
    show (3 : ℝ) / 2 + 1 * (2 - 3 / 2) - 1 = 1 by norm_num]; simp_rw [rlKernel_one, one_smul]
  have hshift (u : ℝ) : rayProfile u - 1 = rayArg u * ml (3 / 2) (5 / 2) (rayArg u) := by
    have h := Complex.mittagLeffler_sub_inv_Gamma (α := 3 / 2) (by norm_num) 1 (rayArg u)
    simpa [rayProfile, ml, Complex.Gamma_one, show (3 / 2 : ℂ) + 1 = 5 / 2 by norm_num] using h
  have hml52_cont : Continuous (ml (3 / 2) (5 / 2)) :=
    (Complex.differentiable_mittagLeffler (α := 3 / 2) (by norm_num) (5 / 2)).continuous
  obtain ⟨B₁, hB₁⟩ := isCompact_closedBall (0 : ℂ) 1 |>.exists_bound_of_continuousOn
    hml52_cont.continuousOn; let B₀ : ℝ := max B₁ (rayBound + 1) + 1
  have : 0 < B₀ := lt_of_lt_of_le (by linarith [rayBound_pos] : (0 : ℝ) < rayBound + 1)
    ((le_max_right B₁ _).trans (by dsimp [B₀]; linarith))
  have hml52_bd (u : ℝ) (hu : 0 ≤ u) : ‖ml (3 / 2) (5 / 2) (rayArg u)‖ ≤ B₀ := by
    rcases le_or_gt u 1 with hu1 | hu1
    · exact (hB₁ _ (by rw [Metric.mem_closedBall, dist_zero_right, norm_rayArg hu]
                       exact Real.rpow_le_one hu hu1 (by norm_num))).trans
        ((le_max_left _ _).trans (by dsimp [B₀]; linarith))
    · have h1_le : 1 ≤ ‖rayArg u‖ := norm_rayArg hu ▸ Real.one_le_rpow hu1.le (by norm_num)
      have hprod : ‖rayArg u‖ * ‖ml (3 / 2) (5 / 2) (rayArg u)‖ ≤ rayBound + 1 := by
        rw [← norm_mul, ← hshift u]; exact (norm_sub_le (rayProfile u) 1).trans
          (by rw [norm_one]; linarith [norm_rayProfile_le hu])
      exact (by nlinarith [norm_nonneg (ml (3 / 2) (5 / 2) (rayArg u))] :
        ‖ml (3 / 2) (5 / 2) (rayArg u)‖ ≤ rayBound + 1).trans
        ((le_max_right _ _).trans (by dsimp [B₀]; linarith))
  have hG52_pos : 0 < Real.Gamma (5 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  let φ (u : ℝ) : ℂ := (Real.Gamma (5 / 2) : ℂ) * ml (3 / 2) (5 / 2) (rayArg u)
  refine tendsto_c0_diag (φ := φ) (x := boundaryGenVec) (t₀ := 0)
    (continuous_const.mul (hml52_cont.comp continuous_rayArg)) (C := Real.Gamma (5 / 2) * B₀)
    (by positivity) (fun u hu ↦ by
      dsimp only [φ]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hG52_pos.le]
      exact mul_le_mul_of_nonneg_left (hml52_bd u hu) hG52_pos.le)
    le_rfl nhdsWithin_le_nhds (eventually_of_mem self_mem_nhdsWithin fun _ (ht : 0 < _) ↦ ht.le)
    (fun n ↦ ?_) (eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) n ↦ ?_)
  · dsimp only [φ, rayArg, natScale, cRpow, ml]; rw [mul_zero, Real.zero_rpow (by norm_num),
      Complex.ofReal_zero, zero_mul, Complex.mittagLeffler_zero,
      show (5 / 2 : ℂ) = ((5 / 2 : ℝ) : ℂ) by norm_num, Complex.Gamma_ofReal, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hG52_pos.ne', Complex.ofReal_one, one_mul]
  · simp only [smul_apply, sub_apply, boundaryCosine_apply ht, Complex.real_smul,
      boundaryGenVec_apply, φ]
    have hray_sub : rayProfile (natScale n t) - 1 =
        (eigVal n * cRpow t (3 / 2)) * ml (3 / 2) (5 / 2) (rayArg (natScale n t)) := by
      rw [hshift]; congr 1; dsimp only [rayArg, eigVal, natScale, cRpow]
      rw [Real.mul_rpow (by positivity) ht.le, Complex.ofReal_mul]; ring
    have ht_inv : cRpow t (-(3 / 2 : ℝ)) * cRpow t (3 / 2) = 1 := by
      rw [cRpow, cRpow, ← Complex.ofReal_mul, ← Real.rpow_add ht]; simp
    rw [show rayProfile (natScale n t) * boundaryDomainVec n - boundaryDomainVec n =
      (rayProfile (natScale n t) - 1) * boundaryDomainVec n by ring, hray_sub]
    linear_combination (Real.Gamma (5 / 2) : ℂ) * ml (3 / 2) (5 / 2) (rayArg (natScale n t)) *
      eigVal n * boundaryDomainVec n * ht_inv
/-- `boundaryDomainVec` belongs to $D(\mathcal{A})$ for `boundaryCosineCLM`. -/
theorem boundaryDomainVec_mem_domain :
    boundaryDomainVec ∈ (fractionalCosineGenerator (3 / 2) 1 boundaryCosineCLM).domain :=
  ⟨boundaryGenVec, hasGenLimit_domainVec⟩
private lemma hasDerivAt_c0Eval {f : ℝ → C₀(ℕ, ℂ)} {f' : C₀(ℕ, ℂ)} {t : ℝ}
    (hf : HasDerivAt f f' t) (n : ℕ) : HasDerivAt (fun s ↦ f s n) (f' n) t :=
  (((c0Eval n).hasFDerivAt.comp_hasDerivAt t hf).congr_deriv
    (ZeroAtInftyContinuousMap.evalCLM_apply ℝ n _)).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ (ZeroAtInftyContinuousMap.evalCLM_apply ℝ n (f s)).symm)
private lemma hasDerivAt_natScale_mul {g : ℝ → ℂ} {g' : ℂ} {s : ℝ} (n : ℕ)
    (hg : HasDerivAt g g' (natScale n s)) :
    HasDerivAt (fun r ↦ g (natScale n r) * boundaryDomainVec n)
      ((((n + 1 : ℕ) : ℝ) : ℂ) * g' * boundaryDomainVec n) s :=
  ((hg.scomp s (((hasDerivAt_id s).const_mul ((n + 1 : ℕ) : ℝ)).congr_deriv (mul_one _))).mul_const
    (boundaryDomainVec n)).congr_deriv (by rw [Complex.real_smul])
/-- For every $t > 0$, the first derivative of $s \mapsto \mathrm{boundaryCosineCLM}(s)\,
\mathrm{boundaryDomainVec}$ fails to be differentiable at $t$. -/
theorem not_differentiableAt_deriv_boundaryCosineCLM {t : ℝ} (ht : 0 < t) :
    ¬ DifferentiableAt ℝ (deriv (fun s ↦ boundaryCosineCLM s boundaryDomainVec)) t := by
  intro hdiff2; let ω (s : ℝ) : C₀(ℕ, ℂ) := boundaryCosineCLM s boundaryDomainVec
  have hd1_coord (s : ℝ) (hs : 0 < s) (n : ℕ) : (deriv ω s) n =
      (((n + 1 : ℕ) : ℝ) : ℂ) * deriv rayProfile (natScale n s) * boundaryDomainVec n :=
    (hasDerivAt_c0Eval ((hasDerivAt_cosine_of_mem_domain (by norm_num) (by norm_num) zero_le_one
      isFractionalCosineFamily_boundaryCosineCLM boundaryDomainVec_mem_domain hs
      ).differentiableAt.hasDerivAt) n).unique ((hasDerivAt_natScale_mul n
      (hasDerivAt_rayProfile_two (by positivity : 0 < natScale n s)).1.hasDerivAt
      ).congr_of_eventuallyEq (eventuallyEq_of_mem (Ioi_mem_nhds hs) fun _ (hr : 0 < _) ↦
        boundaryCosine_apply hr boundaryDomainVec n))
  let v : C₀(ℕ, ℂ) := deriv (deriv ω) t
  have hv_coord (n : ℕ) : v n = (((n + 1 : ℕ) : ℝ) ^ 2 : ℂ) *
      deriv (deriv rayProfile) (natScale n t) * boundaryDomainVec n := by
    rw [(hasDerivAt_c0Eval hdiff2.hasDerivAt n).unique ((hasDerivAt_natScale_mul n
      (((hasDerivAt_rayProfile_two (by positivity : 0 < natScale n t)
        ).2.differentiableAt.hasDerivAt).const_mul (((n + 1 : ℕ) : ℝ) : ℂ))).congr_of_eventuallyEq
      (eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦ hd1_coord s hs n))]; ring
  obtain ⟨U₀, -, hU₀⟩ := norm_deriv_two_ge; obtain ⟨N₂, hN₂⟩ := exists_nat_gt (U₀ / t)
  have hv_lim := v.tendsto_cofinite.norm; rw [Nat.cofinite_eq_atTop, norm_zero] at hv_lim
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hv_lim (1 / 2) (by norm_num); let N : ℕ := max N₁ N₂
  have hsmall : ‖v N‖ < 1 / 2 := by simpa [Real.dist_eq, abs_norm] using hN₁ N (le_max_left _ _)
  have hd2_ge : 1 / 2 ≤ ‖deriv (deriv rayProfile) (natScale N t)‖ := hU₀ _
    (((div_lt_iff₀ ht).mp hN₂).le.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (le_max_right N₁ N₂).trans (Nat.le_succ N)) ht.le))
  have hpow_ge : 1 ≤ ((N + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)) (by norm_num)
  have hbig : 1 / 2 ≤ ‖v N‖ := by
    rw [hv_coord N, boundaryDomainVec_apply, norm_mul, norm_mul, norm_pow, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), mul_right_comm,
      ← Real.rpow_natCast _ 2, ← Real.rpow_add (by positivity),
      show ((2 : ℕ) : ℝ) + -(7 / 4 : ℝ) = 1 / 4 by norm_num]
    nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (N + 1 : ℕ)) (1 / 4 : ℝ)]
  linarith
/-- At $(\gamma, \delta) = (3/2, 1)$, $t \mapsto \mathrm{boundaryCosineCLM}(t)\,
\mathrm{boundaryDomainVec}$ is not a homogeneous strong solution on $(0, \infty)$. -/
theorem not_isHomogeneousStrongSolution_boundaryCosineCLM :
    ¬ IsHomogeneousStrongSolution (3 / 2) 1
      (fractionalCosineGenerator (3 / 2) 1 boundaryCosineCLM) boundaryDomainVec
      (fun t ↦ boundaryCosineCLM t boundaryDomainVec) := by
  intro hsol; have hc2 := (isHomogeneousStrongSolution_iff.mp hsol).2.1
  rw [funext (hilferCompanionIntegral_one_right (3 / 2) _)] at hc2
  exact not_differentiableAt_deriv_boundaryCosineCLM zero_lt_one
    (((hc2.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num)
      isOpen_Ioi.uniqueDiffOn).congr fun s hs ↦ by
        rw [iteratedDerivWithin_of_isOpen isOpen_Ioi hs, iteratedDeriv_one]).differentiableAt
      (Ioi_mem_nhds zero_lt_one))
/-- The totalized order-$2$ Hilfer derivative of $s \mapsto \mathrm{boundaryCosineCLM}(s)\,
\mathrm{boundaryDomainVec}$ at $(\gamma, \delta) = (3/2, 1)$ vanishes identically. -/
theorem hilferDerivTwo_boundaryCosineCLM_eq_zero (t : ℝ) :
    hilferDerivTwo (3 / 2) 1 (fun s ↦ boundaryCosineCLM s boundaryDomainVec) t = 0 := by
  rw [hilferDerivTwo_one_type (by norm_num), riemannLiouvilleIntegral_def,
    setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one,
        deriv_zero_of_not_differentiableAt (not_differentiableAt_deriv_boundaryCosineCLM hs.1),
        smul_zero], integral_zero]
/-- Even without any $C^2$ regularity guard, there exists $t > 0$ where `hilferDerivTwo (3 / 2) 1`
vanishes while $\mathcal{A}(\mathrm{boundaryCosineCLM}(t)\,\mathrm{boundaryDomainVec}) \neq 0$. -/
theorem exists_hilferDerivTwo_ne_generator_boundaryCosineCLM :
    ∃ (t : ℝ) (ht : 0 < t),
      hilferDerivTwo (3 / 2) 1 (fun s ↦ boundaryCosineCLM s boundaryDomainVec) t = 0 ∧
      fractionalCosineGenerator (3 / 2) 1 boundaryCosineCLM
        ⟨boundaryCosineCLM t boundaryDomainVec,
          cosine_mem_domain_generator isFractionalCosineFamily_boundaryCosineCLM ht
            boundaryDomainVec_mem_domain⟩ ≠ 0 := by
  by_contra! hall
  have hAx : fractionalCosineGenerator (3 / 2) 1 boundaryCosineCLM
      ⟨boundaryDomainVec, boundaryDomainVec_mem_domain⟩ = boundaryGenVec :=
    fractionalCosineGenerator_apply_iff.mpr hasGenLimit_domainVec
  have hzero_all (t : ℝ) (ht : 0 < t) : boundaryCosineCLM t boundaryGenVec = 0 := by
    rw [← hAx, ← fractionalCosineGenerator_cosine_eq isFractionalCosineFamily_boundaryCosineCLM ht
      boundaryDomainVec_mem_domain]; exact hall t ht (hilferDerivTwo_boundaryCosineCLM_eq_zero t)
  have hlim := isFractionalCosineFamily_boundaryCosineCLM.initLimit boundaryGenVec
  rw [show (2 : ℝ) - 3 / 2 - 1 * (2 - 3 / 2) = 0 by norm_num,
    show (3 : ℝ) / 2 + 1 * (2 - 3 / 2) - 1 = 1 by norm_num, Real.Gamma_one, inv_one,
    one_smul] at hlim; simp_rw [Real.rpow_zero, one_smul] at hlim
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hgen_zero : boundaryGenVec = 0 := tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦
      (hzero_all t ht).symm))
  have h0_eval : boundaryGenVec 0 = 0 := by rw [hgen_zero]; rfl
  rw [boundaryGenVec_apply, boundaryDomainVec_apply] at h0_eval
  exact mul_ne_zero (eigVal_ne_zero 0) (by norm_num) h0_eval
/-- For $T > 0$ at $(\gamma, \delta) = (3/2, 1)$ with $y = 0$ and $\eta = 0$, $t \mapsto
\mathrm{boundaryCosineCLM}(t)\,\mathrm{boundaryDomainVec}$ is not a Carathéodory solution. -/
theorem not_isInhomogeneousCaratheodorySolution_boundaryCosineCLM {T : ℝ} (hT : 0 < T) :
    ¬ IsInhomogeneousCaratheodorySolution (3 / 2) 1 T
      (fractionalCosineGenerator (3 / 2) 1 boundaryCosineCLM) boundaryDomainVec 0 0
      (fun t ↦ boundaryCosineCLM t boundaryDomainVec) := by
  intro hsol; have hae := (isInhomogeneousCaratheodorySolution_iff.mp hsol).2.2.1
  rw [funext (hilferCompanionIntegral_one_right (3 / 2) _)] at hae
  have hae_false : ∀ᵐ _ ∂(volume.restrict (Ioo 0 T)), False := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae] with t ht hd
    exact not_differentiableAt_deriv_boundaryCosineCLM ht.1 hd.1
  have hvol0 : (volume.restrict (Ioo 0 T)) univ = 0 := (ae_iff.mp hae_false).symm ▸ by simp
  rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero] at hvol0
  exact (ENNReal.ofReal_pos.mpr hT).ne' hvol0
/-- For $T > 0$ at $(\gamma, \delta) = (3/2, 1)$ with $y = 0 \in D(\mathcal{A})$ and $\eta = 0$,
$t \mapsto \mathrm{boundaryCosineCLM}(t)\,\mathrm{boundaryDomainVec}$ is not a strong solution. -/
theorem not_isInhomogeneousStrongSolution_boundaryCosineCLM {T : ℝ} (hT : 0 < T) :
    ¬ IsInhomogeneousStrongSolution (3 / 2) 1 T
      (fractionalCosineGenerator (3 / 2) 1 boundaryCosineCLM) boundaryDomainVec 0 0
      (fun t ↦ boundaryCosineCLM t boundaryDomainVec) :=
  fun hsol ↦ not_isInhomogeneousCaratheodorySolution_boundaryCosineCLM hT
    hsol.isInhomogeneousCaratheodorySolution

end Papers.arxiv_1907_11470
