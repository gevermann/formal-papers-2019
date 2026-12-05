module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Mohamd Saleem Lone,
   Pinaki Ranjan Ghosh, "Conformal image of an osculating curve on a smooth immersed surface",
   arXiv:1907.03597 (v1), https://arxiv.org/abs/1907.03597, DOI:
   https://doi.org/10.1016/j.geomphys.2020.103625. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1907_03597.OsculatingConformal
public import Papers.arxiv_1907_03597.TangentialAndGeodesicCurvature
public import Papers.arxiv_1907_03597.Geodesics

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Counterexamples to Source-Paper Discrepancies

Explicit, smooth, non-degenerate counterexamples demonstrating the falsity of the uncorrected
statements and formulas in `arXiv:1907.03597v1` (`main.tex`) that
are catalogued in `README.md#formalization-notes`.

## Main declarations

- `counterexample_def2_2_reciprocal_dilation`: refutes the reciprocal dilation formulas
  $\delta^2 \langle d\mathcal{G}_p(x_1), d\mathcal{G}_p(x_2) \rangle = \langle x_1, x_2 \rangle$
  and $ds / d\tilde{s} = \delta$ in Definition 2.2 (`main.tex:109, 115`).
- `counterexample_def2_4_normal_dot_nonzero`: refutes the wording $\sigma \cdot \vec{n} = 0$ in
  Definition 2.4 (`main.tex:127`) on the unit circle.
- `counterexample_binormal_cross_missing_areaElement`: refutes the omission of the area-element
  factor $W = \sqrt{EG - F^2}$ in the binormal cross-product display (`main.tex:149`).
- `counterexample_conformal_frenet_ratio_scaling`: refutes the claim $\tilde{\mu} / \tilde{\kappa}
  = \mu / \kappa$ in Section 3 (`main.tex:206, 211-212`).
- `counterexample_mongePatch_secondFundForm_missing_sqrt`, `counterexample_theorem_3_4_and_eq_273`,
  `counterexample_cor3_5_ii_and_cor3_7_i_asymptotic`,
  `counterexample_cor3_5_iii_and_cor3_6_ii_normalCurvature`: refutes the omitted square root in
  `\label{q20}` (`main.tex:242, 250`), the weights in Theorem 3.4 (`main.tex:232, 258`) and Eq.
  (`main.tex:273`), and the uncorrected invariance conditions in Corollaries 3.5–3.7
  (`main.tex:262-291`).
- `counterexample_christoffel_q12_typos`: refutes the typographical substitutions in
  $\Gamma^2_{22}$ and $\Gamma^2_{11}$ in `\label{q12}` (`main.tex:392-393`).
- `counterexample_geodesicCurvature_21k_q23_cor3_12`: refutes the omitted $1/W$ factor in
  `\label{21k}` (`main.tex:384-387`), the $\delta^2$ scaling in Theorem 3.11 `\label{q23}`
  (`main.tex:363, 424`), and the homothetic invariance claim in Corollary 3.12 (`main.tex:428-433`).

## Source correspondence

Each theorem corresponds directly to an entry in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_1907_03597

open PaperLib.Curvilinear InnerProductGeometry ParametricSurface Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Helper derivatives for standard surfaces and circles -/

section Helpers

private def flatCLM : ℝ² →L[ℝ] ℝ³ :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))

private lemma flatPlaneParam_eq_clm' (p : ℝ²) : flatPlaneParam p = flatCLM p := by
  ext k
  fin_cases k <;> simp [flatPlaneParam_def, flatCLM, EuclideanSpace.single]

private lemma contDiff_flat : ContDiff ℝ 2 flatPlaneParam := by
  have hfun : flatPlaneParam = fun q ↦ flatCLM q := funext flatPlaneParam_eq_clm'
  rw [hfun]
  exact flatCLM.contDiff

private lemma fderiv_flat_apply (p h : ℝ²) : fderiv ℝ flatPlaneParam p h = flatPlaneParam h := by
  have hfun : flatPlaneParam = fun q ↦ flatCLM q := funext flatPlaneParam_eq_clm'
  rw [hfun, flatCLM.hasFDerivAt.fderiv]

private lemma areaElement_flat (p : ℝ²) : areaElement flatPlaneParam p = 1 :=
  areaElement_flatPlaneParam p

private lemma normalCross_flat_ne (p : ℝ²) : normalCross flatPlaneParam p ≠ 0 :=
  (areaElement_ne_zero_iff flatPlaneParam p).mp (by simp)

private lemma hasDerivAt_circle (s : ℝ) :
    HasDerivAt unitCircleParam (toLp 2 ![-Real.sin s, Real.cos s]) s := by
  have hfun : unitCircleParam = fun t ↦
      Real.cos t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        Real.sin t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    funext t; ext k; fin_cases k <;> simp [unitCircleParam_def, EuclideanSpace.single]
  rw [hfun]
  have h := ((Real.hasDerivAt_cos s).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    ((Real.hasDerivAt_sin s).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  convert h using 1
  ext k; fin_cases k <;> simp [EuclideanSpace.single]

private lemma deriv_circle (s : ℝ) :
    deriv unitCircleParam s = toLp 2 ![-Real.sin s, Real.cos s] :=
  (hasDerivAt_circle s).deriv

private lemma contDiff_circle : ContDiff ℝ 2 unitCircleParam := by
  have hfun : unitCircleParam = fun t ↦
      Real.cos t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        Real.sin t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    funext t; ext k; fin_cases k <;> simp [unitCircleParam_def, EuclideanSpace.single]
  rw [hfun]
  exact ((Real.contDiff_cos).smul contDiff_const).add ((Real.contDiff_sin).smul contDiff_const)

private lemma deriv_flat_circle (s : ℝ) :
    deriv (surfaceCurve flatPlaneParam unitCircleParam) s =
      toLp 2 ![-Real.sin s, Real.cos s, 0] := by
  have hfun : surfaceCurve flatPlaneParam unitCircleParam = ⇑flatCLM ∘ unitCircleParam := by
    rw [surfaceCurve_def]; funext t; exact flatPlaneParam_eq_clm' (unitCircleParam t)
  rw [hfun, (flatCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_circle s)).deriv]
  ext k; fin_cases k <;> simp [flatCLM, EuclideanSpace.single]

private lemma norm_deriv_flat_circle (s : ℝ) :
    ‖deriv (surfaceCurve flatPlaneParam unitCircleParam) s‖ = 1 := by
  have hsq : ‖deriv (surfaceCurve flatPlaneParam unitCircleParam) s‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, deriv_flat_circle s,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp [dotProduct, Fin.sum_univ_three]
    have hc := Real.cos_sq_add_sin_sq s
    nlinarith
  nlinarith [norm_nonneg (deriv (surfaceCurve flatPlaneParam unitCircleParam) s)]

private lemma deriv_deriv_flat_circle (s : ℝ) :
    deriv (deriv (surfaceCurve flatPlaneParam unitCircleParam)) s =
      toLp 2 ![-Real.cos s, -Real.sin s, 0] := by
  have hfun : deriv (surfaceCurve flatPlaneParam unitCircleParam) =
      fun t ↦ (-Real.sin t) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        Real.cos t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    funext t; rw [deriv_flat_circle t]; ext k; fin_cases k <;> simp [EuclideanSpace.single]
  rw [hfun]
  have hd := (((Real.hasDerivAt_sin s).neg).smul_const
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
    ((Real.hasDerivAt_cos s).smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))
  have hd0 : deriv (fun t ↦ (-Real.sin t) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      Real.cos t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) s =
      (-Real.cos s) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (-Real.sin s) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := hd.deriv
  rw [hd0]
  ext k; fin_cases k <;> simp [EuclideanSpace.single]

private lemma norm_toLp3_one_of_sq {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    ‖(toLp 2 ![a, b, c] : ℝ³)‖ = 1 := by
  have hsq : ‖(toLp 2 ![a, b, c] : ℝ³)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two]
    change a * a + b * b + c * c = 1
    nlinarith
  nlinarith [norm_nonneg (toLp 2 ![a, b, c] : ℝ³)]

private lemma norm_toLp3_four : ‖(toLp 2 ![0, 0, 4] : ℝ³)‖ = 4 := by
  have hsq : ‖(toLp 2 ![0, 0, 4] : ℝ³)‖ ^ 2 = 16 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  nlinarith [norm_nonneg (toLp 2 ![0, 0, 4] : ℝ³)]

end Helpers

/-! ### Erratum 1: Reciprocal dilation formulas in Definition 2.2 (`main.tex:109, 115`) -/

/-- Under the homothety $\Psi(p) = 2 \Phi(p)$ ($\delta \equiv 2$) on the flat plane along the
unit-speed line $\gamma(s) = (s, 0)$, the true conformal inner-product law
$\langle d\Psi_0(e_0), d\Psi_0(e_0) \rangle = \delta^2 \langle d\Phi_0(e_0), d\Phi_0(e_0) \rangle$
holds, whereas the reciprocal formulas $\delta^2 \langle d\Psi_0(e_0), d\Psi_0(e_0) \rangle =
\langle d\Phi_0(e_0), d\Phi_0(e_0) \rangle$ (`main.tex:109`) and
$\|\sigma'(0)\| / \|\tilde{\sigma}'(0)\| = \delta(0)$ (`main.tex:115`) both fail
($16 \neq 1$ and $1/2 \neq 2$). -/
theorem counterexample_def2_2_reciprocal_dilation :
    let Ψ : ℝ² → ℝ³ := fun p ↦ (2 : ℝ) • flatPlaneParam p
    let δ : ℝ² → ℝ := fun _ ↦ 2
    let γ : ℝ → ℝ² := fun s ↦ toLp 2 ![s, 0]
    let e₀ : ℝ² := EuclideanSpace.single (0 : Fin 2) 1
    IsLocalConformalAt flatPlaneParam Ψ δ 0 ∧
      (δ 0) ^ 2 * inner ℝ (fderiv ℝ Ψ 0 e₀) (fderiv ℝ Ψ 0 e₀) ≠
        inner ℝ (fderiv ℝ flatPlaneParam 0 e₀) (fderiv ℝ flatPlaneParam 0 e₀) ∧
      ‖deriv (surfaceCurve flatPlaneParam γ) 0‖ / ‖deriv (surfaceCurve Ψ γ) 0‖ ≠ δ 0 := by
  intro Ψ δ γ e₀
  have hconf : IsLocalConformalAt flatPlaneParam Ψ δ 0 :=
    isLocalConformalAt_const_smul (contDiff_flat.differentiable (by norm_num) 0) (by norm_num)
  have hγ_eq : γ = fun s : ℝ ↦ s • e₀ := by
    funext s; ext k; fin_cases k <;> simp [γ, e₀, EuclideanSpace.single]
  have hγ_diff : DifferentiableAt ℝ γ 0 := by
    rw [hγ_eq]; exact (differentiableAt_id).smul_const e₀
  have hγ'0 : deriv γ 0 = e₀ := by
    rw [hγ_eq]
    have hd : HasDerivAt (fun s : ℝ ↦ s • e₀) e₀ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const e₀
    exact hd.deriv
  have hΦ_diff : DifferentiableAt ℝ flatPlaneParam (γ 0) :=
    contDiff_flat.differentiable (by norm_num) _
  have hΨ_diff : DifferentiableAt ℝ Ψ (γ 0) :=
    ((contDiff_const_smul (2 : ℝ)).comp contDiff_flat).differentiable (by norm_num) _
  have hnormΦ : ‖deriv (surfaceCurve flatPlaneParam γ) 0‖ = 1 := by
    rw [deriv_surfaceCurve hΦ_diff hγ_diff, hγ'0, paramTangent_def, paramTangent_def,
      fderiv_flat_apply, fderiv_flat_apply]
    have hv : (e₀ : ℝ²) 0 • flatPlaneParam (EuclideanSpace.single 0 1) +
        (e₀ : ℝ²) 1 • flatPlaneParam (EuclideanSpace.single 1 1) = toLp 2 ![1, 0, 0] := by
      ext k; fin_cases k <;> simp [e₀, flatPlaneParam_def, EuclideanSpace.single]
    rw [hv]
    exact norm_toLp3_one_of_sq (by norm_num)
  have hγ0 : γ 0 = 0 := by ext k; fin_cases k <;> simp [γ]
  have hnormΨ : ‖deriv (surfaceCurve Ψ γ) 0‖ = 2 := by
    rw [norm_deriv_surfaceCurve_conformal hΦ_diff hΨ_diff hγ_diff (hγ0 ▸ hconf), hnormΦ]
    simp [δ]
  refine ⟨hconf, ?_, ?_⟩
  · have hfΨ : fderiv ℝ Ψ 0 = (2 : ℝ) • fderiv ℝ flatPlaneParam 0 :=
      ((contDiff_flat.differentiable (by norm_num) 0).hasFDerivAt.const_smul (2 : ℝ)).fderiv
    rw [hfΨ, FunLike.coe_smul, Pi.smul_apply, fderiv_flat_apply]
    have hev : flatPlaneParam e₀ = toLp 2 ![1, 0, 0] := by
      ext k; fin_cases k <;> simp [e₀, flatPlaneParam_def, EuclideanSpace.single]
    rw [hev, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_toLp3_one_of_sq (by norm_num)]
    norm_num
  · rw [hnormΦ, hnormΨ]
    norm_num

/-! ### Erratum 2: Normal vs. binormal wording in Definition 2.4 (`main.tex:127`) -/

/-- The unit circle $\sigma(s) = (\cos s, \sin s, 0)$ on the flat plane is a genuine osculating
curve at $s = 0$ ($\langle \sigma(0), \vec{b}(0) \rangle = 0$), yet
$\langle \sigma(0), \vec{n}(0) \rangle = -1 \neq 0$, refuting the wording $\sigma \cdot \vec{n} = 0$
in Definition 2.4 (`main.tex:127`). -/
theorem counterexample_def2_4_normal_dot_nonzero :
    let σ := surfaceCurve flatPlaneParam unitCircleParam
    IsOsculatingCurveAt σ 0 ∧ inner ℝ (σ 0) (principalNormal σ 0) ≠ 0 := by
  intro σ
  have hσ2 : ContDiffAt ℝ 2 σ 0 :=
    contDiffAt_surfaceCurve contDiff_flat.contDiffAt contDiff_circle.contDiffAt
  have hunit : ∀ᶠ t in 𝓝 (0 : ℝ), ‖deriv σ t‖ = 1 :=
    Filter.Eventually.of_forall norm_deriv_flat_circle
  have hκ : frenetCurvature σ 0 = 1 := by
    rw [frenetCurvature_of_unitSpeed hσ2 hunit, deriv_deriv_flat_circle 0]
    exact norm_toLp3_one_of_sq (by simp)
  have hn0 : principalNormal σ 0 = toLp 2 ![-1, 0, 0] := by
    rw [principalNormal_def, curveNormalAccel_of_unitSpeed hσ2 hunit,
      ← frenetCurvature_of_unitSpeed hσ2 hunit, hκ, inv_one, one_smul, deriv_deriv_flat_circle 0]
    ext k; fin_cases k <;> simp
  have hosc : IsOsculatingCurveAt σ 0 := by
    refine isOsculatingCurveAt_of_eq_linear_comb (α := 0) (β := -1) ?_
    rw [zero_smul, zero_add, deriv_deriv_flat_circle 0]
    ext k; fin_cases k <;> simp [σ, surfaceCurve_apply, flatPlaneParam_def, unitCircleParam_def]
  refine ⟨hosc, ?_⟩
  rw [hn0, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  simp [σ, surfaceCurve_apply, flatPlaneParam_def, unitCircleParam_def, dotProduct,
    Fin.sum_univ_three]

/-! ### Erratum 3: Omitted area element $W$ in $\sigma' \times \sigma''$ (`main.tex:149`) -/

/-- On the scaled plane $\Phi(u, v) = (2u, 2v, 0)$ (where $W = 4 \neq 1$), along the unit-speed
circle $\gamma(s) = (\tfrac{1}{2}\cos s, \tfrac{1}{2}\sin s)$ at $s = 0$, the true cross product
$\sigma'(0) \times \sigma''(0) = (0, 0, 1)$ includes the area element $W = 4$, whereas the formula
in `main.tex:149` omits $W$ and evaluates to $(0, 0, 1/4) \neq (0, 0, 1)$. -/
theorem counterexample_binormal_cross_missing_areaElement :
    let Φ : ℝ² → ℝ³ := fun p ↦ (2 : ℝ) • flatPlaneParam p
    let γ : ℝ → ℝ² := fun s ↦ (1 / 2 : ℝ) • unitCircleParam s
    toLp 2 (ofLp (deriv (surfaceCurve Φ γ) 0) ⨯₃
        ofLp (deriv (deriv (surfaceCurve Φ γ)) 0)) ≠
      (deriv γ 0 0 * deriv (deriv γ) 0 1 - deriv (deriv γ) 0 0 * deriv γ 0 1) •
        unitNormal Φ (γ 0) := by
  intro Φ γ
  have hσ_eq : surfaceCurve Φ γ = surfaceCurve flatPlaneParam unitCircleParam := by
    rw [surfaceCurve_def, surfaceCurve_def]
    funext s
    ext k
    fin_cases k <;> simp [Φ, γ, flatPlaneParam_def, unitCircleParam_def]
  have hγ_d1 : HasDerivAt γ ((1 / 2 : ℝ) • toLp 2 ![-Real.sin 0, Real.cos 0]) 0 :=
    (hasDerivAt_circle 0).const_smul (1 / 2 : ℝ)
  have hγ_d2 : deriv (deriv γ) 0 = toLp 2 ![-1 / 2, 0] := by
    have hfun : deriv γ =
        fun s : ℝ ↦ (-1 / 2 * Real.sin s) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (1 / 2 * Real.cos s) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      funext s
      rw [show deriv γ s = (1 / 2 : ℝ) • toLp 2 ![-Real.sin s, Real.cos s] from
        ((hasDerivAt_circle s).const_smul (1 / 2 : ℝ)).deriv]
      ext k; fin_cases k <;> simp [EuclideanSpace.single]; ring
    rw [hfun]
    have hd := (((Real.hasDerivAt_sin 0).const_mul (-1 / 2 : ℝ)).smul_const
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
      (((Real.hasDerivAt_cos 0).const_mul (1 / 2 : ℝ)).smul_const
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    have hd0 : deriv (fun s : ℝ ↦
        (-1 / 2 * Real.sin s) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (1 / 2 * Real.cos s) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 =
        (-1 / 2 * Real.cos 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (1 / 2 * -Real.sin 0) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := hd.deriv
    rw [hd0]
    ext k; fin_cases k <;> simp [EuclideanSpace.single]
  have hΦ_fd : fderiv ℝ Φ (γ 0) = (2 : ℝ) • fderiv ℝ flatPlaneParam (γ 0) :=
    ((contDiff_flat.differentiable (by norm_num) (γ 0)).hasFDerivAt.const_smul (2 : ℝ)).fderiv
  have hN : unitNormal Φ (γ 0) = toLp 2 ![0, 0, 1] := by
    have ht0 : paramTangent Φ (γ 0) 0 = toLp 2 ![2, 0, 0] := by
      rw [paramTangent_def, hΦ_fd, FunLike.coe_smul, Pi.smul_apply, fderiv_flat_apply]
      ext k; fin_cases k <;> simp [flatPlaneParam_def, EuclideanSpace.single]
    have ht1 : paramTangent Φ (γ 0) 1 = toLp 2 ![0, 2, 0] := by
      rw [paramTangent_def, hΦ_fd, FunLike.coe_smul, Pi.smul_apply, fderiv_flat_apply]
      ext k; fin_cases k <;> simp [flatPlaneParam_def, EuclideanSpace.single]
    have hnc : normalCross Φ (γ 0) = toLp 2 ![0, 0, 4] := by
      rw [normalCross_def, ht0, ht1]
      ext k; fin_cases k <;> simp [crossProduct]; norm_num
    rw [unitNormal_def, hnc, norm_toLp3_four]
    ext k; fin_cases k <;> simp
  rw [hσ_eq, deriv_flat_circle 0, deriv_deriv_flat_circle 0, hγ_d1.deriv, hγ_d2, hN]
  intro heq
  have hz := congrArg (fun v : ℝ³ ↦ v 2) heq
  simp [crossProduct] at hz
  norm_num at hz

/-! ### Erratum 4: Conformal scaling of $\tilde{\mu} / \tilde{\kappa}$ (`main.tex:206, 211-212`) -/

/-- Under the homothety $\Psi(p) = 2 \Phi(p)$ ($\delta \equiv 2$) on the flat plane along the unit
circle $\gamma(s) = (\cos s, \sin s)$ at $s = 0$, the true Frenet normal coefficient ratio of
$\tilde{\sigma} = \Psi \circ \gamma$ is $\tilde{\mu} / \tilde{\kappa} = \delta^2 (\mu / \kappa) =
-4 \neq -1 = \mu / \kappa$, refuting `main.tex:206, 211-212`. -/
theorem counterexample_conformal_frenet_ratio_scaling :
    let Ψ : ℝ² → ℝ³ := fun p ↦ (2 : ℝ) • flatPlaneParam p
    let σ := surfaceCurve flatPlaneParam unitCircleParam
    let σTilde := surfaceCurve Ψ unitCircleParam
    inner ℝ (σTilde 0) (principalNormal σTilde 0) / frenetCurvature σTilde 0 ≠
      inner ℝ (σ 0) (principalNormal σ 0) / frenetCurvature σ 0 := by
  intro Ψ σ σTilde
  have hσ2 : ContDiffAt ℝ 2 σ 0 :=
    contDiffAt_surfaceCurve contDiff_flat.contDiffAt contDiff_circle.contDiffAt
  have hunit : ∀ᶠ t in 𝓝 (0 : ℝ), ‖deriv σ t‖ = 1 :=
    Filter.Eventually.of_forall norm_deriv_flat_circle
  have hκ : frenetCurvature σ 0 = 1 := by
    rw [frenetCurvature_of_unitSpeed hσ2 hunit, deriv_deriv_flat_circle 0]
    exact norm_toLp3_one_of_sq (by simp)
  have hn : principalNormal σ 0 = toLp 2 ![-1, 0, 0] := by
    rw [principalNormal_def, curveNormalAccel_of_unitSpeed hσ2 hunit,
      ← frenetCurvature_of_unitSpeed hσ2 hunit, hκ, inv_one, one_smul, deriv_deriv_flat_circle 0]
    ext k; fin_cases k <;> simp
  have hσTilde_eq : σTilde = fun t ↦ (2 : ℝ) • σ t := by
    dsimp only [σ, σTilde]
    rw [surfaceCurve_def, surfaceCurve_def]
    rfl
  have hσTilde_d1 (t : ℝ) : deriv σTilde t = (2 : ℝ) • deriv σ t := by
    rw [hσTilde_eq]
    have hσ_diff : DifferentiableAt ℝ σ t :=
      (contDiffAt_surfaceCurve contDiff_flat.contDiffAt contDiff_circle.contDiffAt).differentiableAt
        (by norm_num)
    exact (hσ_diff.hasDerivAt.const_smul (2 : ℝ)).deriv
  have hσTilde_d2 : deriv (deriv σTilde) 0 = (2 : ℝ) • deriv (deriv σ) 0 := by
    have hfun : deriv σTilde = fun t ↦ (2 : ℝ) • deriv σ t := funext hσTilde_d1
    rw [hfun]
    have hf1 : DifferentiableAt ℝ (deriv σ) 0 := by
      have hc1 : ContDiffAt ℝ 1 (fderiv ℝ σ) 0 := hσ2.fderiv_right (m := 1) (by norm_num)
      exact ((ContinuousLinearMap.apply ℝ ℝ³ (1 : ℝ)).contDiff.contDiffAt.comp 0
        hc1).differentiableAt (by norm_num)
    exact (hf1.hasDerivAt.const_smul (2 : ℝ)).deriv
  have hnorm_d1 : ‖deriv σTilde 0‖ = 2 := by
    rw [hσTilde_d1 0, norm_smul, Real.norm_ofNat, norm_deriv_flat_circle 0, mul_one]
  have hacc_Tilde : curveNormalAccel σTilde 0 = toLp 2 ![-2, 0, 0] := by
    rw [curveNormalAccel_def, hσTilde_d1 0, hσTilde_d2, deriv_flat_circle 0,
      deriv_deriv_flat_circle 0]
    ext k; fin_cases k <;>
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  have hκ_Tilde : frenetCurvature σTilde 0 = 1 / 2 := by
    rw [frenetCurvature_def, hnorm_d1, hacc_Tilde]
    have hsq : ‖toLp 2 (![-2, 0, 0] : Fin 3 → ℝ)‖ ^ 2 = 4 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simp [dotProduct, Fin.sum_univ_three]
      norm_num
    have hn2 : ‖toLp 2 (![-2, 0, 0] : Fin 3 → ℝ)‖ = 2 := by
      nlinarith [norm_nonneg (toLp 2 (![-2, 0, 0] : Fin 3 → ℝ))]
    rw [hn2]
    norm_num
  have hn_Tilde : principalNormal σTilde 0 = toLp 2 ![-1, 0, 0] := by
    rw [principalNormal_def, hacc_Tilde]
    have hn2 : ‖toLp 2 (![-2, 0, 0] : Fin 3 → ℝ)‖ = 2 := by
      have hsq : ‖toLp 2 (![-2, 0, 0] : Fin 3 → ℝ)‖ ^ 2 = 4 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        simp [dotProduct, Fin.sum_univ_three]
        norm_num
      nlinarith [norm_nonneg (toLp 2 (![-2, 0, 0] : Fin 3 → ℝ))]
    rw [hn2]
    ext k; fin_cases k <;> simp
  rw [hκ, hn, hκ_Tilde, hn_Tilde]
  simp [σ, σTilde, Ψ, surfaceCurve_apply, flatPlaneParam_def, unitCircleParam_def,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  norm_num

/-! ### Erratum 5: Monge patch `\label{q20}`, Theorem 3.4 `\label{q21}`, and Corollaries 3.5–3.7 -/

/-- On the parabolic Monge patch $\Phi(u, v) = (u, v, \tfrac{1}{2}u^2)$ at $p = (1, 0)$, the true
second fundamental form coefficient is $L = 1/\sqrt{2}$, whereas omitting the square root in
`\label{q20}` (`main.tex:242, 250`) gives $f_{uu} / W^2 = 1/2 \neq 1/\sqrt{2}$. -/
theorem counterexample_mongePatch_secondFundForm_missing_sqrt :
    let f : ℝ² → ℝ := fun p ↦ (1 / 2 : ℝ) * p 0 ^ 2
    let p : ℝ² := toLp 2 ![1, 0]
    secondFundFormMat (mongePatch f) p 0 0 ≠
      partialDeriv 0 (partialDeriv 0 f) p / areaElement (mongePatch f) p ^ 2 := by
  intro f p
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  have hf_cd : ContDiff ℝ 2 f :=
    contDiff_const.mul (P0.contDiff.pow 2)
  have hf_eq : f = fun y ↦ (1 / 2 : ℝ) * (⇑P0 * ⇑P0) y := by
    funext y; simp [f, P0, sq]
  have hf_pd : partialDeriv 0 f = P0 := by
    funext q
    rw [hf_eq, partialDeriv_eq_fderiv]
    have hd : HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * (⇑P0 * ⇑P0) y) (q 0 • P0) q := by
      have hm := ((P0.hasFDerivAt (x := q)).mul (P0.hasFDerivAt (x := q))).const_mul (1 / 2 : ℝ)
      refine hm.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [add_apply, smul_apply, smul_eq_mul, P0, PiLp.proj_apply]
      ring
    rw [hd.fderiv]
    simp [P0, EuclideanSpace.single]
  have hf_pd2 : partialDeriv 0 (partialDeriv 0 f) p = 1 := by
    rw [hf_pd, partialDeriv_eq_fderiv, P0.hasFDerivAt.fderiv]
    simp [P0, EuclideanSpace.single]
  have hW2 : areaElement (mongePatch f) p ^ 2 = 2 := by
    rw [(firstFundForm_mongePatch (hf_cd.differentiable (by norm_num) p)).2.2.2, hf_pd]
    have hpd1 : partialDeriv 1 f p = 0 := by
      rw [hf_eq, partialDeriv_eq_fderiv]
      have hd : HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * (⇑P0 * ⇑P0) y)
          ((1 / 2 : ℝ) • (P0 p • P0 + P0 p • P0)) p :=
        ((P0.hasFDerivAt (x := p)).mul (P0.hasFDerivAt (x := p))).const_mul (1 / 2 : ℝ)
      rw [hd.fderiv]
      simp [P0, EuclideanSpace.single]
    rw [hpd1]
    simp [P0, p]
    norm_num
  have hW_ne : areaElement (mongePatch f) p ≠ 0 := by
    intro h0; rw [h0] at hW2; norm_num at hW2
  rw [secondFundFormMat_mongePatch hf_cd.contDiffAt 0 0, hf_pd2]
  intro heq
  have hW_eq : areaElement (mongePatch f) p = areaElement (mongePatch f) p ^ 2 := by
    have h1 : (1 : ℝ) * areaElement (mongePatch f) p ^ 2 =
        1 * areaElement (mongePatch f) p := by
      calc
        1 * areaElement (mongePatch f) p ^ 2
          = (1 / areaElement (mongePatch f) p) * areaElement (mongePatch f) p ^ 2 *
              areaElement (mongePatch f) p := by field_simp [hW_ne]
        _ = (1 / areaElement (mongePatch f) p ^ 2) * areaElement (mongePatch f) p ^ 2 *
              areaElement (mongePatch f) p := by rw [heq]
        _ = 1 * areaElement (mongePatch f) p := by field_simp [hW_ne]
    linarith
  rw [hW2] at hW_eq
  rw [hW_eq] at hW2
  norm_num at hW2

/-- Under the local isometry from `flatPlaneParam` to $\Psi(u, v) = (v, \cos u, \sin u)$
($\delta \equiv 1$), along the unit-speed circle $\gamma(s) = (\cos s, \sin s)$ at $s = \pi/2$,
$\sigma$ is a unit-speed osculating curve, satisfies the conformal transfer condition
$\tilde{\sigma} = \xi \tilde{\sigma}' + (\mu / \kappa) \tilde{\sigma}''$, and is asymptotic on
$\Phi$ ($\kappa_n = 0$), yet $\langle \tilde{\sigma}, \tilde{\mathbf{N}} \rangle = 1 \neq 0 =
\langle \sigma, \mathbf{N} \rangle$, refuting Corollary 3.5(ii), Corollary 3.6(i), and
Corollary 3.7(i) (`main.tex:266, 281, 288`). -/
theorem counterexample_cor3_5_ii_and_cor3_7_i_asymptotic :
    let Ψ : ℝ² → ℝ³ := fun p ↦ toLp 2 ![p 1, Real.cos (p 0), Real.sin (p 0)]
    let s₀ : ℝ := Real.pi / 2
    IsLocalIsometryAt flatPlaneParam Ψ (unitCircleParam s₀) ∧
      IsOsculatingCurveAt (surfaceCurve flatPlaneParam unitCircleParam) s₀ ∧
      IsAsymptoticAt flatPlaneParam unitCircleParam s₀ ∧
      inner ℝ (surfaceCurve Ψ unitCircleParam s₀) (unitNormal Ψ (unitCircleParam s₀)) ≠
        inner ℝ (surfaceCurve flatPlaneParam unitCircleParam s₀)
          (unitNormal flatPlaneParam (unitCircleParam s₀)) := by
  intro Ψ s₀
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hΨ_sum : Ψ = fun p ↦ P1 p • EuclideanSpace.single (0 : Fin 3) 1 +
      Real.cos (P0 p) • EuclideanSpace.single (1 : Fin 3) 1 +
      Real.sin (P0 p) • EuclideanSpace.single (2 : Fin 3) 1 := by
    funext p; ext k; fin_cases k <;> simp [Ψ, P0, P1, EuclideanSpace.single]
  have hΨ_hf (p : ℝ²) : HasFDerivAt Ψ
      ((P1).smulRight (EuclideanSpace.single (0 : Fin 3) 1) +
        ((-Real.sin (p 0)) • P0).smulRight (EuclideanSpace.single (1 : Fin 3) 1) +
        ((Real.cos (p 0)) • P0).smulRight (EuclideanSpace.single (2 : Fin 3) 1)) p := by
    rw [hΨ_sum]
    have hc : HasFDerivAt (fun q ↦ Real.cos (P0 q)) ((-Real.sin (p 0)) • P0) p := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_cos (p 0)).comp_hasFDerivAt p P0.hasFDerivAt
    have hs : HasFDerivAt (fun q ↦ Real.sin (P0 q)) ((Real.cos (p 0)) • P0) p := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_sin (p 0)).comp_hasFDerivAt p P0.hasFDerivAt
    exact ((P1.hasFDerivAt (x := p)).smul_const _).add (hc.smul_const _) |>.add (hs.smul_const _)
  have hΨ_t0 (p : ℝ²) : paramTangent Ψ p 0 = toLp 2 ![0, -Real.sin (p 0), Real.cos (p 0)] := by
    rw [paramTangent_def, (hΨ_hf p).fderiv]
    ext k; fin_cases k <;> simp [P0, P1, EuclideanSpace.single]
  have hΨ_t1 (p : ℝ²) : paramTangent Ψ p 1 = toLp 2 ![1, 0, 0] := by
    rw [paramTangent_def, (hΨ_hf p).fderiv]
    ext k; fin_cases k <;> simp [P0, P1, EuclideanSpace.single]
  have hIΨ (p : ℝ²) : firstFundForm Ψ p = 1 := by
    ext i j
    rw [firstFundForm_apply]
    fin_cases i <;> fin_cases j <;> dsimp only
    · rw [Matrix.one_apply_eq]
      change ⟪paramTangent Ψ p 0, paramTangent Ψ p 0⟫ = 1
      rw [hΨ_t0 p]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]
      change 0 * 0 + (-Real.sin (p 0)) * (-Real.sin (p 0)) + Real.cos (p 0) * Real.cos (p 0) = 1
      nlinarith [Real.sin_sq_add_cos_sq (p 0)]
    · simp [hΨ_t0, hΨ_t1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    · simp [hΨ_t0, hΨ_t1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    · rw [Matrix.one_apply_eq]
      change ⟪paramTangent Ψ p 1, paramTangent Ψ p 1⟫ = 1
      rw [hΨ_t1 p]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]
      norm_num
  have hIΦ (p : ℝ²) : firstFundForm flatPlaneParam p = 1 := by
    ext i j
    rw [firstFundForm_apply, paramTangent_def, paramTangent_def, fderiv_flat_apply,
      fderiv_flat_apply]
    fin_cases i <;> fin_cases j <;> dsimp only
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.one_apply_eq]
      have hv : flatPlaneParam (EuclideanSpace.single 0 1) = toLp 2 ![1, 0, 0] := by
        ext k; fin_cases k <;> simp [flatPlaneParam_def, EuclideanSpace.single]
      rw [hv, real_inner_self_eq_norm_sq, norm_toLp3_one_of_sq (by norm_num), one_pow]
    · simp [flatPlaneParam_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_three, EuclideanSpace.single]
    · simp [flatPlaneParam_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_three, EuclideanSpace.single]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.one_apply_eq]
      have hv : flatPlaneParam (EuclideanSpace.single 1 1) = toLp 2 ![0, 1, 0] := by
        ext k; fin_cases k <;> simp [flatPlaneParam_def, EuclideanSpace.single]
      rw [hv, real_inner_self_eq_norm_sq, norm_toLp3_one_of_sq (by norm_num), one_pow]
  have hiso : IsLocalIsometryAt flatPlaneParam Ψ (unitCircleParam s₀) := by
    rw [isLocalIsometryAt_iff_firstFundForm, hIΨ, hIΦ]
  have hosc : IsOsculatingCurveAt (surfaceCurve flatPlaneParam unitCircleParam) s₀ := by
    refine isOsculatingCurveAt_of_eq_linear_comb (α := 0) (β := -1) ?_
    rw [zero_smul, zero_add, deriv_deriv_flat_circle s₀]
    ext k; fin_cases k <;>
      simp [surfaceCurve_apply, flatPlaneParam_def, unitCircleParam_def]
  have hNΦ : unitNormal flatPlaneParam (unitCircleParam s₀) = toLp 2 ![0, 0, 1] := by
    have ht0 : paramTangent flatPlaneParam (unitCircleParam s₀) 0 = toLp 2 ![1, 0, 0] := by
      rw [paramTangent_def, fderiv_flat_apply]
      ext k; fin_cases k <;> simp [flatPlaneParam_def, EuclideanSpace.single]
    have ht1 : paramTangent flatPlaneParam (unitCircleParam s₀) 1 = toLp 2 ![0, 1, 0] := by
      rw [paramTangent_def, fderiv_flat_apply]
      ext k; fin_cases k <;> simp [flatPlaneParam_def, EuclideanSpace.single]
    have hnc : normalCross flatPlaneParam (unitCircleParam s₀) = toLp 2 ![0, 0, 1] := by
      rw [normalCross_def, ht0, ht1]
      ext k; fin_cases k <;> simp [crossProduct]
    rw [unitNormal_def, hnc, norm_toLp3_one_of_sq (by norm_num), inv_one, one_smul]
  have hasymp : IsAsymptoticAt flatPlaneParam unitCircleParam s₀ := by
    rw [isAsymptoticAt_iff, normalCurvature_def, deriv_deriv_flat_circle s₀, hNΦ,
      norm_deriv_flat_circle s₀]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  have hNΨ : unitNormal Ψ (unitCircleParam s₀) = toLp 2 ![0, 1, 0] := by
    have hnc : normalCross Ψ (unitCircleParam s₀) = toLp 2 ![0, 1, 0] := by
      rw [normalCross_def, hΨ_t0, hΨ_t1]
      ext k; fin_cases k <;> simp [crossProduct, unitCircleParam_def, s₀]
    rw [unitNormal_def, hnc, norm_toLp3_one_of_sq (by norm_num), inv_one, one_smul]
  refine ⟨hiso, hosc, hasymp, ?_⟩
  rw [hNΨ, hNΦ]
  simp [Ψ, surfaceCurve_apply, flatPlaneParam_def, unitCircleParam_def, s₀,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]

/-! ### Erratum 6: Christoffel symbol typos in `\label{q12}` (`main.tex:392-393`) -/

/-- On the cubic Monge patch $\Phi(u, v) = (u, v, u^2 v + u v^2)$ at $p = (1, 1)$, we have
$E_u \neq E_v$ and $G_u \neq G_v$, so the true Christoffel symbols $\Gamma^2_{22}$ and
$\Gamma^2_{11}$ differ from the formulas printed in `\label{q12}` (`main.tex:392-393`) where
$G_u$ is misprinted as $G_v$ and $E_u$ as $E_v$. -/
theorem counterexample_christoffel_q12_typos :
    let f : ℝ² → ℝ := fun p ↦ p 0 ^ 2 * p 1 + p 0 * p 1 ^ 2
    let Φ := mongePatch f
    let p : ℝ² := toLp 2 ![1, 1]
    christoffelSecond Φ p 1 1 1 ≠
        (firstFundForm Φ p 0 0 * partialDeriv 1 (fun q ↦ firstFundForm Φ q 1 1) p +
          firstFundForm Φ p 0 1 *
            (partialDeriv 1 (fun q ↦ firstFundForm Φ q 1 1) p -
              2 * partialDeriv 1 (fun q ↦ firstFundForm Φ q 0 1) p)) /
          (2 * areaElement Φ p ^ 2) ∧
      christoffelSecond Φ p 1 0 0 ≠
        (firstFundForm Φ p 0 0 *
            (2 * partialDeriv 0 (fun q ↦ firstFundForm Φ q 0 1) p -
              partialDeriv 1 (fun q ↦ firstFundForm Φ q 0 0) p) -
          firstFundForm Φ p 0 1 * partialDeriv 1 (fun q ↦ firstFundForm Φ q 0 0) p) /
          (2 * areaElement Φ p ^ 2) := by
  intro f Φ p
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hf_cd : ContDiff ℝ 2 f :=
    ((P0.contDiff.pow 2).mul P1.contDiff).add (P0.contDiff.mul (P1.contDiff.pow 2))
  have hf_eq : f = ⇑P0 * ⇑P0 * ⇑P1 + ⇑P0 * (⇑P1 * ⇑P1) := by
    funext q; simp [f, P0, P1, sq]
  have hf_grad (q : ℝ²) :
      HasFDerivAt f ((2 * q 0 * q 1 + q 1 ^ 2) • P0 + (q 0 ^ 2 + 2 * q 0 * q 1) • P1) q := by
    rw [hf_eq]
    have h1 := ((P0.hasFDerivAt (x := q)).mul (P0.hasFDerivAt (x := q))).mul
      (P1.hasFDerivAt (x := q))
    have h2 := (P0.hasFDerivAt (x := q)).mul
      ((P1.hasFDerivAt (x := q)).mul (P1.hasFDerivAt (x := q)))
    refine (h1.add h2).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [add_apply, smul_apply, Pi.mul_apply, smul_eq_mul, P0, P1, PiLp.proj_apply]
    ring
  have hf_pd0 : partialDeriv 0 f = fun q ↦ 2 * q 0 * q 1 + q 1 ^ 2 := by
    funext q
    rw [partialDeriv_eq_fderiv, (hf_grad q).fderiv]
    simp [P0, P1, EuclideanSpace.single]
  have hf_pd1 : partialDeriv 1 f = fun q ↦ q 0 ^ 2 + 2 * q 0 * q 1 := by
    funext q
    rw [partialDeriv_eq_fderiv, (hf_grad q).fderiv]
    simp [P0, P1, EuclideanSpace.single]
  have hE_eq : (fun q ↦ firstFundForm Φ q 0 0) =
      (fun _ ↦ (1 : ℝ)) + ((fun y ↦ (2 : ℝ) * P0 y) * ⇑P1 + ⇑P1 * ⇑P1) *
        ((fun y ↦ (2 : ℝ) * P0 y) * ⇑P1 + ⇑P1 * ⇑P1) := by
    funext q
    rw [(firstFundForm_mongePatch (hf_cd.differentiable (by norm_num) q)).1, hf_pd0]
    simp [P0, P1, sq]
  have hG_eq : (fun q ↦ firstFundForm Φ q 1 1) =
      (fun _ ↦ (1 : ℝ)) + (⇑P0 * ⇑P0 + (fun y ↦ (2 : ℝ) * P0 y) * ⇑P1) *
        (⇑P0 * ⇑P0 + (fun y ↦ (2 : ℝ) * P0 y) * ⇑P1) := by
    funext q
    rw [(firstFundForm_mongePatch (hf_cd.differentiable (by norm_num) q)).2.2.1, hf_pd1]
    simp [P0, P1, sq]
  have hF_p : firstFundForm Φ p 0 1 = 9 := by
    rw [(firstFundForm_mongePatch (hf_cd.differentiable (by norm_num) p)).2.1, hf_pd0, hf_pd1]
    simp [p]; norm_num
  have hW2_p : areaElement Φ p ^ 2 = 19 := by
    rw [(firstFundForm_mongePatch (hf_cd.differentiable (by norm_num) p)).2.2.2, hf_pd0, hf_pd1]
    simp [p]; norm_num
  have hE_grad : HasFDerivAt (fun q ↦ firstFundForm Φ q 0 0)
      (((fun y ↦ (2 : ℝ) * P0 y) * ⇑P1 + ⇑P1 * ⇑P1) p •
          (((2 : ℝ) * P0 p) • P1 + P1 p • ((2 : ℝ) • P0) + (P1 p • P1 + P1 p • P1)) +
        ((fun y ↦ (2 : ℝ) * P0 y) * ⇑P1 + ⇑P1 * ⇑P1) p •
          (((2 : ℝ) * P0 p) • P1 + P1 p • ((2 : ℝ) • P0) + (P1 p • P1 + P1 p • P1))) p := by
    rw [hE_eq]
    have h1 := ((P0.hasFDerivAt (x := p)).const_mul (2 : ℝ)).mul (P1.hasFDerivAt (x := p))
    have h2 := (P1.hasFDerivAt (x := p)).mul (P1.hasFDerivAt (x := p))
    have hbase := h1.add h2
    have hsq := hbase.mul hbase
    simpa using (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) p).add hsq
  have hG_grad : HasFDerivAt (fun q ↦ firstFundForm Φ q 1 1)
      ((⇑P0 * ⇑P0 + (fun y ↦ (2 : ℝ) * P0 y) * ⇑P1) p •
          (P0 p • P0 + P0 p • P0 + (((2 : ℝ) * P0 p) • P1 + P1 p • ((2 : ℝ) • P0))) +
        (⇑P0 * ⇑P0 + (fun y ↦ (2 : ℝ) * P0 y) * ⇑P1) p •
          (P0 p • P0 + P0 p • P0 + (((2 : ℝ) * P0 p) • P1 + P1 p • ((2 : ℝ) • P0)))) p := by
    rw [hG_eq]
    have h1 := (P0.hasFDerivAt (x := p)).mul (P0.hasFDerivAt (x := p))
    have h2 := ((P0.hasFDerivAt (x := p)).const_mul (2 : ℝ)).mul (P1.hasFDerivAt (x := p))
    have hbase := h1.add h2
    have hsq := hbase.mul hbase
    simpa using (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) p).add hsq
  have hEu : partialDeriv 0 (fun q ↦ firstFundForm Φ q 0 0) p = 12 := by
    rw [partialDeriv_eq_fderiv, hE_grad.fderiv]
    simp [P0, P1, p, EuclideanSpace.single]; norm_num
  have hEv : partialDeriv 1 (fun q ↦ firstFundForm Φ q 0 0) p = 24 := by
    rw [partialDeriv_eq_fderiv, hE_grad.fderiv]
    simp [P0, P1, p, EuclideanSpace.single]; norm_num
  have hGu : partialDeriv 0 (fun q ↦ firstFundForm Φ q 1 1) p = 24 := by
    rw [partialDeriv_eq_fderiv, hG_grad.fderiv]
    simp [P0, P1, p, EuclideanSpace.single]; norm_num
  have hGv : partialDeriv 1 (fun q ↦ firstFundForm Φ q 1 1) p = 12 := by
    rw [partialDeriv_eq_fderiv, hG_grad.fderiv]
    simp [P0, P1, p, EuclideanSpace.single]; norm_num
  have hΦ_cd : ContDiffAt ℝ 2 Φ p := by
    have hfun : Φ = fun q ↦ P0 q • EuclideanSpace.single (0 : Fin 3) 1 +
        P1 q • EuclideanSpace.single (1 : Fin 3) 1 +
        f q • EuclideanSpace.single (2 : Fin 3) 1 := by
      funext q; ext k; fin_cases k <;> simp [Φ, mongePatch_apply, P0, P1, EuclideanSpace.single]
    rw [hfun]
    exact ((P0.contDiff.contDiffAt.smul contDiffAt_const).add
      (P1.contDiff.contDiffAt.smul contDiffAt_const)).add
      (hf_cd.contDiffAt.smul contDiffAt_const)
  refine ⟨?_, ?_⟩
  · rw [christoffelSecond_111 hΦ_cd, hF_p, hGu, hGv, hW2_p]
    intro heq
    linarith
  · rw [christoffelSecond_100 hΦ_cd, hF_p, hEu, hEv, hW2_p]
    intro heq
    linarith

/-! ### Erratum 7: Geodesic curvature `\label{21k}`, Theorem 3.11 `\label{q23}`, and Cor. 3.12 -/

/-- Under the homothety $\Psi(p) = 2 \Phi(p)$ ($\delta \equiv 2$) on the flat plane along the unit
circle $\gamma(s) = (\cos s, \sin s)$ at $s = 0$, the true geodesic curvatures are
$\kappa_g(0) = 1$ and $\tilde{\kappa}_g(0) = 1/2$, while $W(0) = 1$, $\tilde{W}(0) = 4$, and
$f(E, F, G, \delta) = 0$. Consequently:
1. `\label{21k}` (`main.tex:384-387`) omits $1 / \tilde{W}$ and yields $\tilde{W} \tilde{\kappa}_g
   = 2 \neq 1/2$;
2. Theorem 3.11 `\label{q23}` (`main.tex:363, 424`) and Corollary 3.12 (`main.tex:428-433`)
   predict $\tilde{\kappa}_g(0) = \delta^2 (\kappa_g(0) + f) = 4 \neq 1/2$. -/
theorem counterexample_geodesicCurvature_21k_q23_cor3_12 :
    let Ψ : ℝ² → ℝ³ := fun p ↦ (2 : ℝ) • flatPlaneParam p
    let δ : ℝ² → ℝ := fun _ ↦ 2
    geodesicCurvature Ψ unitCircleParam 0 ≠
        areaElement Ψ (unitCircleParam 0) * geodesicCurvature Ψ unitCircleParam 0 ∧
      geodesicCurvature Ψ unitCircleParam 0 ≠
        (δ (unitCircleParam 0)) ^ 2 *
          (geodesicCurvature flatPlaneParam unitCircleParam 0 +
            geodesicCurvatureConformalShift flatPlaneParam δ unitCircleParam 0) := by
  intro Ψ δ
  have hconf : ∀ᶠ q in 𝓝 (unitCircleParam 0), IsLocalConformalAt flatPlaneParam Ψ δ q :=
    Filter.Eventually.of_forall fun q ↦
      isLocalConformalAt_const_smul (contDiff_flat.differentiable (by norm_num) q) (by norm_num)
  have hconst : ∀ᶠ q in 𝓝 (unitCircleParam 0), δ q = 2 :=
    Filter.Eventually.of_forall fun _ ↦ rfl
  have hNΦ : unitNormal flatPlaneParam (unitCircleParam 0) = toLp 2 ![0, 0, 1] := by
    have ht0 : paramTangent flatPlaneParam (unitCircleParam 0) 0 = toLp 2 ![1, 0, 0] := by
      rw [paramTangent_def, fderiv_flat_apply]
      ext k; fin_cases k <;> simp [flatPlaneParam_def, EuclideanSpace.single]
    have ht1 : paramTangent flatPlaneParam (unitCircleParam 0) 1 = toLp 2 ![0, 1, 0] := by
      rw [paramTangent_def, fderiv_flat_apply]
      ext k; fin_cases k <;> simp [flatPlaneParam_def, EuclideanSpace.single]
    have hnc : normalCross flatPlaneParam (unitCircleParam 0) = toLp 2 ![0, 0, 1] := by
      rw [normalCross_def, ht0, ht1]
      ext k; fin_cases k <;> simp [crossProduct]
    rw [unitNormal_def, hnc, norm_toLp3_one_of_sq (by norm_num), inv_one, one_smul]
  have hkgΦ : geodesicCurvature flatPlaneParam unitCircleParam 0 = 1 := by
    rw [geodesicCurvature_def, norm_deriv_flat_circle 0, deriv_flat_circle 0,
      deriv_deriv_flat_circle 0, hNΦ]
    simp only [crossProduct, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd, Real.cos_zero, Real.sin_zero,
      neg_zero, one_pow, div_one]
    norm_num
  have hΨ_cd : ContDiff ℝ 2 Ψ := (contDiff_const_smul (2 : ℝ)).comp contDiff_flat
  have hkgΨ : geodesicCurvature Ψ unitCircleParam 0 = 1 / 2 := by
    rw [geodesicCurvature_const_conformal (Ψ := Ψ) contDiff_flat.contDiffAt hΨ_cd.contDiffAt
      (normalCross_flat_ne _) contDiff_circle.contDiffAt hconst hconf
      (norm_deriv_flat_circle 0), hkgΦ]
    norm_num
  have hWΨ : areaElement Ψ (unitCircleParam 0) = 4 := by
    rw [areaElement_of_isLocalConformalAt hconf.self_of_nhds, areaElement_flat]
    simp [δ]
    norm_num
  rw [hkgΨ, hWΨ, hkgΦ, geodesicCurvatureConformalShift_const hconst]
  simp [δ]
  norm_num

end

end Papers.arxiv_1907_03597
