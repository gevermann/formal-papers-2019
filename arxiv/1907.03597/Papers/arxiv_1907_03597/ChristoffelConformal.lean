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

public import Papers.arxiv_1907_03597.Defs

/-!
# Metric Derivatives, Explicit Christoffel Symbols, and Conformal Shifts

Conformal metric-derivative identities, Christoffel first-kind identities, explicit `(E, F, G)`
formulas for the six Christoffel symbols of the second kind, and the conformal transformation
$\tilde{\Gamma}^k_{ij} = \Gamma^k_{ij} + \vartheta^k_{ij}$ used across Sections 3 and 4 of
`arXiv:1907.03597v1`.

## Main declarations

- `partialDeriv_firstFundForm_conformal`: conformal metric derivative law
  $\partial_k \tilde{I}_{ij} = 2\delta (\partial_k \delta) I_{ij} + \delta^2 \partial_k I_{ij}$.
- `inner_paramSecondDeriv_00_0`, `inner_paramSecondDeriv_00_1`, `inner_paramSecondDeriv_01_0`,
  `inner_paramSecondDeriv_01_1`, `inner_paramSecondDeriv_11_1`, `inner_paramSecondDeriv_11_0`:
  all six inner products of second derivatives with coordinate tangents in terms of $E, F, G$.
- `invFirstFundForm_entry_00`, `invFirstFundForm_entry_01`, `invFirstFundForm_entry_10`,
  `invFirstFundForm_entry_11`: explicit inverse first fundamental form entries in terms of
  $E, F, G$ and $W = \sqrt{EG - F^2}$.
- `christoffelSecond_000`, `christoffelSecond_111`, `christoffelSecond_100`,
  `christoffelSecond_011`, `christoffelSecond_101`, `christoffelSecond_001`: explicit `(E, F, G)`
  formulas for all six Christoffel symbols of the second kind.
- `conformalChristoffelShift`, `christoffelSecond_conformal`, `conformalChristoffelShift_000`,
  `conformalChristoffelShift_100`, `conformalChristoffelShift_001`,
  `conformalChristoffelShift_101`, `conformalChristoffelShift_011`,
  `conformalChristoffelShift_111`, `conformalChristoffelShift_const`: conformal Christoffel shift
  $\vartheta^k_{ij}$, the conformal transformation law $\tilde{\Gamma}^k_{ij} = \Gamma^k_{ij} +
  \vartheta^k_{ij}$, all six explicit formulas, and vanishing under constant dilation.

## Source correspondence

Corresponds to equations in Sections 3 and 4 of `arXiv:1907.03597v1`:
- Metric conformal derivatives (`\label{12a}`, `main.tex:309-317`):
  `partialDeriv_firstFundForm_conformal`.
- Second-derivative inner products (`\label{a2.9}`, `main.tex:321-328`):
  `inner_paramSecondDeriv_00_0` through `inner_paramSecondDeriv_11_0`.
- Christoffel symbols of the second kind (`\label{q12}`, `main.tex:390-398`):
  `christoffelSecond_000`, `christoffelSecond_111`, `christoffelSecond_100`,
  `christoffelSecond_011`, `christoffelSecond_101`, `christoffelSecond_001`.
- Conformal Christoffel shifts (`\label{q13}`, `main.tex:401-417`):
  `conformalChristoffelShift`, `christoffelSecond_conformal`,
  `conformalChristoffelShift_000` through `conformalChristoffelShift_111`,
  `conformalChristoffelShift_const`.

## Formalization Notes

See `README.md#formalization-notes` for typographical substitutions in `main.tex:392-393`
(`Γ²₂₂` and `Γ²₁₁`), where the repaired identities are proved here and refuted in
`Counterexamples.lean`.
-/

public section

namespace Papers.arxiv_1907_03597

open PaperLib.Curvilinear ParametricSurface
open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Conformal derivatives of the first fundamental form -/

section MetricDerivatives

private lemma differentiableAt_paramTangent_local {Φ : ℝ² → ℝ³} {p : ℝ²}
    (hΦ : ContDiffAt ℝ 2 Φ p) (i : Fin 2) :
    DifferentiableAt ℝ (fun q ↦ paramTangent Φ q i) p := by
  have hft : HasFDerivAt (fun q ↦ paramTangent Φ q i)
      ((fderiv ℝ (fderiv ℝ Φ) p).flip (EuclideanSpace.single i 1)) p := by
    simpa only [paramTangent_def] using
      hΦ.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single i 1)
  exact hft.differentiableAt

/-- Each entry `q ↦ firstFundForm Φ q i j` is differentiable at a `C²` point. -/
theorem differentiableAt_firstFundForm_entry {Φ : ℝ² → ℝ³} {p : ℝ²}
    (hΦ : ContDiffAt ℝ 2 Φ p) (i j : Fin 2) :
    DifferentiableAt ℝ (fun q ↦ firstFundForm Φ q i j) p := by
  have hfun : (fun q ↦ firstFundForm Φ q i j) =
      fun q ↦ inner ℝ (paramTangent Φ q i) (paramTangent Φ q j) := by
    funext q; exact firstFundForm_apply Φ q i j
  rw [hfun]
  exact (differentiableAt_paramTangent_local hΦ i).inner ℝ
    (differentiableAt_paramTangent_local hΦ j)

/-- Partial derivatives of the conformally scaled first fundamental form (`\label{12a}`,
`main.tex:309-317`):
$\partial_k \tilde{I}_{ij} = 2 \delta (\partial_k \delta) I_{ij} + \delta^2 \partial_k I_{ij}$. -/
theorem partialDeriv_firstFundForm_conformal {Φ Ψ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {p : ℝ²}
    (hΦ : ContDiffAt ℝ 2 Φ p) (hδ : DifferentiableAt ℝ δ p)
    (hconf : ∀ᶠ q in 𝓝 p, IsLocalConformalAt Φ Ψ δ q) (k i j : Fin 2) :
    partialDeriv k (fun q ↦ firstFundForm Ψ q i j) p =
      2 * δ p * partialDeriv k δ p * firstFundForm Φ p i j +
        (δ p) ^ 2 * partialDeriv k (fun q ↦ firstFundForm Φ q i j) p := by
  have hev : (fun q ↦ firstFundForm Ψ q i j) =ᶠ[𝓝 p]
      fun q ↦ (δ q) ^ 2 * firstFundForm Φ q i j := by
    filter_upwards [hconf] with q hq
    have hI := (isLocalConformalAt_iff_firstFundForm Φ Ψ δ q).mp hq
    rw [hI.2]
    rfl
  rw [partialDeriv_eq_fderiv, Filter.EventuallyEq.fderiv_eq hev]
  have hδ2 : HasFDerivAt (fun q ↦ (δ q) ^ 2) ((2 * δ p) • fderiv ℝ δ p) p := by
    have hmul : HasFDerivAt (fun q ↦ δ q * δ q) (δ p • fderiv ℝ δ p + δ p • fderiv ℝ δ p) p :=
      hδ.hasFDerivAt.mul hδ.hasFDerivAt
    have hfun : (fun q ↦ δ q * δ q) = fun q ↦ (δ q) ^ 2 := by funext q; ring
    rw [hfun] at hmul
    convert hmul using 1
    ext v
    simp only [smul_apply, add_apply, smul_eq_mul]
    ring
  have hg : HasFDerivAt (fun q ↦ firstFundForm Φ q i j)
      (fderiv ℝ (fun q ↦ firstFundForm Φ q i j) p) p :=
    (differentiableAt_firstFundForm_entry hΦ i j).hasFDerivAt
  have hprod : HasFDerivAt (fun q ↦ (δ q) ^ 2 * firstFundForm Φ q i j)
      ((δ p) ^ 2 • fderiv ℝ (fun q ↦ firstFundForm Φ q i j) p +
        firstFundForm Φ p i j • ((2 * δ p) • fderiv ℝ δ p)) p :=
    hδ2.mul hg
  rw [hprod.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ← partialDeriv_eq_fderiv]
  ring

/-- Every partial derivative of a locally constant scalar function vanishes. -/
theorem partialDeriv_const_nhds {δ : ℝ² → ℝ} {c : ℝ} {p : ℝ²}
    (hconst : ∀ᶠ q in 𝓝 p, δ q = c) (k : Fin 2) :
    partialDeriv k δ p = 0 := by
  rw [partialDeriv_eq_fderiv, Filter.EventuallyEq.fderiv_eq hconst, fderiv_const_apply]
  rfl

end MetricDerivatives

/-! ### Christoffel first-kind metric identities -/

section FirstKindIdentities

/-- $\Phi_{uu} \cdot \Phi_u = E_u / 2$ (`\label{a2.9}`, `main.tex:321`). -/
theorem inner_paramSecondDeriv_00_0 {Φ : ℝ² → ℝ³} {p : ℝ²} (hΦ : ContDiffAt ℝ 2 Φ p) :
    inner ℝ (paramSecondDeriv Φ p 0 0) (paramTangent Φ p 0) =
      partialDeriv 0 (fun q ↦ firstFundForm Φ q 0 0) p / 2 := by
  have h := partialDeriv_firstFundForm_eq hΦ 0 0 0
  rw [christoffelFirst_def] at h
  linarith

/-- $\Phi_{uv} \cdot \Phi_u = E_v / 2$ (`\label{a2.10}`, `main.tex:326`). -/
theorem inner_paramSecondDeriv_01_0 {Φ : ℝ² → ℝ³} {p : ℝ²} (hΦ : ContDiffAt ℝ 2 Φ p) :
    inner ℝ (paramSecondDeriv Φ p 0 1) (paramTangent Φ p 0) =
      partialDeriv 1 (fun q ↦ firstFundForm Φ q 0 0) p / 2 := by
  have h := partialDeriv_firstFundForm_eq hΦ 1 0 0
  rw [christoffelFirst_def] at h
  linarith

/-- $\Phi_{uu} \cdot \Phi_v = F_u - E_v / 2$ (`\label{a2.10}`, `main.tex:326`). -/
theorem inner_paramSecondDeriv_00_1 {Φ : ℝ² → ℝ³} {p : ℝ²} (hΦ : ContDiffAt ℝ 2 Φ p) :
    inner ℝ (paramSecondDeriv Φ p 0 0) (paramTangent Φ p 1) =
      partialDeriv 0 (fun q ↦ firstFundForm Φ q 0 1) p -
        partialDeriv 1 (fun q ↦ firstFundForm Φ q 0 0) p / 2 := by
  have hF := partialDeriv_firstFundForm_eq hΦ 0 0 1
  have hE := inner_paramSecondDeriv_01_0 hΦ
  rw [christoffelFirst_def, christoffelFirst_def, paramSecondDeriv_comm hΦ 1 0] at hF
  linarith

/-- $\Phi_{uv} \cdot \Phi_v = G_u / 2$ (`\label{a2.10}`, `main.tex:326`). -/
theorem inner_paramSecondDeriv_01_1 {Φ : ℝ² → ℝ³} {p : ℝ²} (hΦ : ContDiffAt ℝ 2 Φ p) :
    inner ℝ (paramSecondDeriv Φ p 0 1) (paramTangent Φ p 1) =
      partialDeriv 0 (fun q ↦ firstFundForm Φ q 1 1) p / 2 := by
  have h := partialDeriv_firstFundForm_eq hΦ 0 1 1
  rw [christoffelFirst_def, paramSecondDeriv_comm hΦ 1 0] at h
  linarith

/-- $\Phi_{vv} \cdot \Phi_v = G_v / 2$ (`\label{a2.10}`, `main.tex:327`). -/
theorem inner_paramSecondDeriv_11_1 {Φ : ℝ² → ℝ³} {p : ℝ²} (hΦ : ContDiffAt ℝ 2 Φ p) :
    inner ℝ (paramSecondDeriv Φ p 1 1) (paramTangent Φ p 1) =
      partialDeriv 1 (fun q ↦ firstFundForm Φ q 1 1) p / 2 := by
  have h := partialDeriv_firstFundForm_eq hΦ 1 1 1
  rw [christoffelFirst_def] at h
  linarith

/-- $\Phi_{vv} \cdot \Phi_u = F_v - G_u / 2$ (`\label{a2.10}`, `main.tex:327`). -/
theorem inner_paramSecondDeriv_11_0 {Φ : ℝ² → ℝ³} {p : ℝ²} (hΦ : ContDiffAt ℝ 2 Φ p) :
    inner ℝ (paramSecondDeriv Φ p 1 1) (paramTangent Φ p 0) =
      partialDeriv 1 (fun q ↦ firstFundForm Φ q 0 1) p -
        partialDeriv 0 (fun q ↦ firstFundForm Φ q 1 1) p / 2 := by
  have hF := partialDeriv_firstFundForm_eq hΦ 1 0 1
  have hG := inner_paramSecondDeriv_01_1 hΦ
  rw [christoffelFirst_def, christoffelFirst_def] at hF
  linarith

end FirstKindIdentities

/-! ### Explicit inverse metric and Christoffel symbols -/

section ExplicitChristoffel

/-- Determinant of `firstFundForm Φ p` in classical `(E, F, G)` notation:
$W^2 = EG - F^2$. -/
theorem areaElement_sq_eq_EG_sub_F_sq (Φ : ℝ² → ℝ³) (p : ℝ²) :
    areaElement Φ p ^ 2 =
      firstFundForm Φ p 0 0 * firstFundForm Φ p 1 1 - firstFundForm Φ p 0 1 ^ 2 := by
  rw [areaElement_sq, Matrix.det_fin_two, ← (firstFundForm_isSymm Φ p).apply 1 0]
  ring

private lemma invFirstFundForm_eq_adj_div (Φ : ℝ² → ℝ³) (p : ℝ²) :
    invFirstFundForm Φ p =
      (areaElement Φ p ^ 2)⁻¹ • (firstFundForm Φ p).adjugate := by
  rw [invFirstFundForm_def, Matrix.inv_def, Ring.inverse_eq_inv, areaElement_sq]

/-- Explicit `(0, 0)` entry of the inverse first fundamental form: $I^{00} = G / W^2$. -/
theorem invFirstFundForm_entry_00 (Φ : ℝ² → ℝ³) (p : ℝ²) :
    invFirstFundForm Φ p 0 0 = firstFundForm Φ p 1 1 / areaElement Φ p ^ 2 := by
  rw [invFirstFundForm_eq_adj_div, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_fin_two]
  simp [div_eq_inv_mul]

/-- Explicit `(0, 1)` entry of the inverse first fundamental form: $I^{01} = -F / W^2$. -/
theorem invFirstFundForm_entry_01 (Φ : ℝ² → ℝ³) (p : ℝ²) :
    invFirstFundForm Φ p 0 1 = -firstFundForm Φ p 0 1 / areaElement Φ p ^ 2 := by
  rw [invFirstFundForm_eq_adj_div, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_fin_two]
  simp [div_eq_inv_mul]

/-- Explicit `(1, 0)` entry of the inverse first fundamental form: $I^{10} = -F / W^2$. -/
theorem invFirstFundForm_entry_10 (Φ : ℝ² → ℝ³) (p : ℝ²) :
    invFirstFundForm Φ p 1 0 = -firstFundForm Φ p 0 1 / areaElement Φ p ^ 2 := by
  rw [← (invFirstFundForm_isSymm Φ p).apply 1 0, invFirstFundForm_entry_01]

/-- Explicit `(1, 1)` entry of the inverse first fundamental form: $I^{11} = E / W^2$. -/
theorem invFirstFundForm_entry_11 (Φ : ℝ² → ℝ³) (p : ℝ²) :
    invFirstFundForm Φ p 1 1 = firstFundForm Φ p 0 0 / areaElement Φ p ^ 2 := by
  rw [invFirstFundForm_eq_adj_div, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_fin_two]
  simp [div_eq_inv_mul]

private lemma partialDeriv_firstFundForm_10 (Φ : ℝ² → ℝ³) (p : ℝ²) (k : Fin 2) :
    partialDeriv k (fun q ↦ firstFundForm Φ q 1 0) p =
      partialDeriv k (fun q ↦ firstFundForm Φ q 0 1) p := by
  have hfun : (fun q ↦ firstFundForm Φ q 1 0) = fun q ↦ firstFundForm Φ q 0 1 := by
    funext q; exact ((firstFundForm_isSymm Φ q).apply 1 0).symm
  rw [hfun]

/-- Explicit formula for $\Gamma^1_{11}$ (`\label{q12}`, `main.tex:392`):
$\Gamma^1_{11} = \frac{1}{2 W^2}(G E_u + F(E_v - 2 F_u))$. -/
theorem christoffelSecond_000 {Φ : ℝ² → ℝ³} {p : ℝ²} (hΦ : ContDiffAt ℝ 2 Φ p) :
    christoffelSecond Φ p 0 0 0 =
      (firstFundForm Φ p 1 1 * partialDeriv 0 (fun q ↦ firstFundForm Φ q 0 0) p +
        firstFundForm Φ p 0 1 *
          (partialDeriv 1 (fun q ↦ firstFundForm Φ q 0 0) p -
            2 * partialDeriv 0 (fun q ↦ firstFundForm Φ q 0 1) p)) /
        (2 * areaElement Φ p ^ 2) := by
  rw [christoffelSecond_eq_koszul hΦ 0 0 0, Fin.sum_univ_two, invFirstFundForm_entry_00,
    invFirstFundForm_entry_01]
  ring

/-- Explicit formula for $\Gamma^2_{22}$ (repaired `\label{q12}`, `main.tex:392`):
$\Gamma^2_{22} = \frac{1}{2 W^2}(E G_v + F(G_u - 2 F_v))$. -/
theorem christoffelSecond_111 {Φ : ℝ² → ℝ³} {p : ℝ²} (hΦ : ContDiffAt ℝ 2 Φ p) :
    christoffelSecond Φ p 1 1 1 =
      (firstFundForm Φ p 0 0 * partialDeriv 1 (fun q ↦ firstFundForm Φ q 1 1) p +
        firstFundForm Φ p 0 1 *
          (partialDeriv 0 (fun q ↦ firstFundForm Φ q 1 1) p -
            2 * partialDeriv 1 (fun q ↦ firstFundForm Φ q 0 1) p)) /
        (2 * areaElement Φ p ^ 2) := by
  rw [christoffelSecond_eq_koszul hΦ 1 1 1, Fin.sum_univ_two, invFirstFundForm_entry_10,
    invFirstFundForm_entry_11, partialDeriv_firstFundForm_10]
  ring

/-- Explicit formula for $\Gamma^2_{11}$ (repaired `\label{q12}`, `main.tex:393`):
$\Gamma^2_{11} = \frac{1}{2 W^2}(E(2 F_u - E_v) - F E_u)$. -/
theorem christoffelSecond_100 {Φ : ℝ² → ℝ³} {p : ℝ²} (hΦ : ContDiffAt ℝ 2 Φ p) :
    christoffelSecond Φ p 1 0 0 =
      (firstFundForm Φ p 0 0 *
          (2 * partialDeriv 0 (fun q ↦ firstFundForm Φ q 0 1) p -
            partialDeriv 1 (fun q ↦ firstFundForm Φ q 0 0) p) -
        firstFundForm Φ p 0 1 * partialDeriv 0 (fun q ↦ firstFundForm Φ q 0 0) p) /
        (2 * areaElement Φ p ^ 2) := by
  rw [christoffelSecond_eq_koszul hΦ 1 0 0, Fin.sum_univ_two, invFirstFundForm_entry_10,
    invFirstFundForm_entry_11]
  ring

/-- Explicit formula for $\Gamma^1_{22}$ (`\label{q12}`, `main.tex:393`):
$\Gamma^1_{22} = \frac{1}{2 W^2}(G(2 F_v - G_u) - F G_v)$. -/
theorem christoffelSecond_011 {Φ : ℝ² → ℝ³} {p : ℝ²} (hΦ : ContDiffAt ℝ 2 Φ p) :
    christoffelSecond Φ p 0 1 1 =
      (firstFundForm Φ p 1 1 *
          (2 * partialDeriv 1 (fun q ↦ firstFundForm Φ q 0 1) p -
            partialDeriv 0 (fun q ↦ firstFundForm Φ q 1 1) p) -
        firstFundForm Φ p 0 1 * partialDeriv 1 (fun q ↦ firstFundForm Φ q 1 1) p) /
        (2 * areaElement Φ p ^ 2) := by
  rw [christoffelSecond_eq_koszul hΦ 0 1 1, Fin.sum_univ_two, invFirstFundForm_entry_00,
    invFirstFundForm_entry_01, partialDeriv_firstFundForm_10]
  ring

/-- Explicit formula for $\Gamma^2_{12} = \Gamma^2_{21}$ (`\label{q12}`, `main.tex:394`):
$\Gamma^2_{12} = \frac{1}{2 W^2}(E G_u - F E_v)$. -/
theorem christoffelSecond_101 {Φ : ℝ² → ℝ³} {p : ℝ²} (hΦ : ContDiffAt ℝ 2 Φ p) :
    christoffelSecond Φ p 1 0 1 =
      (firstFundForm Φ p 0 0 * partialDeriv 0 (fun q ↦ firstFundForm Φ q 1 1) p -
        firstFundForm Φ p 0 1 * partialDeriv 1 (fun q ↦ firstFundForm Φ q 0 0) p) /
        (2 * areaElement Φ p ^ 2) := by
  rw [christoffelSecond_eq_koszul hΦ 1 0 1, Fin.sum_univ_two, invFirstFundForm_entry_10,
    invFirstFundForm_entry_11, partialDeriv_firstFundForm_10]
  ring

/-- Explicit formula for $\Gamma^1_{12} = \Gamma^1_{21}$ (`\label{q12}`, `main.tex:395`):
$\Gamma^1_{12} = \frac{1}{2 W^2}(G E_v - F G_u)$. -/
theorem christoffelSecond_001 {Φ : ℝ² → ℝ³} {p : ℝ²} (hΦ : ContDiffAt ℝ 2 Φ p) :
    christoffelSecond Φ p 0 0 1 =
      (firstFundForm Φ p 1 1 * partialDeriv 1 (fun q ↦ firstFundForm Φ q 0 0) p -
        firstFundForm Φ p 0 1 * partialDeriv 0 (fun q ↦ firstFundForm Φ q 1 1) p) /
        (2 * areaElement Φ p ^ 2) := by
  rw [christoffelSecond_eq_koszul hΦ 0 0 1, Fin.sum_univ_two, invFirstFundForm_entry_00,
    invFirstFundForm_entry_01, partialDeriv_firstFundForm_10]
  ring

end ExplicitChristoffel

/-! ### Conformal Christoffel shifts -/

section ConformalShifts

/-- The conformal Christoffel shift tensor $\vartheta^k_{ij}$ associated with a surface
parametrization $\Phi$ and dilation factor $\delta$:
$\vartheta^k_{ij} = \frac{1}{\delta}\left(\delta^k_i \delta_j + \delta^k_j \delta_i -
I_{ij} \sum_l I^{kl} \delta_l\right)$. -/
def conformalChristoffelShift (Φ : ℝ² → ℝ³) (δ : ℝ² → ℝ) (p : ℝ²) (k i j : Fin 2) : ℝ :=
  ((if k = i then (1 : ℝ) else 0) * partialDeriv j δ p +
    (if k = j then (1 : ℝ) else 0) * partialDeriv i δ p -
    firstFundForm Φ p i j *
      ∑ l : Fin 2, invFirstFundForm Φ p k l * partialDeriv l δ p) / δ p

/-- Definitional unfolding of `conformalChristoffelShift`. -/
theorem conformalChristoffelShift_def (Φ : ℝ² → ℝ³) (δ : ℝ² → ℝ) (p : ℝ²) (k i j : Fin 2) :
    conformalChristoffelShift Φ δ p k i j =
      ((if k = i then (1 : ℝ) else 0) * partialDeriv j δ p +
        (if k = j then (1 : ℝ) else 0) * partialDeriv i δ p -
        firstFundForm Φ p i j *
          ∑ l : Fin 2, invFirstFundForm Φ p k l * partialDeriv l δ p) / δ p := by rfl

/-- Symmetry of the conformal Christoffel shift in its lower indices. -/
theorem conformalChristoffelShift_comm (Φ : ℝ² → ℝ³) (δ : ℝ² → ℝ) (p : ℝ²) (k i j : Fin 2) :
    conformalChristoffelShift Φ δ p k i j = conformalChristoffelShift Φ δ p k j i := by
  simp only [conformalChristoffelShift_def]
  have hsym : firstFundForm Φ p i j = firstFundForm Φ p j i :=
    (firstFundForm_isSymm Φ p).apply j i
  rw [hsym]
  ring

/-- Vanishing of the conformal Christoffel shift when the dilation factor $\delta$ is locally
constant (homothetic and isometric motions). -/
theorem conformalChristoffelShift_const {Φ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {c : ℝ} {p : ℝ²}
    (hconst : ∀ᶠ q in 𝓝 p, δ q = c) (k i j : Fin 2) :
    conformalChristoffelShift Φ δ p k i j = 0 := by
  rw [conformalChristoffelShift_def, Fin.sum_univ_two, partialDeriv_const_nhds hconst j,
    partialDeriv_const_nhds hconst i, partialDeriv_const_nhds hconst 0,
    partialDeriv_const_nhds hconst 1]
  ring

/-- **Conformal transformation law for Christoffel symbols** (`\label{q13}`, `main.tex:401-406`):
at any regular $C^2$ point where $\Phi$ and $\Psi$ are locally conformally related with $C^1$
nonzero dilation factor $\delta$,
$\tilde{\Gamma}^k_{ij}(p) = \Gamma^k_{ij}(p) + \vartheta^k_{ij}(p)$. -/
theorem christoffelSecond_conformal {Φ Ψ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {p : ℝ²}
    (hΦ : ContDiffAt ℝ 2 Φ p) (hΨ : ContDiffAt ℝ 2 Ψ p) (hδ : DifferentiableAt ℝ δ p)
    (hnc : normalCross Φ p ≠ 0) (hconf : ∀ᶠ q in 𝓝 p, IsLocalConformalAt Φ Ψ δ q)
    (k i j : Fin 2) :
    christoffelSecond Ψ p k i j =
      christoffelSecond Φ p k i j + conformalChristoffelShift Φ δ p k i j := by
  have hconf_p : IsLocalConformalAt Φ Ψ δ p := hconf.self_of_nhds
  have hδ_ne : δ p ≠ 0 := ((isLocalConformalAt_iff_firstFundForm Φ Ψ δ p).mp hconf_p).1
  have hmul : invFirstFundForm Φ p * firstFundForm Φ p = 1 :=
    invFirstFundForm_mul_firstFundForm hnc
  have hkr (m : Fin 2) :
      ∑ l : Fin 2, invFirstFundForm Φ p k l * firstFundForm Φ p m l =
        if k = m then (1 : ℝ) else 0 := by
    have hkl := congrFun (congrFun hmul k) m
    simp only [Matrix.mul_apply, Matrix.one_apply] at hkl
    convert hkl using 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← (firstFundForm_isSymm Φ p).apply m l]
  rw [christoffelSecond_eq_koszul hΨ k i j, christoffelSecond_eq_koszul hΦ k i j,
    conformalChristoffelShift_def, invFirstFundForm_of_isLocalConformalAt hconf_p]
  have hsplit :
      (1 / 2 : ℝ) * ∑ l : Fin 2,
          (((δ p) ^ 2)⁻¹ • invFirstFundForm Φ p) k l *
            (partialDeriv i (fun q ↦ firstFundForm Ψ q j l) p +
              partialDeriv j (fun q ↦ firstFundForm Ψ q i l) p -
              partialDeriv l (fun q ↦ firstFundForm Ψ q i j) p) =
      (1 / 2 : ℝ) * ∑ l : Fin 2,
          invFirstFundForm Φ p k l *
            (partialDeriv i (fun q ↦ firstFundForm Φ q j l) p +
              partialDeriv j (fun q ↦ firstFundForm Φ q i l) p -
              partialDeriv l (fun q ↦ firstFundForm Φ q i j) p) +
        (δ p)⁻¹ *
          ((∑ l : Fin 2, invFirstFundForm Φ p k l * firstFundForm Φ p j l) * partialDeriv i δ p +
            (∑ l : Fin 2, invFirstFundForm Φ p k l * firstFundForm Φ p i l) * partialDeriv j δ p -
            firstFundForm Φ p i j *
              ∑ l : Fin 2, invFirstFundForm Φ p k l * partialDeriv l δ p) := by
    simp only [Matrix.smul_apply, smul_eq_mul, partialDeriv_firstFundForm_conformal hΦ hδ hconf,
      Fin.sum_univ_two]
    field_simp [hδ_ne]
    ring
  rw [hsplit, hkr j, hkr i, div_eq_inv_mul]
  ring

/-- Explicit formula for $\vartheta^1_{11}$ (`\label{q16}`, `main.tex:411`):
$\vartheta^1_{11} = (E G \delta_u - 2 F^2 \delta_u + F E \delta_v) / (\delta W^2)$. -/
theorem conformalChristoffelShift_000 {Φ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {p : ℝ²}
    (hnc : normalCross Φ p ≠ 0) :
    conformalChristoffelShift Φ δ p 0 0 0 =
      (firstFundForm Φ p 0 0 * firstFundForm Φ p 1 1 * partialDeriv 0 δ p -
        2 * firstFundForm Φ p 0 1 ^ 2 * partialDeriv 0 δ p +
        firstFundForm Φ p 0 1 * firstFundForm Φ p 0 0 * partialDeriv 1 δ p) /
        (δ p * areaElement Φ p ^ 2) := by
  have hW2 : areaElement Φ p ^ 2 ≠ 0 := pow_ne_zero 2 ((areaElement_ne_zero_iff Φ p).mpr hnc)
  have hW := areaElement_sq_eq_EG_sub_F_sq Φ p
  have hW2' : firstFundForm Φ p 0 0 * firstFundForm Φ p 1 1 - firstFundForm Φ p 0 1 ^ 2 ≠ 0 :=
    hW ▸ hW2
  rw [conformalChristoffelShift_def, Fin.sum_univ_two, invFirstFundForm_entry_00,
    invFirstFundForm_entry_01]
  simp only [↓reduceIte, one_mul]
  by_cases hδ : δ p = 0
  · simp [hδ]
  · rw [hW]
    field_simp [hδ, hW2']
    ring

/-- Explicit formula for $\vartheta^2_{11}$ (`\label{q16}`, `main.tex:412`):
$\vartheta^2_{11} = (E F \delta_u - E^2 \delta_v) / (\delta W^2)$. -/
theorem conformalChristoffelShift_100 (Φ : ℝ² → ℝ³) (δ : ℝ² → ℝ) (p : ℝ²) :
    conformalChristoffelShift Φ δ p 1 0 0 =
      (firstFundForm Φ p 0 0 * firstFundForm Φ p 0 1 * partialDeriv 0 δ p -
        firstFundForm Φ p 0 0 ^ 2 * partialDeriv 1 δ p) /
        (δ p * areaElement Φ p ^ 2) := by
  rw [conformalChristoffelShift_def, Fin.sum_univ_two, invFirstFundForm_entry_10,
    invFirstFundForm_entry_11]
  simp only [Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte, zero_mul, add_zero, zero_sub]
  ring

/-- Explicit formula for $\vartheta^1_{12}$ (`\label{q16}`, `main.tex:413`):
$\vartheta^1_{12} = (E G \delta_v - F G \delta_u) / (\delta W^2)$. -/
theorem conformalChristoffelShift_001 {Φ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {p : ℝ²}
    (hnc : normalCross Φ p ≠ 0) :
    conformalChristoffelShift Φ δ p 0 0 1 =
      (firstFundForm Φ p 0 0 * firstFundForm Φ p 1 1 * partialDeriv 1 δ p -
        firstFundForm Φ p 0 1 * firstFundForm Φ p 1 1 * partialDeriv 0 δ p) /
        (δ p * areaElement Φ p ^ 2) := by
  set W2 := areaElement Φ p ^ 2
  have hW2 : W2 ≠ 0 := pow_ne_zero 2 ((areaElement_ne_zero_iff Φ p).mpr hnc)
  have hW : W2 = firstFundForm Φ p 0 0 * firstFundForm Φ p 1 1 - firstFundForm Φ p 0 1 ^ 2 :=
    areaElement_sq_eq_EG_sub_F_sq Φ p
  rw [conformalChristoffelShift_def, Fin.sum_univ_two, invFirstFundForm_entry_00,
    invFirstFundForm_entry_01]
  simp only [↓reduceIte, one_mul, Fin.zero_eq_one_iff, Nat.succ_ne_self, zero_mul, add_zero]
  by_cases hδ : δ p = 0
  · simp [hδ]
  · change (_ - _ * (_ / W2 * _ + _ / W2 * _)) / δ p = _ / (δ p * W2)
    field_simp [hδ, hW2]
    rw [hW]
    ring

/-- Explicit formula for $\vartheta^2_{12}$ (`\label{q16}`, `main.tex:414`):
$\vartheta^2_{12} = (E G \delta_u - F E \delta_v) / (\delta W^2)$. -/
theorem conformalChristoffelShift_101 {Φ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {p : ℝ²}
    (hnc : normalCross Φ p ≠ 0) :
    conformalChristoffelShift Φ δ p 1 0 1 =
      (firstFundForm Φ p 0 0 * firstFundForm Φ p 1 1 * partialDeriv 0 δ p -
        firstFundForm Φ p 0 1 * firstFundForm Φ p 0 0 * partialDeriv 1 δ p) /
        (δ p * areaElement Φ p ^ 2) := by
  set W2 := areaElement Φ p ^ 2
  have hW2 : W2 ≠ 0 := pow_ne_zero 2 ((areaElement_ne_zero_iff Φ p).mpr hnc)
  have hW : W2 = firstFundForm Φ p 0 0 * firstFundForm Φ p 1 1 - firstFundForm Φ p 0 1 ^ 2 :=
    areaElement_sq_eq_EG_sub_F_sq Φ p
  rw [conformalChristoffelShift_def, Fin.sum_univ_two, invFirstFundForm_entry_10,
    invFirstFundForm_entry_11]
  simp only [Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte, zero_mul, one_mul, zero_add]
  by_cases hδ : δ p = 0
  · simp [hδ]
  · change (_ - _ * (_ / W2 * _ + _ / W2 * _)) / δ p = _ / (δ p * W2)
    field_simp [hδ, hW2]
    rw [hW]
    ring

/-- Explicit formula for $\vartheta^1_{22}$ (`\label{q16}`, `main.tex:415`):
$\vartheta^1_{22} = (G F \delta_v - G^2 \delta_u) / (\delta W^2)$. -/
theorem conformalChristoffelShift_011 (Φ : ℝ² → ℝ³) (δ : ℝ² → ℝ) (p : ℝ²) :
    conformalChristoffelShift Φ δ p 0 1 1 =
      (firstFundForm Φ p 1 1 * firstFundForm Φ p 0 1 * partialDeriv 1 δ p -
        firstFundForm Φ p 1 1 ^ 2 * partialDeriv 0 δ p) /
        (δ p * areaElement Φ p ^ 2) := by
  rw [conformalChristoffelShift_def, Fin.sum_univ_two, invFirstFundForm_entry_00,
    invFirstFundForm_entry_01]
  simp only [Fin.zero_eq_one_iff, Nat.succ_ne_self, ↓reduceIte, zero_mul, add_zero, zero_sub]
  ring

/-- Explicit formula for $\vartheta^2_{22}$ (`\label{q16}`, `main.tex:415`):
$\vartheta^2_{22} = (E G \delta_v - 2 F^2 \delta_v + F G \delta_u) / (\delta W^2)$. -/
theorem conformalChristoffelShift_111 {Φ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {p : ℝ²}
    (hnc : normalCross Φ p ≠ 0) :
    conformalChristoffelShift Φ δ p 1 1 1 =
      (firstFundForm Φ p 0 0 * firstFundForm Φ p 1 1 * partialDeriv 1 δ p -
        2 * firstFundForm Φ p 0 1 ^ 2 * partialDeriv 1 δ p +
        firstFundForm Φ p 0 1 * firstFundForm Φ p 1 1 * partialDeriv 0 δ p) /
        (δ p * areaElement Φ p ^ 2) := by
  set W2 := areaElement Φ p ^ 2
  have hW2 : W2 ≠ 0 := pow_ne_zero 2 ((areaElement_ne_zero_iff Φ p).mpr hnc)
  have hW : W2 = firstFundForm Φ p 0 0 * firstFundForm Φ p 1 1 - firstFundForm Φ p 0 1 ^ 2 :=
    areaElement_sq_eq_EG_sub_F_sq Φ p
  rw [conformalChristoffelShift_def, Fin.sum_univ_two, invFirstFundForm_entry_10,
    invFirstFundForm_entry_11]
  simp only [↓reduceIte, one_mul]
  by_cases hδ : δ p = 0
  · simp [hδ]
  · change (_ - _ * (_ / W2 * _ + _ / W2 * _)) / δ p = _ / (δ p * W2)
    field_simp [hδ, hW2]
    rw [hW]
    ring

/-- Christoffel symbols of the second kind are invariant under homothetic and isometric motions
(`main.tex:497`). -/
theorem christoffelSecond_const_conformal {Φ Ψ : ℝ² → ℝ³} {δ : ℝ² → ℝ} {c : ℝ} {p : ℝ²}
    (hΦ : ContDiffAt ℝ 2 Φ p) (hΨ : ContDiffAt ℝ 2 Ψ p) (hnc : normalCross Φ p ≠ 0)
    (hconst : ∀ᶠ q in 𝓝 p, δ q = c) (hconf : ∀ᶠ q in 𝓝 p, IsLocalConformalAt Φ Ψ δ q)
    (k i j : Fin 2) :
    christoffelSecond Ψ p k i j = christoffelSecond Φ p k i j := by
  have hδ : DifferentiableAt ℝ δ p :=
    (differentiableAt_const c).congr_of_eventuallyEq hconst
  rw [christoffelSecond_conformal hΦ hΨ hδ hnc hconf, conformalChristoffelShift_const hconst,
    add_zero]

end ConformalShifts

end

end Papers.arxiv_1907_03597
