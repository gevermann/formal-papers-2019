module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vittorio Latorre, "Topology Optimization with Bilevel Knapsack: An Efficient 51 Lines MATLAB Code",
arXiv:1902.00877 (v1), https://arxiv.org/abs/1902.00877v1. Original paper copyright (c) 2019
Vittorio Latorre, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1902_00877.ElasticDiscretization

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Three-Dimensional Hexahedral $Q_1$ Cantilever Beam Model (`TOSSE3D`)

Three-dimensional isotropic Voigt elasticity, 8-node trilinear hexahedral $Q_1$ stiffness matrix,
Gauss–Legendre vs. triple integral equivalence on $[0, 1]^3$, left-face rigid-motion elimination,
and stiffness coercivity for Vittorio Latorre, *"Topology Optimization with Bilevel Knapsack: An
Efficient 51 Lines MATLAB Code"*, `arXiv:1902.00877v1` (Section 5.2, Figure 3).

## Main declarations

- `Papers.arxiv_1902_00877.isotropicVoigt3D`,
  `Papers.arxiv_1902_00877.isSymm_isotropicVoigt3D`,
  `Papers.arxiv_1902_00877.posDef_isotropicVoigt3D`,
  `Papers.arxiv_1902_00877.gaussPt01`, `Papers.arxiv_1902_00877.hexCornerCoords`,
  `Papers.arxiv_1902_00877.hexQ1RefShape`, `Papers.arxiv_1902_00877.sum_hexQ1RefShape`,
  `Papers.arxiv_1902_00877.hexQ1InterpMatrix`, `Papers.arxiv_1902_00877.hexQ1StrainMatrix`,
  `Papers.arxiv_1902_00877.hexQ1ElemStiffness`,
  `Papers.arxiv_1902_00877.hexQ1ElemStiffness_eq_iteratedIntegral`,
  `Papers.arxiv_1902_00877.isSymm_hexQ1ElemStiffness`,
  `Papers.arxiv_1902_00877.posSemidef_hexQ1ElemStiffness`,
  `Papers.arxiv_1902_00877.eq_zero_of_leftFace_zero_of_hexQ1StrainEnergy_zero`,
  `Papers.arxiv_1902_00877.nodeDof3D`, `Papers.arxiv_1902_00877.hexQ1LocalToGlobal3D`,
  `Papers.arxiv_1902_00877.cantileverFixedDofs3D`, `Papers.arxiv_1902_00877.cantileverLoad3D`,
  `Papers.arxiv_1902_00877.eq_zero_of_fixedLeftFace_of_forall_hexQ1StrainEnergy_zero`,
  `Papers.arxiv_1902_00877.pos_quad_cantilever3D`,
  `Papers.arxiv_1902_00877.elemCount3D_cantileverBenchmark`,
  `Papers.arxiv_1902_00877.dofCount3D_cantileverBenchmark`.

## Source correspondence

- `TOSSE1.tex` (`arXiv:1902.00877v1`): Section 5.2 (Figure 3, lines 429–447).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1902_00877

open Matrix MeasureTheory

/-! ### 3D Trilinear Hexahedral $Q_1$ Cantilever Extension (`TOSSE3D`) -/

section HexQ1Cantilever3D

private lemma sq_eq_zero_of_le_zero_aux {x : ℝ} (h : x ^ 2 ≤ 0) : x = 0 :=
  sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg x))

private lemma card_filter_val_lt {m k : ℕ} (hle : k ≤ m) :
    (Finset.univ.filter fun g : Fin m ↦ g.val < k).card = k := by
  conv_rhs => rw [← Fintype.card_fin k, ← Finset.card_univ]
  symm
  exact Finset.card_bij (fun (i : Fin k) _ ↦ ⟨i.val, lt_of_lt_of_le i.isLt hle⟩)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun g hg ↦ ⟨⟨g.val, (Finset.mem_filter.mp hg).2⟩, Finset.mem_univ _, rfl⟩)

private lemma exists_admissible_dotProduct_ne_zero {m : ℕ} {fixed : Finset (Fin m)}
    {f : Fin m → ℝ} {g₀ : Fin m} (hg₀ : g₀ ∉ fixed) (hf : f g₀ ≠ 0) :
    ∃ v : Fin m → ℝ, (∀ g ∈ fixed, v g = 0) ∧ dotProduct v f ≠ 0 :=
  ⟨fun g ↦ if g = g₀ then 1 else 0,
    fun g hg ↦ by have hne : g ≠ g₀ := fun h ↦ hg₀ (h ▸ hg); simp [hne],
    by simpa [dotProduct] using hf⟩

private lemma pos_quad_assembledStiffness_of_strain_zero {E : Type*} [Fintype E] {dLoc m : ℕ}
    {L : E → Matrix (Fin dLoc) (Fin m) ℝ} {Ke : Matrix (Fin dLoc) (Fin dLoc) ℝ}
    (hpsd : Ke.PosSemidef) {w : E → ℝ} (hw : ∀ e, 0 < w e) {u : Fin m → ℝ} (hu : u ≠ 0)
    (huniq : (∀ e : E, elemStrainEnergy Ke (elemDisp L u e) = 0) → u = 0) :
    0 < dotProduct u ((assembledStiffness L (fun _ ↦ Ke) w).mulVec u) := by
  rw [quad_assembledStiffness_eq_sum]
  have hterm : ∀ e : E, 0 ≤ w e * elemStrainEnergy Ke (elemDisp L u e) :=
    fun e ↦ mul_nonneg (hw e).le (elemStrainEnergy_nonneg hpsd _)
  refine lt_of_le_of_ne (Finset.sum_nonneg fun e _ ↦ hterm e) fun hzero ↦ hu ?_
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ hterm e).mp hzero.symm
  exact huniq fun e ↦ (mul_eq_zero.mp (hall e (Finset.mem_univ e))).resolve_left (hw e).ne'

/-- Isotropic 3D $6 \times 6$ Voigt elasticity matrix for Young's modulus `E₀` and Poisson's ratio
`ν` in engineering strain ordering `(ε_xx, ε_yy, ε_zz, γ_yz, γ_xz, γ_xy)`. -/
noncomputable def isotropicVoigt3D (E₀ ν : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  (E₀ / ((1 + ν) * (1 - 2 * ν))) • Matrix.of fun (i j : Fin 6) ↦ match i, j with
    | 0, 0 => 1 - ν | 0, 1 => ν | 0, 2 => ν | 1, 0 => ν | 1, 1 => 1 - ν | 1, 2 => ν
    | 2, 0 => ν | 2, 1 => ν | 2, 2 => 1 - ν
    | 3, 3 => (1 - 2 * ν) / 2 | 4, 4 => (1 - 2 * ν) / 2 | 5, 5 => (1 - 2 * ν) / 2 | _, _ => 0
theorem isotropicVoigt3D_def (E₀ ν : ℝ) : isotropicVoigt3D E₀ ν =
    (E₀ / ((1 + ν) * (1 - 2 * ν))) • Matrix.of fun (i j : Fin 6) ↦ match i, j with
      | 0, 0 => 1 - ν | 0, 1 => ν | 0, 2 => ν | 1, 0 => ν | 1, 1 => 1 - ν | 1, 2 => ν
      | 2, 0 => ν | 2, 1 => ν | 2, 2 => 1 - ν
      | 3, 3 => (1 - 2 * ν) / 2 | 4, 4 => (1 - 2 * ν) / 2 | 5, 5 => (1 - 2 * ν) / 2
      | _, _ => 0 := by rfl

/-- Symmetry of `isotropicVoigt3D E₀ ν`. -/
theorem isSymm_isotropicVoigt3D (E₀ ν : ℝ) : (isotropicVoigt3D E₀ ν).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [isotropicVoigt3D_def]

private lemma dotProduct_isotropicVoigt3D_mulVec (E₀ ν : ℝ) (ε : Fin 6 → ℝ) :
    dotProduct ε ((isotropicVoigt3D E₀ ν).mulVec ε) = (E₀ / ((1 + ν) * (1 - 2 * ν))) *
      (((1 - 2 * ν) / 3) * ((ε 0 - ε 1) ^ 2 + (ε 1 - ε 2) ^ 2 + (ε 2 - ε 0) ^ 2) +
        ((1 + ν) / 3) * (ε 0 + ε 1 + ε 2) ^ 2 +
        ((1 - 2 * ν) / 2) * (ε 3 ^ 2 + ε 4 ^ 2 + ε 5 ^ 2)) := by
  simp only [isotropicVoigt3D_def, Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, Fin.isValue]; ring

/-- Positive definiteness of `isotropicVoigt3D E₀ ν` for `0 < E₀` and `-1 < ν < 1 / 2`. -/
theorem posDef_isotropicVoigt3D {E₀ ν : ℝ} (hE₀ : 0 < E₀) (hν_gt : -1 < ν) (hν_lt : ν < 1 / 2) :
    (isotropicVoigt3D E₀ ν).PosDef := by
  have h1pν : 0 < 1 + ν := by linarith
  have h1m2ν : 0 < 1 - 2 * ν := by linarith
  have hHerm : (isotropicVoigt3D E₀ ν).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (isSymm_isotropicVoigt3D E₀ ν).eq
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun ε hε ↦ ?_
  change 0 < dotProduct ε ((isotropicVoigt3D E₀ ν).mulVec ε)
  rw [dotProduct_isotropicVoigt3D_mulVec]; refine mul_pos (div_pos hE₀ (mul_pos h1pν h1m2ν)) ?_
  by_contra hle; push Not at hle
  have hd : 0 ≤ ((1 - 2 * ν) / 3) * ((ε 0 - ε 1) ^ 2 + (ε 1 - ε 2) ^ 2 + (ε 2 - ε 0) ^ 2) := by
    positivity
  have hs : 0 ≤ ((1 + ν) / 3) * (ε 0 + ε 1 + ε 2) ^ 2 := by positivity
  have hg : 0 ≤ ((1 - 2 * ν) / 2) * (ε 3 ^ 2 + ε 4 ^ 2 + ε 5 ^ 2) := by positivity
  have h01 := sq_eq_zero_of_le_zero_aux
    (x := ε 0 - ε 1) (by nlinarith [sq_nonneg (ε 1 - ε 2), sq_nonneg (ε 2 - ε 0)])
  have h12 := sq_eq_zero_of_le_zero_aux
    (x := ε 1 - ε 2) (by nlinarith [sq_nonneg (ε 0 - ε 1), sq_nonneg (ε 2 - ε 0)])
  have htr := sq_eq_zero_of_le_zero_aux (x := ε 0 + ε 1 + ε 2) (by nlinarith)
  have he3 := sq_eq_zero_of_le_zero_aux (x := ε 3) (by nlinarith [sq_nonneg (ε 4), sq_nonneg (ε 5)])
  have he4 := sq_eq_zero_of_le_zero_aux (x := ε 4) (by nlinarith [sq_nonneg (ε 3), sq_nonneg (ε 5)])
  have he5 := sq_eq_zero_of_le_zero_aux (x := ε 5) (by nlinarith [sq_nonneg (ε 3), sq_nonneg (ε 4)])
  have he0 : ε 0 = 0 := by linarith
  have he1 : ε 1 = 0 := by linarith
  have he2 : ε 2 = 0 := by linarith
  exact hε (by ext i; fin_cases i <;> assumption)

/-- One-dimensional linear reference shape functions `1 - t` (`b = 0`) and `t` (`b = 1`) on
`[0, 1]`. -/
def linShape01 (b : Fin 2) (t : ℝ) : ℝ := match b with | 0 => 1 - t | 1 => t
theorem linShape01_def (b : Fin 2) (t : ℝ) :
    linShape01 b t = match b with | 0 => 1 - t | 1 => t := by rfl
@[simp, grind =] theorem linShape01_zero (t : ℝ) : linShape01 0 t = 1 - t := by rfl
@[simp, grind =] theorem linShape01_one (t : ℝ) : linShape01 1 t = t := by rfl

/-- Derivative `-1` (`b = 0`) or `1` (`b = 1`) of `linShape01 b`. -/
def linShapeDeriv01 (b : Fin 2) : ℝ := match b with | 0 => -1 | 1 => 1
theorem linShapeDeriv01_def (b : Fin 2) :
    linShapeDeriv01 b = match b with | 0 => -1 | 1 => 1 := by rfl
@[simp, grind =] theorem linShapeDeriv01_zero : linShapeDeriv01 0 = -1 := by rfl
@[simp, grind =] theorem linShapeDeriv01_one : linShapeDeriv01 1 = 1 := by rfl

/-- Exact derivative of `linShape01 b` at every `t : ℝ`. -/
theorem hasDerivAt_linShape01 (b : Fin 2) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ linShape01 b s) (linShapeDeriv01 b) t := by
  fin_cases b <;> dsimp
  · have heq : (fun s : ℝ ↦ linShape01 0 s) = fun s ↦ 1 + s * (-1) := by ext s; simp; ring
    rw [heq, linShapeDeriv01_zero]
    have hd := HasDerivAt.add (hasDerivAt_const t (1 : ℝ)) ((hasDerivAt_id t).mul_const (-1))
    rwa [zero_add, one_mul] at hd
  · exact hasDerivAt_id t

private lemma linShape01_eq_affine (b : Fin 2) (t : ℝ) :
    linShape01 b t = linShape01 b 0 + linShapeDeriv01 b * t := by
  fin_cases b <;> [ (simp; ring); simp ]

/-- Two-point Gauss–Legendre quadrature nodes `1 / 2 ∓ 1 / (2 * √3)` on `[0, 1]`. -/
noncomputable def gaussPt01 (s : Fin 2) : ℝ :=
  match s with | 0 => 1 / 2 - 1 / (2 * Real.sqrt 3) | 1 => 1 / 2 + 1 / (2 * Real.sqrt 3)
theorem gaussPt01_def (s : Fin 2) : gaussPt01 s = match s with
  | 0 => 1 / 2 - 1 / (2 * Real.sqrt 3) | 1 => 1 / 2 + 1 / (2 * Real.sqrt 3) := by rfl
@[simp, grind =] theorem gaussPt01_zero : gaussPt01 0 = 1 / 2 - 1 / (2 * Real.sqrt 3) := by rfl
@[simp, grind =] theorem gaussPt01_one : gaussPt01 1 = 1 / 2 + 1 / (2 * Real.sqrt 3) := by rfl

/-- Both 2-point Gauss–Legendre nodes lie strictly inside `(0, 1)` and are strictly ordered. -/
theorem gaussPt01_mem_Ioo : 0 < gaussPt01 0 ∧ gaussPt01 0 < gaussPt01 1 ∧ gaussPt01 1 < 1 := by
  have hsqrt_gt : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos : 0 < 1 / (2 * Real.sqrt 3) := by positivity
  have hlt : 1 / (2 * Real.sqrt 3) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  rw [gaussPt01_zero, gaussPt01_one]; exact ⟨by linarith, by linarith, by linarith⟩

private lemma intervalIntegral_quad_eq_gaussPt01 (c₀ c₁ c₂ : ℝ) :
    (∫ t in (0 : ℝ)..1, (c₀ + c₁ * t + c₂ * t ^ 2)) =
      (1 / 2 : ℝ) * ∑ s : Fin 2, (c₀ + c₁ * gaussPt01 s + c₂ * (gaussPt01 s) ^ 2) := by
  let F : ℝ → ℝ := fun t ↦ c₀ * t + (c₁ / 2) * t ^ 2 + (c₂ / 3) * t ^ 3
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (c₀ + c₁ * t + c₂ * t ^ 2) t := fun t _ ↦ by
    have hd := HasDerivAt.add (HasDerivAt.add ((hasDerivAt_id t).const_mul c₀)
      ((hasDerivAt_pow 2 t).const_mul (c₁ / 2))) ((hasDerivAt_pow 3 t).const_mul (c₂ / 3))
    have hval : c₀ * 1 + c₁ / 2 * (((2 : ℕ) : ℝ) * t ^ (2 - 1)) +
        c₂ / 3 * (((3 : ℕ) : ℝ) * t ^ (3 - 1)) = c₀ + c₁ * t + c₂ * t ^ 2 := by norm_num; ring
    rwa [hval] at hd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2).intervalIntegrable 0 1)]
  dsimp [F]; rw [Fin.sum_univ_two, gaussPt01_zero, gaussPt01_one]
  set δ : ℝ := 1 / (2 * Real.sqrt 3)
  have hδ : δ ^ 2 = 1 / 12 := by
    dsimp [δ]; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have halg : (1 / 2 : ℝ) * ((c₀ + c₁ * (1 / 2 - δ) + c₂ * (1 / 2 - δ) ^ 2) +
      (c₀ + c₁ * (1 / 2 + δ) + c₂ * (1 / 2 + δ) ^ 2)) =
      c₀ + c₁ / 2 + c₂ * (1 / 4 + δ ^ 2) := by ring
  rw [halg, hδ]; ring

private lemma intervalIntegral_mul_affine_eq_gaussPt01 (a₁ b₁ a₂ b₂ : ℝ) :
    (∫ t in (0 : ℝ)..1, (a₁ + b₁ * t) * (a₂ + b₂ * t)) =
      (1 / 2 : ℝ) * ∑ s : Fin 2, (a₁ + b₁ * gaussPt01 s) * (a₂ + b₂ * gaussPt01 s) := by
  have heq : (fun t : ℝ ↦ (a₁ + b₁ * t) * (a₂ + b₂ * t)) =
      fun t : ℝ ↦ (a₁ * a₂) + (a₁ * b₂ + b₁ * a₂) * t + (b₁ * b₂) * t ^ 2 := by ext t; ring
  rw [heq, intervalIntegral_quad_eq_gaussPt01, Fin.sum_univ_two, Fin.sum_univ_two]; ring

/-- Binary corner-coordinate equivalence `Fin 8 ≃ Fin 2 × Fin 2 × Fin 2` on the unit cube
`[0, 1]^3`, mapping `c` to `(c / 4, (c / 2) % 2, c % 2)`. -/
def hexCornerCoords : Fin 8 ≃ Fin 2 × Fin 2 × Fin 2 where
  toFun c := (⟨c.val / 4, by omega⟩, ⟨(c.val / 2) % 2, by omega⟩, ⟨c.val % 2, by omega⟩)
  invFun p := ⟨4 * p.1.val + 2 * p.2.1.val + p.2.2.val, by omega⟩
  left_inv c := by ext; dsimp; omega
  right_inv p := by rcases p with ⟨cx, cy, cz⟩; ext <;> dsimp <;> omega
@[simp, grind =] theorem hexCornerCoords_apply (c : Fin 8) : hexCornerCoords c =
    (⟨c.val / 4, by omega⟩, ⟨(c.val / 2) % 2, by omega⟩, ⟨c.val % 2, by omega⟩) := by rfl
@[simp, grind =] theorem hexCornerCoords_symm_apply (p : Fin 2 × Fin 2 × Fin 2) :
    (hexCornerCoords.symm p).val = 4 * p.1.val + 2 * p.2.1.val + p.2.2.val := by rfl

/-- Trilinear reference shape function $N_c(\xi, \eta, \zeta)$ on $[0, 1]^3$ for corner
`c : Fin 8`. -/
def hexQ1RefShape (c : Fin 8) (ξ η ζ : ℝ) : ℝ :=
  let p := hexCornerCoords c; linShape01 p.1 ξ * linShape01 p.2.1 η * linShape01 p.2.2 ζ
theorem hexQ1RefShape_def (c : Fin 8) (ξ η ζ : ℝ) : hexQ1RefShape c ξ η ζ =
    let p := hexCornerCoords c; linShape01 p.1 ξ * linShape01 p.2.1 η * linShape01 p.2.2 ζ := by rfl

/-- Partition-of-unity identity $\sum_{c=0}^7 N_c(\xi, \eta, \zeta) = 1$ on $\mathbb{R}^3$. -/
theorem sum_hexQ1RefShape (ξ η ζ : ℝ) : ∑ c : Fin 8, hexQ1RefShape c ξ η ζ = 1 := by
  rw [← Equiv.sum_comp hexCornerCoords.symm (fun c ↦ hexQ1RefShape c ξ η ζ)]
  simp only [hexQ1RefShape_def, Equiv.apply_symm_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    linShape01_zero, linShape01_one]; ring

/-- Partial derivative $\partial_\xi N_c(\xi, \eta, \zeta)$ of `hexQ1RefShape`. -/
def hexQ1RefShapeDerivXi (c : Fin 8) (η ζ : ℝ) : ℝ :=
  let p := hexCornerCoords c; linShapeDeriv01 p.1 * linShape01 p.2.1 η * linShape01 p.2.2 ζ
theorem hexQ1RefShapeDerivXi_def (c : Fin 8) (η ζ : ℝ) : hexQ1RefShapeDerivXi c η ζ =
    let p := hexCornerCoords c; linShapeDeriv01 p.1 * linShape01 p.2.1 η * linShape01 p.2.2 ζ := by
  rfl

/-- Partial derivative $\partial_\eta N_c(\xi, \eta, \zeta)$ of `hexQ1RefShape`. -/
def hexQ1RefShapeDerivEta (c : Fin 8) (ξ ζ : ℝ) : ℝ :=
  let p := hexCornerCoords c; linShape01 p.1 ξ * linShapeDeriv01 p.2.1 * linShape01 p.2.2 ζ
theorem hexQ1RefShapeDerivEta_def (c : Fin 8) (ξ ζ : ℝ) : hexQ1RefShapeDerivEta c ξ ζ =
    let p := hexCornerCoords c; linShape01 p.1 ξ * linShapeDeriv01 p.2.1 * linShape01 p.2.2 ζ := by
  rfl

/-- Partial derivative $\partial_\zeta N_c(\xi, \eta, \zeta)$ of `hexQ1RefShape`. -/
def hexQ1RefShapeDerivZeta (c : Fin 8) (ξ η : ℝ) : ℝ :=
  let p := hexCornerCoords c; linShape01 p.1 ξ * linShape01 p.2.1 η * linShapeDeriv01 p.2.2
theorem hexQ1RefShapeDerivZeta_def (c : Fin 8) (ξ η : ℝ) : hexQ1RefShapeDerivZeta c ξ η =
    let p := hexCornerCoords c; linShape01 p.1 ξ * linShape01 p.2.1 η * linShapeDeriv01 p.2.2 := by
  rfl

/-- Exact $\xi$-derivative of `hexQ1RefShape c · η ζ`. -/
theorem hasDerivAt_hexQ1RefShape_xi (c : Fin 8) (ξ η ζ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ hexQ1RefShape c s η ζ) (hexQ1RefShapeDerivXi c η ζ) ξ := by
  simp only [hexQ1RefShape_def, hexQ1RefShapeDerivXi_def]
  exact ((hasDerivAt_linShape01 (hexCornerCoords c).1 ξ).mul_const _).mul_const _

/-- Exact $\eta$-derivative of `hexQ1RefShape c ξ · ζ`. -/
theorem hasDerivAt_hexQ1RefShape_eta (c : Fin 8) (ξ η ζ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ hexQ1RefShape c ξ s ζ) (hexQ1RefShapeDerivEta c ξ ζ) η := by
  simp only [hexQ1RefShape_def, hexQ1RefShapeDerivEta_def]
  exact ((hasDerivAt_linShape01 (hexCornerCoords c).2.1 η).const_mul _).mul_const _

/-- Exact $\zeta$-derivative of `hexQ1RefShape c ξ η ·`. -/
theorem hasDerivAt_hexQ1RefShape_zeta (c : Fin 8) (ξ η ζ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ hexQ1RefShape c ξ η s) (hexQ1RefShapeDerivZeta c ξ η) ζ := by
  simp only [hexQ1RefShape_def, hexQ1RefShapeDerivZeta_def]
  exact (hasDerivAt_linShape01 (hexCornerCoords c).2.2 ζ).const_mul _

/-- Trilinear $3 \times 24$ displacement interpolation matrix $N(\xi, \eta, \zeta)$ on $[0, 1]^3$.
-/
def hexQ1InterpMatrix (ξ η ζ : ℝ) : Matrix (Fin 3) (Fin 24) ℝ :=
  Matrix.of fun i j ↦ if j.val % 3 = i.val then hexQ1RefShape ⟨j.val / 3, by omega⟩ ξ η ζ else 0
theorem hexQ1InterpMatrix_def (ξ η ζ : ℝ) : hexQ1InterpMatrix ξ η ζ = Matrix.of fun i j ↦
    if j.val % 3 = i.val then hexQ1RefShape ⟨j.val / 3, by omega⟩ ξ η ζ else 0 := by rfl
@[simp, grind =] theorem hexQ1InterpMatrix_apply (ξ η ζ : ℝ) (i : Fin 3) (j : Fin 24) :
    hexQ1InterpMatrix ξ η ζ i j =
      if j.val % 3 = i.val then hexQ1RefShape ⟨j.val / 3, by omega⟩ ξ η ζ else 0 := by rfl

/-- Trilinear $6 \times 24$ engineering strain-displacement matrix $B(\xi, \eta, \zeta)$ producing
$(\partial_\xi u_x, \partial_\eta u_y, \partial_\zeta u_z, \partial_\zeta u_y + \partial_\eta u_z,
\partial_\zeta u_x + \partial_\xi u_z, \partial_\eta u_x + \partial_\xi u_y)$. -/
def hexQ1StrainMatrix (ξ η ζ : ℝ) : Matrix (Fin 6) (Fin 24) ℝ :=
  Matrix.of fun k j ↦ let c : Fin 8 := ⟨j.val / 3, by omega⟩; let d : ℕ := j.val % 3
    match k with
    | 0 => if d = 0 then hexQ1RefShapeDerivXi c η ζ else 0
    | 1 => if d = 1 then hexQ1RefShapeDerivEta c ξ ζ else 0
    | 2 => if d = 2 then hexQ1RefShapeDerivZeta c ξ η else 0
    | 3 => if d = 1 then hexQ1RefShapeDerivZeta c ξ η
           else if d = 2 then hexQ1RefShapeDerivEta c ξ ζ else 0
    | 4 => if d = 0 then hexQ1RefShapeDerivZeta c ξ η
           else if d = 2 then hexQ1RefShapeDerivXi c η ζ else 0
    | 5 => if d = 0 then hexQ1RefShapeDerivEta c ξ ζ
           else if d = 1 then hexQ1RefShapeDerivXi c η ζ else 0
theorem hexQ1StrainMatrix_def (ξ η ζ : ℝ) : hexQ1StrainMatrix ξ η ζ = Matrix.of fun k j ↦
    let c : Fin 8 := ⟨j.val / 3, by omega⟩; let d : ℕ := j.val % 3; match k with
    | 0 => if d = 0 then hexQ1RefShapeDerivXi c η ζ else 0
    | 1 => if d = 1 then hexQ1RefShapeDerivEta c ξ ζ else 0
    | 2 => if d = 2 then hexQ1RefShapeDerivZeta c ξ η else 0
    | 3 => if d = 1 then hexQ1RefShapeDerivZeta c ξ η
           else if d = 2 then hexQ1RefShapeDerivEta c ξ ζ else 0
    | 4 => if d = 0 then hexQ1RefShapeDerivZeta c ξ η
           else if d = 2 then hexQ1RefShapeDerivXi c η ζ else 0
    | 5 => if d = 0 then hexQ1RefShapeDerivEta c ξ ζ
           else if d = 1 then hexQ1RefShapeDerivXi c η ζ else 0 := by rfl
@[simp, grind =] theorem hexQ1StrainMatrix_apply (ξ η ζ : ℝ) (k : Fin 6) (j : Fin 24) :
    hexQ1StrainMatrix ξ η ζ k j = let c : Fin 8 := ⟨j.val / 3, by omega⟩; let d : ℕ := j.val % 3
      match k with
      | 0 => if d = 0 then hexQ1RefShapeDerivXi c η ζ else 0
      | 1 => if d = 1 then hexQ1RefShapeDerivEta c ξ ζ else 0
      | 2 => if d = 2 then hexQ1RefShapeDerivZeta c ξ η else 0
      | 3 => if d = 1 then hexQ1RefShapeDerivZeta c ξ η
             else if d = 2 then hexQ1RefShapeDerivEta c ξ ζ else 0
      | 4 => if d = 0 then hexQ1RefShapeDerivZeta c ξ η
             else if d = 2 then hexQ1RefShapeDerivXi c η ζ else 0
      | 5 => if d = 0 then hexQ1RefShapeDerivEta c ξ ζ
             else if d = 1 then hexQ1RefShapeDerivXi c η ζ else 0 := by rfl

/-- Unit-cube $24 \times 24$ trilinear hexahedral element stiffness matrix defined by exact
$2 \times 2 \times 2$ Gauss–Legendre quadrature on $[0, 1]^3$ with weight $1 / 8$. -/
noncomputable def hexQ1ElemStiffness (E₀ ν : ℝ) : Matrix (Fin 24) (Fin 24) ℝ :=
  ∑ g : Fin 2 × Fin 2 × Fin 2, (1 / 8 : ℝ) •
    ((hexQ1StrainMatrix (gaussPt01 g.1) (gaussPt01 g.2.1) (gaussPt01 g.2.2))ᵀ *
      isotropicVoigt3D E₀ ν * hexQ1StrainMatrix (gaussPt01 g.1) (gaussPt01 g.2.1) (gaussPt01 g.2.2))
theorem hexQ1ElemStiffness_def (E₀ ν : ℝ) : hexQ1ElemStiffness E₀ ν =
    ∑ g : Fin 2 × Fin 2 × Fin 2, (1 / 8 : ℝ) •
      ((hexQ1StrainMatrix (gaussPt01 g.1) (gaussPt01 g.2.1) (gaussPt01 g.2.2))ᵀ *
        isotropicVoigt3D E₀ ν * hexQ1StrainMatrix (gaussPt01 g.1) (gaussPt01 g.2.1)
          (gaussPt01 g.2.2)) := by rfl

private def hexLocalEquiv : (Fin 8 × Fin 3) ≃ Fin 24 where
  toFun p := ⟨3 * p.1.val + p.2.val, by omega⟩
  invFun j := (⟨j.val / 3, by omega⟩, ⟨j.val % 3, by omega⟩)
  left_inv p := by rcases p with ⟨c, d⟩; ext <;> dsimp <;> omega
  right_inv j := by ext; dsimp; omega
private lemma hexLocalEquiv_div (c : Fin 8) (d : Fin 3) :
    (⟨(hexLocalEquiv (c, d)).val / 3, by omega⟩ : Fin 8) = c :=
  Fin.ext (by dsimp [hexLocalEquiv]; omega)
private lemma hexLocalEquiv_mod (c : Fin 8) (d : Fin 3) : (hexLocalEquiv (c, d)).val % 3 = d.val :=
  by dsimp [hexLocalEquiv]; omega

private def hexDerivAxis (k d : ℕ) : Option (Fin 3) :=
  if (k = 0 ∧ d = 0) ∨ (k = 4 ∧ d = 2) ∨ (k = 5 ∧ d = 1) then some 0
  else if (k = 1 ∧ d = 1) ∨ (k = 3 ∧ d = 2) ∨ (k = 5 ∧ d = 0) then some 1
  else if (k = 2 ∧ d = 2) ∨ (k = 3 ∧ d = 1) ∨ (k = 4 ∧ d = 0) then some 2 else none
private def hexAffineCoeff (axis : Fin 3) (k : Fin 6) (j : Fin 24) : ℝ × ℝ :=
  let p := hexCornerCoords ⟨j.val / 3, by omega⟩
  let b : Fin 2 := match axis with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
  match hexDerivAxis k.val (j.val % 3) with
  | none => (0, 0)
  | some a => if a = axis then (linShapeDeriv01 b, 0) else (linShape01 b 0, linShapeDeriv01 b)

private lemma hexQ1StrainMatrix_eq_prod_affine (ξ η ζ : ℝ) (k : Fin 6) (j : Fin 24) :
    hexQ1StrainMatrix ξ η ζ k j =
      ((hexAffineCoeff 0 k j).1 + (hexAffineCoeff 0 k j).2 * ξ) *
        ((hexAffineCoeff 1 k j).1 + (hexAffineCoeff 1 k j).2 * η) *
        ((hexAffineCoeff 2 k j).1 + (hexAffineCoeff 2 k j).2 * ζ) := by
  obtain ⟨⟨c, d⟩, rfl⟩ := hexLocalEquiv.surjective j; rw [hexQ1StrainMatrix_apply]
  simp only [hexAffineCoeff, hexLocalEquiv_div, hexLocalEquiv_mod]
  fin_cases k <;> fin_cases d <;> dsimp [hexDerivAxis]
  all_goals norm_num
  all_goals rw [← linShape01_eq_affine, ← linShape01_eq_affine]; rfl

private lemma triple_integral_separable (d : ℝ) (fX fY fZ : ℝ → ℝ) :
    (∫ ξ in (0 : ℝ)..1, ∫ η in (0 : ℝ)..1, ∫ ζ in (0 : ℝ)..1, d * fX ξ * fY η * fZ ζ) =
      d * (∫ ξ in (0 : ℝ)..1, fX ξ) * (∫ η in (0 : ℝ)..1, fY η) *
        (∫ ζ in (0 : ℝ)..1, fZ ζ) := by
  have hZ : ∀ ξ η : ℝ, (∫ ζ in (0 : ℝ)..1, d * fX ξ * fY η * fZ ζ) =
      (d * fX ξ * fY η) * ∫ ζ in (0 : ℝ)..1, fZ ζ :=
    fun ξ η ↦ intervalIntegral.integral_const_mul (d * fX ξ * fY η) fZ
  have hY : ∀ ξ : ℝ, (∫ η in (0 : ℝ)..1, (d * fX ξ * fY η) * ∫ ζ in (0 : ℝ)..1, fZ ζ) =
      (d * (∫ η in (0 : ℝ)..1, fY η) * ∫ ζ in (0 : ℝ)..1, fZ ζ) * fX ξ := fun ξ ↦ by
    have heq : (fun η : ℝ ↦ (d * fX ξ * fY η) * ∫ ζ in (0 : ℝ)..1, fZ ζ) =
        fun η : ℝ ↦ (d * (∫ ζ in (0 : ℝ)..1, fZ ζ) * fX ξ) * fY η := by ext η; ring
    rw [heq, intervalIntegral.integral_const_mul]; ring
  simp only [hZ]; simp only [hY]; rw [intervalIntegral.integral_const_mul]; ring

/-- Exact entrywise identity between the $2 \times 2 \times 2$ Gauss–Legendre definition of
`hexQ1ElemStiffness` and the triple integral over $[0, 1]^3$. -/
theorem hexQ1ElemStiffness_eq_iteratedIntegral (E₀ ν : ℝ) (i j : Fin 24) :
    hexQ1ElemStiffness E₀ ν i j =
      ∫ ξ in (0 : ℝ)..1, ∫ η in (0 : ℝ)..1, ∫ ζ in (0 : ℝ)..1,
        ((hexQ1StrainMatrix ξ η ζ)ᵀ * isotropicVoigt3D E₀ ν * hexQ1StrainMatrix ξ η ζ) i j := by
  let q : Fin 3 → Fin 6 × Fin 6 → ℝ → ℝ := fun ax p t ↦
    ((hexAffineCoeff ax p.1 i).1 + (hexAffineCoeff ax p.1 i).2 * t) *
      ((hexAffineCoeff ax p.2 j).1 + (hexAffineCoeff ax p.2 j).2 * t)
  have hq_cont : ∀ ax p, Continuous (q ax p) := fun ax p ↦ by dsimp [q]; fun_prop
  have hq_int : ∀ ax p, (∫ t in (0 : ℝ)..1, q ax p t) =
      (1 / 2 : ℝ) * ∑ s : Fin 2, q ax p (gaussPt01 s) :=
    fun ax p ↦ intervalIntegral_mul_affine_eq_gaussPt01 _ _ _ _
  let term : Fin 6 × Fin 6 → ℝ → ℝ → ℝ → ℝ :=
    fun p ξ η ζ ↦ isotropicVoigt3D E₀ ν p.1 p.2 * q 0 p ξ * q 1 p η * q 2 p ζ
  have hpt : ∀ ξ η ζ : ℝ,
      ((hexQ1StrainMatrix ξ η ζ)ᵀ * isotropicVoigt3D E₀ ν * hexQ1StrainMatrix ξ η ζ) i j =
        ∑ p : Fin 6 × Fin 6, term p ξ η ζ := fun ξ η ζ ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hexQ1StrainMatrix_eq_prod_affine ξ η ζ r i, hexQ1StrainMatrix_eq_prod_affine ξ η ζ s j]
    dsimp [term, q]; ring
  simp only [hpt]
  have hsumZ : ∀ ξ η : ℝ, (∫ ζ in (0 : ℝ)..1, ∑ p : Fin 6 × Fin 6, term p ξ η ζ) =
      ∑ p : Fin 6 × Fin 6, ∫ ζ in (0 : ℝ)..1, term p ξ η ζ := fun ξ η ↦
    intervalIntegral.integral_finsetSum fun p _ ↦
      ((hq_cont 2 p).const_mul _).intervalIntegrable 0 1
  have hZ : ∀ p ξ η, (∫ ζ in (0 : ℝ)..1, term p ξ η ζ) =
      (isotropicVoigt3D E₀ ν p.1 p.2 * q 0 p ξ * ∫ ζ in (0 : ℝ)..1, q 2 p ζ) * q 1 p η :=
    fun p ξ η ↦ by dsimp [term]; rw [intervalIntegral.integral_const_mul]; ring
  have hsumY : ∀ ξ : ℝ,
      (∫ η in (0 : ℝ)..1, ∑ p : Fin 6 × Fin 6, ∫ ζ in (0 : ℝ)..1, term p ξ η ζ) =
        ∑ p : Fin 6 × Fin 6, ∫ η in (0 : ℝ)..1, ∫ ζ in (0 : ℝ)..1, term p ξ η ζ := fun ξ ↦
    intervalIntegral.integral_finsetSum fun p _ ↦ by
      simp only [hZ p ξ]; exact ((hq_cont 1 p).const_mul _).intervalIntegrable 0 1
  have hYZ : ∀ p ξ, (∫ η in (0 : ℝ)..1, ∫ ζ in (0 : ℝ)..1, term p ξ η ζ) =
      (isotropicVoigt3D E₀ ν p.1 p.2 * (∫ η in (0 : ℝ)..1, q 1 p η) *
        ∫ ζ in (0 : ℝ)..1, q 2 p ζ) * q 0 p ξ := fun p ξ ↦ by
    simp only [hZ p ξ]; rw [intervalIntegral.integral_const_mul]; ring
  simp only [hsumZ]; simp only [hsumY]
  rw [intervalIntegral.integral_finsetSum fun p _ ↦ by
    simp only [hYZ p]; exact ((hq_cont 0 p).const_mul _).intervalIntegrable 0 1]
  have hgauss : ∀ p : Fin 6 × Fin 6,
      (∫ ξ in (0 : ℝ)..1, ∫ η in (0 : ℝ)..1, ∫ ζ in (0 : ℝ)..1, term p ξ η ζ) =
        (1 / 8 : ℝ) * ∑ g : Fin 2 × Fin 2 × Fin 2,
          term p (gaussPt01 g.1) (gaussPt01 g.2.1) (gaussPt01 g.2.2) := fun p ↦ by
    dsimp [term]; rw [triple_integral_separable, hq_int, hq_int, hq_int]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two]; ring
  simp only [hgauss, ← Finset.mul_sum]
  rw [Finset.sum_comm, hexQ1ElemStiffness_def]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hpt]

private lemma hexQ1ElemStiffness_eq_assembled (E₀ ν : ℝ) :
    hexQ1ElemStiffness E₀ ν = assembledStiffness
      (fun g : Fin 2 × Fin 2 × Fin 2 ↦
        hexQ1StrainMatrix (gaussPt01 g.1) (gaussPt01 g.2.1) (gaussPt01 g.2.2))
      (fun _ ↦ isotropicVoigt3D E₀ ν) (fun _ ↦ (1 / 8 : ℝ)) := by
  rw [hexQ1ElemStiffness_def, assembledStiffness_def]

/-- Symmetry of the $24 \times 24$ hexahedral element stiffness matrix `hexQ1ElemStiffness`. -/
theorem isSymm_hexQ1ElemStiffness (E₀ ν : ℝ) : (hexQ1ElemStiffness E₀ ν).IsSymm := by
  rw [hexQ1ElemStiffness_eq_assembled]
  exact isSymm_assembledStiffness _ (fun _ ↦ isSymm_isotropicVoigt3D E₀ ν) _

/-- Positive semidefiniteness of `hexQ1ElemStiffness E₀ ν` for `0 < E₀` and `-1 < ν < 1 / 2`. -/
theorem posSemidef_hexQ1ElemStiffness {E₀ ν : ℝ} (hE₀ : 0 < E₀) (hν_gt : -1 < ν)
    (hν_lt : ν < 1 / 2) : (hexQ1ElemStiffness E₀ ν).PosSemidef := by
  rw [hexQ1ElemStiffness_eq_assembled]
  exact posSemidef_assembledStiffness _
    (fun _ ↦ (posDef_isotropicVoigt3D hE₀ hν_gt hν_lt).posSemidef) (fun _ ↦ by norm_num)

private lemma affine_eq_zero_of_gaussPt01 {c₀ c₁ : ℝ}
    (h : ∀ s : Fin 2, c₀ * linShape01 0 (gaussPt01 s) + c₁ * linShape01 1 (gaussPt01 s) = 0) :
    ∀ b : Fin 2, (if b = 0 then c₀ else c₁) = 0 := by
  have h0 := h 0; have h1 := h 1; simp only [linShape01_zero, linShape01_one] at h0 h1
  have hdiff : (c₁ - c₀) * (gaussPt01 1 - gaussPt01 0) = 0 := by linarith
  have heq : c₁ = c₀ := by
    have hsub := (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr gaussPt01_mem_Ioo.2.1.ne')
    linarith
  rw [heq] at h0; have hc0 : c₀ = 0 := by linarith
  intro b; fin_cases b <;> simp [hc0, heq]

private lemma bilinear_eq_zero_of_gaussPt01 {a : Fin 2 → Fin 2 → ℝ}
    (h : ∀ sy sz : Fin 2, ∑ cy : Fin 2, ∑ cz : Fin 2,
      a cy cz * linShape01 cy (gaussPt01 sy) * linShape01 cz (gaussPt01 sz) = 0) :
    ∀ cy cz : Fin 2, a cy cz = 0 := by
  have hZ : ∀ (sy cz : Fin 2), ∑ cy : Fin 2, a cy cz * linShape01 cy (gaussPt01 sy) = 0 :=
    fun sy cz ↦ by
      have h' : ∀ sz : Fin 2,
          (∑ cy : Fin 2, a cy 0 * linShape01 cy (gaussPt01 sy)) * linShape01 0 (gaussPt01 sz) +
            (∑ cy : Fin 2, a cy 1 * linShape01 cy (gaussPt01 sy)) * linShape01 1 (gaussPt01 sz) =
            0 := fun sz ↦ by have hsz := h sy sz; simp only [Fin.sum_univ_two] at hsz ⊢; linarith
      have hb := affine_eq_zero_of_gaussPt01 h' cz; fin_cases cz <;> simpa using hb
  intro cy cz
  have hb := affine_eq_zero_of_gaussPt01 (fun sy ↦ by simpa [Fin.sum_univ_two] using hZ sy cz) cy
  fin_cases cy <;> simpa using hb

/-- Clamping the four left-face (`cx = 0`) corners eliminates all rigid-body and zero-energy modes
of `hexQ1ElemStiffness` for `0 < E₀` and `-1 < ν < 1 / 2`. -/
theorem eq_zero_of_leftFace_zero_of_hexQ1StrainEnergy_zero {E₀ ν : ℝ} (hE₀ : 0 < E₀)
    (hν_gt : -1 < ν) (hν_lt : ν < 1 / 2) {ue : Fin 24 → ℝ}
    (hleft : ∀ j : Fin 24, (hexCornerCoords ⟨j.val / 3, by omega⟩).1 = 0 → ue j = 0)
    (hE : elemStrainEnergy (hexQ1ElemStiffness E₀ ν) ue = 0) : ue = 0 := by
  have hD := posDef_isotropicVoigt3D hE₀ hν_gt hν_lt
  rw [elemStrainEnergy_def, hexQ1ElemStiffness_eq_assembled, quad_assembledStiffness_eq_sum] at hE
  have hBg_zero : ∀ g : Fin 2 × Fin 2 × Fin 2,
      (hexQ1StrainMatrix (gaussPt01 g.1) (gaussPt01 g.2.1) (gaussPt01 g.2.2)).mulVec ue = 0 := by
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun g _ ↦
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) (elemStrainEnergy_nonneg hD.posSemidef
        (elemDisp (fun q : Fin 2 × Fin 2 × Fin 2 ↦
          hexQ1StrainMatrix (gaussPt01 q.1) (gaussPt01 q.2.1) (gaussPt01 q.2.2)) ue g))).mp hE
    intro g
    have hg := (mul_eq_zero.mp (hall g (Finset.mem_univ g))).resolve_left (by norm_num)
    rw [elemStrainEnergy_def, elemDisp_def] at hg; by_contra hne
    have hpos : 0 < dotProduct
        ((hexQ1StrainMatrix (gaussPt01 g.1) (gaussPt01 g.2.1) (gaussPt01 g.2.2)).mulVec ue)
        ((isotropicVoigt3D E₀ ν).mulVec
          ((hexQ1StrainMatrix (gaussPt01 g.1) (gaussPt01 g.2.1) (gaussPt01 g.2.2)).mulVec ue)) := by
      simpa using hD.dotProduct_mulVec_pos hne
    linarith
  have hleft_cd : ∀ (cy cz : Fin 2) (d : Fin 3),
      ue (hexLocalEquiv (hexCornerCoords.symm (0, cy, cz), d)) = 0 := fun cy cz d ↦ by
    refine hleft _ ?_; rw [hexLocalEquiv_div, Equiv.apply_symm_apply]
  have hrow : ∀ (k : Fin 6) (ξ η ζ : ℝ), ((hexQ1StrainMatrix ξ η ζ).mulVec ue) k =
      ∑ cy : Fin 2, ∑ cz : Fin 2, ∑ d : Fin 3,
        hexQ1StrainMatrix ξ η ζ k (hexLocalEquiv (hexCornerCoords.symm (1, cy, cz), d)) *
          ue (hexLocalEquiv (hexCornerCoords.symm (1, cy, cz), d)) := fun k ξ η ζ ↦ by
    rw [Matrix.mulVec, dotProduct,
      ← Equiv.sum_comp hexLocalEquiv (fun j ↦ hexQ1StrainMatrix ξ η ζ k j * ue j),
      Fintype.sum_prod_type, ← Equiv.sum_comp hexCornerCoords.symm
        (fun c ↦ ∑ d : Fin 3, hexQ1StrainMatrix ξ η ζ k (hexLocalEquiv (c, d)) *
          ue (hexLocalEquiv (c, d))), Fintype.sum_prod_type, Fin.sum_univ_two]
    have h0 : (∑ x : Fin 2 × Fin 2, ∑ d : Fin 3,
        hexQ1StrainMatrix ξ η ζ k (hexLocalEquiv (hexCornerCoords.symm (0, x), d)) *
          ue (hexLocalEquiv (hexCornerCoords.symm (0, x), d))) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun d _ ↦ by rw [hleft_cd x.1 x.2 d, mul_zero]
    rw [h0, zero_add, Fintype.sum_prod_type]
  have hv_of_row : ∀ (d : Fin 3) (k : Fin 6),
      (∀ (sy sz cy cz : Fin 2),
        (∑ d' : Fin 3, hexQ1StrainMatrix (gaussPt01 0) (gaussPt01 sy) (gaussPt01 sz) k
            (hexLocalEquiv (hexCornerCoords.symm (1, cy, cz), d')) *
          ue (hexLocalEquiv (hexCornerCoords.symm (1, cy, cz), d'))) =
        ue (hexLocalEquiv (hexCornerCoords.symm (1, cy, cz), d)) *
          linShape01 cy (gaussPt01 sy) * linShape01 cz (gaussPt01 sz)) →
      ∀ cy cz : Fin 2, ue (hexLocalEquiv (hexCornerCoords.symm (1, cy, cz), d)) = 0 :=
    fun d k hsum_eq ↦ bilinear_eq_zero_of_gaussPt01 fun sy sz ↦ by
      have hz := congrFun (hBg_zero (0, sy, sz)) k; rw [Pi.zero_apply, hrow] at hz; rw [← hz]
      exact Finset.sum_congr rfl fun cy _ ↦ Finset.sum_congr rfl fun cz _ ↦
        (hsum_eq sy sz cy cz).symm
  have hv0 := hv_of_row 0 0 fun sy sz cy cz ↦ by
    rw [Fin.sum_univ_three]; simp only [hexQ1StrainMatrix_apply, hexLocalEquiv_div,
      hexLocalEquiv_mod, Fin.val_zero, Fin.val_one, Fin.val_two, hexQ1RefShapeDerivXi_def,
      Equiv.apply_symm_apply, linShapeDeriv01_one]; norm_num; ring
  have hv1 := hv_of_row 1 5 fun sy sz cy cz ↦ by
    rw [Fin.sum_univ_three]; simp only [hexQ1StrainMatrix_apply, hexLocalEquiv_div,
      hexLocalEquiv_mod, Fin.val_zero, Fin.val_one, Fin.val_two, hv0 cy cz,
      hexQ1RefShapeDerivXi_def, Equiv.apply_symm_apply, linShapeDeriv01_one]; norm_num; ring
  have hv2 := hv_of_row 2 4 fun sy sz cy cz ↦ by
    rw [Fin.sum_univ_three]; simp only [hexQ1StrainMatrix_apply, hexLocalEquiv_div,
      hexLocalEquiv_mod, Fin.val_zero, Fin.val_one, Fin.val_two, hv0 cy cz,
      hexQ1RefShapeDerivXi_def, Equiv.apply_symm_apply, linShapeDeriv01_one]; norm_num; ring
  ext j; obtain ⟨⟨c, d⟩, rfl⟩ := hexLocalEquiv.surjective j
  obtain ⟨⟨cx, cy, cz⟩, rfl⟩ := hexCornerCoords.symm.surjective c
  fin_cases cx
  · exact hleft_cd cy cz d
  · fin_cases d <;> [exact hv0 cy cz; exact hv1 cy cz; exact hv2 cy cz]

/-- Global 3D nodal DOF index `3 * ((ix * (nely + 1) + iy) * (nelz + 1) + iz) + dir` on a
`nelx × nely × nelz` structured hexahedral mesh. -/
def nodeDof3D (nelx nely nelz : ℕ)
    (node : Fin (nelx + 1) × Fin (nely + 1) × Fin (nelz + 1)) (dir : Fin 3) :
    Fin (dofCount3D nelx nely nelz) :=
  ⟨3 * ((node.1.val * (nely + 1) + node.2.1.val) * (nelz + 1) + node.2.2.val) + dir.val, by
    rw [dofCount3D_def]
    have hx := node.1.isLt; have hy := node.2.1.isLt
    have hz := node.2.2.isLt; have hd := dir.isLt
    have h1 : node.1.val * (nely + 1) + node.2.1.val < (nelx + 1) * (nely + 1) := by nlinarith
    have h2 : (node.1.val * (nely + 1) + node.2.1.val) * (nelz + 1) + node.2.2.val <
        (nelx + 1) * (nely + 1) * (nelz + 1) := by nlinarith
    nlinarith⟩
@[simp, grind =] theorem nodeDof3D_val (nelx nely nelz : ℕ)
    (node : Fin (nelx + 1) × Fin (nely + 1) × Fin (nelz + 1)) (dir : Fin 3) :
    (nodeDof3D nelx nely nelz node dir).val =
      3 * ((node.1.val * (nely + 1) + node.2.1.val) * (nelz + 1) + node.2.2.val) + dir.val := by
  rfl

/-- Left-face characterization: `nodeDof3D` is `< 3 * (nely + 1) * (nelz + 1)` iff `node.1 = 0`. -/
@[grind =] theorem nodeDof3D_lt_leftFace_iff (nelx nely nelz : ℕ)
    (node : Fin (nelx + 1) × Fin (nely + 1) × Fin (nelz + 1)) (dir : Fin 3) :
    (nodeDof3D nelx nely nelz node dir).val < 3 * (nely + 1) * (nelz + 1) ↔ node.1.val = 0 := by
  rw [nodeDof3D_val]; have hy := node.2.1.isLt; have hz := node.2.2.isLt; have hd := dir.isLt
  refine ⟨fun hlt ↦ ?_, fun hx ↦ ?_⟩
  · by_contra hne; have hx := Nat.pos_of_ne_zero hne
    have h1 : nely + 1 ≤ node.1.val * (nely + 1) + node.2.1.val := by nlinarith
    have h2 : (nely + 1) * (nelz + 1) ≤
        (node.1.val * (nely + 1) + node.2.1.val) * (nelz + 1) + node.2.2.val := by nlinarith
    nlinarith
  · rw [hx, zero_mul, zero_add]
    have h2 : node.2.1.val * (nelz + 1) + node.2.2.val < (nely + 1) * (nelz + 1) := by nlinarith
    nlinarith

/-- Grid node coordinates of corner `c : Fin 8` of 3D element `p = (ix, iy, iz)`. -/
def hexCornerNode3D {nelx nely nelz : ℕ} (p : Fin nelx × Fin nely × Fin nelz) (c : Fin 8) :
    Fin (nelx + 1) × Fin (nely + 1) × Fin (nelz + 1) :=
  let q := hexCornerCoords c
  (⟨p.1.val + q.1.val, by omega⟩, ⟨p.2.1.val + q.2.1.val, by omega⟩,
   ⟨p.2.2.val + q.2.2.val, by omega⟩)
theorem hexCornerNode3D_def {nelx nely nelz : ℕ} (p : Fin nelx × Fin nely × Fin nelz) (c : Fin 8) :
    hexCornerNode3D p c = let q := hexCornerCoords c
      (⟨p.1.val + q.1.val, by omega⟩, ⟨p.2.1.val + q.2.1.val, by omega⟩,
       ⟨p.2.2.val + q.2.2.val, by omega⟩) := by rfl

/-- Global 3D DOF index corresponding to local DOF `j : Fin 24` of hexahedral element `p`. -/
def hexLocalDof3D (nelx nely nelz : ℕ) (p : Fin nelx × Fin nely × Fin nelz) (j : Fin 24) :
    Fin (dofCount3D nelx nely nelz) :=
  nodeDof3D nelx nely nelz (hexCornerNode3D p ⟨j.val / 3, by omega⟩) ⟨j.val % 3, by omega⟩
theorem hexLocalDof3D_def (nelx nely nelz : ℕ) (p : Fin nelx × Fin nely × Fin nelz) (j : Fin 24) :
    hexLocalDof3D nelx nely nelz p j = nodeDof3D nelx nely nelz
      (hexCornerNode3D p ⟨j.val / 3, by omega⟩) ⟨j.val % 3, by omega⟩ := by rfl

/-- Element-to-global $24 \times m$ DOF extraction matrix on a structured `nelx × nely × nelz`
hexahedral mesh. -/
def hexQ1LocalToGlobal3D (nelx nely nelz : ℕ) (p : Fin nelx × Fin nely × Fin nelz) :
    Matrix (Fin 24) (Fin (dofCount3D nelx nely nelz)) ℝ :=
  Matrix.of fun j g ↦ if g = hexLocalDof3D nelx nely nelz p j then 1 else 0
theorem hexQ1LocalToGlobal3D_def (nelx nely nelz : ℕ) (p : Fin nelx × Fin nely × Fin nelz) :
    hexQ1LocalToGlobal3D nelx nely nelz p =
      Matrix.of fun j g ↦ if g = hexLocalDof3D nelx nely nelz p j then 1 else 0 := by rfl
@[simp, grind =] theorem hexQ1LocalToGlobal3D_apply (nelx nely nelz : ℕ)
    (p : Fin nelx × Fin nely × Fin nelz) (j : Fin 24) (g : Fin (dofCount3D nelx nely nelz)) :
    hexQ1LocalToGlobal3D nelx nely nelz p j g =
      if g = hexLocalDof3D nelx nely nelz p j then 1 else 0 := by rfl
@[simp, grind =] theorem elemDisp_hexQ1LocalToGlobal3D_apply (nelx nely nelz : ℕ)
    (u : Fin (dofCount3D nelx nely nelz) → ℝ) (p : Fin nelx × Fin nely × Fin nelz) (j : Fin 24) :
    elemDisp (hexQ1LocalToGlobal3D nelx nely nelz) u p j = u (hexLocalDof3D nelx nely nelz p j) :=
  by simp [elemDisp_def, Matrix.mulVec, dotProduct]

/-- Clamped left-face global DOFs `{g | g.val < 3 * (nely + 1) * (nelz + 1)}` for the 3D
cantilever beam (`TOSSE3D`). -/
def cantileverFixedDofs3D (nelx nely nelz : ℕ) : Finset (Fin (dofCount3D nelx nely nelz)) :=
  Finset.univ.filter fun g ↦ g.val < 3 * (nely + 1) * (nelz + 1)
theorem cantileverFixedDofs3D_def (nelx nely nelz : ℕ) : cantileverFixedDofs3D nelx nely nelz =
    Finset.univ.filter fun g ↦ g.val < 3 * (nely + 1) * (nelz + 1) := by rfl
@[simp, grind =] theorem mem_cantileverFixedDofs3D_iff {nelx nely nelz : ℕ}
    {g : Fin (dofCount3D nelx nely nelz)} :
    g ∈ cantileverFixedDofs3D nelx nely nelz ↔ g.val < 3 * (nely + 1) * (nelz + 1) := by
  simp [cantileverFixedDofs3D_def]

/-- The 3D cantilever left face clamps `3 * (nely + 1) * (nelz + 1)` global DOFs. -/
theorem card_cantileverFixedDofs3D (nelx nely nelz : ℕ) :
    (cantileverFixedDofs3D nelx nely nelz).card = 3 * (nely + 1) * (nelz + 1) :=
  card_filter_val_lt (by
    rw [dofCount3D_def]
    have h1 : nely + 1 ≤ (nelx + 1) * (nely + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    nlinarith)

/-- Right-face bottom-edge vertical (`dir = 1`) load DOFs `(nelx, 0, iz)` for `iz : Fin (nelz + 1)`
of the 3D cantilever beam (`TOSSE3D`). -/
def cantileverLoadDofs3D (nelx nely nelz : ℕ) : Finset (Fin (dofCount3D nelx nely nelz)) :=
  Finset.univ.image fun iz : Fin (nelz + 1) ↦ nodeDof3D nelx nely nelz (Fin.last nelx, 0, iz) 1
theorem cantileverLoadDofs3D_def (nelx nely nelz : ℕ) :
    cantileverLoadDofs3D nelx nely nelz = Finset.univ.image fun iz : Fin (nelz + 1) ↦
      nodeDof3D nelx nely nelz (Fin.last nelx, 0, iz) 1 := by rfl

/-- Global downward line-load vector `-1` on `cantileverLoadDofs3D nelx nely nelz` for the 3D
cantilever beam. -/
def cantileverLoad3D (nelx nely nelz : ℕ) : Fin (dofCount3D nelx nely nelz) → ℝ :=
  fun g ↦ if g ∈ cantileverLoadDofs3D nelx nely nelz then -1 else 0
theorem cantileverLoad3D_def (nelx nely nelz : ℕ) : cantileverLoad3D nelx nely nelz =
    fun g ↦ if g ∈ cantileverLoadDofs3D nelx nely nelz then -1 else 0 := by rfl
@[simp, grind =] theorem cantileverLoad3D_apply (nelx nely nelz : ℕ)
    (g : Fin (dofCount3D nelx nely nelz)) : cantileverLoad3D nelx nely nelz g =
      if g ∈ cantileverLoadDofs3D nelx nely nelz then -1 else 0 := by rfl

/-- For `1 ≤ nelx`, the right-face 3D cantilever load DOFs are disjoint from the clamped left-face
DOFs. -/
theorem disjoint_cantileverLoadDofs3D_cantileverFixedDofs3D {nelx : ℕ} (hnelx : 1 ≤ nelx)
    (nely nelz : ℕ) :
    Disjoint (cantileverLoadDofs3D nelx nely nelz) (cantileverFixedDofs3D nelx nely nelz) := by
  refine Finset.disjoint_left.mpr fun g hgL hgF ↦ ?_
  rw [cantileverLoadDofs3D_def, Finset.mem_image] at hgL; rcases hgL with ⟨iz, -, rfl⟩
  rw [mem_cantileverFixedDofs3D_iff, nodeDof3D_lt_leftFace_iff, Fin.val_last] at hgF; omega

/-- For `1 ≤ nelx`, there exists a kinematically admissible 3D displacement pairing nontrivially
with `cantileverLoad3D nelx nely nelz`. -/
theorem exists_admissible_dotProduct_cantileverLoad3D_ne_zero {nelx : ℕ} (hnelx : 1 ≤ nelx)
    (nely nelz : ℕ) : ∃ v : Fin (dofCount3D nelx nely nelz) → ℝ,
      (∀ g ∈ cantileverFixedDofs3D nelx nely nelz, v g = 0) ∧
        dotProduct v (cantileverLoad3D nelx nely nelz) ≠ 0 := by
  have hg₀ : nodeDof3D nelx nely nelz (Fin.last nelx, 0, 0) 1 ∈
      cantileverLoadDofs3D nelx nely nelz := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  exact exists_admissible_dotProduct_ne_zero (Finset.disjoint_left.mp
    (disjoint_cantileverLoadDofs3D_cantileverFixedDofs3D hnelx nely nelz) hg₀) (by simp [hg₀])

/-- Global discrete Korn/uniqueness theorem for a clamped left face on a `nelx × nely × nelz`
trilinear hexahedral mesh with `1 ≤ nely`, `1 ≤ nelz`, `0 < E₀`, and `-1 < ν < 1 / 2`. -/
theorem eq_zero_of_fixedLeftFace_of_forall_hexQ1StrainEnergy_zero {nelx nely nelz : ℕ}
    (hnely : 1 ≤ nely) (hnelz : 1 ≤ nelz) {E₀ ν : ℝ} (hE₀ : 0 < E₀)
    (hν_gt : -1 < ν) (hν_lt : ν < 1 / 2) {u : Fin (dofCount3D nelx nely nelz) → ℝ}
    (hleft : ∀ g : Fin (dofCount3D nelx nely nelz),
      g.val < 3 * (nely + 1) * (nelz + 1) → u g = 0)
    (hstrain : ∀ p : Fin nelx × Fin nely × Fin nelz,
      elemStrainEnergy (hexQ1ElemStiffness E₀ ν)
        (elemDisp (hexQ1LocalToGlobal3D nelx nely nelz) u p) = 0) : u = 0 := by
  have hnode : ∀ (nx : ℕ) (hnx : nx < nelx + 1) (ny : Fin (nely + 1)) (nz : Fin (nelz + 1))
      (dir : Fin 3), u (nodeDof3D nelx nely nelz (⟨nx, hnx⟩, ny, nz) dir) = 0 := by
    intro nx; induction nx with
    | zero =>
      exact fun hnx ny nz dir ↦
        hleft _ ((nodeDof3D_lt_leftFace_iff nelx nely nelz (⟨0, hnx⟩, ny, nz) dir).mpr rfl)
    | succ nx ih =>
      intro hnx ny nz dir
      let iy : ℕ := min ny.val (nely - 1); let iz : ℕ := min nz.val (nelz - 1)
      let p : Fin nelx × Fin nely × Fin nelz := (⟨nx, by omega⟩, ⟨iy, by omega⟩, ⟨iz, by omega⟩)
      have hue := eq_zero_of_leftFace_zero_of_hexQ1StrainEnergy_zero hE₀ hν_gt hν_lt
        (fun j hj ↦ by
          rw [elemDisp_hexQ1LocalToGlobal3D_apply, hexLocalDof3D_def, hexCornerNode3D_def]
          have hcx : (hexCornerCoords ⟨j.val / 3, by omega⟩).1.val = 0 := congrArg Fin.val hj
          have hnx_eq : (⟨nx + (hexCornerCoords ⟨j.val / 3, by omega⟩).1.val, by omega⟩ :
              Fin (nelx + 1)) = ⟨nx, by omega⟩ := Fin.ext (by dsimp; rw [hcx]; omega)
          dsimp [p]; rw [hnx_eq]; exact ih (by omega) _ _ _) (hstrain p)
      let cy : Fin 2 := if ny.val < nely then 0 else 1
      let cz : Fin 2 := if nz.val < nelz then 0 else 1
      let c : Fin 8 := hexCornerCoords.symm (1, cy, cz)
      have hj := congrFun hue (hexLocalEquiv (c, dir))
      rw [Pi.zero_apply, elemDisp_hexQ1LocalToGlobal3D_apply, hexLocalDof3D_def,
        hexLocalEquiv_div, show (⟨(hexLocalEquiv (c, dir)).val % 3, by omega⟩ : Fin 3) = dir from
          Fin.ext (hexLocalEquiv_mod c dir), hexCornerNode3D_def] at hj
      have hnode_eq : (let q := hexCornerCoords c;
          (⟨p.1.val + q.1.val, by omega⟩, ⟨p.2.1.val + q.2.1.val, by omega⟩,
            ⟨p.2.2.val + q.2.2.val, by omega⟩) :
            Fin (nelx + 1) × Fin (nely + 1) × Fin (nelz + 1)) = (⟨nx + 1, hnx⟩, ny, nz) := by
        simp only [c, Equiv.apply_symm_apply]
        refine Prod.ext (Fin.ext rfl) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;>
          [ (dsimp [p, iy, cy]; split_ifs <;> [omega; (have := ny.isLt; omega)]);
            (dsimp [p, iz, cz]; split_ifs <;> [omega; (have := nz.isLt; omega)]) ]
      rwa [hnode_eq] at hj
  ext g
  have hg : g.val < 3 * (nelx + 1) * (nely + 1) * (nelz + 1) := by
    rw [← dofCount3D_def]; exact g.isLt
  have hg3 : g.val / 3 < (nelx + 1) * (nely + 1) * (nelz + 1) :=
    (Nat.div_lt_iff_lt_mul (by norm_num)).mpr (by nlinarith)
  let qz := (g.val / 3) / (nelz + 1)
  have hqz : qz < (nelx + 1) * (nely + 1) := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hg3
  let nx : Fin (nelx + 1) := ⟨qz / (nely + 1), (Nat.div_lt_iff_lt_mul (by positivity)).mpr hqz⟩
  let ny : Fin (nely + 1) := ⟨qz % (nely + 1), Nat.mod_lt _ (by positivity)⟩
  let nz : Fin (nelz + 1) := ⟨(g.val / 3) % (nelz + 1), Nat.mod_lt _ (by positivity)⟩
  let dir : Fin 3 := ⟨g.val % 3, Nat.mod_lt _ (by positivity)⟩
  have hg_eq : g = nodeDof3D nelx nely nelz (nx, ny, nz) dir := by
    apply Fin.ext; rw [nodeDof3D_val]
    have h1 : qz / (nely + 1) * (nely + 1) + qz % (nely + 1) = qz := by
      simpa [Nat.mul_comm] using Nat.div_add_mod qz (nely + 1)
    have h2 : qz * (nelz + 1) + (g.val / 3) % (nelz + 1) = g.val / 3 := by
      dsimp [qz]; simpa [Nat.mul_comm] using Nat.div_add_mod (g.val / 3) (nelz + 1)
    dsimp [nx, ny, nz, dir]; rw [h1, h2]; omega
  rw [hg_eq]; exact hnode nx.val nx.isLt ny nz dir

/-- Unconditional positive definiteness of the assembled 3D trilinear hexahedral $Q_1$ stiffness
quadratic form on the 3D cantilever beam (`TOSSE3D`) for `1 ≤ nely`, `1 ≤ nelz`, `0 < E₀`,
`-1 < ν < 1 / 2`, and `∀ p, 0 < w p`. -/
theorem pos_quad_cantilever3D {nelx nely nelz : ℕ} (hnely : 1 ≤ nely) (hnelz : 1 ≤ nelz)
    {E₀ ν : ℝ} (hE₀ : 0 < E₀) (hν_gt : -1 < ν) (hν_lt : ν < 1 / 2)
    {w : Fin nelx × Fin nely × Fin nelz → ℝ} (hw : ∀ p, 0 < w p)
    {u : Fin (dofCount3D nelx nely nelz) → ℝ}
    (hfix : ∀ g ∈ cantileverFixedDofs3D nelx nely nelz, u g = 0) (hu : u ≠ 0) :
    0 < dotProduct u ((assembledStiffness (hexQ1LocalToGlobal3D nelx nely nelz)
      (fun _ ↦ hexQ1ElemStiffness E₀ ν) w).mulVec u) :=
  pos_quad_assembledStiffness_of_strain_zero (posSemidef_hexQ1ElemStiffness hE₀ hν_gt hν_lt) hw hu
    (eq_zero_of_fixedLeftFace_of_forall_hexQ1StrainEnergy_zero hnely hnelz hE₀ hν_gt hν_lt
      fun g hg ↦ hfix g (mem_cantileverFixedDofs3D_iff.mpr hg))

/-- Element count `elemCount3D 60 20 4 = 4800` of the 3D cantilever benchmark mesh. -/
theorem elemCount3D_cantileverBenchmark : elemCount3D 60 20 4 = 4800 := by rw [elemCount3D_def]

/-- Global nodal DOF count `dofCount3D 60 20 4 = 19215` (`3 * 61 * 21 * 5`) of the 3D cantilever
benchmark mesh. -/
theorem dofCount3D_cantileverBenchmark : dofCount3D 60 20 4 = 19215 := by rw [dofCount3D_def]

end HexQ1Cantilever3D

end Papers.arxiv_1902_00877
