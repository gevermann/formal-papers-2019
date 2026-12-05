module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Madhuri Patil, Sachin Bhalekar, "Analysis of solution trajectories of linear fractional order
systems", arXiv:1904.08715v1, https://arxiv.org/abs/1904.08715v1 (Pramana 94.1 (2020): 1-14,
DOI: 10.1007/s12043-020-01951-8). Original paper copyright (c) 2019 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1904_08715.MittagLefflerMatrix

/-!
# Section 4 Concrete Linear ODE and Fractional System Examples (`arXiv:1904.08715`)

Formalizes all six concrete planar and three-dimensional examples from Section 4 of Madhuri Patil
and Sachin Bhalekar, *Analysis of solution trajectories of linear fractional order systems*
(`arXiv:1904.08715`, `1.tex`, lines 285–641): explicit
closed-form solutions via matrix exponentials and matrix Mittag-Leffler functions, Caputo
fractional derivative verification on $(0, \infty)$, classical trajectory-shift invariance
$Y(t) = X(t + 1)$ (`Y '' Ici 0 ⊆ X '' Ici 0`, `Set.range Y = Set.range X`), and the fractional
trajectory transformation law $Y(t) = E_\alpha(t_1^\alpha A) X(t)$.

## Main declarations

- **General trajectory transformation laws**: `linearODESol_linearODESol`,
  `linearODESol_shifted`, `linearFDESol_linearFDESol`,
  `eq_mulVec_linearFDESol_of_volterra`, `eq_mulVec_linearFDESol_of_volterra_Ici`,
  `eq_mulVec_linearFDESol_of_caputoDeriv`.
- **Example 4.1 (`(3.16)`–`(3.17)`)**: `ex41Mat₁`, `ex41Mat₁_def`,
  `ex41Mat₂`, `ex41Mat₂_def`, `exp_smul_ex41Mat₁`,
  `linearODESol_ex41₁_eq`, `linearODESol_ex41₁_init11`, `ex41₁_shifted`,
  `ex41₁_shifted_init11`, `exp_smul_ex41Mat₂`, `linearODESol_ex41₂_eq`,
  `linearODESol_ex41₂_init11`, `ex41₂_shifted`, `ex41₂_shifted_init11`.
- **Example 4.2 (`(3.19)`–`(3.20)`)**: `ex42Mat`, `ex42Mat_def`,
  `mittagLefflerOne_smul_ex42Mat`, `linearFDESol_ex42_eq`,
  `linearFDESol_ex42_init12`, `caputoDeriv_ex42_eq`, `ex42_transform`,
  `ex42_transform_volterra`, `ex42_transform_init12`.
- **Example 4.3 (`(3.21)`–`(3.22)`)**: `ex43Mat`, `ex43Mat_def`,
  `mittagLefflerOne_smul_ex43Mat`, `linearFDESol_ex43_eq`,
  `linearFDESol_ex43_init11`, `caputoDeriv_ex43_eq`, `ex43_transform`,
  `ex43_transform_volterra`, `ex43_transform_init11`.
- **Example 4.4 (`(3.24)`–`(3.25)`)**: `ex44Mat₁`, `ex44Mat₁_def`,
  `ex44Mat₂`, `ex44Mat₂_def`, `exp_smul_ex44Mat₁`,
  `linearODESol_ex44₁_eq`, `linearODESol_ex44₁_init111`, `ex44₁_shifted`,
  `ex44₁_shifted_init111`, `exp_smul_ex44Mat₂`, `linearODESol_ex44₂_eq`,
  `linearODESol_ex44₂_init111`, `ex44₂_shifted`, `ex44₂_shifted_init111`.
- **Example 4.5 (`(3.27)`–`(3.28)`)**: `ex45Mat`, `ex45Mat_def`,
  `mittagLefflerOne_smul_ex45Mat`, `linearFDESol_ex45_eq`,
  `linearFDESol_ex45_init111`, `caputoDeriv_ex45_eq`, `ex45_transform`,
  `ex45_transform_volterra`, `ex45_transform_init111`.
- **Example 4.6 (`(3.29)`–`(3.30)`)**: `ex46Mat`, `ex46Mat_def`,
  `mittagLefflerOne_smul_ex46Mat`, `linearFDESol_ex46_eq`,
  `linearFDESol_ex46_init111`, `caputoDeriv_ex46_eq`, `ex46_transform`,
  `ex46_transform_volterra`, `ex46_transform_init111`.

## Source correspondence

- `1.tex`:
  - `\label{Ex 3,4.1}`, eqs. `(3.16)`–`(3.17)` (lines 285–303): `ex41Mat₁`,
    `ex41Mat₂`, `linearODESol_ex41₁_eq`, `ex41₁_shifted`,
    `linearODESol_ex41₂_eq`, `ex41₂_shifted`.
  - `\label{Ex 3,4.2}`, eqs. `(3.19)`–`(3.20)` (lines 386–405): `ex42Mat`,
    `linearFDESol_ex42_eq`, `caputoDeriv_ex42_eq`, `ex42_transform`.
  - `\label{Ex 3,4.3}`, eqs. `(3.21)`–`(3.22)` (lines 406–425): `ex43Mat`,
    `linearFDESol_ex43_eq`, `caputoDeriv_ex43_eq`, `ex43_transform`.
  - `\label{Ex 3,4.4}`, eqs. `(3.24)`–`(3.25)` (lines 500–520): `ex44Mat₁`,
    `ex44Mat₂`, `linearODESol_ex44₁_eq`, `ex44₁_shifted`,
    `linearODESol_ex44₂_eq`, `ex44₂_shifted`.
  - `\label{Ex 3,4.5}`, eqs. `(3.27)`–`(3.28)` (lines 599–620): `ex45Mat`,
    `linearFDESol_ex45_eq`, `caputoDeriv_ex45_eq`, `ex45_transform`.
  - `\label{Ex 3,4.6}`, eqs. `(3.29)`–`(3.30)` (lines 621–641): `ex46Mat`,
    `linearFDESol_ex46_eq`, `caputoDeriv_ex46_eq`, `ex46_transform`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1904_08715

open Matrix

/-! ### General Trajectory-Shift and Fractional Transformation Laws -/

section TrajectoryTransform

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Re-anchoring a classical linear ODE solution at $X(t_1)$ shifts the parameter by $t_1$:
$X_{\mathrm{new}}(t) = X(t + t_1)$. -/
theorem linearODESol_linearODESol (A : Matrix n n ℝ) (x₀ : n → ℝ) (t₁ t : ℝ) :
    linearODESol A (linearODESol A x₀ t₁) t = linearODESol A x₀ (t + t₁) := by
  rw [linearODESol_def, linearODESol_def, linearODESol_def, Matrix.mulVec_mulVec,
    ← Matrix.exp_add_of_commute (t • A) (t₁ • A) (((Commute.refl A).smul_left t).smul_right t₁),
    ← add_smul]

/-- Any differentiable solution $Y$ to $\dot{Y}(t) = A Y(t)$ starting at $Y(0) = X(t_1)$ with
$t_1 \ge 0$ satisfies $Y(t) = X(t + t_1)$, $Y([0, \infty)) \subseteq X([0, \infty))$, and
$\mathrm{range}(Y) = \mathrm{range}(X)$. -/
theorem linearODESol_shifted (A : Matrix n n ℝ) (x₀ : n → ℝ) {t₁ : ℝ} (ht₁ : 0 ≤ t₁)
    {Y : ℝ → (n → ℝ)} (hY : ∀ t, HasDerivAt Y (A.mulVec (Y t)) t)
    (hY0 : Y 0 = linearODESol A x₀ t₁) :
    (∀ t, Y t = linearODESol A x₀ (t + t₁)) ∧
      Y '' Ici 0 ⊆ linearODESol A x₀ '' Ici 0 ∧
      Set.range Y = Set.range (linearODESol A x₀) := by
  have hYeq : ∀ t, Y t = linearODESol A x₀ (t + t₁) := fun t ↦
    (linearODESol_unique A (linearODESol A x₀ t₁) hY0 hY t).trans
      (linearODESol_linearODESol A x₀ t₁ t)
  refine ⟨hYeq, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨t + t₁, mem_Ici.mpr (by linarith [mem_Ici.mp ht]), (hYeq t).symm⟩
  · ext p
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t + t₁, (hYeq t).symm⟩
    · rintro ⟨t, rfl⟩
      refine ⟨t - t₁, ?_⟩
      rw [hYeq (t - t₁), sub_add_cancel]

/-- Re-anchoring the canonical linear Caputo FDE solution at $X(t_1)$ multiplies the original
trajectory by $T = E_\alpha(t_1^\alpha A)$:
$Y(t) = E_\alpha(t_1^\alpha A) X(t)$. -/
theorem linearFDESol_linearFDESol (α : ℝ) (A : Matrix n n ℝ) (x₀ : n → ℝ) (t₁ t : ℝ) :
    linearFDESol α A (linearFDESol α A x₀ t₁) t =
      (mittagLefflerOne α ((t₁ ^ α) • A)).mulVec (linearFDESol α A x₀ t) := by
  rw [linearFDESol_def, linearFDESol_def, linearFDESol_def, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, mittagLefflerOne_smul_commute]

/-- Uniqueness-backed Volterra fractional trajectory transformation on $[0, b]$: for $\alpha > 0$,
any continuous solution $Y$ on $[0, b]$ of $Y(t) = X(t_1) + (I_{0^+}^\alpha (A Y))(t)$ satisfies
$Y(t) = E_\alpha(t_1^\alpha A) X(t)$ on $[0, b]$. -/
theorem eq_mulVec_linearFDESol_of_volterra {α b : ℝ} (hα : 0 < α) (A : Matrix n n ℝ)
    (x₀ : n → ℝ) (t₁ : ℝ) {Y : ℝ → (n → ℝ)} (hY_cont : ContinuousOn Y (Icc 0 b))
    (hY_vol : ∀ t ∈ Icc 0 b,
      Y t = linearFDESol α A x₀ t₁ +
        MeasureTheory.riemannLiouvilleIntegral α 0 (fun s ↦ A.mulVec (Y s)) t)
    {t : ℝ} (ht : t ∈ Icc 0 b) :
    Y t = (mittagLefflerOne α ((t₁ ^ α) • A)).mulVec (linearFDESol α A x₀ t) :=
  (eq_linearFDESol_of_volterra hα A (linearFDESol α A x₀ t₁) hY_cont hY_vol ht).trans
    (linearFDESol_linearFDESol α A x₀ t₁ t)

/-- Global half-line Volterra fractional trajectory transformation on $[0, \infty)$: for
$\alpha > 0$, any continuous solution $Y$ on $[0, \infty)$ of
$Y(t) = X(t_1) + (I_{0^+}^\alpha (A Y))(t)$ satisfies $Y(t) = E_\alpha(t_1^\alpha A) X(t)$ for
all $t \ge 0$. -/
theorem eq_mulVec_linearFDESol_of_volterra_Ici {α : ℝ} (hα : 0 < α) (A : Matrix n n ℝ)
    (x₀ : n → ℝ) (t₁ : ℝ) {Y : ℝ → (n → ℝ)} (hY_cont : ContinuousOn Y (Ici 0))
    (hY_vol : ∀ t ≥ 0,
      Y t = linearFDESol α A x₀ t₁ +
        MeasureTheory.riemannLiouvilleIntegral α 0 (fun s ↦ A.mulVec (Y s)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    Y t = (mittagLefflerOne α ((t₁ ^ α) • A)).mulVec (linearFDESol α A x₀ t) :=
  eq_mulVec_linearFDESol_of_volterra hα A x₀ t₁ (hY_cont.mono Icc_subset_Ici_self)
    (fun s hs ↦ hY_vol s hs.1) ⟨ht, le_rfl⟩

/-- Uniqueness-backed fractional trajectory transformation on $[0, b]$ for $C^1$ solutions: any
$C^1$ solution $Y$ on $[0, b]$ of ${}_0^C\mathrm{D}_t^\alpha Y(t) = A Y(t)$ ($0 < \alpha < 1$) with
$Y(0) = X(t_1)$ satisfies $Y(t) = E_\alpha(t_1^\alpha A) X(t)$ on $[0, b]$. Note that $C^1[0, b]$
excludes non-equilibrium solutions ($A X(t_1) \neq 0$) when $0 < \alpha < 1$ and $b > 0$;
non-vacuous uniqueness for all continuous solutions is given by `eq_mulVec_linearFDESol_of_volterra`
and `eq_mulVec_linearFDESol_of_volterra_Ici`. -/
theorem eq_mulVec_linearFDESol_of_caputoDeriv {α b : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (A : Matrix n n ℝ) (x₀ : n → ℝ) (t₁ : ℝ) {Y : ℝ → (n → ℝ)}
    (hY_diff : ContDiffOn ℝ 1 Y (Icc 0 b)) (hY0 : Y 0 = linearFDESol α A x₀ t₁)
    (hY_eq : ∀ t ∈ Ioo 0 b, MeasureTheory.caputoDeriv α 0 Y t = A.mulVec (Y t))
    {t : ℝ} (ht : t ∈ Icc 0 b) :
    Y t = (mittagLefflerOne α ((t₁ ^ α) • A)).mulVec (linearFDESol α A x₀ t) :=
  (eq_linearFDESol_of_caputoDeriv hα0 hα1 A (linearFDESol α A x₀ t₁)
    hY_diff hY0 hY_eq ht).trans (linearFDESol_linearFDESol α A x₀ t₁ t)

end TrajectoryTransform

/-! ### Private Similarity, Matrix-Vector, and Caputo Verification Helpers -/

section Helpers

private lemma mittagLefflerOne_smul_conj {n : Type*} [Fintype n] [DecidableEq n]
    {P Q A D : Matrix n n ℝ} (hPQ : P * Q = 1) (hQP : Q * P = 1) (hA : A = P * D * Q)
    (α s : ℝ) :
    mittagLefflerOne α (s • A) = P * mittagLefflerOne α (s • D) * Q := by
  have hPU : IsUnit P := ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩
  have hPinv : P⁻¹ = Q := Matrix.inv_eq_right_inv hPQ
  rw [hA, ← Matrix.smul_mul, ← Matrix.mul_smul, ← hPinv,
    mittagLefflerOne_conj α P (s • D) hPU]

private lemma exp_smul_conj {n : Type*} [Fintype n] [DecidableEq n]
    {P Q A D : Matrix n n ℝ} (hPQ : P * Q = 1) (hQP : Q * P = 1) (hA : A = P * D * Q)
    (t : ℝ) :
    NormedSpace.exp (t • A) = P * NormedSpace.exp (t • D) * Q := by
  simpa only [mittagLefflerOne_one] using mittagLefflerOne_smul_conj hPQ hQP hA 1 t

private lemma of_fin2_mulVec (a b c d x y : ℝ) :
    (Matrix.of ![![a, b], ![c, d]]).mulVec ![x, y] = ![a * x + b * y, c * x + d * y] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma of_fin3_mulVec (a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ x y z : ℝ) :
    (Matrix.of ![![a₀₀, a₀₁, a₀₂], ![a₁₀, a₁₁, a₁₂], ![a₂₀, a₂₁, a₂₂]]).mulVec ![x, y, z] =
      ![a₀₀ * x + a₀₁ * y + a₀₂ * z,
        a₁₀ * x + a₁₁ * y + a₁₂ * z,
        a₂₀ * x + a₂₁ * y + a₂₂ * z] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc]

private lemma caputoDeriv_eq_of_eqOn_Ici {k : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (A : Matrix (Fin k) (Fin k) ℝ) (x₀ : Fin k → ℝ) (sol : ℝ → (Fin k → ℝ))
    (hsol : ∀ s, 0 ≤ s → linearFDESol α A x₀ s = sol s) {t : ℝ} (ht : 0 < t) :
    MeasureTheory.caputoDeriv α 0 sol t = A.mulVec (sol t) := by
  have hcongr : MeasureTheory.caputoDeriv α 0 sol t =
      MeasureTheory.caputoDeriv α 0 (linearFDESol α A x₀) t := by
    rw [MeasureTheory.caputoDeriv_def, MeasureTheory.caputoDeriv_def]
    refine MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ ?_
    have hev : sol =ᶠ[𝓝 s] linearFDESol α A x₀ :=
      eventually_of_mem (Ioi_mem_nhds hs.1) fun r hr ↦ (hsol r hr.le).symm
    exact hev.deriv_eq
  rw [hcongr, caputoDeriv_linearFDESol hα0 hα1 A x₀ ht, hsol t ht.le]

private def p21Mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1]]
private def q21Mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-1, 1]]

private lemma p21_mul_q21 : p21Mat * q21Mat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [p21Mat, q21Mat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma q21_mul_p21 : q21Mat * p21Mat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [p21Mat, q21Mat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma p21_mul_diag_mul_q21 (d₀ d₁ : ℝ) :
    p21Mat * diagonal ![d₀, d₁] * q21Mat = Matrix.of ![![d₀, 0], ![d₀ - d₁, d₁]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [p21Mat, q21Mat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring

private def p22Mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 2]]
private noncomputable def q22Mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1 / 2]]

private lemma p22_mul_q22 : p22Mat * q22Mat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [p22Mat, q22Mat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma q22_mul_p22 : q22Mat * p22Mat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [p22Mat, q22Mat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma p22_mul_rotScaleMat2_mul_q22 (r m : ℝ) :
    p22Mat * rotScaleMat2 r m * q22Mat = Matrix.of ![![r, m / 2], ![-2 * m, r]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [p22Mat, q22Mat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring

private def p31Mat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 3, 0], ![0, 2, 1], ![0, 1, 2]]

private noncomputable def q31Mat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, -2, 1], ![0, 2 / 3, -1 / 3], ![0, -1 / 3, 2 / 3]]

private lemma p31_mul_q31 : p31Mat * q31Mat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [p31Mat, q31Mat, Matrix.mul_apply, Fin.sum_univ_three] <;>
    norm_num

private lemma q31_mul_p31 : q31Mat * p31Mat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [p31Mat, q31Mat, Matrix.mul_apply, Fin.sum_univ_three] <;>
    norm_num

private lemma p31_mul_diag_mul_q31 (d₀ d₁ d₂ : ℝ) :
    p31Mat * diagonal ![d₀, d₁, d₂] * q31Mat =
      Matrix.of
        ![![d₀, 2 * (d₁ - d₀), d₀ - d₁],
          ![0, (4 * d₁ - d₂) / 3, 2 * (d₂ - d₁) / 3],
          ![0, 2 * (d₁ - d₂) / 3, (4 * d₂ - d₁) / 3]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [p31Mat, q31Mat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;>
    ring

private def p32Mat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 0, 1], ![1, -1, 0], ![0, -1, 0]]
private def q32Mat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 1, -1], ![0, 0, -1], ![1, 0, 0]]

private lemma p32_mul_q32 : p32Mat * q32Mat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [p32Mat, q32Mat, Matrix.mul_apply, Fin.sum_univ_three]

private lemma q32_mul_p32 : q32Mat * p32Mat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [p32Mat, q32Mat, Matrix.mul_apply, Fin.sum_univ_three]

private lemma p32_mul_rotScaleMat3_mul_q32 (r m d : ℝ) :
    p32Mat * rotScaleMat3 r m d * q32Mat =
      Matrix.of ![![d, 0, 0], ![0, r + m, -2 * m], ![0, m, r - m]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [p32Mat, q32Mat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;>
    ring

end Helpers

/-! ### Example 4.1: Classical Planar Systems `(3.16)` and `(3.17)` -/

section Example41

/-- Coefficient matrix $\begin{bmatrix} -1 & 0 \\ 1 & -2 \end{bmatrix}$ of system `(3.16)`. -/
def ex41Mat₁ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-1, 0], ![1, -2]]

/-- Definitional unfolding of `ex41Mat₁`. -/
theorem ex41Mat₁_def : ex41Mat₁ = Matrix.of ![![-1, 0], ![1, -2]] := rfl

private lemma ex41Mat₁_conj : ex41Mat₁ = p21Mat * diagonal ![-1, -2] * q21Mat := by
  rw [p21_mul_diag_mul_q21, ex41Mat₁_def]
  norm_num

/-- Closed-form matrix exponential $\exp(t\, \mathrm{ex41Mat}_1)$ for system `(3.16)`. -/
theorem exp_smul_ex41Mat₁ (t : ℝ) :
    NormedSpace.exp (t • ex41Mat₁) =
      Matrix.of ![![Real.exp (-t), 0],
        ![Real.exp (-t) - Real.exp (-2 * t), Real.exp (-2 * t)]] := by
  rw [exp_smul_conj p21_mul_q21 q21_mul_p21 ex41Mat₁_conj t,
    show t • diagonal ![-1, -2] = diagonal ![-t, -2 * t] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [smul_eq_mul]; ring,
    Matrix.exp_diagonal,
    show NormedSpace.exp ![-t, -2 * t] = ![Real.exp (-t), Real.exp (-2 * t)] by
      ext i; fin_cases i <;> simp [Real.exp_eq_exp_ℝ],
    p21_mul_diag_mul_q21]

/-- Closed-form solution of system `(3.16)` for an arbitrary initial condition
$X(0) = [c_1, c_2]^T$. -/
theorem linearODESol_ex41₁_eq (c₁ c₂ t : ℝ) :
    linearODESol ex41Mat₁ ![c₁, c₂] t =
      ![c₁ * Real.exp (-t), c₁ * Real.exp (-t) + (c₂ - c₁) * Real.exp (-2 * t)] := by
  rw [linearODESol_def, exp_smul_ex41Mat₁, of_fin2_mulVec]
  ext i
  fin_cases i <;> simp <;> ring

/-- Closed-form solution of system `(3.16)` with $X(0) = [1, 1]^T$:
$X(t) = [e^{-t}, e^{-t}]^T$. -/
theorem linearODESol_ex41₁_init11 (t : ℝ) :
    linearODESol ex41Mat₁ ![1, 1] t = ![Real.exp (-t), Real.exp (-t)] := by
  rw [linearODESol_ex41₁_eq]
  simp

/-- Trajectory-shift invariance for system `(3.16)`: any solution $Y$ with $Y(0) = X(1)$ satisfies
$Y(t) = X(t + 1)$, $Y([0, \infty)) \subseteq X([0, \infty))$, and
$\mathrm{range}(Y) = \mathrm{range}(X)$. -/
theorem ex41₁_shifted (x₀ : Fin 2 → ℝ) {Y : ℝ → (Fin 2 → ℝ)}
    (hY : ∀ t, HasDerivAt Y (ex41Mat₁.mulVec (Y t)) t)
    (hY0 : Y 0 = linearODESol ex41Mat₁ x₀ 1) :
    (∀ t, Y t = linearODESol ex41Mat₁ x₀ (t + 1)) ∧
      Y '' Ici 0 ⊆ linearODESol ex41Mat₁ x₀ '' Ici 0 ∧
      Set.range Y = Set.range (linearODESol ex41Mat₁ x₀) :=
  linearODESol_shifted ex41Mat₁ x₀ zero_le_one hY hY0

/-- Specialization of `ex41₁_shifted` to the initial point $X(0) = [1, 1]^T$. -/
theorem ex41₁_shifted_init11 {Y : ℝ → (Fin 2 → ℝ)}
    (hY : ∀ t, HasDerivAt Y (ex41Mat₁.mulVec (Y t)) t)
    (hY0 : Y 0 = linearODESol ex41Mat₁ ![1, 1] 1) :
    (∀ t, Y t = ![Real.exp (-(t + 1)), Real.exp (-(t + 1))]) ∧
      Y '' Ici 0 ⊆ linearODESol ex41Mat₁ ![1, 1] '' Ici 0 ∧
      Set.range Y = Set.range (linearODESol ex41Mat₁ ![1, 1]) := by
  obtain ⟨h1, h2, h3⟩ := ex41₁_shifted ![1, 1] hY hY0
  exact ⟨fun t ↦ (h1 t).trans (linearODESol_ex41₁_init11 (t + 1)), h2, h3⟩

/-- Coefficient matrix $\begin{bmatrix} 0 & 1 \\ -4 & 0 \end{bmatrix}$ of system `(3.17)`. -/
def ex41Mat₂ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![-4, 0]]

/-- Definitional unfolding of `ex41Mat₂`. -/
theorem ex41Mat₂_def : ex41Mat₂ = Matrix.of ![![0, 1], ![-4, 0]] := rfl

private lemma ex41Mat₂_conj : ex41Mat₂ = p22Mat * rotScaleMat2 0 2 * q22Mat := by
  rw [p22_mul_rotScaleMat2_mul_q22, ex41Mat₂_def]
  norm_num

/-- Closed-form matrix exponential $\exp(t\, \mathrm{ex41Mat}_2)$ for system `(3.17)`. -/
theorem exp_smul_ex41Mat₂ (t : ℝ) :
    NormedSpace.exp (t • ex41Mat₂) =
      Matrix.of ![![Real.cos (2 * t), Real.sin (2 * t) / 2],
        ![-2 * Real.sin (2 * t), Real.cos (2 * t)]] := by
  rw [exp_smul_conj p22_mul_q22 q22_mul_p22 ex41Mat₂_conj t, smul_rotScaleMat2, mul_zero,
    exp_rotScaleMat2, Real.exp_zero, one_mul, one_mul, p22_mul_rotScaleMat2_mul_q22,
    mul_comm t 2]

/-- Closed-form solution of system `(3.17)` for an arbitrary initial condition
$X(0) = [c_1, c_2]^T$. -/
theorem linearODESol_ex41₂_eq (c₁ c₂ t : ℝ) :
    linearODESol ex41Mat₂ ![c₁, c₂] t =
      ![c₁ * Real.cos (2 * t) + (c₂ / 2) * Real.sin (2 * t),
        -2 * c₁ * Real.sin (2 * t) + c₂ * Real.cos (2 * t)] := by
  rw [linearODESol_def, exp_smul_ex41Mat₂, of_fin2_mulVec]
  ext i
  fin_cases i <;> simp <;> ring

/-- Closed-form solution of system `(3.17)` with $X(0) = [1, 1]^T$. -/
theorem linearODESol_ex41₂_init11 (t : ℝ) :
    linearODESol ex41Mat₂ ![1, 1] t =
      ![Real.cos (2 * t) + Real.sin (2 * t) / 2, -2 * Real.sin (2 * t) + Real.cos (2 * t)] := by
  rw [linearODESol_ex41₂_eq]
  ext i
  fin_cases i <;> simp; ring

/-- Trajectory-shift invariance for system `(3.17)`: any solution $Y$ with $Y(0) = X(1)$ satisfies
$Y(t) = X(t + 1)$, $Y([0, \infty)) \subseteq X([0, \infty))$, and
$\mathrm{range}(Y) = \mathrm{range}(X)$. -/
theorem ex41₂_shifted (x₀ : Fin 2 → ℝ) {Y : ℝ → (Fin 2 → ℝ)}
    (hY : ∀ t, HasDerivAt Y (ex41Mat₂.mulVec (Y t)) t)
    (hY0 : Y 0 = linearODESol ex41Mat₂ x₀ 1) :
    (∀ t, Y t = linearODESol ex41Mat₂ x₀ (t + 1)) ∧
      Y '' Ici 0 ⊆ linearODESol ex41Mat₂ x₀ '' Ici 0 ∧
      Set.range Y = Set.range (linearODESol ex41Mat₂ x₀) :=
  linearODESol_shifted ex41Mat₂ x₀ zero_le_one hY hY0

/-- Specialization of `ex41₂_shifted` to the initial point $X(0) = [1, 1]^T$. -/
theorem ex41₂_shifted_init11 {Y : ℝ → (Fin 2 → ℝ)}
    (hY : ∀ t, HasDerivAt Y (ex41Mat₂.mulVec (Y t)) t)
    (hY0 : Y 0 = linearODESol ex41Mat₂ ![1, 1] 1) :
    (∀ t, Y t = ![Real.cos (2 * (t + 1)) + Real.sin (2 * (t + 1)) / 2,
        -2 * Real.sin (2 * (t + 1)) + Real.cos (2 * (t + 1))]) ∧
      Y '' Ici 0 ⊆ linearODESol ex41Mat₂ ![1, 1] '' Ici 0 ∧
      Set.range Y = Set.range (linearODESol ex41Mat₂ ![1, 1]) := by
  obtain ⟨h1, h2, h3⟩ := ex41₂_shifted ![1, 1] hY hY0
  exact ⟨fun t ↦ (h1 t).trans (linearODESol_ex41₂_init11 (t + 1)), h2, h3⟩

end Example41

/-! ### Example 4.2: Fractional Planar System `(3.19)`–`(3.20)` -/

section Example42

/-- Coefficient matrix $\begin{bmatrix} -1 & 0 \\ 1 & -2 \end{bmatrix}$ of fractional system
`(3.19)`. -/
def ex42Mat : Matrix (Fin 2) (Fin 2) ℝ := ex41Mat₁

/-- Definitional unfolding of `ex42Mat`. -/
theorem ex42Mat_def : ex42Mat = ex41Mat₁ := rfl

/-- Closed-form matrix Mittag-Leffler evaluation $E_\alpha(s\, \mathrm{ex42Mat})$ for $\alpha > 0$
and $s \in \mathbb{R}$. -/
theorem mittagLefflerOne_smul_ex42Mat {α : ℝ} (hα : 0 < α) (s : ℝ) :
    mittagLefflerOne α (s • ex42Mat) =
      Matrix.of ![![Real.mittagLefflerOne α (-s), 0],
        ![Real.mittagLefflerOne α (-s) - Real.mittagLefflerOne α (-2 * s),
          Real.mittagLefflerOne α (-2 * s)]] := by
  rw [ex42Mat_def, mittagLefflerOne_smul_conj p21_mul_q21 q21_mul_p21 ex41Mat₁_conj α s,
    show s • diagonal ![-1, -2] = diagonal ![-s, -2 * s] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [smul_eq_mul]; ring,
    mittagLefflerOne_diagonal hα,
    show (fun i ↦ Real.mittagLefflerOne α (![-s, -2 * s] i)) =
        ![Real.mittagLefflerOne α (-s), Real.mittagLefflerOne α (-2 * s)] by
      ext i; fin_cases i <;> rfl,
    p21_mul_diag_mul_q21]

/-- Exact component formula `(3.20)` for the Caputo fractional system `(3.19)` with initial
condition $X(0) = [c_1, c_2]^T$ ($\alpha > 0$, $t \ge 0$). -/
theorem linearFDESol_ex42_eq {α : ℝ} (hα : 0 < α) (c₁ c₂ t : ℝ) :
    linearFDESol α ex42Mat ![c₁, c₂] t =
      ![c₁ * Real.mittagLefflerOne α (-(t ^ α)),
        c₁ * Real.mittagLefflerOne α (-(t ^ α)) +
          (c₂ - c₁) * Real.mittagLefflerOne α (-2 * t ^ α)] := by
  rw [linearFDESol_def, mittagLefflerOne_smul_ex42Mat hα (t ^ α), of_fin2_mulVec]
  ext i
  fin_cases i <;> simp <;> ring

/-- Specialization of `(3.20)` to the initial point $X(0) = [1, 2]^T$. -/
theorem linearFDESol_ex42_init12 {α : ℝ} (hα : 0 < α) (t : ℝ) :
    linearFDESol α ex42Mat ![1, 2] t =
      ![Real.mittagLefflerOne α (-(t ^ α)),
        Real.mittagLefflerOne α (-(t ^ α)) + Real.mittagLefflerOne α (-2 * t ^ α)] := by
  rw [linearFDESol_ex42_eq hα]
  norm_num

/-- Direct Caputo derivative verification of formula `(3.20)` for system `(3.19)` on $(0, \infty)$
when $0 < \alpha < 1$. -/
theorem caputoDeriv_ex42_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (c₁ c₂ : ℝ)
    {t : ℝ} (ht : 0 < t) :
    MeasureTheory.caputoDeriv α 0
        (fun s ↦ ![c₁ * Real.mittagLefflerOne α (-(s ^ α)),
          c₁ * Real.mittagLefflerOne α (-(s ^ α)) +
            (c₂ - c₁) * Real.mittagLefflerOne α (-2 * s ^ α)]) t =
      ex42Mat.mulVec ![c₁ * Real.mittagLefflerOne α (-(t ^ α)),
        c₁ * Real.mittagLefflerOne α (-(t ^ α)) +
          (c₂ - c₁) * Real.mittagLefflerOne α (-2 * t ^ α)] :=
  caputoDeriv_eq_of_eqOn_Ici hα0 hα1 ex42Mat ![c₁, c₂] _
    (fun s _ ↦ linearFDESol_ex42_eq hα0 c₁ c₂ s) ht

/-- Linear transformation law $Y(t) = T X(t)$ with $T = E_\alpha(t_1^\alpha\, \mathrm{ex42Mat})$
for the re-anchored solution $Y$ of `(3.19)` starting at $Y(0) = X(t_1)$. -/
theorem ex42_transform (α : ℝ) (x₀ : Fin 2 → ℝ) (t₁ t : ℝ) :
    linearFDESol α ex42Mat (linearFDESol α ex42Mat x₀ t₁) t =
      (mittagLefflerOne α ((t₁ ^ α) • ex42Mat)).mulVec (linearFDESol α ex42Mat x₀ t) :=
  linearFDESol_linearFDESol α ex42Mat x₀ t₁ t

/-- Uniqueness-backed linear transformation law $Y(t) = T X(t)$ for any continuous Volterra
solution $Y$ of `(3.19)` on $[0, \infty)$ starting at $X(t_1)$. -/
theorem ex42_transform_volterra {α : ℝ} (hα : 0 < α) (x₀ : Fin 2 → ℝ) (t₁ : ℝ)
    {Y : ℝ → (Fin 2 → ℝ)} (hY_cont : ContinuousOn Y (Ici 0))
    (hY_vol : ∀ t ≥ 0,
      Y t = linearFDESol α ex42Mat x₀ t₁ +
        MeasureTheory.riemannLiouvilleIntegral α 0 (fun s ↦ ex42Mat.mulVec (Y s)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    Y t = (mittagLefflerOne α ((t₁ ^ α) • ex42Mat)).mulVec (linearFDESol α ex42Mat x₀ t) :=
  eq_mulVec_linearFDESol_of_volterra_Ici hα ex42Mat x₀ t₁ hY_cont hY_vol ht

/-- Explicit trajectory transformation at $t_1 = 1$ with $X(0) = [1, 2]^T$ for system `(3.19)`. -/
theorem ex42_transform_init12 (α t : ℝ) :
    linearFDESol α ex42Mat (linearFDESol α ex42Mat ![1, 2] 1) t =
      (mittagLefflerOne α ex42Mat).mulVec (linearFDESol α ex42Mat ![1, 2] t) := by
  simpa only [Real.one_rpow, one_smul] using ex42_transform α ![1, 2] 1 t

end Example42

/-! ### Example 4.3: Fractional Planar System `(3.21)`–`(3.22)` -/

section Example43

/-- Coefficient matrix $\begin{bmatrix} 0 & 1 \\ -4 & 0 \end{bmatrix}$ of fractional system
`(3.21)`. -/
def ex43Mat : Matrix (Fin 2) (Fin 2) ℝ := ex41Mat₂

/-- Definitional unfolding of `ex43Mat`. -/
theorem ex43Mat_def : ex43Mat = ex41Mat₂ := rfl

/-- Closed-form matrix Mittag-Leffler evaluation $E_\alpha(s\, \mathrm{ex43Mat})$ for $\alpha > 0$
and $s \in \mathbb{R}$. -/
theorem mittagLefflerOne_smul_ex43Mat {α : ℝ} (hα : 0 < α) (s : ℝ) :
    mittagLefflerOne α (s • ex43Mat) =
      Matrix.of
        ![![(Complex.mittagLefflerOne α (2 * Complex.I * (s : ℂ))).re,
            (Complex.mittagLefflerOne α (2 * Complex.I * (s : ℂ))).im / 2],
          ![-2 * (Complex.mittagLefflerOne α (2 * Complex.I * (s : ℂ))).im,
            (Complex.mittagLefflerOne α (2 * Complex.I * (s : ℂ))).re]] := by
  rw [ex43Mat_def, mittagLefflerOne_smul_conj p22_mul_q22 q22_mul_p22 ex41Mat₂_conj α s,
    smul_rotScaleMat2, mul_zero, mittagLefflerOne_rotScaleMat2 hα, p22_mul_rotScaleMat2_mul_q22,
    Complex.ofReal_zero, zero_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
    show (s : ℂ) * 2 * Complex.I = 2 * Complex.I * (s : ℂ) by ring]

/-- Exact component formula `(3.22)` for the Caputo fractional system `(3.21)` with initial
condition $X(0) = [c_1, c_2]^T$ for $\alpha > 0$ and $t \ge 0$. -/
theorem linearFDESol_ex43_eq {α : ℝ} (hα : 0 < α) (c₁ c₂ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    linearFDESol α ex43Mat ![c₁, c₂] t =
      ![c₁ * (Complex.mittagLefflerOne α (2 * Complex.I * (t : ℂ) ^ (α : ℂ))).re +
          (c₂ / 2) * (Complex.mittagLefflerOne α (2 * Complex.I * (t : ℂ) ^ (α : ℂ))).im,
        -2 * c₁ * (Complex.mittagLefflerOne α (2 * Complex.I * (t : ℂ) ^ (α : ℂ))).im +
          c₂ * (Complex.mittagLefflerOne α (2 * Complex.I * (t : ℂ) ^ (α : ℂ))).re] := by
  rw [linearFDESol_def, mittagLefflerOne_smul_ex43Mat hα (t ^ α), Complex.ofReal_cpow ht α,
    of_fin2_mulVec]
  ext i
  fin_cases i <;> (simp; ring)

/-- Specialization of `(3.22)` to the initial point $X(0) = [1, 1]^T$. -/
theorem linearFDESol_ex43_init11 {α : ℝ} (hα : 0 < α) {t : ℝ} (ht : 0 ≤ t) :
    linearFDESol α ex43Mat ![1, 1] t =
      ![(Complex.mittagLefflerOne α (2 * Complex.I * (t : ℂ) ^ (α : ℂ))).re +
          (Complex.mittagLefflerOne α (2 * Complex.I * (t : ℂ) ^ (α : ℂ))).im / 2,
        -2 * (Complex.mittagLefflerOne α (2 * Complex.I * (t : ℂ) ^ (α : ℂ))).im +
          (Complex.mittagLefflerOne α (2 * Complex.I * (t : ℂ) ^ (α : ℂ))).re] := by
  rw [linearFDESol_ex43_eq hα 1 1 ht]
  ext i
  fin_cases i
  · simp [div_eq_mul_inv]; ring
  · simp

/-- Direct Caputo derivative verification of formula `(3.22)` for system `(3.21)` on $(0, \infty)$
when $0 < \alpha < 1$. -/
theorem caputoDeriv_ex43_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (c₁ c₂ : ℝ)
    {t : ℝ} (ht : 0 < t) :
    MeasureTheory.caputoDeriv α 0
        (fun s ↦
          ![c₁ * (Complex.mittagLefflerOne α (2 * Complex.I * (s : ℂ) ^ (α : ℂ))).re +
              (c₂ / 2) * (Complex.mittagLefflerOne α (2 * Complex.I * (s : ℂ) ^ (α : ℂ))).im,
            -2 * c₁ * (Complex.mittagLefflerOne α (2 * Complex.I * (s : ℂ) ^ (α : ℂ))).im +
              c₂ * (Complex.mittagLefflerOne α (2 * Complex.I * (s : ℂ) ^ (α : ℂ))).re]) t =
      ex43Mat.mulVec
        ![c₁ * (Complex.mittagLefflerOne α (2 * Complex.I * (t : ℂ) ^ (α : ℂ))).re +
            (c₂ / 2) * (Complex.mittagLefflerOne α (2 * Complex.I * (t : ℂ) ^ (α : ℂ))).im,
          -2 * c₁ * (Complex.mittagLefflerOne α (2 * Complex.I * (t : ℂ) ^ (α : ℂ))).im +
            c₂ * (Complex.mittagLefflerOne α (2 * Complex.I * (t : ℂ) ^ (α : ℂ))).re] :=
  caputoDeriv_eq_of_eqOn_Ici hα0 hα1 ex43Mat ![c₁, c₂] _
    (fun s hs ↦ linearFDESol_ex43_eq hα0 c₁ c₂ (t := s) hs) ht

/-- Linear transformation law $Y(t) = T X(t)$ with $T = E_\alpha(t_1^\alpha\, \mathrm{ex43Mat})$
for the re-anchored solution $Y$ of `(3.21)` starting at $Y(0) = X(t_1)$. -/
theorem ex43_transform (α : ℝ) (x₀ : Fin 2 → ℝ) (t₁ t : ℝ) :
    linearFDESol α ex43Mat (linearFDESol α ex43Mat x₀ t₁) t =
      (mittagLefflerOne α ((t₁ ^ α) • ex43Mat)).mulVec (linearFDESol α ex43Mat x₀ t) :=
  linearFDESol_linearFDESol α ex43Mat x₀ t₁ t

/-- Uniqueness-backed linear transformation law $Y(t) = T X(t)$ for any continuous Volterra
solution $Y$ of `(3.21)` on $[0, \infty)$ starting at $X(t_1)$. -/
theorem ex43_transform_volterra {α : ℝ} (hα : 0 < α) (x₀ : Fin 2 → ℝ) (t₁ : ℝ)
    {Y : ℝ → (Fin 2 → ℝ)} (hY_cont : ContinuousOn Y (Ici 0))
    (hY_vol : ∀ t ≥ 0,
      Y t = linearFDESol α ex43Mat x₀ t₁ +
        MeasureTheory.riemannLiouvilleIntegral α 0 (fun s ↦ ex43Mat.mulVec (Y s)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    Y t = (mittagLefflerOne α ((t₁ ^ α) • ex43Mat)).mulVec (linearFDESol α ex43Mat x₀ t) :=
  eq_mulVec_linearFDESol_of_volterra_Ici hα ex43Mat x₀ t₁ hY_cont hY_vol ht

/-- Explicit trajectory transformation at $t_1 = 1$ with $X(0) = [1, 1]^T$ for system `(3.21)`. -/
theorem ex43_transform_init11 (α t : ℝ) :
    linearFDESol α ex43Mat (linearFDESol α ex43Mat ![1, 1] 1) t =
      (mittagLefflerOne α ex43Mat).mulVec (linearFDESol α ex43Mat ![1, 1] t) := by
  simpa only [Real.one_rpow, one_smul] using ex43_transform α ![1, 1] 1 t

end Example43

/-! ### Example 4.4: Classical 3D Systems `(3.24)` and `(3.25)` -/

section Example44

/-- Coefficient matrix $\begin{bmatrix} 1 & 2 & -1 \\ 0 & 3 & -2 \\ 0 & 2 & -2 \end{bmatrix}$ of
system `(3.24)`. -/
def ex44Mat₁ : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 2, -1], ![0, 3, -2], ![0, 2, -2]]

/-- Definitional unfolding of `ex44Mat₁`. -/
theorem ex44Mat₁_def : ex44Mat₁ = Matrix.of ![![1, 2, -1], ![0, 3, -2], ![0, 2, -2]] := rfl

private lemma ex44Mat₁_conj : ex44Mat₁ = p31Mat * diagonal ![1, 2, -1] * q31Mat := by
  rw [p31_mul_diag_mul_q31, ex44Mat₁_def]
  norm_num

/-- Closed-form matrix exponential $\exp(t\, \mathrm{ex44Mat}_1)$ for system `(3.24)`. -/
theorem exp_smul_ex44Mat₁ (t : ℝ) :
    NormedSpace.exp (t • ex44Mat₁) =
      Matrix.of
        ![![Real.exp t, 2 * (Real.exp (2 * t) - Real.exp t), Real.exp t - Real.exp (2 * t)],
          ![0, (4 * Real.exp (2 * t) - Real.exp (-t)) / 3,
            2 * (Real.exp (-t) - Real.exp (2 * t)) / 3],
          ![0, 2 * (Real.exp (2 * t) - Real.exp (-t)) / 3,
            (4 * Real.exp (-t) - Real.exp (2 * t)) / 3]] := by
  rw [exp_smul_conj p31_mul_q31 q31_mul_p31 ex44Mat₁_conj t,
    show t • diagonal ![1, 2, -1] = diagonal ![t, 2 * t, -t] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [smul_eq_mul]; ring,
    Matrix.exp_diagonal,
    show NormedSpace.exp ![t, 2 * t, -t] = ![Real.exp t, Real.exp (2 * t), Real.exp (-t)] by
      ext i; fin_cases i <;> simp [Real.exp_eq_exp_ℝ],
    p31_mul_diag_mul_q31]

/-- Closed-form solution of system `(3.24)` for an arbitrary initial condition
$X(0) = [c_1, c_2, c_3]^T$. -/
theorem linearODESol_ex44₁_eq (c₁ c₂ c₃ t : ℝ) :
    linearODESol ex44Mat₁ ![c₁, c₂, c₃] t =
      ![c₁ * Real.exp t + 2 * c₂ * (Real.exp (2 * t) - Real.exp t) +
          c₃ * (Real.exp t - Real.exp (2 * t)),
        (c₂ / 3) * (4 * Real.exp (2 * t) - Real.exp (-t)) +
          (2 * c₃ / 3) * (Real.exp (-t) - Real.exp (2 * t)),
        (2 * c₂ / 3) * (Real.exp (2 * t) - Real.exp (-t)) +
          (c₃ / 3) * (4 * Real.exp (-t) - Real.exp (2 * t))] := by
  rw [linearODESol_def, exp_smul_ex44Mat₁, of_fin3_mulVec]
  ext i
  fin_cases i <;> simp <;> ring

/-- Closed-form solution of system `(3.24)` with $X(0) = [1, 1, 1]^T$. -/
theorem linearODESol_ex44₁_init111 (t : ℝ) :
    linearODESol ex44Mat₁ ![1, 1, 1] t =
      ![Real.exp (2 * t),
        (2 * Real.exp (2 * t) + Real.exp (-t)) / 3,
        (Real.exp (2 * t) + 2 * Real.exp (-t)) / 3] := by
  rw [linearODESol_ex44₁_eq]
  ext i
  fin_cases i <;> simp <;> ring

/-- Trajectory-shift invariance for system `(3.24)`: any solution $Y$ with $Y(0) = X(1)$ satisfies
$Y(t) = X(t + 1)$, $Y([0, \infty)) \subseteq X([0, \infty))$, and
$\mathrm{range}(Y) = \mathrm{range}(X)$. -/
theorem ex44₁_shifted (x₀ : Fin 3 → ℝ) {Y : ℝ → (Fin 3 → ℝ)}
    (hY : ∀ t, HasDerivAt Y (ex44Mat₁.mulVec (Y t)) t)
    (hY0 : Y 0 = linearODESol ex44Mat₁ x₀ 1) :
    (∀ t, Y t = linearODESol ex44Mat₁ x₀ (t + 1)) ∧
      Y '' Ici 0 ⊆ linearODESol ex44Mat₁ x₀ '' Ici 0 ∧
      Set.range Y = Set.range (linearODESol ex44Mat₁ x₀) :=
  linearODESol_shifted ex44Mat₁ x₀ zero_le_one hY hY0

/-- Specialization of `ex44₁_shifted` to the initial point $X(0) = [1, 1, 1]^T$. -/
theorem ex44₁_shifted_init111 {Y : ℝ → (Fin 3 → ℝ)}
    (hY : ∀ t, HasDerivAt Y (ex44Mat₁.mulVec (Y t)) t)
    (hY0 : Y 0 = linearODESol ex44Mat₁ ![1, 1, 1] 1) :
    (∀ t, Y t =
        ![Real.exp (2 * (t + 1)),
          (2 * Real.exp (2 * (t + 1)) + Real.exp (-(t + 1))) / 3,
          (Real.exp (2 * (t + 1)) + 2 * Real.exp (-(t + 1))) / 3]) ∧
      Y '' Ici 0 ⊆ linearODESol ex44Mat₁ ![1, 1, 1] '' Ici 0 ∧
      Set.range Y = Set.range (linearODESol ex44Mat₁ ![1, 1, 1]) := by
  obtain ⟨h1, h2, h3⟩ := ex44₁_shifted ![1, 1, 1] hY hY0
  exact ⟨fun t ↦ (h1 t).trans (linearODESol_ex44₁_init111 (t + 1)), h2, h3⟩

/-- Coefficient matrix $\begin{bmatrix} 0 & 2 & 0 \\ -2 & 0 & 0 \\ 0 & 0 & -3 \end{bmatrix}$ of
system `(3.25)`. -/
def ex44Mat₂ : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 2, 0], ![-2, 0, 0], ![0, 0, -3]]

/-- Definitional unfolding of `ex44Mat₂`. -/
theorem ex44Mat₂_def : ex44Mat₂ = Matrix.of ![![0, 2, 0], ![-2, 0, 0], ![0, 0, -3]] := rfl

private lemma ex44Mat₂_eq_rotScaleMat3 : ex44Mat₂ = rotScaleMat3 0 2 (-3) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ex44Mat₂_def]

/-- Closed-form matrix exponential $\exp(t\, \mathrm{ex44Mat}_2)$ for system `(3.25)`. -/
theorem exp_smul_ex44Mat₂ (t : ℝ) :
    NormedSpace.exp (t • ex44Mat₂) =
      rotScaleMat3 (Real.cos (2 * t)) (Real.sin (2 * t)) (Real.exp (-3 * t)) := by
  rw [ex44Mat₂_eq_rotScaleMat3, smul_rotScaleMat3, mul_zero, exp_rotScaleMat3, Real.exp_zero,
    one_mul, one_mul, mul_comm t 2, mul_comm t (-3)]

/-- Closed-form solution of system `(3.25)` for an arbitrary initial condition
$X(0) = [c_1, c_2, c_3]^T$. -/
theorem linearODESol_ex44₂_eq (c₁ c₂ c₃ t : ℝ) :
    linearODESol ex44Mat₂ ![c₁, c₂, c₃] t =
      ![c₁ * Real.cos (2 * t) + c₂ * Real.sin (2 * t),
        -c₁ * Real.sin (2 * t) + c₂ * Real.cos (2 * t),
        c₃ * Real.exp (-3 * t)] := by
  rw [linearODESol_def, exp_smul_ex44Mat₂]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- Closed-form solution of system `(3.25)` with $X(0) = [1, 1, 1]^T$. -/
theorem linearODESol_ex44₂_init111 (t : ℝ) :
    linearODESol ex44Mat₂ ![1, 1, 1] t =
      ![Real.cos (2 * t) + Real.sin (2 * t),
        -Real.sin (2 * t) + Real.cos (2 * t),
        Real.exp (-3 * t)] := by
  rw [linearODESol_ex44₂_eq]
  simp

/-- Trajectory-shift invariance for system `(3.25)`: any solution $Y$ with $Y(0) = X(1)$ satisfies
$Y(t) = X(t + 1)$, $Y([0, \infty)) \subseteq X([0, \infty))$, and
$\mathrm{range}(Y) = \mathrm{range}(X)$. -/
theorem ex44₂_shifted (x₀ : Fin 3 → ℝ) {Y : ℝ → (Fin 3 → ℝ)}
    (hY : ∀ t, HasDerivAt Y (ex44Mat₂.mulVec (Y t)) t)
    (hY0 : Y 0 = linearODESol ex44Mat₂ x₀ 1) :
    (∀ t, Y t = linearODESol ex44Mat₂ x₀ (t + 1)) ∧
      Y '' Ici 0 ⊆ linearODESol ex44Mat₂ x₀ '' Ici 0 ∧
      Set.range Y = Set.range (linearODESol ex44Mat₂ x₀) :=
  linearODESol_shifted ex44Mat₂ x₀ zero_le_one hY hY0

/-- Specialization of `ex44₂_shifted` to the initial point $X(0) = [1, 1, 1]^T$. -/
theorem ex44₂_shifted_init111 {Y : ℝ → (Fin 3 → ℝ)}
    (hY : ∀ t, HasDerivAt Y (ex44Mat₂.mulVec (Y t)) t)
    (hY0 : Y 0 = linearODESol ex44Mat₂ ![1, 1, 1] 1) :
    (∀ t, Y t =
        ![Real.cos (2 * (t + 1)) + Real.sin (2 * (t + 1)),
          -Real.sin (2 * (t + 1)) + Real.cos (2 * (t + 1)),
          Real.exp (-3 * (t + 1))]) ∧
      Y '' Ici 0 ⊆ linearODESol ex44Mat₂ ![1, 1, 1] '' Ici 0 ∧
      Set.range Y = Set.range (linearODESol ex44Mat₂ ![1, 1, 1]) := by
  obtain ⟨h1, h2, h3⟩ := ex44₂_shifted ![1, 1, 1] hY hY0
  exact ⟨fun t ↦ (h1 t).trans (linearODESol_ex44₂_init111 (t + 1)), h2, h3⟩

end Example44

/-! ### Example 4.5: Fractional 3D System `(3.27)`–`(3.28)` -/

section Example45

/-- Coefficient matrix $\begin{bmatrix} 1 & 2 & -1 \\ 0 & 3 & -2 \\ 0 & 2 & -2 \end{bmatrix}$ of
fractional system `(3.27)`. -/
def ex45Mat : Matrix (Fin 3) (Fin 3) ℝ := ex44Mat₁

/-- Definitional unfolding of `ex45Mat`. -/
theorem ex45Mat_def : ex45Mat = ex44Mat₁ := rfl

/-- Closed-form matrix Mittag-Leffler evaluation $E_\alpha(s\, \mathrm{ex45Mat})$ for $\alpha > 0$
and $s \in \mathbb{R}$. -/
theorem mittagLefflerOne_smul_ex45Mat {α : ℝ} (hα : 0 < α) (s : ℝ) :
    mittagLefflerOne α (s • ex45Mat) =
      Matrix.of
        ![![Real.mittagLefflerOne α s,
            2 * (Real.mittagLefflerOne α (2 * s) - Real.mittagLefflerOne α s),
            Real.mittagLefflerOne α s - Real.mittagLefflerOne α (2 * s)],
          ![0,
            (4 * Real.mittagLefflerOne α (2 * s) - Real.mittagLefflerOne α (-s)) / 3,
            2 * (Real.mittagLefflerOne α (-s) - Real.mittagLefflerOne α (2 * s)) / 3],
          ![0,
            2 * (Real.mittagLefflerOne α (2 * s) - Real.mittagLefflerOne α (-s)) / 3,
            (4 * Real.mittagLefflerOne α (-s) - Real.mittagLefflerOne α (2 * s)) / 3]] := by
  rw [ex45Mat_def, mittagLefflerOne_smul_conj p31_mul_q31 q31_mul_p31 ex44Mat₁_conj α s,
    show s • diagonal ![1, 2, -1] = diagonal ![s, 2 * s, -s] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [smul_eq_mul]; ring,
    mittagLefflerOne_diagonal hα,
    show (fun i ↦ Real.mittagLefflerOne α (![s, 2 * s, -s] i)) =
        ![Real.mittagLefflerOne α s, Real.mittagLefflerOne α (2 * s),
          Real.mittagLefflerOne α (-s)] by
      ext i; fin_cases i <;> rfl,
    p31_mul_diag_mul_q31]

/-- Exact component formula `(3.28)` for the Caputo fractional system `(3.27)` with initial
condition $X(0) = [c_1, c_2, c_3]^T$ ($\alpha > 0$, $t \ge 0$). -/
theorem linearFDESol_ex45_eq {α : ℝ} (hα : 0 < α) (c₁ c₂ c₃ t : ℝ) :
    linearFDESol α ex45Mat ![c₁, c₂, c₃] t =
      ![c₁ * Real.mittagLefflerOne α (t ^ α) +
          2 * c₂ * (Real.mittagLefflerOne α (2 * t ^ α) - Real.mittagLefflerOne α (t ^ α)) +
          c₃ * (Real.mittagLefflerOne α (t ^ α) - Real.mittagLefflerOne α (2 * t ^ α)),
        (c₂ / 3) * (4 * Real.mittagLefflerOne α (2 * t ^ α) - Real.mittagLefflerOne α (-(t ^ α))) +
          (2 * c₃ / 3) *
            (Real.mittagLefflerOne α (-(t ^ α)) - Real.mittagLefflerOne α (2 * t ^ α)),
        (2 * c₂ / 3) *
            (Real.mittagLefflerOne α (2 * t ^ α) - Real.mittagLefflerOne α (-(t ^ α))) +
          (c₃ / 3) *
            (4 * Real.mittagLefflerOne α (-(t ^ α)) - Real.mittagLefflerOne α (2 * t ^ α))] := by
  rw [linearFDESol_def, mittagLefflerOne_smul_ex45Mat hα (t ^ α), of_fin3_mulVec]
  ext i
  fin_cases i <;> simp <;> ring

/-- Specialization of `(3.28)` to the initial point $X(0) = [1, 1, 1]^T$. -/
theorem linearFDESol_ex45_init111 {α : ℝ} (hα : 0 < α) (t : ℝ) :
    linearFDESol α ex45Mat ![1, 1, 1] t =
      ![Real.mittagLefflerOne α (2 * t ^ α),
        (2 * Real.mittagLefflerOne α (2 * t ^ α) + Real.mittagLefflerOne α (-(t ^ α))) / 3,
        (Real.mittagLefflerOne α (2 * t ^ α) + 2 * Real.mittagLefflerOne α (-(t ^ α))) / 3] := by
  rw [linearFDESol_ex45_eq hα]
  ext i
  fin_cases i <;> simp <;> ring

/-- Direct Caputo derivative verification of formula `(3.28)` for system `(3.27)` on $(0, \infty)$
when $0 < \alpha < 1$. -/
theorem caputoDeriv_ex45_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (c₁ c₂ c₃ : ℝ)
    {t : ℝ} (ht : 0 < t) :
    MeasureTheory.caputoDeriv α 0
        (fun s ↦
          ![c₁ * Real.mittagLefflerOne α (s ^ α) +
              2 * c₂ * (Real.mittagLefflerOne α (2 * s ^ α) - Real.mittagLefflerOne α (s ^ α)) +
              c₃ * (Real.mittagLefflerOne α (s ^ α) - Real.mittagLefflerOne α (2 * s ^ α)),
            (c₂ / 3) *
                (4 * Real.mittagLefflerOne α (2 * s ^ α) - Real.mittagLefflerOne α (-(s ^ α))) +
              (2 * c₃ / 3) *
                (Real.mittagLefflerOne α (-(s ^ α)) - Real.mittagLefflerOne α (2 * s ^ α)),
            (2 * c₂ / 3) *
                (Real.mittagLefflerOne α (2 * s ^ α) - Real.mittagLefflerOne α (-(s ^ α))) +
              (c₃ / 3) *
                (4 * Real.mittagLefflerOne α (-(s ^ α)) -
                  Real.mittagLefflerOne α (2 * s ^ α))]) t =
      ex45Mat.mulVec
        ![c₁ * Real.mittagLefflerOne α (t ^ α) +
            2 * c₂ * (Real.mittagLefflerOne α (2 * t ^ α) - Real.mittagLefflerOne α (t ^ α)) +
            c₃ * (Real.mittagLefflerOne α (t ^ α) - Real.mittagLefflerOne α (2 * t ^ α)),
          (c₂ / 3) *
              (4 * Real.mittagLefflerOne α (2 * t ^ α) - Real.mittagLefflerOne α (-(t ^ α))) +
            (2 * c₃ / 3) *
              (Real.mittagLefflerOne α (-(t ^ α)) - Real.mittagLefflerOne α (2 * t ^ α)),
          (2 * c₂ / 3) *
              (Real.mittagLefflerOne α (2 * t ^ α) - Real.mittagLefflerOne α (-(t ^ α))) +
            (c₃ / 3) *
              (4 * Real.mittagLefflerOne α (-(t ^ α)) -
                Real.mittagLefflerOne α (2 * t ^ α))] :=
  caputoDeriv_eq_of_eqOn_Ici hα0 hα1 ex45Mat ![c₁, c₂, c₃] _
    (fun s _ ↦ linearFDESol_ex45_eq hα0 c₁ c₂ c₃ s) ht

/-- Linear transformation law $Y(t) = T X(t)$ with $T = E_\alpha(t_1^\alpha\, \mathrm{ex45Mat})$
for the re-anchored solution $Y$ of `(3.27)` starting at $Y(0) = X(t_1)$. -/
theorem ex45_transform (α : ℝ) (x₀ : Fin 3 → ℝ) (t₁ t : ℝ) :
    linearFDESol α ex45Mat (linearFDESol α ex45Mat x₀ t₁) t =
      (mittagLefflerOne α ((t₁ ^ α) • ex45Mat)).mulVec (linearFDESol α ex45Mat x₀ t) :=
  linearFDESol_linearFDESol α ex45Mat x₀ t₁ t

/-- Uniqueness-backed linear transformation law $Y(t) = T X(t)$ for any continuous Volterra
solution $Y$ of `(3.27)` on $[0, \infty)$ starting at $X(t_1)$. -/
theorem ex45_transform_volterra {α : ℝ} (hα : 0 < α) (x₀ : Fin 3 → ℝ) (t₁ : ℝ)
    {Y : ℝ → (Fin 3 → ℝ)} (hY_cont : ContinuousOn Y (Ici 0))
    (hY_vol : ∀ t ≥ 0,
      Y t = linearFDESol α ex45Mat x₀ t₁ +
        MeasureTheory.riemannLiouvilleIntegral α 0 (fun s ↦ ex45Mat.mulVec (Y s)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    Y t = (mittagLefflerOne α ((t₁ ^ α) • ex45Mat)).mulVec (linearFDESol α ex45Mat x₀ t) :=
  eq_mulVec_linearFDESol_of_volterra_Ici hα ex45Mat x₀ t₁ hY_cont hY_vol ht

/-- Explicit trajectory transformation at $t_1 = 1$ with $X(0) = [1, 1, 1]^T$ for system
`(3.27)`. -/
theorem ex45_transform_init111 (α t : ℝ) :
    linearFDESol α ex45Mat (linearFDESol α ex45Mat ![1, 1, 1] 1) t =
      (mittagLefflerOne α ex45Mat).mulVec (linearFDESol α ex45Mat ![1, 1, 1] t) := by
  simpa only [Real.one_rpow, one_smul] using ex45_transform α ![1, 1, 1] 1 t

end Example45

/-! ### Example 4.6: Fractional 3D System `(3.29)`–`(3.30)` -/

section Example46

/-- Coefficient matrix $\begin{bmatrix} -3 & 0 & 0 \\ 0 & 3 & -2 \\ 0 & 1 & 1 \end{bmatrix}$ of
fractional system `(3.29)`. -/
def ex46Mat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-3, 0, 0], ![0, 3, -2], ![0, 1, 1]]

/-- Definitional unfolding of `ex46Mat`. -/
theorem ex46Mat_def : ex46Mat = Matrix.of ![![-3, 0, 0], ![0, 3, -2], ![0, 1, 1]] := rfl

private lemma ex46Mat_conj : ex46Mat = p32Mat * rotScaleMat3 2 1 (-3) * q32Mat := by
  rw [p32_mul_rotScaleMat3_mul_q32, ex46Mat_def]
  norm_num

/-- Closed-form matrix Mittag-Leffler evaluation $E_\alpha(s\, \mathrm{ex46Mat})$ for $\alpha > 0$
and $s \in \mathbb{R}$. -/
theorem mittagLefflerOne_smul_ex46Mat {α : ℝ} (hα : 0 < α) (s : ℝ) :
    mittagLefflerOne α (s • ex46Mat) =
      Matrix.of
        ![![Real.mittagLefflerOne α (-3 * s), 0, 0],
          ![0,
            (Complex.mittagLefflerOne α ((2 + Complex.I) * (s : ℂ))).re +
              (Complex.mittagLefflerOne α ((2 + Complex.I) * (s : ℂ))).im,
            -2 * (Complex.mittagLefflerOne α ((2 + Complex.I) * (s : ℂ))).im],
          ![0,
            (Complex.mittagLefflerOne α ((2 + Complex.I) * (s : ℂ))).im,
            (Complex.mittagLefflerOne α ((2 + Complex.I) * (s : ℂ))).re -
              (Complex.mittagLefflerOne α ((2 + Complex.I) * (s : ℂ))).im]] := by
  rw [mittagLefflerOne_smul_conj p32_mul_q32 q32_mul_p32 ex46Mat_conj α s,
    smul_rotScaleMat3, mul_one, mittagLefflerOne_rotScaleMat3 hα,
    p32_mul_rotScaleMat3_mul_q32, mul_comm s (-3), mul_comm s 2, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  rw [show (2 : ℂ) * (s : ℂ) + (s : ℂ) * Complex.I = (2 + Complex.I) * (s : ℂ) by ring]

/-- Exact component formula `(3.30)` for the Caputo fractional system `(3.29)` with initial
condition $X(0) = [c_1, c_2, c_3]^T$ for $\alpha > 0$ and $t \ge 0$. -/
theorem linearFDESol_ex46_eq {α : ℝ} (hα : 0 < α) (c₁ c₂ c₃ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    linearFDESol α ex46Mat ![c₁, c₂, c₃] t =
      ![c₁ * Real.mittagLefflerOne α (-3 * t ^ α),
        c₂ * (Complex.mittagLefflerOne α ((2 + Complex.I) * (t : ℂ) ^ (α : ℂ))).re +
          (c₂ - 2 * c₃) *
            (Complex.mittagLefflerOne α ((2 + Complex.I) * (t : ℂ) ^ (α : ℂ))).im,
        c₃ * (Complex.mittagLefflerOne α ((2 + Complex.I) * (t : ℂ) ^ (α : ℂ))).re +
          (c₂ - c₃) *
            (Complex.mittagLefflerOne α ((2 + Complex.I) * (t : ℂ) ^ (α : ℂ))).im] := by
  rw [linearFDESol_def, mittagLefflerOne_smul_ex46Mat hα (t ^ α), Complex.ofReal_cpow ht α,
    of_fin3_mulVec]
  ext i
  fin_cases i <;> (simp; ring)

/-- Specialization of `(3.30)` to the initial point $X(0) = [1, 1, 1]^T$. -/
theorem linearFDESol_ex46_init111 {α : ℝ} (hα : 0 < α) {t : ℝ} (ht : 0 ≤ t) :
    linearFDESol α ex46Mat ![1, 1, 1] t =
      ![Real.mittagLefflerOne α (-3 * t ^ α),
        (Complex.mittagLefflerOne α ((2 + Complex.I) * (t : ℂ) ^ (α : ℂ))).re -
          (Complex.mittagLefflerOne α ((2 + Complex.I) * (t : ℂ) ^ (α : ℂ))).im,
        (Complex.mittagLefflerOne α ((2 + Complex.I) * (t : ℂ) ^ (α : ℂ))).re] := by
  rw [linearFDESol_ex46_eq hα 1 1 1 ht]
  ext i
  fin_cases i
  · simp
  · simp; ring
  · simp

/-- Direct Caputo derivative verification of formula `(3.30)` for system `(3.29)` on $(0, \infty)$
when $0 < \alpha < 1$. -/
theorem caputoDeriv_ex46_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (c₁ c₂ c₃ : ℝ)
    {t : ℝ} (ht : 0 < t) :
    MeasureTheory.caputoDeriv α 0
        (fun s ↦
          ![c₁ * Real.mittagLefflerOne α (-3 * s ^ α),
            c₂ * (Complex.mittagLefflerOne α ((2 + Complex.I) * (s : ℂ) ^ (α : ℂ))).re +
              (c₂ - 2 * c₃) *
                (Complex.mittagLefflerOne α ((2 + Complex.I) * (s : ℂ) ^ (α : ℂ))).im,
            c₃ * (Complex.mittagLefflerOne α ((2 + Complex.I) * (s : ℂ) ^ (α : ℂ))).re +
              (c₂ - c₃) *
                (Complex.mittagLefflerOne α ((2 + Complex.I) * (s : ℂ) ^ (α : ℂ))).im]) t =
      ex46Mat.mulVec
        ![c₁ * Real.mittagLefflerOne α (-3 * t ^ α),
          c₂ * (Complex.mittagLefflerOne α ((2 + Complex.I) * (t : ℂ) ^ (α : ℂ))).re +
            (c₂ - 2 * c₃) *
              (Complex.mittagLefflerOne α ((2 + Complex.I) * (t : ℂ) ^ (α : ℂ))).im,
          c₃ * (Complex.mittagLefflerOne α ((2 + Complex.I) * (t : ℂ) ^ (α : ℂ))).re +
            (c₂ - c₃) *
              (Complex.mittagLefflerOne α ((2 + Complex.I) * (t : ℂ) ^ (α : ℂ))).im] :=
  caputoDeriv_eq_of_eqOn_Ici hα0 hα1 ex46Mat ![c₁, c₂, c₃] _
    (fun s hs ↦ linearFDESol_ex46_eq hα0 c₁ c₂ c₃ (t := s) hs) ht

/-- Linear transformation law $Y(t) = T X(t)$ with $T = E_\alpha(t_1^\alpha\, \mathrm{ex46Mat})$
for the re-anchored solution $Y$ of `(3.29)` starting at $Y(0) = X(t_1)$. -/
theorem ex46_transform (α : ℝ) (x₀ : Fin 3 → ℝ) (t₁ t : ℝ) :
    linearFDESol α ex46Mat (linearFDESol α ex46Mat x₀ t₁) t =
      (mittagLefflerOne α ((t₁ ^ α) • ex46Mat)).mulVec (linearFDESol α ex46Mat x₀ t) :=
  linearFDESol_linearFDESol α ex46Mat x₀ t₁ t

/-- Uniqueness-backed linear transformation law $Y(t) = T X(t)$ for any continuous Volterra
solution $Y$ of `(3.29)` on $[0, \infty)$ starting at $X(t_1)$. -/
theorem ex46_transform_volterra {α : ℝ} (hα : 0 < α) (x₀ : Fin 3 → ℝ) (t₁ : ℝ)
    {Y : ℝ → (Fin 3 → ℝ)} (hY_cont : ContinuousOn Y (Ici 0))
    (hY_vol : ∀ t ≥ 0,
      Y t = linearFDESol α ex46Mat x₀ t₁ +
        MeasureTheory.riemannLiouvilleIntegral α 0 (fun s ↦ ex46Mat.mulVec (Y s)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    Y t = (mittagLefflerOne α ((t₁ ^ α) • ex46Mat)).mulVec (linearFDESol α ex46Mat x₀ t) :=
  eq_mulVec_linearFDESol_of_volterra_Ici hα ex46Mat x₀ t₁ hY_cont hY_vol ht

/-- Explicit trajectory transformation at $t_1 = 1$ with $X(0) = [1, 1, 1]^T$ for system
`(3.29)`. -/
theorem ex46_transform_init111 (α t : ℝ) :
    linearFDESol α ex46Mat (linearFDESol α ex46Mat ![1, 1, 1] 1) t =
      (mittagLefflerOne α ex46Mat).mulVec (linearFDESol α ex46Mat ![1, 1, 1] t) := by
  simpa only [Real.one_rpow, one_smul] using ex46_transform α ![1, 1, 1] 1 t

end Example46

end Papers.arxiv_1904_08715
