module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Claudio Arancibia-Ibarra, "The Basins of Attraction in a Modified May-Holling-Tanner Predator-Prey
Model with Allee Effect", arXiv:1901.01118v1 (submitted 2018-12-28, 2019),
https://arxiv.org/abs/1901.01118. Original paper copyright (c) 2019 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Dimensional and Nondimensionalized Modified May–Holling–Tanner Models

Models, nondimensionalization, topological equivalence, Kolmogorov structure, and nullcline
algebra for the modified May–Holling–Tanner predator-prey system with Allee effect and alternative
food source (`arXiv:1901.01118v1`, Sections 1 and 2).

## Main declarations

* `Papers.arxiv_1901_01118.DimensionalParams`: positive ecological parameters `(r, s, n, K, q, c)`
  and Allee threshold `m ∈ (-K, K)`.
* `Papers.arxiv_1901_01118.Params`: nondimensionalized parameter tuple
  `(M, S, Q, C) ∈ (-1, 1) × ℝ₊³` with strong (`0 < M`) and weak (`M ≤ 0`) Allee predicates.
* `Papers.arxiv_1901_01118.dimField`, `Papers.arxiv_1901_01118.mhtField`: planar vector fields
  of the dimensional and nondimensionalized systems.
* `Papers.arxiv_1901_01118.rescaleState`, `Papers.arxiv_1901_01118.rescaleMap`,
  `Papers.arxiv_1901_01118.det_rescaleJacMatrix`,
  `Papers.arxiv_1901_01118.isGlobalForwardODESol_dimField_iff`: orientation-preserving
  diffeomorphic topological equivalence between the dimensional and nondimensionalized models.
* `Papers.arxiv_1901_01118.preyNullcline`, `Papers.arxiv_1901_01118.predatorNullcline`,
  `Papers.arxiv_1901_01118.nullclinePoly`, `Papers.arxiv_1901_01118.discriminant`,
  `Papers.arxiv_1901_01118.midRoot`, `Papers.arxiv_1901_01118.rootOne`,
  `Papers.arxiv_1901_01118.rootTwo`: nullcline functions and quadratic root formulas.

## Source correspondence

* `MHT1_A_F_preprint.tex` (Section 1 "Introduction", Section 2 "The Model"):
  - Equation (4): `DimensionalParams`, `dimField`.
  - Nondimensionalization `φ` and `Π = (-1, 1) × ℝ₊³`: `DimensionalParams.toParams`, `Params`,
    `rescaleState`, `rescaleMap`, `det_rescaleJacMatrix`, `isGlobalForwardODESol_dimField_iff`.
  - Equation (5) and Kolmogorov form: `mhtField`, `mhtField_eq_kolmogorov`.
  - Nullclines (6) and discriminant (7): `preyNullcline`, `predatorNullcline`, `nullclinePoly`,
    `discriminant`, `midRoot`, `rootOne`, `rootTwo`.
-/

@[expose] public section

open Filter Matrix Set Topology
open scoped NNReal

namespace Papers.arxiv_1901_01118

/-! ### 1. Parameter Spaces and Vector Fields -/

/-- Dimensional ecological parameters `(r, s, n, K, q, c, m)` for the modified
May–Holling–Tanner predator-prey model with Allee threshold `m ∈ (-K, K)`. -/
@[ext]
structure DimensionalParams where
  /-- Intrinsic prey growth rate `r > 0`. -/
  r : ℝ
  /-- Intrinsic predator growth rate `s > 0`. -/
  s : ℝ
  /-- Food-quality conversion factor `n > 0`. -/
  n : ℝ
  /-- Prey carrying capacity `K > 0`. -/
  K : ℝ
  /-- Maximum per-capita predation rate `q > 0`. -/
  q : ℝ
  /-- Alternative food capacity `c > 0`. -/
  c : ℝ
  /-- Allee threshold `m ∈ (-K, K)`. -/
  m : ℝ
  r_pos : 0 < r
  s_pos : 0 < s
  n_pos : 0 < n
  K_pos : 0 < K
  q_pos : 0 < q
  c_pos : 0 < c
  neg_K_lt_m : -K < m
  m_lt_K : m < K

/-- Nondimensionalized parameter tuple `(M, S, Q, C) ∈ (-1, 1) × ℝ₊³`. -/
@[ext]
structure Params where
  /-- Rescaled Allee threshold `M = m / K ∈ (-1, 1)`. -/
  M : ℝ
  /-- Rescaled predator growth rate `S = s / (K * r) > 0`. -/
  S : ℝ
  /-- Rescaled predation rate `Q = n * q / r > 0`. -/
  Q : ℝ
  /-- Rescaled alternative food capacity `C = c / (K * n) > 0`. -/
  C : ℝ
  neg_one_lt_M : -1 < M
  M_lt_one : M < 1
  S_pos : 0 < S
  Q_pos : 0 < Q
  C_pos : 0 < C

/-- Strong Allee effect regime `0 < M` (`M ∈ (0, 1)`). -/
def Params.IsStrongAllee (p : Params) : Prop := 0 < p.M

theorem Params.isStrongAllee_def (p : Params) : p.IsStrongAllee = (0 < p.M) := rfl

@[simp, grind =]
theorem Params.isStrongAllee_iff {p : Params} : p.IsStrongAllee ↔ 0 < p.M := Iff.rfl

/-- Weak Allee effect regime `M ≤ 0` (`M ∈ (-1, 0]`). -/
def Params.IsWeakAllee (p : Params) : Prop := p.M ≤ 0

theorem Params.isWeakAllee_def (p : Params) : p.IsWeakAllee = (p.M ≤ 0) := rfl

@[simp, grind =]
theorem Params.isWeakAllee_iff {p : Params} : p.IsWeakAllee ↔ p.M ≤ 0 := Iff.rfl

theorem Params.isStrongAllee_or_isWeakAllee (p : Params) :
    p.IsStrongAllee ∨ p.IsWeakAllee := lt_or_ge 0 p.M

theorem Params.not_isWeakAllee_iff {p : Params} : ¬ p.IsWeakAllee ↔ p.IsStrongAllee := not_le

/-- Nondimensionalization map `(r, s, n, K, q, c, m) ↦ (m/K, s/(K*r), n*q/r, c/(K*n))`. -/
noncomputable def DimensionalParams.toParams (d : DimensionalParams) : Params where
  M := d.m / d.K
  S := d.s / (d.K * d.r)
  Q := d.n * d.q / d.r
  C := d.c / (d.K * d.n)
  neg_one_lt_M := by
    rw [lt_div_iff₀ d.K_pos]
    linarith [d.neg_K_lt_m]
  M_lt_one := by
    rw [div_lt_one d.K_pos]
    exact d.m_lt_K
  S_pos := div_pos d.s_pos (mul_pos d.K_pos d.r_pos)
  Q_pos := div_pos (mul_pos d.n_pos d.q_pos) d.r_pos
  C_pos := div_pos d.c_pos (mul_pos d.K_pos d.n_pos)

/-- Biological state domain `Ω = {(x, y) ∈ ℝ² | 0 ≤ x ∧ 0 ≤ y}`. -/
def stateQuadrant : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ 0 ≤ z.2}

theorem stateQuadrant_def : stateQuadrant = {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2} := rfl

/-- Open first quadrant `{(u, v) ∈ ℝ² | 0 < u ∧ 0 < v}`. -/
def openFirstQuad : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ 0 < z.2}

theorem openFirstQuad_subset_stateQuadrant : openFirstQuad ⊆ stateQuadrant :=
  fun _ hz ↦ ⟨hz.1.le, hz.2.le⟩

theorem isOpen_openFirstQuad : IsOpen openFirstQuad :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)

theorem isClosed_stateQuadrant : IsClosed stateQuadrant :=
  (isClosed_le continuous_const continuous_fst).inter (isClosed_le continuous_const continuous_snd)

/-- Dimensional vector field of system `\eqref{hta1}` on `ℝ × ℝ`. -/
noncomputable def dimField (d : DimensionalParams) (z : ℝ × ℝ) : ℝ × ℝ :=
  (d.r * z.1 * (1 - z.1 / d.K) * (z.1 - d.m) - d.q * z.1 * z.2,
   d.s * z.2 * (1 - z.2 / (d.n * z.1 + d.c)))

theorem dimField_def (d : DimensionalParams) (z : ℝ × ℝ) :
    dimField d z =
      (d.r * z.1 * (1 - z.1 / d.K) * (z.1 - d.m) - d.q * z.1 * z.2,
       d.s * z.2 * (1 - z.2 / (d.n * z.1 + d.c))) := rfl

@[simp, grind =]
theorem dimField_fst (d : DimensionalParams) (u v : ℝ) :
    (dimField d (u, v)).1 = d.r * u * (1 - u / d.K) * (u - d.m) - d.q * u * v := rfl

@[simp, grind =]
theorem dimField_snd (d : DimensionalParams) (u v : ℝ) :
    (dimField d (u, v)).2 = d.s * v * (1 - v / (d.n * u + d.c)) := rfl

/-- Nondimensionalized vector field of system `\eqref{hta2}` on `ℝ × ℝ`. -/
noncomputable def mhtField (p : Params) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * ((1 - z.1) * (z.1 - p.M) - p.Q * z.2),
   p.S * z.2 / (z.1 + p.C) * (z.1 - z.2 + p.C))

theorem mhtField_def (p : Params) (z : ℝ × ℝ) :
    mhtField p z =
      (z.1 * ((1 - z.1) * (z.1 - p.M) - p.Q * z.2),
       p.S * z.2 / (z.1 + p.C) * (z.1 - z.2 + p.C)) := rfl

@[simp, grind =]
theorem mhtField_fst (p : Params) (u v : ℝ) :
    (mhtField p (u, v)).1 = u * ((1 - u) * (u - p.M) - p.Q * v) := rfl

@[simp, grind =]
theorem mhtField_snd (p : Params) (u v : ℝ) :
    (mhtField p (u, v)).2 = p.S * v / (u + p.C) * (u - v + p.C) := rfl

/-- Kolmogorov factorization `du/dτ = u * R(u, v)` and `dv/dτ = v * W(u, v)` of `\eqref{hta2}`. -/
theorem mhtField_eq_kolmogorov (p : Params) (u v : ℝ) :
    mhtField p (u, v) =
      (u * ((1 - u) * (u - p.M) - p.Q * v),
       v * (p.S * (u - v + p.C) / (u + p.C))) := by
  ext
  · simp [mhtField]
  · simp [mhtField]; ring

/-! ### 2. Topological Equivalence and Rescaling Diffeomorphism -/

/-- Spatial rescaling `(u, v) ↦ (K * u, K * n * v)` from nondimensionalized to dimensional
coordinates. -/
def rescaleState (d : DimensionalParams) (z : ℝ × ℝ) : ℝ × ℝ :=
  (d.K * z.1, d.K * d.n * z.2)

@[simp]
theorem rescaleState_apply (d : DimensionalParams) (u v : ℝ) :
    rescaleState d (u, v) = (d.K * u, d.K * d.n * v) := rfl

theorem rescaleState_mem_stateQuadrant_iff (d : DimensionalParams) (z : ℝ × ℝ) :
    rescaleState d z ∈ stateQuadrant ↔ z ∈ stateQuadrant := by
  simp only [stateQuadrant, mem_ofPred_eq, rescaleState]
  exact ⟨fun h ↦ ⟨nonneg_of_mul_nonneg_right h.1 d.K_pos,
      nonneg_of_mul_nonneg_right h.2 (mul_pos d.K_pos d.n_pos)⟩,
    fun h ↦ ⟨mul_nonneg d.K_pos.le h.1, mul_nonneg (mul_pos d.K_pos d.n_pos).le h.2⟩⟩

/-- Space-time rescaling `φ(u, v, τ) = (K * u, K * n * v, τ / (K * r))` (`\section{The Model}`). -/
noncomputable def rescaleMap (d : DimensionalParams) (w : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  (rescaleState d w.1, w.2 / (d.K * d.r))

/-- Linearization matrix of `rescaleMap` in coordinates `(u, v, τ)`. -/
noncomputable def rescaleJacMatrix (d : DimensionalParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![d.K, d.K * d.n, (d.K * d.r)⁻¹]

/-- The Jacobian determinant of the space-time rescaling `φ` equals `K * n / r > 0`, confirming
that `φ` is an orientation-preserving diffeomorphism. -/
theorem det_rescaleJacMatrix (d : DimensionalParams) :
    (rescaleJacMatrix d).det = d.K * d.n / d.r ∧ 0 < (rescaleJacMatrix d).det := by
  have hdet : (rescaleJacMatrix d).det = d.K * d.n / d.r := by
    rw [rescaleJacMatrix, Matrix.det_diagonal, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Matrix.vecEmpty, Function.comp_apply, Fin.succ_zero_eq_one]
    have hK : d.K ≠ 0 := d.K_pos.ne'
    field_simp [hK]
  exact ⟨hdet, hdet ▸ div_pos (mul_pos d.K_pos d.n_pos) d.r_pos⟩

/-- Pointwise relation between `dimField` and `mhtField` under `rescaleState` on the valid
domain `u + C ≠ 0`. -/
theorem dimField_rescaleState (d : DimensionalParams) {u : ℝ} (huc : u + d.toParams.C ≠ 0)
    (v : ℝ) :
    dimField d (rescaleState d (u, v)) =
      (d.K ^ 2 * d.r * (mhtField d.toParams (u, v)).1,
       d.K ^ 2 * d.n * d.r * (mhtField d.toParams (u, v)).2) := by
  have hK : d.K ≠ 0 := d.K_pos.ne'
  have hr : d.r ≠ 0 := d.r_pos.ne'
  have hn : d.n ≠ 0 := d.n_pos.ne'
  ext
  · simp only [dimField_fst, rescaleState_apply, mhtField_fst, DimensionalParams.toParams]
    field_simp [hK, hr, hn]
  · simp only [dimField_snd, rescaleState_apply, mhtField_snd, DimensionalParams.toParams]
    have huc' : u + d.c / (d.K * d.n) ≠ 0 := huc
    have hden : d.n * (d.K * u) + d.c ≠ 0 := by
      intro h0
      apply huc'
      calc u + d.c / (d.K * d.n) = (d.n * (d.K * u) + d.c) / (d.K * d.n) := by
            field_simp [hK, hn]
        _ = 0 := by rw [h0, zero_div]
    field_simp [hK, hr, hn, huc', hden]
    have hden' : d.K * d.n * u + d.c ≠ 0 := by intro h; apply hden; linarith
    have hinv : (d.K * d.n * u + d.c) * (d.K * d.n * u + d.c)⁻¹ = 1 :=
      mul_inv_cancel₀ hden'
    linear_combination -d.s * v * hinv

/-- Forward global ODE solutions of the nondimensionalized system `\eqref{hta2}` in `Ω` correspond
bijectively via `(u(τ), v(τ)) ↦ (K * u(K * r * t), K * n * v(K * r * t))` to forward global
ODE solutions of the dimensional system `\eqref{hta1}` in `Ω`. -/
theorem isGlobalForwardODESol_dimField_iff (d : DimensionalParams) (γ : ℝ → ℝ × ℝ) :
    ODE.IsGlobalForwardODESol (dimField d) stateQuadrant (rescaleState d (γ 0))
        (fun t ↦ rescaleState d (γ (d.K * d.r * t))) ↔
      ODE.IsGlobalForwardODESol (mhtField d.toParams) stateQuadrant (γ 0) γ := by
  have hKr : 0 < d.K * d.r := mul_pos d.K_pos d.r_pos
  have hK : d.K ≠ 0 := d.K_pos.ne'
  have hr : d.r ≠ 0 := d.r_pos.ne'
  have hn : d.n ≠ 0 := d.n_pos.ne'
  constructor
  · intro hdim
    refine ⟨by simp, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
    · have ht : τ / (d.K * d.r) ∈ Ici (0 : ℝ) := div_nonneg hτ hKr.le
      have hmem := hdim.mem_domain ht
      simp only [mul_div_cancel₀ _ hKr.ne', rescaleState_mem_stateQuadrant_iff] at hmem
      exact hmem
    · have ht : τ / (d.K * d.r) ∈ Ici (0 : ℝ) := div_nonneg hτ hKr.le
      have hmem := hdim.mem_domain ht
      simp only [mul_div_cancel₀ _ hKr.ne', rescaleState_mem_stateQuadrant_iff] at hmem
      have huc : (γ τ).1 + d.toParams.C ≠ 0 := by
        have h1 : 0 ≤ (γ τ).1 := hmem.1
        linarith [d.toParams.C_pos]
      have h1 := hdim.hasDerivWithinAt ht
      have hlin : HasDerivWithinAt (fun s : ℝ ↦ s / (d.K * d.r)) (d.K * d.r)⁻¹ (Ici (0 : ℝ)) τ := by
        simpa [div_eq_mul_inv] using (hasDerivWithinAt_id τ (Ici (0 : ℝ))).mul_const (d.K * d.r)⁻¹
      have hmap : MapsTo (fun s : ℝ ↦ s / (d.K * d.r)) (Ici (0 : ℝ)) (Ici (0 : ℝ)) :=
        fun s hs ↦ div_nonneg hs hKr.le
      have hcomp : HasDerivWithinAt (fun s ↦ rescaleState d (γ s))
          ((d.K * d.r)⁻¹ • dimField d (rescaleState d (γ τ))) (Ici (0 : ℝ)) τ := by
        have hc := h1.scomp τ hlin hmap
        have hfn : ((fun t ↦ rescaleState d (γ (d.K * d.r * t))) ∘
            fun s ↦ s / (d.K * d.r)) = fun s ↦ rescaleState d (γ s) := by
          funext s; simp [mul_div_cancel₀ _ hKr.ne']
        rw [hfn, mul_div_cancel₀ _ hKr.ne'] at hc
        exact hc
      have hd1 : HasDerivWithinAt (fun s ↦ (γ s).1)
          (mhtField d.toParams (γ τ)).1 (Ici (0 : ℝ)) τ := by
        have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ hcomp
        simp only [Function.comp_def, ContinuousLinearMap.coe_fst', rescaleState, Prod.smul_fst,
          smul_eq_mul] at hfst
        have hval : (d.K * d.r)⁻¹ * (dimField d (d.K * (γ τ).1, d.K * d.n * (γ τ).2)).1 =
            d.K * (mhtField d.toParams (γ τ)).1 := by
          have hdim1 := congrArg Prod.fst (dimField_rescaleState d huc (γ τ).2)
          simp only [rescaleState_apply] at hdim1
          rw [hdim1]; field_simp [hK, hr]
        rw [hval] at hfst
        simpa [inv_mul_cancel_left₀ hK] using hfst.const_mul d.K⁻¹
      have hd2 : HasDerivWithinAt (fun s ↦ (γ s).2)
          (mhtField d.toParams (γ τ)).2 (Ici (0 : ℝ)) τ := by
        have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ hcomp
        simp only [Function.comp_def, ContinuousLinearMap.coe_snd', rescaleState, Prod.smul_snd,
          smul_eq_mul] at hsnd
        have hval : (d.K * d.r)⁻¹ * (dimField d (d.K * (γ τ).1, d.K * d.n * (γ τ).2)).2 =
            (d.K * d.n) * (mhtField d.toParams (γ τ)).2 := by
          have hdim2 := congrArg Prod.snd (dimField_rescaleState d huc (γ τ).2)
          simp only [rescaleState_apply] at hdim2
          rw [hdim2]; field_simp [hK, hr, hn]
        rw [hval] at hsnd
        simpa [inv_mul_cancel_left₀ hK, inv_mul_cancel_left₀ hn, mul_assoc] using
          hsnd.const_mul (d.K * d.n)⁻¹
      exact hd1.prodMk hd2
  · intro hmht
    refine ⟨by simp, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hτ : d.K * d.r * t ∈ Ici (0 : ℝ) := mul_nonneg hKr.le ht
      rw [rescaleState_mem_stateQuadrant_iff]
      exact hmht.mem_domain hτ
    · have hτ : d.K * d.r * t ∈ Ici (0 : ℝ) := mul_nonneg hKr.le ht
      have hmem := hmht.mem_domain hτ
      have huc : (γ (d.K * d.r * t)).1 + d.toParams.C ≠ 0 := by
        have h1 : 0 ≤ (γ (d.K * d.r * t)).1 := hmem.1
        linarith [d.toParams.C_pos]
      have h1 := hmht.hasDerivWithinAt hτ
      have hlin : HasDerivWithinAt (fun s : ℝ ↦ d.K * d.r * s) (d.K * d.r) (Ici (0 : ℝ)) t := by
        simpa using (hasDerivWithinAt_id t (Ici (0 : ℝ))).const_mul (d.K * d.r)
      have hmap : MapsTo (fun s : ℝ ↦ d.K * d.r * s) (Ici (0 : ℝ)) (Ici (0 : ℝ)) :=
        fun s hs ↦ mul_nonneg hKr.le hs
      have hcomp := h1.scomp t hlin hmap
      have hd1 : HasDerivWithinAt (fun s ↦ d.K * (γ (d.K * d.r * s)).1)
          (dimField d (rescaleState d (γ (d.K * d.r * t)))).1 (Ici (0 : ℝ)) t := by
        have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hcomp
        simp only [Function.comp_def, ContinuousLinearMap.coe_fst'] at hfst
        rw [dimField_rescaleState d huc]
        simpa [mul_left_comm, mul_assoc, sq] using hfst.const_mul d.K
      have hd2 : HasDerivWithinAt (fun s ↦ d.K * d.n * (γ (d.K * d.r * s)).2)
          (dimField d (rescaleState d (γ (d.K * d.r * t)))).2 (Ici (0 : ℝ)) t := by
        have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hcomp
        simp only [Function.comp_def, ContinuousLinearMap.coe_snd'] at hsnd
        rw [dimField_rescaleState d huc]
        simpa [mul_left_comm, mul_assoc, sq] using hsnd.const_mul (d.K * d.n)
      exact hd1.prodMk hd2

/-! ### 3. Nullclines and Quadratic Root Formulas -/

/-- Prey nullcline `g(u) = (1 - u)(u - M) / Q` (`\section{The Model}`). -/
noncomputable def preyNullcline (p : Params) (u : ℝ) : ℝ :=
  (1 - u) * (u - p.M) / p.Q

theorem preyNullcline_def (p : Params) (u : ℝ) :
    preyNullcline p u = (1 - u) * (u - p.M) / p.Q := rfl

/-- Predator nullcline `h(u) = u + C` (`\section{The Model}`). -/
def predatorNullcline (p : Params) (u : ℝ) : ℝ :=
  u + p.C

theorem predatorNullcline_def (p : Params) (u : ℝ) :
    predatorNullcline p u = u + p.C := rfl

/-- Equilibrium polynomial `d(u) = u² - (1 + M - Q) u + (M + C Q)` (`\eqref{htae1}`). -/
def nullclinePoly (p : Params) (u : ℝ) : ℝ :=
  u ^ 2 - (1 + p.M - p.Q) * u + (p.M + p.C * p.Q)

theorem nullclinePoly_def (p : Params) (u : ℝ) :
    nullclinePoly p u = u ^ 2 - (1 + p.M - p.Q) * u + (p.M + p.C * p.Q) := rfl

/-- Discriminant `Δ = (1 + M - Q)² - 4(M + C Q)` (`\eqref{delta}`). -/
def discriminant (p : Params) : ℝ :=
  (1 + p.M - p.Q) ^ 2 - 4 * (p.M + p.C * p.Q)

theorem discriminant_def (p : Params) :
    discriminant p = (1 + p.M - p.Q) ^ 2 - 4 * (p.M + p.C * p.Q) := rfl

/-- Symmetry midpoint `E = (1 + M - Q) / 2` of `nullclinePoly`. -/
noncomputable def midRoot (p : Params) : ℝ :=
  (1 + p.M - p.Q) / 2

theorem midRoot_def (p : Params) : midRoot p = (1 + p.M - p.Q) / 2 := rfl

/-- Smaller quadratic root `u₁ = (1 + M - Q - √Δ) / 2` (`\eqref{delta}`). -/
noncomputable def rootOne (p : Params) : ℝ :=
  (1 + p.M - p.Q - Real.sqrt (discriminant p)) / 2

theorem rootOne_def (p : Params) :
    rootOne p = (1 + p.M - p.Q - Real.sqrt (discriminant p)) / 2 := rfl

/-- Larger quadratic root `u₂ = (1 + M - Q + √Δ) / 2` (`\eqref{delta}`). -/
noncomputable def rootTwo (p : Params) : ℝ :=
  (1 + p.M - p.Q + Real.sqrt (discriminant p)) / 2

theorem rootTwo_def (p : Params) :
    rootTwo p = (1 + p.M - p.Q + Real.sqrt (discriminant p)) / 2 := rfl

theorem predatorNullcline_sub_preyNullcline (p : Params) (u : ℝ) :
    predatorNullcline p u - preyNullcline p u = nullclinePoly p u / p.Q := by
  have hQ : p.Q ≠ 0 := p.Q_pos.ne'
  simp only [predatorNullcline, preyNullcline, nullclinePoly]
  field_simp [hQ]
  ring

theorem preyNullcline_eq_predatorNullcline_iff (p : Params) (u : ℝ) :
    preyNullcline p u = predatorNullcline p u ↔ nullclinePoly p u = 0 := by
  rw [← sub_eq_zero, ← neg_eq_zero, neg_sub, predatorNullcline_sub_preyNullcline,
    div_eq_zero_iff, or_iff_left p.Q_pos.ne']

theorem nullclinePoly_zero (p : Params) : nullclinePoly p 0 = p.M + p.C * p.Q := by
  simp [nullclinePoly]

theorem nullclinePoly_one (p : Params) : nullclinePoly p 1 = p.Q * (1 + p.C) := by
  simp [nullclinePoly]; ring

theorem nullclinePoly_one_pos (p : Params) : 0 < nullclinePoly p 1 := by
  rw [nullclinePoly_one]
  exact mul_pos p.Q_pos (by linarith [p.C_pos])

theorem nullclinePoly_midRoot (p : Params) :
    nullclinePoly p (midRoot p) = -discriminant p / 4 := by
  simp only [nullclinePoly, midRoot, discriminant]; ring

theorem midRoot_lt_one (p : Params) : midRoot p < 1 := by
  simp only [midRoot]
  linarith [p.M_lt_one, p.Q_pos]

theorem rootOne_le_midRoot (p : Params) : rootOne p ≤ midRoot p := by
  simp only [rootOne, midRoot]
  linarith [Real.sqrt_nonneg (discriminant p)]

theorem midRoot_le_rootTwo (p : Params) : midRoot p ≤ rootTwo p := by
  simp only [midRoot, rootTwo]
  linarith [Real.sqrt_nonneg (discriminant p)]

theorem rootOne_add_rootTwo (p : Params) : rootOne p + rootTwo p = 1 + p.M - p.Q := by
  simp only [rootOne, rootTwo]; ring

theorem rootOne_mul_rootTwo {p : Params} (hΔ : 0 ≤ discriminant p) :
    rootOne p * rootTwo p = p.M + p.C * p.Q := by
  have hsq : Real.sqrt (discriminant p) ^ 2 = discriminant p := Real.sq_sqrt hΔ
  rw [rootOne, rootTwo,
    show (1 + p.M - p.Q - Real.sqrt (discriminant p)) / 2 *
        ((1 + p.M - p.Q + Real.sqrt (discriminant p)) / 2) =
      ((1 + p.M - p.Q) ^ 2 - Real.sqrt (discriminant p) ^ 2) / 4 by ring,
    hsq, discriminant]
  ring

theorem nullclinePoly_eq_factored {p : Params} (hΔ : 0 ≤ discriminant p) (u : ℝ) :
    nullclinePoly p u = (u - rootOne p) * (u - rootTwo p) := by
  have hsum := rootOne_add_rootTwo p
  have hprod := rootOne_mul_rootTwo hΔ
  simp only [nullclinePoly]
  linear_combination u * hsum - hprod

theorem nullclinePoly_eq_zero_iff {p : Params} (hΔ : 0 ≤ discriminant p) (u : ℝ) :
    nullclinePoly p u = 0 ↔ u = rootOne p ∨ u = rootTwo p := by
  rw [nullclinePoly_eq_factored hΔ, mul_eq_zero, sub_eq_zero, sub_eq_zero]

theorem rootTwo_lt_one {p : Params} (hΔ : 0 ≤ discriminant p) : rootTwo p < 1 := by
  by_contra hge
  push Not at hge
  have hE : midRoot p < 1 := midRoot_lt_one p
  have h1 : rootOne p < 1 := (rootOne_le_midRoot p).trans_lt hE
  have hpoly : nullclinePoly p 1 ≤ 0 := by
    rw [nullclinePoly_eq_factored hΔ]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  linarith [nullclinePoly_one_pos p]

end Papers.arxiv_1901_01118
