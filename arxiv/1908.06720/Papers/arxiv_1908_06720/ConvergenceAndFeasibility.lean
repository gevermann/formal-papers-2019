module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iordanis Kerenidis, Anupam Prakash, Dániel
   Szilágyi, "Quantum algorithms for Second-Order Cone Programming and Support Vector Machines",
   arXiv:1908.06720, https://arxiv.org/abs/1908.06720, DOI:
   https://doi.org/10.22331/q-2021-04-08-427. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1908_06720.NewtonIteration

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Global Convergence, Runtime Complexity, and Linear Infeasibility (Theorems 5 & 6)

Formalization of Algorithm 1 (`alg:qipm`, `main.tex:377-392`), Theorem 5 (`thm:runtime`,
`main.tex:415-421, 685-703`), and Theorem 6 (`thm:feasibility`, `main.tex:423-429, 706-736`) from
Kerenidis, Prakash, and Szilágyi, *Quantum algorithms for Second-Order Cone Programming and Support
Vector Machines* (`arXiv:1908.06720`).

## Main definitions

* `QIPMTrace`: formal execution trace of Algorithm 1 over `T` inexact Newton iterations.
* `iterPrecision`: per-iteration tomography precision `δᵢ = (ξ / 4) min(λ_min(xᵢ), λ_min(sᵢ))`
  (`eq:definition of delta`, `main.tex:692`).
* `qipmIterationCount`: explicit iteration ceiling `⌈200 √r ln(μ₀ / ε)⌉`.

## Main results

* `matOpNorm_sqrtQuadRep_inv_eq`: `‖T_{x⁻¹}‖₂ = λ_min(x)⁻¹` (`main.tex:688`).
* `theorem5_precision_sufficient`: Euclidean tomography error `≤ δᵢ` implies Theorem 4's Frobenius
  error budgets.
* `theorem5_iteration_complexity`: `⌈200 √r ln(μ₀ / ε)⌉` iterations suffice to reduce the duality
  gap from `μ₀` to at most `ε`.
* `theorem5_runtime_bound`: total runtime bound combining iteration count with per-iteration
  quantum linear-system and tomography costs (`main.tex:418, 700`).
* `theorem6_exact_residuals` and `theorem6_linear_infeasibility`: exact residual identities
  `A x_T - b = A(Δx̄_T - Δx_T)` and `Aᵀ y_T + s_T - c = Aᵀ(Δȳ_T - Δy_T) + (Δs̄_T - Δs_T)` (no
  error accumulation across iterations) and norm bounds `‖A x_T - b‖ ≤ δ ‖A‖₂` and
  `‖Aᵀ y_T + s_T - c‖ ≤ δ (‖A‖₂ + 1)`.
* `witness_theorem6_nonvacuous`: unconditional non-degenerate execution trace witness for
  Theorem 6.
-/

public section

namespace Papers.arxiv_1908_06720

open scoped RealInnerProductSpace

/-- Execution trace of Algorithm 1 (`alg:qipm`, `main.tex:377-392`) over `T` iterations, recording
iterates `(x_t, y_t, s_t)`, exact Newton directions `(Δx_t, Δy_t, Δs_t)`, and approximate
tomography directions `(Δx̄_t, Δȳ_t, Δs̄_t)`. -/
@[ext]
structure QIPMTrace {r m : ℕ} {k : Fin r → ℕ} (P : SOCP k m) (T : ℕ) where
  /-- Primal iterates `x_0, …, x_T`. -/
  x : Fin (T + 1) → BlockSpace k
  /-- Dual iterates `y_0, …, y_T`. -/
  y : Fin (T + 1) → EuclideanSpace ℝ (Fin m)
  /-- Dual slack iterates `s_0, …, s_T`. -/
  s : Fin (T + 1) → BlockSpace k
  /-- Exact primal Newton increments `Δx_1, …, Δx_T`. -/
  dx : Fin T → BlockSpace k
  /-- Exact dual Newton increments `Δy_1, …, Δy_T`. -/
  dy : Fin T → EuclideanSpace ℝ (Fin m)
  /-- Exact dual slack Newton increments `Δs_1, …, Δs_T`. -/
  ds : Fin T → BlockSpace k
  /-- Approximate (tomography) primal increments `Δx̄_1, …, Δx̄_T`. -/
  dxHat : Fin T → BlockSpace k
  /-- Approximate (tomography) dual increments `Δȳ_1, …, Δȳ_T`. -/
  dyHat : Fin T → EuclideanSpace ℝ (Fin m)
  /-- Approximate (tomography) dual slack increments `Δs̄_1, …, Δs̄_T`. -/
  dsHat : Fin T → BlockSpace k
  /-- Initial point `(x_0, y_0, s_0)` is strictly feasible. -/
  init_feasible : P.IsStrictlyFeasible (x 0) (y 0) (s 0)
  /-- At each step `t`, `(Δx_t, Δy_t, Δs_t)` solves the Newton system at `(x_t, y_t, s_t)`. -/
  step_newton : ∀ t : Fin T,
    P.IsNewtonSolution (x t.castSucc) (y t.castSucc) (s t.castSucc)
      (qipmSigma r) (dualityGap (x t.castSucc) (s t.castSucc)) (dx t) (dy t) (ds t)
  /-- Primal update `x_{t+1} = x_t + Δx̄_t`. -/
  step_x : ∀ t : Fin T, x t.succ = x t.castSucc + dxHat t
  /-- Dual update `y_{t+1} = y_t + Δȳ_t`. -/
  step_y : ∀ t : Fin T, y t.succ = y t.castSucc + dyHat t
  /-- Dual slack update `s_{t+1} = s_t + Δs̄_t`. -/
  step_s : ∀ t : Fin T, s t.succ = s t.castSucc + dsHat t

/-- Per-iteration tomography precision `δᵢ = (ξ / 4) min(λ_min(xᵢ), λ_min(sᵢ))`
(`eq:definition of delta`, `main.tex:692`). -/
@[expose] noncomputable def iterPrecision {r : ℕ} {k : Fin r → ℕ} (hr : 0 < r)
    (x s : BlockSpace k) : ℝ :=
  (qipmXi / 4) * min (blockMinEig hr x) (blockMinEig hr s)

/-- Explicit upper bound on the number of QIPM iterations `⌈200 √r ln(μ₀ / ε)⌉`. -/
@[expose] noncomputable def qipmIterationCount (r : ℕ) (μ₀ ε : ℝ) : ℕ :=
  Nat.ceil (200 * Real.sqrt (r : ℝ) * Real.log (μ₀ / ε))

/-! ### Theorem 5: Precision Sufficiency, Iteration Complexity, and Runtime Bound -/

/-- Exact operator-norm identity `‖T_{x⁻¹}‖₂ = λ_min(x)⁻¹` (`main.tex:688`). -/
theorem matOpNorm_sqrtQuadRep_inv_eq {r : ℕ} {k : Fin r → ℕ} (hr : 0 < r) {x : BlockSpace k}
    (hx : x ∈ productLorentzConeInterior k) :
    matOpNorm (blockSqrtQuadRep (blockInv x)) = (blockMinEig hr x)⁻¹ := by
  rw [matOpNorm_blockSqrtQuadRep (blockInv_mem_interior hx), blockSpecNorm_blockInv hr hx]

/-- **Theorem 5 (precision sufficiency)** (`eq:definition of delta`, `main.tex:690-694`):
choosing Euclidean tomography accuracy `≤ δᵢ = (ξ / 4) min(λ_min(x), λ_min(s))` satisfies both
Frobenius error hypotheses of Theorem 4. -/
theorem theorem5_precision_sufficient {r : ℕ} {k : Fin r → ℕ} (hr : 0 < r)
    {x s dx dxHat ds dsHat : BlockSpace k}
    (hx : x ∈ productLorentzConeInterior k) (hs : s ∈ productLorentzConeInterior k)
    (hdx : ‖dx - dxHat‖ ≤ iterPrecision hr x s)
    (hds : ‖ds - dsHat‖ ≤ iterPrecision hr x s) :
    blockFrobNorm (dx - dxHat) ≤ qipmXi / matOpNorm (blockSqrtQuadRep (blockInv x)) ∧
    blockFrobNorm (ds - dsHat) ≤ qipmXi / (2 * matOpNorm (blockSqrtQuadRep (blockInv s))) := by
  have hsq2_le : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hmin_x : min (blockMinEig hr x) (blockMinEig hr s) ≤ blockMinEig hr x := min_le_left _ _
  have hmin_s : min (blockMinEig hr x) (blockMinEig hr s) ≤ blockMinEig hr s := min_le_right _ _
  have hmin_pos : 0 < min (blockMinEig hr x) (blockMinEig hr s) :=
    lt_min ((mem_productLorentzConeInterior_iff_blockMinEig_pos hr x).mp hx)
      ((mem_productLorentzConeInterior_iff_blockMinEig_pos hr s).mp hs)
  have hxi_pos : (0 : ℝ) < qipmXi := by rw [qipmXi_eq]; norm_num
  have hδ_nn : 0 ≤ iterPrecision hr x s :=
    mul_nonneg (div_nonneg (le_of_lt hxi_pos) (by norm_num)) (le_of_lt hmin_pos)
  constructor
  · rw [matOpNorm_sqrtQuadRep_inv_eq hr hx, div_inv_eq_mul, blockFrobNorm_eq_sqrt_two_mul_norm]
    calc Real.sqrt 2 * ‖dx - dxHat‖
        ≤ 2 * iterPrecision hr x s := mul_le_mul hsq2_le hdx (norm_nonneg _) (by norm_num)
      _ = (qipmXi / 2) * min (blockMinEig hr x) (blockMinEig hr s) := by
          unfold iterPrecision; ring
      _ ≤ qipmXi * blockMinEig hr x := by
          have h1 : (qipmXi / 2) * min (blockMinEig hr x) (blockMinEig hr s) ≤
              qipmXi * min (blockMinEig hr x) (blockMinEig hr s) :=
            mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hmin_pos)
          have h2 : qipmXi * min (blockMinEig hr x) (blockMinEig hr s) ≤
              qipmXi * blockMinEig hr x :=
            mul_le_mul_of_nonneg_left hmin_x (le_of_lt hxi_pos)
          exact h1.trans h2
  · rw [matOpNorm_sqrtQuadRep_inv_eq hr hs, div_eq_mul_inv, mul_inv, inv_inv,
      blockFrobNorm_eq_sqrt_two_mul_norm]
    calc Real.sqrt 2 * ‖ds - dsHat‖
        ≤ 2 * iterPrecision hr x s := mul_le_mul hsq2_le hds (norm_nonneg _) (by norm_num)
      _ = qipmXi * (2 : ℝ)⁻¹ * min (blockMinEig hr x) (blockMinEig hr s) := by
          unfold iterPrecision; ring
      _ ≤ qipmXi * (2 : ℝ)⁻¹ * blockMinEig hr s :=
          mul_le_mul_of_nonneg_left hmin_s
            (mul_nonneg (le_of_lt hxi_pos) (by norm_num))
      _ = qipmXi * ((2 : ℝ)⁻¹ * blockMinEig hr s) := mul_assoc _ _ _

/-- **Theorem 5 (iteration complexity)** (`main.tex:329, 414-420`): if each iteration reduces the
duality gap by a factor `≤ 1 - 0.005 / √r` (`r ≥ 1`), then `K = ⌈200 √r ln(μ₀ / ε)⌉` iterations
achieve duality gap `μ K ≤ ε`. -/
theorem theorem5_iteration_complexity {r : ℕ} (hr : 0 < r) {μ₀ ε : ℝ}
    (hε : 0 < ε) (hμ₀ : ε ≤ μ₀) {μ : ℕ → ℝ} (h0 : μ 0 = μ₀)
    (hstep : ∀ t : ℕ, μ (t + 1) ≤ (1 - (5 / 1000 : ℝ) / Real.sqrt (r : ℝ)) * μ t) :
    let K := qipmIterationCount r μ₀ ε
    μ K ≤ ε ∧ (K : ℝ) < 200 * Real.sqrt (r : ℝ) * Real.log (μ₀ / ε) + 1 := by
  intro K
  have hμ₀_pos : 0 < μ₀ := lt_of_lt_of_le hε hμ₀
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have hsqr1 : 1 ≤ Real.sqrt (r : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hr1
  have hsqr_pos : 0 < Real.sqrt (r : ℝ) := lt_of_lt_of_le zero_lt_one hsqr1
  set γ : ℝ := (5 / 1000 : ℝ) / Real.sqrt (r : ℝ)
  have hγ_pos : 0 < γ := div_pos (by norm_num) hsqr_pos
  have h1γ_nn : 0 ≤ 1 - γ := by
    have : γ ≤ 5 / 1000 :=
      (div_le_div_of_nonneg_left (by norm_num) zero_lt_one hsqr1).trans (by rw [div_one])
    linarith
  have hind : ∀ t : ℕ, μ t ≤ (1 - γ) ^ t * μ₀ := by
    intro t
    induction t with
    | zero => simp [h0]
    | succ t ih =>
      calc μ (t + 1) ≤ (1 - γ) * μ t := hstep t
        _ ≤ (1 - γ) * ((1 - γ) ^ t * μ₀) := mul_le_mul_of_nonneg_left ih h1γ_nn
        _ = (1 - γ) ^ (t + 1) * μ₀ := by rw [pow_succ']; ring
  have h1γ_exp : 1 - γ ≤ Real.exp (-γ) := by
    have := Real.add_one_le_exp (-γ)
    linarith
  have hpow_exp : (1 - γ) ^ K ≤ Real.exp (-(K : ℝ) * γ) := by
    calc (1 - γ) ^ K ≤ (Real.exp (-γ)) ^ K := pow_le_pow_left₀ h1γ_nn h1γ_exp K
      _ = Real.exp ((K : ℝ) * (-γ)) := (Real.exp_nat_mul (-γ) K).symm
      _ = Real.exp (-(K : ℝ) * γ) := by ring_nf
  have hK_ge : 200 * Real.sqrt (r : ℝ) * Real.log (μ₀ / ε) ≤ (K : ℝ) := Nat.le_ceil _
  have hlog_nn : 0 ≤ Real.log (μ₀ / ε) := Real.log_nonneg ((one_le_div hε).mpr hμ₀)
  have hK_lt : (K : ℝ) < 200 * Real.sqrt (r : ℝ) * Real.log (μ₀ / ε) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hsqr_pos)) hlog_nn)
  have hexp_le : Real.exp (-(K : ℝ) * γ) ≤ ε / μ₀ := by
    have hmul : Real.log (μ₀ / ε) ≤ (K : ℝ) * γ := by
      have h1 := mul_le_mul_of_nonneg_right hK_ge (le_of_lt hγ_pos)
      have h2 : 200 * Real.sqrt (r : ℝ) * Real.log (μ₀ / ε) * γ = Real.log (μ₀ / ε) := by
        dsimp only [γ]; field_simp [ne_of_gt hsqr_pos]; ring
      linarith
    have hneg : -(K : ℝ) * γ ≤ -Real.log (μ₀ / ε) := by linarith
    calc Real.exp (-(K : ℝ) * γ) ≤ Real.exp (-Real.log (μ₀ / ε)) := Real.exp_le_exp.mpr hneg
      _ = (Real.exp (Real.log (μ₀ / ε)))⁻¹ := Real.exp_neg _
      _ = (μ₀ / ε)⁻¹ := by rw [Real.exp_log (div_pos hμ₀_pos hε)]
      _ = ε / μ₀ := inv_div μ₀ ε
  refine ⟨?_, hK_lt⟩
  calc μ K ≤ (1 - γ) ^ K * μ₀ := hind K
    _ ≤ Real.exp (-(K : ℝ) * γ) * μ₀ := mul_le_mul_of_nonneg_right hpow_exp (le_of_lt hμ₀_pos)
    _ ≤ (ε / μ₀) * μ₀ := mul_le_mul_of_nonneg_right hexp_le (le_of_lt hμ₀_pos)
    _ = ε := div_mul_cancel₀ ε (ne_of_gt hμ₀_pos)

/-- **Theorem 5 (runtime composition)** (`thm:runtime`, `main.tex:415-421, 697-702`):
combining `K = qipmIterationCount r μ₀ ε` iterations with per-iteration quantum linear-system and
tomography cost bounded by `C_iter · (n κ ζ / δ²) · log(κ ζ / δ) · L` (where `L` collects
polylogarithmic factors in `n` and `m`) yields total runtime
`≤ 201 · C_iter · √r · log(μ₀ / ε) · (n κ ζ / δ²) · log(κ ζ / δ) · L` whenever `μ₀ / ε ≥ e`. -/
theorem theorem5_runtime_bound {r : ℕ} (hr : 0 < r)
    {n μ₀ ε κ ζ δ C_iter L T_iter : ℝ}
    (hε : 0 < ε) (hgap : Real.exp 1 * ε ≤ μ₀)
    (hn : 0 ≤ n) (hκ : 0 < κ) (hζ : 0 < ζ) (hδ : 0 < δ)
    (hC : 0 ≤ C_iter) (hL : 0 ≤ L) (hlog_nn : 0 ≤ Real.log (κ * ζ / δ))
    (hiter : T_iter ≤ C_iter * (n * κ * ζ / δ ^ 2) * Real.log (κ * ζ / δ) * L) :
    (qipmIterationCount r μ₀ ε : ℝ) * T_iter ≤
      201 * C_iter *
        (Real.sqrt (r : ℝ) * Real.log (μ₀ / ε) *
          (n * κ * ζ / δ ^ 2) * Real.log (κ * ζ / δ)) * L := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have hsqr1 : 1 ≤ Real.sqrt (r : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hr1
  have hlog1 : 1 ≤ Real.log (μ₀ / ε) := by
    have hdiv : Real.exp 1 ≤ μ₀ / ε := (le_div_iff₀ hε).mpr hgap
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (μ₀ / ε) := Real.log_le_log (Real.exp_pos 1) hdiv
  have hprod1 : 1 ≤ Real.sqrt (r : ℝ) * Real.log (μ₀ / ε) :=
    one_mul (1 : ℝ) ▸ mul_le_mul hsqr1 hlog1 zero_le_one (le_trans zero_le_one hsqr1)
  have hK_le : (qipmIterationCount r μ₀ ε : ℝ) ≤ 201 * (Real.sqrt (r : ℝ) * Real.log (μ₀ / ε)) := by
    have hK_lt : (qipmIterationCount r μ₀ ε : ℝ) <
        200 * Real.sqrt (r : ℝ) * Real.log (μ₀ / ε) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg (by norm_num) (le_trans zero_le_one hsqr1))
        (le_trans zero_le_one hlog1))
    linarith
  have hfac_nn : 0 ≤ C_iter * (n * κ * ζ / δ ^ 2) * Real.log (κ * ζ / δ) * L :=
    mul_nonneg (mul_nonneg (mul_nonneg hC (div_nonneg
      (mul_nonneg (mul_nonneg hn (le_of_lt hκ)) (le_of_lt hζ))
      (le_of_lt (pow_pos hδ 2)))) hlog_nn) hL
  calc (qipmIterationCount r μ₀ ε : ℝ) * T_iter
      ≤ (qipmIterationCount r μ₀ ε : ℝ) *
          (C_iter * (n * κ * ζ / δ ^ 2) * Real.log (κ * ζ / δ) * L) :=
        mul_le_mul_of_nonneg_left hiter (Nat.cast_nonneg _)
    _ ≤ (201 * (Real.sqrt (r : ℝ) * Real.log (μ₀ / ε))) *
          (C_iter * (n * κ * ζ / δ ^ 2) * Real.log (κ * ζ / δ) * L) :=
        mul_le_mul_of_nonneg_right hK_le hfac_nn
    _ = 201 * C_iter *
          (Real.sqrt (r : ℝ) * Real.log (μ₀ / ε) *
            (n * κ * ζ / δ ^ 2) * Real.log (κ * ζ / δ)) * L := by ring

/-! ### Theorem 6: Non-Accumulating Linear Infeasibility (`main.tex:423-429, 706-736`) -/

/-- Telescoping sum identity (`eq:eq11`, `main.tex:716`):
`A x_T - b = A (∑_{t < T} Δx̄_t)`. -/
theorem trace_primal_residual_eq_sum {r m T : ℕ} {k : Fin r → ℕ} {P : SOCP k m}
    (tr : QIPMTrace P T) :
    Matrix.toEuclideanLin P.A (tr.x (Fin.last T)) - P.b =
      Matrix.toEuclideanLin P.A (∑ t : Fin T, tr.dxHat t) := by
  have hx_sum : ∀ j : Fin (T + 1),
      tr.x j = tr.x 0 + ∑ t : Fin T, if (t : ℕ) < (j : ℕ) then tr.dxHat t else 0 := by
    intro ⟨j, hj⟩
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j < T := Nat.lt_of_succ_lt_succ hj
      let t₀ : Fin T := ⟨j, hj'⟩
      have hstep := tr.step_x t₀
      have ihj := ih (Nat.lt_trans hj' (Nat.lt_succ_self T))
      change tr.x t₀.succ = _
      rw [hstep]
      change tr.x ⟨j, Nat.lt_trans hj' (Nat.lt_succ_self T)⟩ + tr.dxHat t₀ = _
      rw [ihj, add_assoc]
      congr 1
      have hsplit : (∑ t : Fin T, if (t : ℕ) < j + 1 then tr.dxHat t else 0) =
          (∑ t : Fin T, if (t : ℕ) < j then tr.dxHat t else 0) + tr.dxHat t₀ := by
        have hpt : ∀ t : Fin T,
            (if (t : ℕ) < j + 1 then tr.dxHat t else 0) =
            (if (t : ℕ) < j then tr.dxHat t else 0) + (if t = t₀ then tr.dxHat t else 0) := by
          intro t
          by_cases hlt : (t : ℕ) < j
          · have hne : t ≠ t₀ := fun h ↦ by subst h; exact Nat.lt_irrefl j hlt
            simp [hlt, Nat.lt_succ_of_lt hlt, hne]
          · by_cases heq : t = t₀
            · subst heq; simp [t₀]
            · have hgt : ¬ (t : ℕ) < j + 1 := by
                intro h
                have : (t : ℕ) = j := le_antisymm (Nat.lt_succ_iff.mp h) (Nat.not_lt.mp hlt)
                exact heq (Fin.ext this)
              simp [hlt, heq, hgt]
        simp_rw [hpt, Finset.sum_add_distrib]
        simp
      exact hsplit.symm
  have hlast := hx_sum (Fin.last T)
  have hcond : ∀ t : Fin T, (if (t : ℕ) < (Fin.last T : ℕ) then tr.dxHat t else 0) = tr.dxHat t :=
    fun t ↦ by simp [t.isLt]
  simp_rw [hcond] at hlast
  rw [hlast, map_add, tr.init_feasible.1.1.1, add_sub_cancel_left]

/-- Exact one-step linear residual identities (`main.tex:725, 729`):
at step `T = t₀ + 1`, linear infeasibility depends ONLY on the final iteration's tomography error
and does not accumulate across iterations. -/
theorem theorem6_exact_residuals {r m t₀ : ℕ} {k : Fin r → ℕ} {P : SOCP k m}
    (tr : QIPMTrace P (t₀ + 1)) :
    let lastStep : Fin (t₀ + 1) := Fin.last t₀
    Matrix.toEuclideanLin P.A (tr.x (Fin.last (t₀ + 1))) - P.b =
      Matrix.toEuclideanLin P.A (tr.dxHat lastStep - tr.dx lastStep) ∧
    Matrix.toEuclideanLin P.A.transpose (tr.y (Fin.last (t₀ + 1))) +
        tr.s (Fin.last (t₀ + 1)) - P.c =
      Matrix.toEuclideanLin P.A.transpose (tr.dyHat lastStep - tr.dy lastStep) +
        (tr.dsHat lastStep - tr.ds lastStep) := by
  intro lastStep
  have hlast_eq : lastStep.succ = Fin.last (t₀ + 1) := by ext; simp [lastStep]
  have hnewt := tr.step_newton lastStep
  constructor
  · rw [← hlast_eq, tr.step_x lastStep, map_add, map_sub, hnewt.1]
    abel
  · rw [← hlast_eq, tr.step_y lastStep, tr.step_s lastStep, map_add, map_sub]
    have h2 : Matrix.toEuclideanLin P.A.transpose (tr.dy lastStep) + tr.ds lastStep =
        P.c - tr.s lastStep.castSucc -
          Matrix.toEuclideanLin P.A.transpose (tr.y lastStep.castSucc) := hnewt.2.1
    calc Matrix.toEuclideanLin P.A.transpose (tr.y lastStep.castSucc) +
            Matrix.toEuclideanLin P.A.transpose (tr.dyHat lastStep) +
            (tr.s lastStep.castSucc + tr.dsHat lastStep) - P.c
        = (Matrix.toEuclideanLin P.A.transpose (tr.dyHat lastStep) + tr.dsHat lastStep) -
            (P.c - tr.s lastStep.castSucc -
              Matrix.toEuclideanLin P.A.transpose (tr.y lastStep.castSucc)) := by abel
      _ = (Matrix.toEuclideanLin P.A.transpose (tr.dyHat lastStep) + tr.dsHat lastStep) -
            (Matrix.toEuclideanLin P.A.transpose (tr.dy lastStep) + tr.ds lastStep) := by rw [h2]
      _ = Matrix.toEuclideanLin P.A.transpose (tr.dyHat lastStep) -
            Matrix.toEuclideanLin P.A.transpose (tr.dy lastStep) +
            (tr.dsHat lastStep - tr.ds lastStep) := by abel

/-- **Theorem 6** (`thm:feasibility`, `main.tex:423-429, 706-736`):
after `T = t₀ + 1` iterations, if the final tomography step has Euclidean error `≤ δ`, then
`‖A x_T - b‖ ≤ δ ‖A‖₂` and `‖Aᵀ y_T + s_T - c‖ ≤ δ (‖A‖₂ + 1)`. -/
theorem theorem6_linear_infeasibility {r m t₀ : ℕ} {k : Fin r → ℕ} {P : SOCP k m}
    (tr : QIPMTrace P (t₀ + 1)) {δ : ℝ}
    (hdx : ‖tr.dxHat (Fin.last t₀) - tr.dx (Fin.last t₀)‖ ≤ δ)
    (hdy : ‖tr.dyHat (Fin.last t₀) - tr.dy (Fin.last t₀)‖ ≤ δ)
    (hds : ‖tr.dsHat (Fin.last t₀) - tr.ds (Fin.last t₀)‖ ≤ δ) :
    ‖Matrix.toEuclideanLin P.A (tr.x (Fin.last (t₀ + 1))) - P.b‖ ≤ δ * matOpNorm P.A ∧
    ‖Matrix.toEuclideanLin P.A.transpose (tr.y (Fin.last (t₀ + 1))) +
        tr.s (Fin.last (t₀ + 1)) - P.c‖ ≤ δ * (matOpNorm P.A + 1) := by
  rcases theorem6_exact_residuals tr with ⟨hresP, hresD⟩
  constructor
  · rw [hresP]
    calc ‖Matrix.toEuclideanLin P.A (tr.dxHat (Fin.last t₀) - tr.dx (Fin.last t₀))‖
        ≤ matOpNorm P.A * ‖tr.dxHat (Fin.last t₀) - tr.dx (Fin.last t₀)‖ :=
          norm_toEuclideanLin_le P.A _
      _ ≤ matOpNorm P.A * δ := mul_le_mul_of_nonneg_left hdx (matOpNorm_nonneg P.A)
      _ = δ * matOpNorm P.A := mul_comm _ _
  · rw [hresD]
    have h1 : ‖Matrix.toEuclideanLin P.A.transpose
        (tr.dyHat (Fin.last t₀) - tr.dy (Fin.last t₀))‖ ≤ δ * matOpNorm P.A := by
      calc ‖Matrix.toEuclideanLin P.A.transpose
              (tr.dyHat (Fin.last t₀) - tr.dy (Fin.last t₀))‖
          ≤ matOpNorm P.A.transpose * ‖tr.dyHat (Fin.last t₀) - tr.dy (Fin.last t₀)‖ :=
            norm_toEuclideanLin_le P.A.transpose _
        _ = matOpNorm P.A * ‖tr.dyHat (Fin.last t₀) - tr.dy (Fin.last t₀)‖ := by
            rw [matOpNorm_transpose]
        _ ≤ matOpNorm P.A * δ := mul_le_mul_of_nonneg_left hdy (matOpNorm_nonneg P.A)
        _ = δ * matOpNorm P.A := mul_comm _ _
    calc ‖Matrix.toEuclideanLin P.A.transpose (tr.dyHat (Fin.last t₀) - tr.dy (Fin.last t₀)) +
            (tr.dsHat (Fin.last t₀) - tr.ds (Fin.last t₀))‖
        ≤ ‖Matrix.toEuclideanLin P.A.transpose (tr.dyHat (Fin.last t₀) - tr.dy (Fin.last t₀))‖ +
            ‖tr.dsHat (Fin.last t₀) - tr.ds (Fin.last t₀)‖ := norm_add_le _ _
      _ ≤ δ * matOpNorm P.A + δ := add_le_add h1 hds
      _ = δ * (matOpNorm P.A + 1) := by ring

/-- Unconditional non-degenerate witness for `theorem6_linear_infeasibility` (`r = 2`,
block sizes `3` and `2`, `m = 1`, `T = 1` iteration, nonzero tomography error `δ = 1 / 1000`). -/
theorem witness_theorem6_nonvacuous :
    ∃ (k : Fin 2 → ℕ) (P : SOCP k 1) (tr : QIPMTrace P 1),
      k 0 = 2 ∧ k 1 = 1 ∧
      tr.dxHat 0 ≠ tr.dx 0 ∧
      ‖tr.dxHat 0 - tr.dx 0‖ ≤ 1 / 1000 ∧
      ‖tr.dyHat 0 - tr.dy 0‖ ≤ 1 / 1000 ∧
      ‖tr.dsHat 0 - tr.ds 0‖ ≤ 1 / 1000 := by
  let k : Fin 2 → ℕ := Fin.cases 2 (fun _ ↦ 1)
  let A : Matrix (Fin 1) (BlockIdx k) ℝ := Matrix.of fun _ p ↦ (blockUnit k).ofLp p
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 2)
  let x₀ : BlockSpace k := blockUnit k
  let y₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  let s₀ : BlockSpace k := blockUnit k
  let c : BlockSpace k := Matrix.toEuclideanLin A.transpose y₀ + s₀
  let P : SOCP k 1 := ⟨A, b, c⟩
  have hnorm_ju : ∀ m : ℕ, ‖jordanUnit m‖ ^ 2 = 1 := fun m ↦ by
    rw [norm_sq_eq_head_sq_add_tail_sq]; simp
  have hbu_sq : ⟪blockUnit k, blockUnit k⟫ = 2 := by
    rw [inner_blockSpace_eq_sum, Fin.sum_univ_two]
    simp only [block_blockUnit, real_inner_self_eq_norm_sq, hnorm_ju]
    norm_num
  have hA_inj : Function.Injective (Matrix.toEuclideanLin P.A.transpose) := by
    intro y₁ y₂ h
    ext j
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    have hmul : ∀ y : EuclideanSpace ℝ (Fin 1),
        Matrix.toEuclideanLin P.A.transpose y = y.ofLp 0 • blockUnit k := fun y ↦ by
      ext p
      change (A.transpose.mulVec y.ofLp) p = y.ofLp 0 * (blockUnit k).ofLp p
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.transpose_apply, A,
        Matrix.of_apply]
      ring
    rw [hmul y₁, hmul y₂] at h
    have hinner := congrArg (fun v : BlockSpace k ↦ ⟪blockUnit k, v⟫) h
    simp only [real_inner_smul_right, hbu_sq] at hinner
    linarith
  have hAx : Matrix.toEuclideanLin P.A x₀ = P.b := by
    ext j
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    have hrow : (Matrix.toEuclideanLin P.A x₀).ofLp 0 = ⟪blockUnit k, blockUnit k⟫ := by
      change (A.mulVec (blockUnit k).ofLp) 0 = _
      rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.mulVec, dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [A]
    rw [hrow, hbu_sq]
  have hfeas : P.IsStrictlyFeasible x₀ y₀ s₀ :=
    ⟨⟨⟨hAx, mem_productLorentzCone_of_mem_interior (blockUnit_mem_interior k)⟩,
      ⟨rfl, mem_productLorentzCone_of_mem_interior (blockUnit_mem_interior k)⟩⟩,
      blockUnit_mem_interior k, blockUnit_mem_interior k⟩
  have hgap : dualityGap x₀ s₀ = 1 := by
    rw [dualityGap_eq, inner_blockSpace_eq_sum, Fin.sum_univ_two]
    simp [x₀, s₀, hnorm_ju]
  have hd : centralPathDist x₀ s₀ (dualityGap x₀ s₀) ≤ qipmEta * dualityGap x₀ s₀ := by
    rw [hgap, centralPathDist_eq, qipmEta_eq]
    simp [x₀, s₀, blockSqrtQuadRep_unit, blockFrobNorm_eq_sqrt_two_mul_norm]
  rcases (newton_system_exists_unique P (blockUnit_mem_interior k) (by rw [qipmEta_eq]; norm_num)
    (by rw [qipmEta_eq]; norm_num) (by rw [hgap]; norm_num) hd hA_inj (qipmSigma 2)
    (dualityGap x₀ s₀)).exists with ⟨⟨dx₀, dy₀, ds₀⟩, hsol⟩
  let errX : BlockSpace k := (1 / 2000 : ℝ) • blockEmbed 0 (jordanUnit (k 0))
  let dxHat₀ : BlockSpace k := dx₀ + errX
  let tr : QIPMTrace P 1 :=
    { x := ![x₀, x₀ + dxHat₀]
      y := ![y₀, y₀ + dy₀]
      s := ![s₀, s₀ + ds₀]
      dx := ![dx₀]
      dy := ![dy₀]
      ds := ![ds₀]
      dxHat := ![dxHat₀]
      dyHat := ![dy₀]
      dsHat := ![ds₀]
      init_feasible := hfeas
      step_newton := fun t ↦ by fin_cases t; exact hsol
      step_x := fun t ↦ by fin_cases t; rfl
      step_y := fun t ↦ by fin_cases t; rfl
      step_s := fun t ↦ by fin_cases t; rfl }
  have herrX_ne : errX ≠ 0 := by
    intro h0
    have := congrArg (fun v : BlockSpace k ↦ head (block v 0)) h0
    simp [errX] at this
  have hnorm_err : ‖errX‖ = 1 / 2000 := by
    dsimp only [errX]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_blockEmbed]
    have h1 : ‖jordanUnit (k 0)‖ = 1 :=
      (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hnorm_ju (k 0))
    rw [h1, mul_one]
  refine ⟨k, P, tr, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro heq
    have hsub : dx₀ + errX - dx₀ = 0 := sub_eq_zero.mpr heq
    rw [add_sub_cancel_left] at hsub
    exact herrX_ne hsub
  · change ‖dx₀ + errX - dx₀‖ ≤ 1 / 1000
    rw [add_sub_cancel_left, hnorm_err]; norm_num
  · change ‖dy₀ - dy₀‖ ≤ 1 / 1000; simp
  · change ‖ds₀ - ds₀‖ ≤ 1 / 1000; simp

end Papers.arxiv_1908_06720
