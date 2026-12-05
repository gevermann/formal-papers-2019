module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaitanya Joshi, Paul T. Brown, Stephen
   Joe, "On approximating the shape of one dimensional functions", arXiv:1911.03045v1,
   https://arxiv.org/abs/1911.03045. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.UniformCubeDiscrepancy
public import Papers.arxiv_1911_03045.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.StrongLaw

/-!
# Convergence Theorems for Pointwise-Mean and Partition-Mean Polynomial Approximations

Formalization of Sections 3 and 4.1 of Chaitanya Joshi, Paul T. Brown, and Stephen Joe,
*On approximating the shape of one dimensional functions* (`arXiv:1911.03045v1`), under standard
Lean axioms:

* **Closed Lobatto equidistant nodal interpolation (Section 3.1)**:
  `Papers.arxiv_1911_03045.lobattoEquidistantNodes`, Lebesgue-sum stability bound
  `Papers.arxiv_1911_03045.abs_nodalReconstruct_sub_le`, Cheney--Kincaid quantitative error bound
  `Papers.arxiv_1911_03045.abs_sub_lobattoReconstruct_marginalFun_le`, uniform convergence
  `Papers.arxiv_1911_03045.tendsto_lobattoReconstruct_marginalFun` (and constant-bound and
  iterated-limit specializations), plus unconditional regular-grid fiber convergence
  `Papers.arxiv_1911_03045.tendsto_regularGrid_pointwiseMean_marginalFun`.
* **Quasi-Monte Carlo partition-mean and cell-average interpolation convergence (Section 3.2)**:
  slice-discrepancy convergence `Papers.arxiv_1911_03045.tendsto_qmc_partitionMean`, small-bin
  limit `Papers.arxiv_1911_03045.tendsto_qmc_partitionMean_marginalFun`, and uniform polynomial
  interpolation convergence `Papers.arxiv_1911_03045.tendsto_qmc_partitionInterp_marginalFun`.
* **Monte Carlo strong-law convergence (Section 3.3)**:
  almost-sure partition-mean convergence under `ProbabilityTheory.uniformCubeSeqMeasure`
  (`Papers.arxiv_1911_03045.ae_tendsto_mc_partitionMean`,
  `Papers.arxiv_1911_03045.ae_tendsto_mc_partitionMean_marginalFun`) and almost-sure uniform
  interpolation convergence (`Papers.arxiv_1911_03045.ae_tendsto_mc_partitionInterp_marginalFun`).
* **Exponential distribution analytical verification (Section 4.1)**:
  `Papers.arxiv_1911_03045.expMarginal`, `Papers.arxiv_1911_03045.rescaledExpMarginal`, exact
  $n$-th derivative formula, uniform derivative bound on $[0, 1]$, asymptotic decay
  $(b \lambda)^{n+1} / (n - 1)^n \to 0$, and concrete interpolation convergence corollaries.
-/

@[expose] public section

open Filter MeasureTheory Set PaperLib
open scoped BigOperators ENNReal ProbabilityTheory Topology

namespace Papers.arxiv_1911_03045

/-! ### 1. Closed Lobatto Equidistant Nodal Interpolation (Section 3.1) -/

section LobattoInterpolation

/-- Closed Lobatto equidistant nodes $z_k = k / (n - 1)$ on $[0, 1]$ for `k : Fin n` ($n \ge 2$). -/
noncomputable def lobattoEquidistantNodes (n : ℕ) (k : Fin n) : ℝ :=
  (k.val : ℝ) / ((n - 1 : ℕ) : ℝ)

theorem lobattoEquidistantNodes_def (n : ℕ) :
    lobattoEquidistantNodes n = fun k : Fin n ↦ (k.val : ℝ) / ((n - 1 : ℕ) : ℝ) := rfl

@[simp, grind =]
theorem lobattoEquidistantNodes_apply (n : ℕ) (k : Fin n) :
    lobattoEquidistantNodes n k = (k.val : ℝ) / ((n - 1 : ℕ) : ℝ) := rfl

/-- For `1 ≤ M`, `lobattoEquidistantNodes (M + 1)` coincides with
`Quadrature.equidistantUnitNodes M`. -/
theorem lobattoEquidistantNodes_succ_eq_equidistantUnitNodes {M : ℕ} (hM : 1 ≤ M) :
    lobattoEquidistantNodes (M + 1) = Quadrature.equidistantUnitNodes M := by
  have hM0 : M ≠ 0 := Nat.one_le_iff_ne_zero.mp hM
  funext k
  simp [lobattoEquidistantNodes_apply, Quadrature.equidistantUnitNodes_apply, hM0]

/-- For `2 ≤ n`, `lobattoEquidistantNodes n` is strictly increasing. -/
theorem strictMono_lobattoEquidistantNodes {n : ℕ} (hn : 2 ≤ n) :
    StrictMono (lobattoEquidistantNodes n) := by
  have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  exact fun _ _ hij ↦ div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hn1

/-- For `2 ≤ n`, `lobattoEquidistantNodes n` is injective. -/
theorem injective_lobattoEquidistantNodes {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (lobattoEquidistantNodes n) :=
  (strictMono_lobattoEquidistantNodes hn).injective

/-- For `2 ≤ n`, every node of `lobattoEquidistantNodes n` belongs to $[0, 1]$. -/
theorem lobattoEquidistantNodes_mem_Icc {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    lobattoEquidistantNodes n k ∈ Set.Icc (0 : ℝ) 1 := by
  have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  refine ⟨div_nonneg (Nat.cast_nonneg _) hn1.le, (div_le_one hn1).mpr ?_⟩
  exact_mod_cast (show k.val ≤ n - 1 by omega)

/-- **Lebesgue-sum stability bound for nodal Lagrange reconstruction**: perturbing the nodal
values `u` to `v` changes `Lagrange.nodalReconstruct ξ · x` by at most
$(\sum_k |\ell_k(x)|) \sup_k |u_k - v_k|$. -/
theorem abs_nodalReconstruct_sub_le {M : ℕ} (ξ : Fin (M + 1) → ℝ)
    (u v : Fin (M + 1) → ℝ) (x : ℝ) :
    |Lagrange.nodalReconstruct ξ u x - Lagrange.nodalReconstruct ξ v x| ≤
      (∑ k : Fin (M + 1), |(Lagrange.basis Finset.univ ξ k).eval x|) *
        sSup (Set.range fun k ↦ |u k - v k|) := by
  have hdiff : Lagrange.nodalReconstruct ξ u x - Lagrange.nodalReconstruct ξ v x =
      ∑ k : Fin (M + 1), (Lagrange.basis Finset.univ ξ k).eval x * (u k - v k) := by
    simp only [Lagrange.nodalReconstruct_apply, smul_eq_mul, ← Finset.sum_sub_distrib, ← mul_sub]
  have hbdd : BddAbove (Set.range fun k : Fin (M + 1) ↦ |u k - v k|) :=
    (Set.finite_range _).bddAbove
  rw [hdiff]
  calc |∑ k : Fin (M + 1), (Lagrange.basis Finset.univ ξ k).eval x * (u k - v k)|
      ≤ ∑ k : Fin (M + 1), |(Lagrange.basis Finset.univ ξ k).eval x * (u k - v k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin (M + 1), |(Lagrange.basis Finset.univ ξ k).eval x| * |u k - v k| := by
        simp_rw [abs_mul]
    _ ≤ ∑ k : Fin (M + 1), |(Lagrange.basis Finset.univ ξ k).eval x| *
          sSup (Set.range fun r ↦ |u r - v r|) := by
        gcongr with k
        exact le_csSup hbdd ⟨k, rfl⟩
    _ = (∑ k : Fin (M + 1), |(Lagrange.basis Finset.univ ξ k).eval x|) *
          sSup (Set.range fun r ↦ |u r - v r|) := by
        rw [← Finset.sum_mul]

/-- On $[0, 1]$, the pointwise Lebesgue sum $\sum_k |\ell_k(x)|$ is bounded above by the Lebesgue
constant `Lagrange.lebesgueConstant 0 1 ξ`. -/
theorem sum_abs_basis_eval_le_lebesgueConstant {M : ℕ} (ξ : Fin (M + 1) → ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (∑ k : Fin (M + 1), |(Lagrange.basis Finset.univ ξ k).eval x|) ≤
      Lagrange.lebesgueConstant 0 1 ξ := by
  have hle := ContinuousMap.norm_coe_le_norm (Lagrange.lebesgueFunction 0 1 ξ) ⟨x, hx⟩
  rw [Real.norm_eq_abs, Lagrange.lebesgueFunction_apply,
    abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _), ← Lagrange.lebesgueConstant_def]
    at hle
  exact hle

/-- **Quantitative Cheney--Kincaid error estimate for Lobatto nodal reconstruction**: for $M \ge 1$
($n = M + 1$ equidistant nodes on $[0, 1]$), `ContDiffOn ℝ (M + 1) (marginalFun f j) (Set.Icc 0 1)`
with $(M + 1)$-st derivative bounded by `C (M + 1)`, and any point set `P`, the pointwise
reconstruction error at $x \in [0, 1]$ splits into the Lebesgue-amplified nodal sampling error plus
$C(n) / (4 n (n - 1)^n)$. -/
theorem abs_sub_lobattoReconstruct_marginalFun_le {ι : Type*} [Fintype ι] {s M : ℕ}
    (hM : 1 ≤ M) (P : ι → Fin s → ℝ) (f : (Fin s → ℝ) → ℝ) (j : Fin s) {C : ℕ → ℝ}
    (hdiff : ContDiffOn ℝ (M + 1) (marginalFun f j) (Set.Icc (0 : ℝ) 1))
    (hC : ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin (M + 1) (marginalFun f j) (Set.Icc (0 : ℝ) 1) ξ| ≤ C (M + 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |Lagrange.nodalReconstruct (lobattoEquidistantNodes (M + 1))
        (fun k ↦ pointwiseMean P f j (lobattoEquidistantNodes (M + 1) k)) x -
      marginalFun f j x| ≤
      Lagrange.lebesgueConstant 0 1 (lobattoEquidistantNodes (M + 1)) *
        sSup (Set.range fun k : Fin (M + 1) ↦
          |pointwiseMean P f j (lobattoEquidistantNodes (M + 1) k) -
            marginalFun f j (lobattoEquidistantNodes (M + 1) k)|) +
      C (M + 1) / (4 * ((M + 1 : ℕ) : ℝ) * (M : ℝ) ^ (M + 1)) := by
  let ξ := lobattoEquidistantNodes (M + 1)
  let u : Fin (M + 1) → ℝ := fun k ↦ pointwiseMean P f j (ξ k)
  let v : Fin (M + 1) → ℝ := fun k ↦ marginalFun f j (ξ k)
  have hsup_nn : 0 ≤ sSup (Set.range fun k : Fin (M + 1) ↦ |u k - v k|) :=
    (abs_nonneg _).trans (le_csSup (Set.finite_range _).bddAbove ⟨0, rfl⟩)
  have h1 : |Lagrange.nodalReconstruct ξ u x - Lagrange.nodalReconstruct ξ v x| ≤
      Lagrange.lebesgueConstant 0 1 ξ *
        sSup (Set.range fun k : Fin (M + 1) ↦ |u k - v k|) :=
    (abs_nodalReconstruct_sub_le ξ u v x).trans
      (mul_le_mul_of_nonneg_right (sum_abs_basis_eval_le_lebesgueConstant ξ hx) hsup_nn)
  have h2 : |Lagrange.nodalReconstruct ξ v x - marginalFun f j x| ≤
      C (M + 1) / (4 * ((M + 1 : ℕ) : ℝ) * (M : ℝ) ^ (M + 1)) := by
    rw [abs_sub_comm]
    have hrem := Lagrange.abs_sub_nodalReconstruct_equidistantUnitNodes_le hM hdiff hC hx
    rwa [← lobattoEquidistantNodes_succ_eq_equidistantUnitNodes hM] at hrem
  exact (abs_sub_le (Lagrange.nodalReconstruct ξ u x)
    (Lagrange.nodalReconstruct ξ v x) (marginalFun f j x)).trans (add_le_add h1 h2)

/-- Boundedness above of the uniform Lobatto reconstruction error image on $[0, 1]$. -/
theorem bddAbove_image_abs_sub_lobattoReconstruct {ι : Type*} [Fintype ι] {s M : ℕ}
    (P : ι → Fin s → ℝ) {f : (Fin s → ℝ) → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : Fin s → ℝ) 1)) (j : Fin s) :
    BddAbove ((fun x ↦ |Lagrange.nodalReconstruct (lobattoEquidistantNodes (M + 1))
      (fun k ↦ pointwiseMean P f j (lobattoEquidistantNodes (M + 1) k)) x -
      marginalFun f j x|) '' Set.Icc (0 : ℝ) 1) := by
  have hcont : ContinuousOn (fun x ↦ |Lagrange.nodalReconstruct (lobattoEquidistantNodes (M + 1))
      (fun k ↦ pointwiseMean P f j (lobattoEquidistantNodes (M + 1) k)) x -
      marginalFun f j x|) (Set.Icc (0 : ℝ) 1) :=
    ((Lagrange.contDiff_nodalReconstruct _ _ 0).continuous.continuousOn.sub
      (continuousOn_marginalFun j hf)).abs
  exact (isCompact_Icc.image_of_continuousOn hcont).bddAbove

private lemma tendsto_div_four_mul_succ_mul_pow {C : ℕ → ℝ} (hC0 : ∀ n, 1 ≤ n → 0 ≤ C n)
    (hC_lim : Filter.Tendsto (fun n : ℕ ↦ C n / ((n - 1 : ℕ) : ℝ) ^ n) Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun M : ℕ ↦ C (M + 1) / (4 * ((M + 1 : ℕ) : ℝ) * (M : ℝ) ^ (M + 1)))
      Filter.atTop (nhds 0) := by
  have hshift : Filter.Tendsto (fun M : ℕ ↦ C (M + 1) / (M : ℝ) ^ (M + 1)) Filter.atTop (nhds 0) :=
    (hC_lim.comp (Filter.tendsto_add_atTop_nat 1)).congr fun M ↦ by
      dsimp only [Function.comp_apply]; rw [Nat.add_sub_cancel]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hshift
    (Filter.Eventually.of_forall fun M ↦ div_nonneg (hC0 (M + 1) (Nat.succ_pos M)) (by positivity))
    ((Filter.eventually_ge_atTop 1).mono fun M hM1 ↦ ?_)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hMp1 : (1 : ℝ) ≤ 4 * ((M + 1 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos M
    linarith
  have hden : (M : ℝ) ^ (M + 1) ≤ 4 * ((M + 1 : ℕ) : ℝ) * (M : ℝ) ^ (M + 1) := by
    nlinarith [show (0 : ℝ) < (M : ℝ) ^ (M + 1) by positivity]
  exact div_le_div_of_nonneg_left (hC0 (M + 1) (Nat.succ_pos M)) (by positivity) hden

private lemma tendsto_const_div_sub_one_pow (C₀ : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ C₀ / ((n - 1 : ℕ) : ℝ) ^ n) Filter.atTop (nhds 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hgeom : Filter.Tendsto (fun n : ℕ ↦ |C₀| * (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).const_mul |C₀|
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgeom
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((Filter.eventually_ge_atTop 3).mono fun n hn3 ↦ ?_)
  rw [sub_zero, Real.norm_eq_abs, abs_div]
  have hpow : (2 : ℝ) ^ n ≤ ((n - 1 : ℕ) : ℝ) ^ n :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : 2 ≤ n - 1)) n
  rw [abs_of_pos (lt_of_lt_of_le (by positivity) hpow), one_div_pow, mul_one_div]
  exact div_le_div_of_nonneg_left (abs_nonneg C₀) (by positivity) hpow

/-- **Theorem 3.1 (joint sequence limit)**: for $f$ continuous on $[0, 1]^s$ with
$C^\infty$ $j$-th marginal $f_j$ satisfying $|f_j^{(n)}(\xi)| \le C_n$ and
$C_n / (n - 1)^n \to 0$, if the Lebesgue-weighted nodal sampling error along `P r` vanishes as
$r \to \infty$ while $M_r \to \infty$, then the degree-$M_r$ Lobatto interpolant converges
uniformly to $f_j$ on $[0, 1]$. -/
theorem tendsto_lobattoReconstruct_marginalFun {ι : ℕ → Type*} [∀ r, Fintype (ι r)]
    {s : ℕ} {P : ∀ r, ι r → Fin s → ℝ} {M : ℕ → ℕ} {f : (Fin s → ℝ) → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : Fin s → ℝ) 1)) (j : Fin s) {C : ℕ → ℝ}
    (hdiff : ContDiffOn ℝ ⊤ (marginalFun f j) (Set.Icc (0 : ℝ) 1))
    (hC : ∀ n, 1 ≤ n → ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin n (marginalFun f j) (Set.Icc (0 : ℝ) 1) ξ| ≤ C n)
    (hC_lim : Filter.Tendsto (fun n : ℕ ↦ C n / ((n - 1 : ℕ) : ℝ) ^ n) Filter.atTop (nhds 0))
    (hM_lim : Filter.Tendsto M Filter.atTop Filter.atTop)
    (hnode_lim : Filter.Tendsto (fun r : ℕ ↦
      Lagrange.lebesgueConstant 0 1 (lobattoEquidistantNodes (M r + 1)) *
        sSup (Set.range fun k : Fin (M r + 1) ↦
          |pointwiseMean (P r) f j (lobattoEquidistantNodes (M r + 1) k) -
            marginalFun f j (lobattoEquidistantNodes (M r + 1) k)|))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun r : ℕ ↦ sSup ((fun x ↦
      |Lagrange.nodalReconstruct (lobattoEquidistantNodes (M r + 1))
        (fun k ↦ pointwiseMean (P r) f j (lobattoEquidistantNodes (M r + 1) k)) x -
        marginalFun f j x|) '' Set.Icc (0 : ℝ) 1))
      Filter.atTop (nhds 0) := by
  have hC0 : ∀ n, 1 ≤ n → 0 ≤ C n := fun n hn ↦
    (abs_nonneg _).trans (hC n hn 0 ⟨le_rfl, zero_le_one⟩)
  have hrem_lim : Filter.Tendsto (fun r : ℕ ↦
      C (M r + 1) / (4 * ((M r + 1 : ℕ) : ℝ) * (M r : ℝ) ^ (M r + 1))) Filter.atTop (nhds 0) :=
    (tendsto_div_four_mul_succ_mul_pow hC0 hC_lim).comp hM_lim
  have htot_lim : Filter.Tendsto (fun r : ℕ ↦
      Lagrange.lebesgueConstant 0 1 (lobattoEquidistantNodes (M r + 1)) *
        sSup (Set.range fun k : Fin (M r + 1) ↦
          |pointwiseMean (P r) f j (lobattoEquidistantNodes (M r + 1) k) -
            marginalFun f j (lobattoEquidistantNodes (M r + 1) k)|) +
      C (M r + 1) / (4 * ((M r + 1 : ℕ) : ℝ) * (M r : ℝ) ^ (M r + 1))) Filter.atTop (nhds 0) := by
    simpa only [add_zero] using hnode_lim.add hrem_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htot_lim
    (Filter.Eventually.of_forall fun r ↦ (abs_nonneg _).trans
      (le_csSup (bddAbove_image_abs_sub_lobattoReconstruct (P r) hf j)
        ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩))
    ((hM_lim.eventually (Filter.eventually_ge_atTop 1)).mono fun r hMr ↦ ?_)
  refine csSup_le ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact abs_sub_lobattoReconstruct_marginalFun_le hMr (P r) f j (hdiff.of_le le_top)
    (fun ξ hξ ↦ hC (M r + 1) (Nat.succ_pos _) ξ hξ) hx

/-- **Constant-bound specialization of Theorem 3.1**: when all derivatives of $f_j$ on $[0, 1]$
are bounded by a single constant $C_0$, the growth hypothesis holds automatically. -/
theorem tendsto_lobattoReconstruct_marginalFun_of_const_bound {ι : ℕ → Type*} [∀ r, Fintype (ι r)]
    {s : ℕ} {P : ∀ r, ι r → Fin s → ℝ} {M : ℕ → ℕ} {f : (Fin s → ℝ) → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : Fin s → ℝ) 1)) (j : Fin s) {C₀ : ℝ}
    (hdiff : ContDiffOn ℝ ⊤ (marginalFun f j) (Set.Icc (0 : ℝ) 1))
    (hC₀ : ∀ n, 1 ≤ n → ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin n (marginalFun f j) (Set.Icc (0 : ℝ) 1) ξ| ≤ C₀)
    (hM_lim : Filter.Tendsto M Filter.atTop Filter.atTop)
    (hnode_lim : Filter.Tendsto (fun r : ℕ ↦
      Lagrange.lebesgueConstant 0 1 (lobattoEquidistantNodes (M r + 1)) *
        sSup (Set.range fun k : Fin (M r + 1) ↦
          |pointwiseMean (P r) f j (lobattoEquidistantNodes (M r + 1) k) -
            marginalFun f j (lobattoEquidistantNodes (M r + 1) k)|))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun r : ℕ ↦ sSup ((fun x ↦
      |Lagrange.nodalReconstruct (lobattoEquidistantNodes (M r + 1))
        (fun k ↦ pointwiseMean (P r) f j (lobattoEquidistantNodes (M r + 1) k)) x -
        marginalFun f j x|) '' Set.Icc (0 : ℝ) 1))
      Filter.atTop (nhds 0) :=
  tendsto_lobattoReconstruct_marginalFun hf j hdiff (C := fun _ ↦ C₀)
    (fun n hn ξ hξ ↦ hC₀ n hn ξ hξ) (tendsto_const_div_sub_one_pow C₀) hM_lim hnode_lim

/-- **Iterated-limit form of Theorem 3.1**: for each fixed $M \ge 1$, if
`pointwiseMean (P M m) f j z_k → marginalFun f j z_k` as $m \to \infty$ at every node $z_k$, then
the uniform reconstruction error converges as $m \to \infty$ to a bound vanishing as $M \to \infty$:
$\lim_{M \to \infty} \lim_{m \to \infty} \sup_{x \in [0, 1]} |\hat{f}_{j, M, m}(x) - f_j(x)| = 0$.
-/
theorem tendsto_lobattoReconstruct_marginalFun_iterated {ι : ℕ → ℕ → Type*}
    [∀ M m, Fintype (ι M m)] {s : ℕ} {P : ∀ M m, ι M m → Fin s → ℝ} {f : (Fin s → ℝ) → ℝ}
    (j : Fin s) {C : ℕ → ℝ}
    (hdiff : ContDiffOn ℝ ⊤ (marginalFun f j) (Set.Icc (0 : ℝ) 1))
    (hC : ∀ n, 1 ≤ n → ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin n (marginalFun f j) (Set.Icc (0 : ℝ) 1) ξ| ≤ C n)
    (hC_lim : Filter.Tendsto (fun n : ℕ ↦ C n / ((n - 1 : ℕ) : ℝ) ^ n) Filter.atTop (nhds 0))
    (hlim_m : ∀ (M : ℕ) (k : Fin (M + 1)), Filter.Tendsto
      (fun m : ℕ ↦ pointwiseMean (P M m) f j (lobattoEquidistantNodes (M + 1) k))
      Filter.atTop (nhds (marginalFun f j (lobattoEquidistantNodes (M + 1) k)))) :
    (∀ M : ℕ, 1 ≤ M → ∀ᶠ m in Filter.atTop,
      sSup ((fun x ↦ |Lagrange.nodalReconstruct (lobattoEquidistantNodes (M + 1))
        (fun k ↦ pointwiseMean (P M m) f j (lobattoEquidistantNodes (M + 1) k)) x -
        marginalFun f j x|) '' Set.Icc (0 : ℝ) 1) <
        C (M + 1) / (4 * ((M + 1 : ℕ) : ℝ) * (M : ℝ) ^ (M + 1)) + 1 / ((M + 1 : ℕ) : ℝ)) ∧
    Filter.Tendsto (fun M : ℕ ↦
      C (M + 1) / (4 * ((M + 1 : ℕ) : ℝ) * (M : ℝ) ^ (M + 1)) + 1 / ((M + 1 : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
  have hC0 : ∀ n, 1 ≤ n → 0 ≤ C n := fun n hn ↦
    (abs_nonneg _).trans (hC n hn 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨fun M hM ↦ ?_, ?_⟩
  · let Λ : ℝ := Lagrange.lebesgueConstant 0 1 (lobattoEquidistantNodes (M + 1))
    have hΛ_pos : 0 < Λ + 1 := by
      linarith [Lagrange.lebesgueConstant_nonneg 0 1 (lobattoEquidistantNodes (M + 1))]
    have hMp1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos M)
    let δ : ℝ := (1 / ((M + 1 : ℕ) : ℝ)) / (Λ + 1)
    have hδ : 0 < δ := div_pos (one_div_pos.mpr hMp1_pos) hΛ_pos
    have hall : ∀ᶠ m in Filter.atTop, ∀ k : Fin (M + 1),
        |pointwiseMean (P M m) f j (lobattoEquidistantNodes (M + 1) k) -
          marginalFun f j (lobattoEquidistantNodes (M + 1) k)| < δ := by
      rw [Filter.eventually_all]
      intro k
      have hk := Metric.tendsto_nhds.mp (hlim_m M k) δ hδ
      exact hk.mono fun m hm ↦ by simpa [Real.dist_eq] using hm
    refine hall.mono fun m hm ↦ ?_
    have hsup_lt : sSup (Set.range fun k : Fin (M + 1) ↦
        |pointwiseMean (P M m) f j (lobattoEquidistantNodes (M + 1) k) -
          marginalFun f j (lobattoEquidistantNodes (M + 1) k)|) ≤ δ :=
      csSup_le (Set.range_nonempty _) (by rintro _ ⟨k, rfl⟩; exact (hm k).le)
    have hΛ_le : Λ * sSup (Set.range fun k : Fin (M + 1) ↦
        |pointwiseMean (P M m) f j (lobattoEquidistantNodes (M + 1) k) -
          marginalFun f j (lobattoEquidistantNodes (M + 1) k)|) < 1 / ((M + 1 : ℕ) : ℝ) := by
      have h1 : Λ * sSup (Set.range fun k : Fin (M + 1) ↦
          |pointwiseMean (P M m) f j (lobattoEquidistantNodes (M + 1) k) -
            marginalFun f j (lobattoEquidistantNodes (M + 1) k)|) ≤ Λ * δ :=
        mul_le_mul_of_nonneg_left hsup_lt
          (Lagrange.lebesgueConstant_nonneg 0 1 (lobattoEquidistantNodes (M + 1)))
      have h2 : Λ * δ < (Λ + 1) * δ := mul_lt_mul_of_pos_right (by linarith) hδ
      have h3 : (Λ + 1) * δ = 1 / ((M + 1 : ℕ) : ℝ) := by
        dsimp only [δ]; field_simp [hΛ_pos.ne']
      linarith
    have hcsup_le : sSup ((fun x ↦ |Lagrange.nodalReconstruct (lobattoEquidistantNodes (M + 1))
        (fun k ↦ pointwiseMean (P M m) f j (lobattoEquidistantNodes (M + 1) k)) x -
        marginalFun f j x|) '' Set.Icc (0 : ℝ) 1) ≤
        Λ * sSup (Set.range fun k : Fin (M + 1) ↦
          |pointwiseMean (P M m) f j (lobattoEquidistantNodes (M + 1) k) -
            marginalFun f j (lobattoEquidistantNodes (M + 1) k)|) +
          C (M + 1) / (4 * ((M + 1 : ℕ) : ℝ) * (M : ℝ) ^ (M + 1)) := by
      refine csSup_le ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      exact abs_sub_lobattoReconstruct_marginalFun_le hM (P M m) f j (hdiff.of_le le_top)
        (fun ξ hξ ↦ hC (M + 1) (Nat.succ_pos _) ξ hξ) hx
    linarith
  · have hinv : Filter.Tendsto (fun M : ℕ ↦ 1 / ((M + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
    simpa only [add_zero] using (tendsto_div_four_mul_succ_mul_pow hC0 hC_lim).add hinv

/-- **Unconditional regular-grid fiber convergence**: for any continuous $f$ on $[0, 1]^s$ and
any rational Lobatto node $z_0 = k_0 / (n_0 - 1)$ ($n_0 \ge 2$, $k_0 : \mathrm{Fin}\,n_0$),
refining the $s$-dimensional regular grid with resolution $n_m = m (n_0 - 1) + 1$ ($m \ge 1$) yields
$\hat{f}_j(z_0) \to f_j(z_0)$ as $m \to \infty$. -/
theorem tendsto_regularGrid_pointwiseMean_marginalFun {s n₀ : ℕ} (hn₀ : 2 ≤ n₀)
    {f : (Fin s → ℝ) → ℝ} (hf : ContinuousOn f (Set.Icc (0 : Fin s → ℝ) 1))
    (j : Fin s) (k₀ : Fin n₀) :
    Filter.Tendsto
      (fun m : ℕ ↦ pointwiseMean (Quadrature.regularCubeGrid s (m * (n₀ - 1) + 1)) f j
        (lobattoEquidistantNodes n₀ k₀))
      Filter.atTop (nhds (marginalFun f j (lobattoEquidistantNodes n₀ k₀))) := by
  classical
  let z₀ : ℝ := lobattoEquidistantNodes n₀ k₀
  let g : (Fin (s - 1) → ℝ) → ℝ := fun u ↦ f (insertCoord j z₀ u)
  have hz₀_mem : z₀ ∈ Set.Icc (0 : ℝ) 1 := lobattoEquidistantNodes_mem_Icc hn₀ k₀
  have hg_cont : ContinuousOn g (Set.Icc (0 : Fin (s - 1) → ℝ) 1) :=
    hf.comp ((continuous_insertCoord j).comp (continuous_const.prodMk continuous_id)).continuousOn
      fun u hu ↦ insertCoord_mem_Icc j hz₀_mem hu
  let n : ℕ → ℕ := fun m ↦ m * (n₀ - 1) + 1
  have hn_tendsto : Filter.Tendsto n Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun m hm ↦ ?_⟩
    have hn₀1 : 1 ≤ n₀ - 1 := by omega
    dsimp only [n]
    nlinarith
  have hdisc : Filter.Tendsto (fun m : ℕ ↦
      NumberTheory.Discrepancy.linfStarDiscrepancy
        (Quadrature.regularCubeGridFin (s - 1) (n m)) / (((n m) ^ (s - 1) : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
    have hst := (Quadrature.tendsto_starDiscrepancy_regularCubeGridFin_zero (s - 1)).comp hn_tendsto
    exact hst.congr fun m ↦ by
      dsimp only [Function.comp_apply]
      rw [NumberTheory.Discrepancy.starDiscrepancy_def]
  have hquad := Quadrature.tendsto_equalWeightRule_Icc_of_tendsto_linfStarDiscrepancy
    (N := fun m ↦ (n m) ^ (s - 1)) (P := fun m ↦ Quadrature.regularCubeGridFin (s - 1) (n m))
    hg_cont (Filter.Eventually.of_forall fun m ↦ Nat.one_le_pow _ _ (Nat.succ_pos _))
    (Filter.Eventually.of_forall fun m i ↦ Quadrature.regularCubeGridFin_mem_Icc (s - 1) (n m) i)
    hdisc
  rw [← marginalFun_def f j z₀] at hquad
  refine hquad.congr' ((Filter.eventually_ge_atTop 1).mono fun m hm1 ↦ ?_)
  have hnm2 : 2 ≤ n m := by
    have : 1 ≤ n₀ - 1 := by omega
    dsimp [n]; nlinarith
  let km : Fin (n m) := ⟨m * k₀.val, by
    have hk_lt : k₀.val ≤ n₀ - 1 := by omega
    dsimp [n]; nlinarith⟩
  have hzk : ((km.val : ℝ) / ((n m - 1 : ℕ) : ℝ)) = z₀ := by
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show n m - 1 = m * (n₀ - 1) by dsimp [n]]
    dsimp [km, z₀, lobattoEquidistantNodes]
    push_cast
    field_simp [hm_ne]
  have hmult := (regularGrid_card_and_multiplicity hnm2 j km f).2.2.2
  rw [hzk] at hmult
  rw [Quadrature.regularCubeGridFin_def]
  simp only [Quadrature.equalWeightRule_def, Function.comp_apply, Fintype.card_fin,
    Fintype.card_fun] at hmult ⊢
  rw [Equiv.sum_comp _ (fun x ↦ g (Quadrature.regularCubeGrid (s - 1) (n m) x))]
  exact hmult.symm

end LobattoInterpolation

/-! ### 2. Quasi-Monte Carlo Partition-Mean Convergence (Section 3.2) -/

section QmcPartitionConvergence

/-- Quantitative indicator-sum discrepancy between the coordinate half-open bin `P i j ∈ [z, z + h)`
and the `s`-dimensional slice box `sliceBox j z (z + h)` for point configurations in $[0, 1]^s$. -/
theorem abs_sum_bin_sub_sum_indicator_sliceBox_le {N s : ℕ} (hN : 1 ≤ N)
    {P : Fin N → Fin s → ℝ} (hP : ∀ i, P i ∈ Set.Icc (0 : Fin s → ℝ) 1)
    {f : (Fin s → ℝ) → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x ∈ Set.Icc (0 : Fin s → ℝ) 1, |f x| ≤ B) (j : Fin s) (z h : ℝ)
    [DecidablePred (fun i : Fin N ↦ P i j ∈ Set.Ico z (z + h))] :
    |(∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ P i j ∈ Set.Ico z (z + h)), f (P i)) / (N : ℝ) -
      (∑ i : Fin N, (sliceBox j z (z + h)).indicator f (P i)) / (N : ℝ)| ≤
      B * NumberTheory.Discrepancy.starDiscrepancy P := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let binF := Finset.univ.filter (fun i : Fin N ↦ P i j ∈ Set.Ico z (z + h))
  let inF := Finset.univ.filter (fun i : Fin N ↦ P i ∈ sliceBox j z (z + h))
  let bdF := Finset.univ.filter (fun i : Fin N ↦ P i j ∈ Set.Ico z (z + h) ∧
    P i ∉ sliceBox j z (z + h))
  have hsplit : binF = inF ∪ bdF := by
    ext i
    simp only [binF, inF, bdF, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    refine ⟨fun hj ↦ ?_, ?_⟩
    · by_cases hs : P i ∈ sliceBox j z (z + h)
      · exact Or.inl hs
      · exact Or.inr ⟨hj, hs⟩
    · rintro (hs | ⟨hj, _⟩)
      · exact (mem_sliceBox.mp hs).1
      · exact hj
  have hdisj : Disjoint inF bdF := Finset.disjoint_left.mpr fun i hi1 hi2 ↦
    (Finset.mem_filter.mp hi2).2.2 (Finset.mem_filter.mp hi1).2
  have hin_eq : (∑ i ∈ inF, f (P i)) = ∑ i : Fin N, (sliceBox j z (z + h)).indicator f (P i) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hs : P i ∈ sliceBox j z (z + h)
    · rw [ite_eq_left hs, Set.indicator_of_mem hs]
    · rw [ite_eq_right hs, Set.indicator_of_notMem hs]
  have hsum_diff : (∑ i ∈ binF, f (P i)) -
      (∑ i : Fin N, (sliceBox j z (z + h)).indicator f (P i)) = ∑ i ∈ bdF, f (P i) := by
    rw [hsplit, Finset.sum_union hdisj, hin_eq, add_sub_cancel_left]
  have hbd_card : (bdF.card : ℝ) ≤ (N : ℝ) * NumberTheory.Discrepancy.starDiscrepancy P :=
    (card_filter_mem_Ico_notMem_sliceBox_le P j z (z + h)).1.trans
      (card_filter_mem_Ico_notMem_sliceBox_le P j z (z + h)).2
  rw [← sub_div, hsum_diff, abs_div, abs_of_pos hNpos]
  calc |∑ i ∈ bdF, f (P i)| / (N : ℝ)
      ≤ (∑ i ∈ bdF, |f (P i)|) / (N : ℝ) :=
        div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hNpos.le
    _ ≤ (∑ _ ∈ bdF, B) / (N : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ hB (P i) (hP i)) hNpos.le
    _ = ((bdF.card : ℝ) * B) / (N : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((N : ℝ) * NumberTheory.Discrepancy.starDiscrepancy P) * B) / (N : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbd_card hB0) hNpos.le
    _ = B * NumberTheory.Discrepancy.starDiscrepancy P := by field_simp [hNpos.ne']

/-- Quantitative discrepancy bound for the empirical bin frequency `binCount / N` on $[0, 1]^s$. -/
theorem abs_bin_freq_sub_le_starDiscrepancy {N s : ℕ} (hN : 1 ≤ N)
    {P : Fin N → Fin s → ℝ} (j : Fin s) {z h : ℝ} (hz : 0 ≤ z) (hh : 0 ≤ h) (hzh : z + h ≤ 1)
    [DecidablePred (fun i : Fin N ↦ P i j ∈ Set.Ico z (z + h))] :
    |((Finset.univ.filter (fun i : Fin N ↦ P i j ∈ Set.Ico z (z + h))).card : ℝ) / (N : ℝ) - h| ≤
      ((2 : ℝ) ^ s + 1) * NumberTheory.Discrepancy.starDiscrepancy P := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let binF := Finset.univ.filter (fun i : Fin N ↦ P i j ∈ Set.Ico z (z + h))
  let inF := Finset.univ.filter (fun i : Fin N ↦ P i ∈ sliceBox j z (z + h))
  let bdF := Finset.univ.filter (fun i : Fin N ↦ P i j ∈ Set.Ico z (z + h) ∧
    P i ∉ sliceBox j z (z + h))
  have hsplit : binF = inF ∪ bdF := by
    ext i
    simp only [binF, inF, bdF, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    refine ⟨fun hj ↦ ?_, ?_⟩
    · by_cases hs : P i ∈ sliceBox j z (z + h)
      · exact Or.inl hs
      · exact Or.inr ⟨hj, hs⟩
    · rintro (hs | ⟨hj, _⟩)
      · exact (mem_sliceBox.mp hs).1
      · exact hj
  have hdisj : Disjoint inF bdF := Finset.disjoint_left.mpr fun i hi1 hi2 ↦
    (Finset.mem_filter.mp hi2).2.2 (Finset.mem_filter.mp hi1).2
  have hcard_eq : (binF.card : ℝ) =
      (NumberTheory.Discrepancy.pointCount P (sliceBox j z (z + h)) : ℝ) + (bdF.card : ℝ) := by
    have hnat : binF.card =
        NumberTheory.Discrepancy.pointCount P (sliceBox j z (z + h)) + bdF.card := by
      rw [hsplit, Finset.card_union_of_disjoint hdisj,
        NumberTheory.Discrepancy.pointCount_eq_card_filter]
    exact_mod_cast hnat
  have hu_mem : Function.update (0 : Fin s → ℝ) j z ∈ Set.Icc (0 : Fin s → ℝ) 1 := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · by_cases hij : i = j
      · subst hij; simpa using hz
      · simp [hij]
    · by_cases hij : i = j
      · subst hij; simp; linarith
      · simp [hij]
  have hv_mem : Function.update (1 : Fin s → ℝ) j (z + h) ∈ Set.Icc (0 : Fin s → ℝ) 1 := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · by_cases hij : i = j
      · subst hij; simp; linarith
      · simp [hij]
    · by_cases hij : i = j
      · subst hij; simpa using hzh
      · simp [hij]
  have huv_le : ∀ i : Fin s, Function.update (0 : Fin s → ℝ) j z i ≤
      Function.update (1 : Fin s → ℝ) j (z + h) i := fun i ↦ by
    by_cases hij : i = j
    · subst hij; simp [hh]
    · simp [hij]
  have hloc : |NumberTheory.Discrepancy.localDiscrepancy P (sliceBox j z (z + h))| ≤
      (2 : ℝ) ^ s * ((N : ℝ) * NumberTheory.Discrepancy.starDiscrepancy P) := by
    have h1 := NumberTheory.Discrepancy.abs_localDiscrepancy_le_linfExtremeDiscrepancy P
      hu_mem hv_mem huv_le
    have h2 := NumberTheory.Discrepancy.linfExtremeDiscrepancy_le_two_pow_mul_star P
    rw [NumberTheory.Discrepancy.starDiscrepancy_def, mul_div_cancel₀ _ hNpos.ne']
    exact h1.trans h2
  have hloc_eq : NumberTheory.Discrepancy.localDiscrepancy P (sliceBox j z (z + h)) =
      (NumberTheory.Discrepancy.pointCount P (sliceBox j z (z + h)) : ℝ) - (N : ℝ) * h := by
    rw [NumberTheory.Discrepancy.localDiscrepancy_def,
      volume_real_sliceBox j (by linarith : z ≤ z + h), add_sub_cancel_left]
  have hbd_card : (bdF.card : ℝ) ≤ (N : ℝ) * NumberTheory.Discrepancy.starDiscrepancy P :=
    (card_filter_mem_Ico_notMem_sliceBox_le P j z (z + h)).1.trans
      (card_filter_mem_Ico_notMem_sliceBox_le P j z (z + h)).2
  have hdiff : (binF.card : ℝ) / (N : ℝ) - h =
      (NumberTheory.Discrepancy.localDiscrepancy P (sliceBox j z (z + h)) + (bdF.card : ℝ)) /
        (N : ℝ) := by
    rw [hcard_eq, hloc_eq]; field_simp [hNpos.ne']; ring
  rw [hdiff, abs_div, abs_of_pos hNpos]
  calc |NumberTheory.Discrepancy.localDiscrepancy P (sliceBox j z (z + h)) + (bdF.card : ℝ)| /
        (N : ℝ)
      ≤ (|NumberTheory.Discrepancy.localDiscrepancy P (sliceBox j z (z + h))| +
          |(bdF.card : ℝ)|) / (N : ℝ) :=
        div_le_div_of_nonneg_right (abs_add_le _ _) hNpos.le
    _ ≤ ((2 : ℝ) ^ s * ((N : ℝ) * NumberTheory.Discrepancy.starDiscrepancy P) +
          (N : ℝ) * NumberTheory.Discrepancy.starDiscrepancy P) / (N : ℝ) := by
        rw [abs_of_nonneg (Nat.cast_nonneg bdF.card : (0 : ℝ) ≤ (bdF.card : ℝ))]
        exact div_le_div_of_nonneg_right (add_le_add hloc hbd_card) hNpos.le
    _ = ((2 : ℝ) ^ s + 1) * NumberTheory.Discrepancy.starDiscrepancy P := by
        field_simp [hNpos.ne']

/-- **QMC slice-integral convergence for `partitionMean`**: for any continuous $f$ on $[0, 1]^s$,
$z \in [0, 1)$, and $h \in (0, 1 - z]$, if a sequence of QMC point sets `(P r)` in $[0, 1]^s$ has
$N_r \ge 1$ eventually and `starDiscrepancy (P r) → 0`, then `partitionMean (P r) f j z (z + h)`
converges to $h^{-1} \int_z^{z+h} f_j(t)\,\mathrm{d}t$. -/
theorem tendsto_qmc_partitionMean {ι : ℕ → Type*} [∀ r, Fintype (ι r)]
    {s : ℕ} {P : ∀ r, ι r → Fin s → ℝ} {f : (Fin s → ℝ) → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : Fin s → ℝ) 1)) (j : Fin s)
    {z h : ℝ} (hz : z ∈ Set.Ico (0 : ℝ) 1) (hh : h ∈ Set.Ioc (0 : ℝ) (1 - z))
    (hN : ∀ᶠ r in Filter.atTop, 1 ≤ Fintype.card (ι r))
    (hmem : ∀ᶠ r in Filter.atTop, ∀ i, P r i ∈ Set.Icc (0 : Fin s → ℝ) 1)
    (hdisc : Filter.Tendsto (fun r : ℕ ↦
      NumberTheory.Discrepancy.starDiscrepancy
        (P r ∘ (Fintype.equivFin (ι r)).symm)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun r : ℕ ↦ partitionMean (P r) f j z (z + h))
      Filter.atTop (nhds (h⁻¹ * ∫ t in z..(z + h), marginalFun f j t)) := by
  classical
  let N : ℕ → ℕ := fun r ↦ Fintype.card (ι r)
  let Q : ∀ r, Fin (N r) → Fin s → ℝ := fun r ↦ P r ∘ (Fintype.equivFin (ι r)).symm
  have hpart_eq : ∀ r, partitionMean (P r) f j z (z + h) = partitionMean (Q r) f j z (z + h) :=
    fun r ↦ (partitionMean_comp_equiv (P r) f j z (z + h) (Fintype.equivFin (ι r)).symm).symm
  simp_rw [hpart_eq]
  have hzh1 : z + h ≤ 1 := by linarith [hh.2]
  have hu_mem : Function.update (0 : Fin s → ℝ) j z ∈ Set.Icc (0 : Fin s → ℝ) 1 := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · by_cases hij : i = j
      · subst hij; simpa using hz.1
      · simp [hij]
    · by_cases hij : i = j
      · subst hij; simpa using hz.2.le
      · simp [hij]
  have hv_mem : Function.update (1 : Fin s → ℝ) j (z + h) ∈ Set.Icc (0 : Fin s → ℝ) 1 := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · by_cases hij : i = j
      · subst hij; simp; linarith [hz.1, hh.1]
      · simp [hij]
    · by_cases hij : i = j
      · subst hij; simpa using hzh1
      · simp [hij]
  have huv_le : ∀ i : Fin s, Function.update (0 : Fin s → ℝ) j z i ≤
      Function.update (1 : Fin s → ℝ) j (z + h) i := fun i ↦ by
    by_cases hij : i = j
    · subst hij; simp [hh.1.le]
    · simp [hij]
  have hdisc_div : Filter.Tendsto (fun r : ℕ ↦
      NumberTheory.Discrepancy.linfStarDiscrepancy (Q r) / (N r : ℝ)) Filter.atTop (nhds 0) :=
    hdisc.congr fun r ↦ NumberTheory.Discrepancy.starDiscrepancy_def (Q r)
  have hbox_lim : Filter.Tendsto (fun r : ℕ ↦
      (∑ i : Fin (N r), (sliceBox j z (z + h)).indicator f (Q r i)) / (N r : ℝ))
      Filter.atTop (nhds (∫ t in z..(z + h), marginalFun f j t)) := by
    have h0 := Quadrature.tendsto_indicator_axisBox_sum_div_of_tendsto_linfStarDiscrepancy
      hu_mem hv_mem huv_le hf hN hdisc_div
    rw [← sliceBox_def,
      integral_sliceBox_eq_intervalIntegral_marginalFun j hz.1 (by linarith [hh.1]) hzh1
        hf.integrableOn_Icc] at h0
    exact h0
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, fun _ ↦ zero_le_one⟩)
  have hnum_diff : Filter.Tendsto (fun r : ℕ ↦
      (∑ i ∈ Finset.univ.filter (fun i : Fin (N r) ↦ Q r i j ∈ Set.Ico z (z + h)),
        f (Q r i)) / (N r : ℝ) -
      (∑ i : Fin (N r), (sliceBox j z (z + h)).indicator f (Q r i)) / (N r : ℝ))
      Filter.atTop (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hdisc.const_mul B)
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((hN.and hmem).mono fun r ⟨hNr, hmQ⟩ ↦ ?_)
    rw [sub_zero, Real.norm_eq_abs]
    exact abs_sum_bin_sub_sum_indicator_sliceBox_le hNr (fun i ↦ hmQ _) hB0
      (fun x hx ↦ by simpa [Real.norm_eq_abs] using hB x hx) j z h
  have hnum_lim : Filter.Tendsto (fun r : ℕ ↦
      (∑ i ∈ Finset.univ.filter (fun i : Fin (N r) ↦ Q r i j ∈ Set.Ico z (z + h)),
        f (Q r i)) / (N r : ℝ))
      Filter.atTop (nhds (∫ t in z..(z + h), marginalFun f j t)) := by
    have hsum := hnum_diff.add hbox_lim
    simp only [sub_add_cancel, zero_add] at hsum
    exact hsum
  have hfreq_lim : Filter.Tendsto (fun r : ℕ ↦
      ((Finset.univ.filter (fun i : Fin (N r) ↦ Q r i j ∈ Set.Ico z (z + h))).card : ℝ) /
        (N r : ℝ)) Filter.atTop (nhds h) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hdisc.const_mul ((2 : ℝ) ^ s + 1))
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hN.mono fun r hNr ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_bin_freq_sub_le_starDiscrepancy hNr j hz.1 hh.1.le hzh1
  have hprod := (hfreq_lim.inv₀ hh.1.ne').mul hnum_lim
  refine hprod.congr' ((hN.and (Metric.tendsto_nhds.mp hfreq_lim (h / 2) (half_pos hh.1))).mono
    fun r ⟨hNr, hfr⟩ ↦ ?_)
  have hNr_ne : (N r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hNr)
  have hfr_pos : 0 < ((Finset.univ.filter
      (fun i : Fin (N r) ↦ Q r i j ∈ Set.Ico z (z + h))).card : ℝ) / (N r : ℝ) := by
    have := (abs_lt.mp (Real.dist_eq _ _ ▸ hfr)).1; linarith [hh.1]
  have hcard_ne : ((Finset.univ.filter
      (fun i : Fin (N r) ↦ Q r i j ∈ Set.Ico z (z + h))).card : ℝ) ≠ 0 := by
    intro hc0; rw [hc0, zero_div] at hfr_pos; exact lt_irrefl 0 hfr_pos
  dsimp only
  rw [partitionMean_eq_div_filter]
  field_simp [hNr_ne, hcard_ne]

/-- **Theorem 3.2**: as $r \to \infty$ (vanishing star discrepancy) and then
$h \to 0^+$, `partitionMean` converges to $f_j(z)$ for every $z \in [0, 1)$. -/
theorem tendsto_qmc_partitionMean_marginalFun {ι : ℕ → Type*} [∀ r, Fintype (ι r)]
    {s : ℕ} {P : ∀ r, ι r → Fin s → ℝ} {f : (Fin s → ℝ) → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : Fin s → ℝ) 1)) (j : Fin s)
    {z : ℝ} (hz : z ∈ Set.Ico (0 : ℝ) 1)
    (hN : ∀ᶠ r in Filter.atTop, 1 ≤ Fintype.card (ι r))
    (hmem : ∀ᶠ r in Filter.atTop, ∀ i, P r i ∈ Set.Icc (0 : Fin s → ℝ) 1)
    (hdisc : Filter.Tendsto (fun r : ℕ ↦
      NumberTheory.Discrepancy.starDiscrepancy
        (P r ∘ (Fintype.equivFin (ι r)).symm)) Filter.atTop (nhds 0)) :
    (∀ h ∈ Set.Ioc (0 : ℝ) (1 - z),
      Filter.Tendsto (fun r : ℕ ↦ partitionMean (P r) f j z (z + h))
        Filter.atTop (nhds (h⁻¹ * ∫ t in z..(z + h), marginalFun f j t))) ∧
    Filter.Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ t in z..(z + h), marginalFun f j t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (marginalFun f j z)) :=
  ⟨fun _ hh ↦ tendsto_qmc_partitionMean hf j hz hh hN hmem hdisc,
   tendsto_inv_mul_intervalIntegral_marginalFun hf j hz⟩

/-- **Theorem 3.3 (joint sequence convergence)**: for equidistant partition cells
$[k / (M_r + 1), (k + 1) / (M_r + 1))$ ($M_r \to \infty$) and $C^\infty$ marginal $f_j$ with
$C_n / (n - 1)^n \to 0$, if the Lebesgue-weighted bin-mean error vanishes as $r \to \infty$, then
the degree-$M_r$ Lagrange interpolant through the partition means converges uniformly to $f_j$ on
$[0, 1]$. -/
theorem tendsto_qmc_partitionInterp_marginalFun {ι : ℕ → Type*} [∀ r, Fintype (ι r)]
    {s : ℕ} {P : ∀ r, ι r → Fin s → ℝ} {M : ℕ → ℕ} {f : (Fin s → ℝ) → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : Fin s → ℝ) 1)) (j : Fin s) {C : ℕ → ℝ}
    (hdiff : ContDiffOn ℝ ⊤ (marginalFun f j) (Set.Icc (0 : ℝ) 1))
    (hC : ∀ n, 1 ≤ n → ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin n (marginalFun f j) (Set.Icc (0 : ℝ) 1) ξ| ≤ C n)
    (hC_lim : Filter.Tendsto (fun n : ℕ ↦ C n / ((n - 1 : ℕ) : ℝ) ^ n) Filter.atTop (nhds 0))
    (hM_lim : Filter.Tendsto M Filter.atTop Filter.atTop)
    (hbin_lim : Filter.Tendsto (fun r : ℕ ↦
      Lagrange.lebesgueConstant 0 1 (Quadrature.leftEquidistantNodes (M r + 1)) *
        sSup (Set.range fun k : Fin (M r + 1) ↦
          |partitionMean (P r) f j ((k.val : ℝ) / ((M r + 1 : ℕ) : ℝ))
              (((k.val + 1 : ℕ) : ℝ) / ((M r + 1 : ℕ) : ℝ)) -
            Quadrature.cellAverageVal (M r + 1) (marginalFun f j) k|))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun r : ℕ ↦ sSup ((fun x ↦
      |Lagrange.nodalReconstruct (Quadrature.leftEquidistantNodes (M r + 1))
        (fun k ↦ partitionMean (P r) f j ((k.val : ℝ) / ((M r + 1 : ℕ) : ℝ))
          (((k.val + 1 : ℕ) : ℝ) / ((M r + 1 : ℕ) : ℝ))) x -
        marginalFun f j x|) '' Set.Icc (0 : ℝ) 1))
      Filter.atTop (nhds 0) := by
  have hcell_lim : Filter.Tendsto (fun r : ℕ ↦ sSup ((fun x ↦
      |marginalFun f j x - Lagrange.nodalReconstruct (Quadrature.leftEquidistantNodes (M r + 1))
        (Quadrature.cellAverageVal (M r + 1) (marginalFun f j)) x|) '' Set.Icc (0 : ℝ) 1))
      Filter.atTop (nhds 0) :=
    (Lagrange.tendsto_sup_abs_sub_cellAverage_nodalReconstruct hdiff hC hC_lim).comp hM_lim
  have htot_lim : Filter.Tendsto (fun r : ℕ ↦
      Lagrange.lebesgueConstant 0 1 (Quadrature.leftEquidistantNodes (M r + 1)) *
        sSup (Set.range fun k : Fin (M r + 1) ↦
          |partitionMean (P r) f j ((k.val : ℝ) / ((M r + 1 : ℕ) : ℝ))
              (((k.val + 1 : ℕ) : ℝ) / ((M r + 1 : ℕ) : ℝ)) -
            Quadrature.cellAverageVal (M r + 1) (marginalFun f j) k|) +
      sSup ((fun x ↦
        |marginalFun f j x - Lagrange.nodalReconstruct (Quadrature.leftEquidistantNodes (M r + 1))
          (Quadrature.cellAverageVal (M r + 1) (marginalFun f j)) x|) '' Set.Icc (0 : ℝ) 1))
      Filter.atTop (nhds 0) := by
    simpa only [add_zero] using hbin_lim.add hcell_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htot_lim
    (Filter.Eventually.of_forall fun r ↦ (abs_nonneg _).trans
      (le_csSup (isCompact_Icc.image_of_continuousOn
        (((Lagrange.contDiff_nodalReconstruct _ _ 0).continuous.continuousOn.sub
          (continuousOn_marginalFun j hf)).abs)).bddAbove ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩))
    (Filter.Eventually.of_forall fun r ↦ ?_)
  refine csSup_le ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  let u : Fin (M r + 1) → ℝ := fun k ↦
    partitionMean (P r) f j ((k.val : ℝ) / ((M r + 1 : ℕ) : ℝ))
      (((k.val + 1 : ℕ) : ℝ) / ((M r + 1 : ℕ) : ℝ))
  let v : Fin (M r + 1) → ℝ := Quadrature.cellAverageVal (M r + 1) (marginalFun f j)
  have hsup_nn : 0 ≤ sSup (Set.range fun k : Fin (M r + 1) ↦ |u k - v k|) :=
    (abs_nonneg _).trans (le_csSup (Set.finite_range _).bddAbove ⟨0, rfl⟩)
  have h1 : |Lagrange.nodalReconstruct (Quadrature.leftEquidistantNodes (M r + 1)) u x -
      Lagrange.nodalReconstruct (Quadrature.leftEquidistantNodes (M r + 1)) v x| ≤
      Lagrange.lebesgueConstant 0 1 (Quadrature.leftEquidistantNodes (M r + 1)) *
        sSup (Set.range fun k : Fin (M r + 1) ↦ |u k - v k|) :=
    (abs_nodalReconstruct_sub_le _ u v x).trans
      (mul_le_mul_of_nonneg_right (sum_abs_basis_eval_le_lebesgueConstant _ hx) hsup_nn)
  have h2 : |Lagrange.nodalReconstruct (Quadrature.leftEquidistantNodes (M r + 1)) v x -
      marginalFun f j x| ≤
      sSup ((fun z ↦ |marginalFun f j z -
        Lagrange.nodalReconstruct (Quadrature.leftEquidistantNodes (M r + 1)) v z|) ''
        Set.Icc (0 : ℝ) 1) := by
    rw [abs_sub_comm]
    exact le_csSup (Lagrange.bddAbove_image_abs_sub_nodalReconstruct
      (continuousOn_marginalFun j hf) _ _) ⟨x, hx, rfl⟩
  exact (abs_sub_le (Lagrange.nodalReconstruct _ u x)
    (Lagrange.nodalReconstruct _ v x) (marginalFun f j x)).trans (add_le_add h1 h2)

/-- **Theorem 3.3 (iterated QMC limit)**: for each fixed $M \ge 0$, QMC sequences
`(P M r)` with vanishing star discrepancy produce partition-mean interpolants converging
uniformly on $[0, 1]$ as $r \to \infty$ to the cell-average interpolant, which converges uniformly
to $f_j$ as $M \to \infty$. -/
theorem tendsto_qmc_partitionInterp_marginalFun_iterated {ι : ℕ → ℕ → Type*}
    [∀ M r, Fintype (ι M r)] {s : ℕ} {P : ∀ M r, ι M r → Fin s → ℝ} {f : (Fin s → ℝ) → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : Fin s → ℝ) 1)) (j : Fin s) {C : ℕ → ℝ}
    (hdiff : ContDiffOn ℝ ⊤ (marginalFun f j) (Set.Icc (0 : ℝ) 1))
    (hC : ∀ n, 1 ≤ n → ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin n (marginalFun f j) (Set.Icc (0 : ℝ) 1) ξ| ≤ C n)
    (hC_lim : Filter.Tendsto (fun n : ℕ ↦ C n / ((n - 1 : ℕ) : ℝ) ^ n) Filter.atTop (nhds 0))
    (hN : ∀ M : ℕ, ∀ᶠ r in Filter.atTop, 1 ≤ Fintype.card (ι M r))
    (hmem : ∀ M : ℕ, ∀ᶠ r in Filter.atTop, ∀ i, P M r i ∈ Set.Icc (0 : Fin s → ℝ) 1)
    (hdisc : ∀ M : ℕ, Filter.Tendsto (fun r : ℕ ↦
      NumberTheory.Discrepancy.starDiscrepancy
        (P M r ∘ (Fintype.equivFin (ι M r)).symm)) Filter.atTop (nhds 0)) :
    (∀ (M : ℕ) (k : Fin (M + 1)), Filter.Tendsto (fun r : ℕ ↦
      partitionMean (P M r) f j ((k.val : ℝ) / ((M + 1 : ℕ) : ℝ))
        (((k.val + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds (Quadrature.cellAverageVal (M + 1) (marginalFun f j) k))) ∧
    Filter.Tendsto (fun M : ℕ ↦ sSup ((fun x ↦
      |marginalFun f j x - Lagrange.nodalReconstruct (Quadrature.leftEquidistantNodes (M + 1))
        (Quadrature.cellAverageVal (M + 1) (marginalFun f j)) x|) '' Set.Icc (0 : ℝ) 1))
      Filter.atTop (nhds 0) := by
  refine ⟨fun M k ↦ ?_, Lagrange.tendsto_sup_abs_sub_cellAverage_nodalReconstruct hdiff hC hC_lim⟩
  have hMp1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos M)
  let z : ℝ := (k.val : ℝ) / ((M + 1 : ℕ) : ℝ)
  let h : ℝ := 1 / ((M + 1 : ℕ) : ℝ)
  have hz : z ∈ Set.Ico (0 : ℝ) 1 := ⟨div_nonneg (Nat.cast_nonneg _) hMp1_pos.le,
    (div_lt_one hMp1_pos).mpr (Nat.cast_lt.mpr k.isLt)⟩
  have hh : h ∈ Set.Ioc (0 : ℝ) (1 - z) := by
    refine ⟨one_div_pos.mpr hMp1_pos, ?_⟩
    have hk_le : (k.val : ℝ) + 1 ≤ ((M + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt k.isLt
    dsimp only [z, h]
    rw [one_sub_div hMp1_pos.ne']
    exact div_le_div_of_nonneg_right (by linarith) hMp1_pos.le
  have hzh_eq : z + h = ((k.val + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) := by
    dsimp only [z, h]; push_cast; ring
  have hqmc := tendsto_qmc_partitionMean hf j hz hh (hN M) (hmem M) (hdisc M)
  rw [hzh_eq] at hqmc
  have hval : h⁻¹ * ∫ t in z..(((k.val + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)), marginalFun f j t =
      Quadrature.cellAverageVal (M + 1) (marginalFun f j) k := by
    dsimp only [z, h]; rw [one_div, inv_inv, Quadrature.cellAverageVal_def]
  rwa [hval] at hqmc

end QmcPartitionConvergence

/-! ### 3. Monte Carlo Strong-Law Convergence (Section 3.3) -/

section MonteCarloConvergence

private lemma measurable_indicator_Icc_of_continuousOn {s : ℕ} {f : (Fin s → ℝ) → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : Fin s → ℝ) 1)) :
    Measurable ((Set.Icc (0 : Fin s → ℝ) 1).indicator f) := by
  classical
  have hemb : MeasurableEmbedding (Subtype.val : Set.Icc (0 : Fin s → ℝ) 1 → Fin s → ℝ) :=
    MeasurableEmbedding.subtype_coe isClosed_Icc.measurableSet
  let φ : Set.Icc (0 : Fin s → ℝ) 1 → ℝ := (Set.Icc (0 : Fin s → ℝ) 1).domRestrict f
  have hsub_meas : Measurable φ := (continuousOn_iff_continuous_domRestrict.mp hf).measurable
  have hfn : ((Set.Icc (0 : Fin s → ℝ) 1).indicator f) =
      fun u : Fin s → ℝ ↦ if hu : u ∈ Set.Icc (0 : Fin s → ℝ) 1 then φ ⟨u, hu⟩ else 0 := by
    ext u
    by_cases hu : u ∈ Set.Icc (0 : Fin s → ℝ) 1
    · rw [Set.indicator_of_mem hu, dite_eq_left hu]; rfl
    · rw [Set.indicator_of_notMem hu, dite_eq_right hu]
  rw [hfn]
  intro U hU
  have hpre : (fun u : Fin s → ℝ ↦
      if hu : u ∈ Set.Icc (0 : Fin s → ℝ) 1 then φ ⟨u, hu⟩ else 0) ⁻¹' U =
      (Subtype.val '' (φ ⁻¹' U)) ∪
        (if (0 : ℝ) ∈ U then (Set.Icc (0 : Fin s → ℝ) 1)ᶜ else ∅) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Subtype.exists, exists_and_right,
      exists_eq_right]
    by_cases hu : u ∈ Set.Icc (0 : Fin s → ℝ) 1
    · rw [dite_eq_left hu]
      by_cases h0 : (0 : ℝ) ∈ U <;> simp [hu, h0]
    · rw [dite_eq_right hu]
      by_cases h0 : (0 : ℝ) ∈ U <;> simp [hu, h0]
  rw [hpre]
  refine MeasurableSet.union (hemb.measurableSet_image.mpr (hsub_meas hU)) ?_
  split_ifs
  · exact isClosed_Icc.measurableSet.compl
  · exact MeasurableSet.empty

private lemma ae_tendsto_sliceBox_indicator_avg {s : ℕ} {f : (Fin s → ℝ) → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : Fin s → ℝ) 1)) (j : Fin s)
    {z h : ℝ} (hz : 0 ≤ z) (hh : 0 ≤ h) (hzh : z + h ≤ 1) :
    ∀ᵐ ω ∂ProbabilityTheory.uniformCubeSeqMeasure s,
      Filter.Tendsto (fun N : ℕ ↦
        (∑ i : Fin N, (sliceBox j z (z + h)).indicator f
          (NumberTheory.Discrepancy.seqPrefix ω N i)) / (N : ℝ))
        Filter.atTop (nhds (∫ t in z..(z + h), marginalFun f j t)) := by
  let μ := ProbabilityTheory.uniformCubeSeqMeasure s
  let Bbox := sliceBox j z (z + h)
  have hBbox_meas : MeasurableSet Bbox := NumberTheory.Discrepancy.measurableSet_axisBox _ _
  have hBbox_sub : Bbox ⊆ Set.Icc (0 : Fin s → ℝ) 1 := sliceBox_subset_Icc j hz hzh
  let g : (Fin s → ℝ) → ℝ := Bbox.indicator ((Set.Icc (0 : Fin s → ℝ) 1).indicator f)
  have hg_eq : g = Bbox.indicator f := by
    ext u
    by_cases hu : u ∈ Bbox
    · simp [g, hu, hBbox_sub hu]
    · simp [g, hu]
  have hg_meas : Measurable g := (measurable_indicator_Icc_of_continuousOn hf).indicator hBbox_meas
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, fun _ ↦ zero_le_one⟩)
  have hg_bound : ∀ u : Fin s → ℝ, |g u| ≤ B := fun u ↦ by
    by_cases hu : u ∈ Bbox
    · rw [hg_eq, Set.indicator_of_mem hu, ← Real.norm_eq_abs]
      exact hB u (hBbox_sub hu)
    · rw [hg_eq, Set.indicator_of_notMem hu, abs_zero]; exact hB0
  let X : ℕ → (ℕ → Fin s → ℝ) → ℝ := fun i ω ↦ g (ω (i + 1))
  have hint_g : Integrable g (ProbabilityTheory.uniformCubeMeasure s) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable B (ae_of_all _ fun u ↦ by
      simpa [Real.norm_eq_abs] using hg_bound u)
  have hmp1 := ProbabilityTheory.measurePreserving_eval_uniformCubeSeqMeasure s 1
  have hint_X0 : Integrable (X 0) μ := hmp1.integrable_comp_of_integrable hint_g
  have hindep : Pairwise fun i k ↦ ProbabilityTheory.IndepFun (X i) (X k) μ := fun i k hik ↦
    ((ProbabilityTheory.iIndepFun_eval_uniformCubeSeqMeasure s).indepFun
      (show i + 1 ≠ k + 1 by omega)).comp hg_meas hg_meas
  have hident : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ := fun i ↦
    (ProbabilityTheory.IdentDistrib.mk
      (ProbabilityTheory.measurePreserving_eval_uniformCubeSeqMeasure s (i + 1)).aemeasurable
      (ProbabilityTheory.measurePreserving_eval_uniformCubeSeqMeasure s 1).aemeasurable
      ((ProbabilityTheory.measurePreserving_eval_uniformCubeSeqMeasure s (i + 1)).map_eq.trans
        (ProbabilityTheory.measurePreserving_eval_uniformCubeSeqMeasure s 1).map_eq.symm)).comp
      hg_meas
  have hexp : (∫ ω, X 0 ω ∂μ) = ∫ t in z..(z + h), marginalFun f j t := by
    have hcomp : (∫ ω, g (ω 1) ∂μ) = ∫ u, g u ∂ProbabilityTheory.uniformCubeMeasure s := by
      rw [← (ProbabilityTheory.measurePreserving_eval_uniformCubeSeqMeasure s 1).map_eq,
        integral_map (measurable_pi_apply 1).aemeasurable hg_meas.aestronglyMeasurable]
    change (∫ ω, g (ω 1) ∂μ) = _
    rw [hcomp, ProbabilityTheory.uniformCubeMeasure_eq_restrict_Icc s, hg_eq,
      setIntegral_indicator hBbox_meas, Set.inter_eq_right.mpr hBbox_sub]
    exact integral_sliceBox_eq_intervalIntegral_marginalFun j hz
      (le_add_of_nonneg_right hh) hzh hf.integrableOn_Icc
  refine (ProbabilityTheory.strong_law_ae X hint_X0 hindep hident).mono fun ω hω ↦ ?_
  rw [hexp] at hω
  refine hω.congr fun N ↦ ?_
  dsimp only [X]
  rw [← Fin.sum_univ_eq_sum_range, hg_eq, smul_eq_mul, inv_mul_eq_div]
  rfl

/-- **Monte Carlo SLLN for `partitionMean` (Theorem 3.4, fixed bin)**: under
`ProbabilityTheory.uniformCubeSeqMeasure s` ($s \ge 1$), for any continuous $f$ on $[0, 1]^s$,
$z \in [0, 1)$, and $h \in (0, 1 - z]$, almost surely
`partitionMean (seqPrefix ω N) f j z (z + h) → h⁻¹ * ∫ t in z..(z + h), marginalFun f j t` as
$N \to \infty$. -/
theorem ae_tendsto_mc_partitionMean {s : ℕ} {f : (Fin s → ℝ) → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : Fin s → ℝ) 1)) (j : Fin s)
    {z h : ℝ} (hz : z ∈ Set.Ico (0 : ℝ) 1) (hh : h ∈ Set.Ioc (0 : ℝ) (1 - z)) :
    ∀ᵐ ω ∂ProbabilityTheory.uniformCubeSeqMeasure s,
      Filter.Tendsto (fun N : ℕ ↦
        partitionMean (NumberTheory.Discrepancy.seqPrefix ω N) f j z (z + h))
        Filter.atTop (nhds (h⁻¹ * ∫ t in z..(z + h), marginalFun f j t)) := by
  have hzh1 : z + h ≤ 1 := by linarith [hh.2]
  have hnum := ae_tendsto_sliceBox_indicator_avg hf j hz.1 hh.1.le hzh1
  have hden := ae_tendsto_sliceBox_indicator_avg (s := s) (f := fun _ ↦ (1 : ℝ))
    continuousOn_const j hz.1 hh.1.le hzh1
  have hcube := ProbabilityTheory.ae_forall_mem_unitCube_uniformCubeSeqMeasure s
  refine ((hnum.and hden).and hcube).mono fun ω ⟨⟨hω_num, hω_den⟩, hω_cube⟩ ↦ ?_
  have hden_lim : Filter.Tendsto (fun N : ℕ ↦
      (∑ i : Fin N, (sliceBox j z (z + h)).indicator (1 : (Fin s → ℝ) → ℝ)
        (NumberTheory.Discrepancy.seqPrefix ω N i)) / (N : ℝ))
      Filter.atTop (nhds h) := by
    have hconst : (∫ t in z..(z + h), marginalFun (fun _ : Fin s → ℝ ↦ (1 : ℝ)) j t) = h := by
      simp_rw [marginalFun_const]
      rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, mul_one]
    rwa [hconst] at hω_den
  have hprod := (hden_lim.inv₀ hh.1.ne').mul hω_num
  have hev_pos : ∀ᶠ N : ℕ in Filter.atTop, 0 <
      (∑ i : Fin N, (sliceBox j z (z + h)).indicator (1 : (Fin s → ℝ) → ℝ)
        (NumberTheory.Discrepancy.seqPrefix ω N i)) / (N : ℝ) := by
    have hball := Metric.tendsto_nhds.mp hden_lim (h / 2) (half_pos hh.1)
    exact hball.mono fun N hN ↦ by
      have := (abs_lt.mp (Real.dist_eq _ _ ▸ hN)).1; linarith [hh.1]
  refine hprod.congr' ((hev_pos.and (Filter.eventually_ge_atTop 1)).mono fun N ⟨hposN, hN1⟩ ↦ ?_)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_ne : (∑ i : Fin N, (sliceBox j z (z + h)).indicator (1 : (Fin s → ℝ) → ℝ)
      (NumberTheory.Discrepancy.seqPrefix ω N i)) ≠ 0 := by
    intro hs0; rw [hs0, zero_div] at hposN; exact lt_irrefl 0 hposN
  have hP_cube : ∀ i : Fin N, NumberTheory.Discrepancy.seqPrefix ω N i ∈ MeasureTheory.unitCube s :=
    fun i ↦ hω_cube (i.val + 1)
  dsimp only
  rw [partitionMean_eq_indicator_sliceBox_div_pointCount hP_cube,
    NumberTheory.Discrepancy.cast_pointCount_eq_sum_indicator]
  field_simp [hN_ne, hsum_ne]

/-- **Theorem 3.4**: under `ProbabilityTheory.uniformCubeSeqMeasure s`, for any
$z \in [0, 1)$ and any positive bin-width sequence $h_r \to 0^+$ with $z + h_r \le 1$, almost
surely `partitionMean (seqPrefix ω N) f j z (z + h_r)` converges as $N \to \infty$ for every $r$
to a sequence converging to $f_j(z)$ as $r \to \infty$. -/
theorem ae_tendsto_mc_partitionMean_marginalFun {s : ℕ} {f : (Fin s → ℝ) → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : Fin s → ℝ) 1)) (j : Fin s)
    {z : ℝ} (hz : z ∈ Set.Ico (0 : ℝ) 1) {h : ℕ → ℝ}
    (hh_pos : ∀ r : ℕ, 0 < h r) (hh_le : ∀ r : ℕ, z + h r ≤ 1)
    (hh_lim : Filter.Tendsto h Filter.atTop (nhds 0)) :
    (∀ᵐ ω ∂ProbabilityTheory.uniformCubeSeqMeasure s, ∀ r : ℕ,
      Filter.Tendsto (fun N : ℕ ↦
        partitionMean (NumberTheory.Discrepancy.seqPrefix ω N) f j z (z + h r))
        Filter.atTop (nhds ((h r)⁻¹ * ∫ t in z..(z + h r), marginalFun f j t))) ∧
    Filter.Tendsto (fun r : ℕ ↦ (h r)⁻¹ * ∫ t in z..(z + h r), marginalFun f j t)
      Filter.atTop (nhds (marginalFun f j z)) := by
  refine ⟨ae_all_iff.mpr fun r ↦ ae_tendsto_mc_partitionMean hf j hz
    ⟨hh_pos r, by linarith [hh_le r]⟩, ?_⟩
  have hwithin : Filter.Tendsto h Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hh_lim, Filter.Eventually.of_forall hh_pos⟩
  exact (tendsto_inv_mul_intervalIntegral_marginalFun hf j hz).comp hwithin

/-- **Theorem 3.5**: under `ProbabilityTheory.uniformCubeSeqMeasure s`, almost
surely for every $M \ge 0$ and every equidistant cell $k : \mathrm{Fin}\,(M + 1)$, the Monte
Carlo partition mean `partitionMean (seqPrefix ω N) f j (k / (M + 1)) ((k + 1) / (M + 1))`
converges as $N \to \infty$ to `Quadrature.cellAverageVal (M + 1) (marginalFun f j) k`, and when
$f_j \in C^\infty([0, 1])$ with $C_n / (n - 1)^n \to 0$, the cell-average Lagrange interpolants
converge uniformly on $[0, 1]$ to $f_j$ as $M \to \infty$. -/
theorem ae_tendsto_mc_partitionInterp_marginalFun {s : ℕ} {f : (Fin s → ℝ) → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : Fin s → ℝ) 1)) (j : Fin s) {C : ℕ → ℝ}
    (hdiff : ContDiffOn ℝ ⊤ (marginalFun f j) (Set.Icc (0 : ℝ) 1))
    (hC : ∀ n, 1 ≤ n → ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin n (marginalFun f j) (Set.Icc (0 : ℝ) 1) ξ| ≤ C n)
    (hC_lim : Filter.Tendsto (fun n : ℕ ↦ C n / ((n - 1 : ℕ) : ℝ) ^ n) Filter.atTop (nhds 0)) :
    (∀ᵐ ω ∂ProbabilityTheory.uniformCubeSeqMeasure s, ∀ (M : ℕ) (k : Fin (M + 1)),
      Filter.Tendsto (fun N : ℕ ↦
        partitionMean (NumberTheory.Discrepancy.seqPrefix ω N) f j
          ((k.val : ℝ) / ((M + 1 : ℕ) : ℝ)) (((k.val + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)))
        Filter.atTop (nhds (Quadrature.cellAverageVal (M + 1) (marginalFun f j) k))) ∧
    Filter.Tendsto (fun M : ℕ ↦ sSup ((fun x ↦
      |marginalFun f j x - Lagrange.nodalReconstruct (Quadrature.leftEquidistantNodes (M + 1))
        (Quadrature.cellAverageVal (M + 1) (marginalFun f j)) x|) '' Set.Icc (0 : ℝ) 1))
      Filter.atTop (nhds 0) := by
  refine ⟨ae_all_iff.mpr fun M ↦ ae_all_iff.mpr fun k ↦ ?_,
    Lagrange.tendsto_sup_abs_sub_cellAverage_nodalReconstruct hdiff hC hC_lim⟩
  have hMp1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos M)
  let z : ℝ := (k.val : ℝ) / ((M + 1 : ℕ) : ℝ)
  let h : ℝ := 1 / ((M + 1 : ℕ) : ℝ)
  have hz : z ∈ Set.Ico (0 : ℝ) 1 := ⟨div_nonneg (Nat.cast_nonneg _) hMp1_pos.le,
    (div_lt_one hMp1_pos).mpr (Nat.cast_lt.mpr k.isLt)⟩
  have hh : h ∈ Set.Ioc (0 : ℝ) (1 - z) := by
    refine ⟨one_div_pos.mpr hMp1_pos, ?_⟩
    have hk_le : (k.val : ℝ) + 1 ≤ ((M + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt k.isLt
    dsimp only [z, h]
    rw [one_sub_div hMp1_pos.ne']
    exact div_le_div_of_nonneg_right (by linarith) hMp1_pos.le
  have hzh_eq : z + h = ((k.val + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) := by
    dsimp only [z, h]; push_cast; ring
  have hmc := ae_tendsto_mc_partitionMean hf j hz hh
  refine hmc.mono fun ω hω ↦ ?_
  rw [hzh_eq] at hω
  have hval : h⁻¹ * ∫ t in z..(((k.val + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)), marginalFun f j t =
      Quadrature.cellAverageVal (M + 1) (marginalFun f j) k := by
    dsimp only [z, h]; rw [one_div, inv_inv, Quadrature.cellAverageVal_def]
  rwa [hval] at hω

end MonteCarloConvergence

/-! ### 4. Exponential Distribution Analytical Verification (Section 4.1) -/

section ExponentialVerification

/-- One-dimensional exponential probability density $f(x) = \lambda e^{-\lambda x}$ with rate
parameter `lam`. -/
noncomputable def expMarginal (lam x : ℝ) : ℝ :=
  lam * Real.exp (-lam * x)

theorem expMarginal_def (lam x : ℝ) :
    expMarginal lam x = lam * Real.exp (-lam * x) := rfl

@[simp, grind =]
theorem expMarginal_apply (lam x : ℝ) :
    expMarginal lam x = lam * Real.exp (-lam * x) := rfl

/-- Rescaled exponential density $x \mapsto b \lambda e^{-b \lambda x}$ on $[0, 1]$ obtained by
linearly transforming $[0, b]$ onto $[0, 1]$. -/
noncomputable def rescaledExpMarginal (lam b x : ℝ) : ℝ :=
  b * expMarginal lam (b * x)

theorem rescaledExpMarginal_def (lam b x : ℝ) :
    rescaledExpMarginal lam b x = b * expMarginal lam (b * x) := rfl

@[simp, grind =]
theorem rescaledExpMarginal_apply (lam b x : ℝ) :
    rescaledExpMarginal lam b x = b * expMarginal lam (b * x) := rfl

/-- The rescaled exponential density `rescaledExpMarginal lam b` equals `expMarginal (b * lam)`. -/
theorem rescaledExpMarginal_eq_expMarginal (lam b : ℝ) :
    rescaledExpMarginal lam b = expMarginal (b * lam) := by
  funext x
  simp only [rescaledExpMarginal_apply, expMarginal_apply]
  rw [show -lam * (b * x) = -(b * lam) * x by ring, mul_assoc]

/-- `expMarginal lam` is smooth (`ContDiff ℝ ⊤`) on `ℝ`. -/
theorem contDiff_expMarginal (lam : ℝ) : ContDiff ℝ ⊤ (expMarginal lam) := by
  rw [show expMarginal lam = fun x ↦ lam * Real.exp (-lam * x) from rfl]
  exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

/-- `rescaledExpMarginal lam b` is smooth (`ContDiff ℝ ⊤`) on `ℝ`. -/
theorem contDiff_rescaledExpMarginal (lam b : ℝ) : ContDiff ℝ ⊤ (rescaledExpMarginal lam b) := by
  rw [rescaledExpMarginal_eq_expMarginal]
  exact contDiff_expMarginal (b * lam)

/-- Exact $n$-th derivative formula
$\mathrm{d}^n (\lambda e^{-\lambda x}) / \mathrm{d}x^n = (-1)^n \lambda^{n+1} e^{-\lambda x}$. -/
theorem iteratedDeriv_expMarginal : ∀ (n : ℕ) (lam x : ℝ),
    iteratedDeriv n (expMarginal lam) x = (-1 : ℝ) ^ n * lam ^ (n + 1) * Real.exp (-lam * x)
  | 0, lam, x => by simp [expMarginal_apply]
  | n + 1, lam, x => by
      have heq : iteratedDeriv n (expMarginal lam) =
          fun y ↦ (-1 : ℝ) ^ n * lam ^ (n + 1) * Real.exp (-lam * y) :=
        funext fun y ↦ iteratedDeriv_expMarginal n lam y
      have hderiv : HasDerivAt (fun y : ℝ ↦ (-1 : ℝ) ^ n * lam ^ (n + 1) * Real.exp (-lam * y))
          ((-1 : ℝ) ^ n * lam ^ (n + 1) * (Real.exp (-lam * x) * (-lam))) x := by
        simpa using ((Real.hasDerivAt_exp (-lam * x)).comp x
          ((hasDerivAt_id x).const_mul (-lam))).const_mul ((-1 : ℝ) ^ n * lam ^ (n + 1))
      rw [iteratedDeriv_succ, heq, hderiv.deriv]
      ring

/-- Exact $n$-th derivative formula for the $[0, b]$-rescaled exponential marginal on $[0, 1]$:
$\mathrm{d}^n (b \lambda e^{-b \lambda x}) / \mathrm{d}x^n =
(-1)^n (b \lambda)^{n+1} e^{-b \lambda x}$. -/
theorem iteratedDeriv_rescaledExpMarginal (n : ℕ) (lam b x : ℝ) :
    iteratedDeriv n (rescaledExpMarginal lam b) x =
      (-1 : ℝ) ^ n * (b * lam) ^ (n + 1) * Real.exp (-b * lam * x) := by
  rw [rescaledExpMarginal_eq_expMarginal, iteratedDeriv_expMarginal]
  ring_nf

/-- On $[0, 1]$, `iteratedDerivWithin n (rescaledExpMarginal lam b) (Set.Icc 0 1) x` agrees with
`iteratedDeriv n (rescaledExpMarginal lam b) x`. -/
theorem iteratedDerivWithin_rescaledExpMarginal_Icc (n : ℕ) (lam b : ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDerivWithin n (rescaledExpMarginal lam b) (Set.Icc (0 : ℝ) 1) x =
      (-1 : ℝ) ^ n * (b * lam) ^ (n + 1) * Real.exp (-b * lam * x) := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    (((contDiff_rescaledExpMarginal lam b).of_le le_top).contDiffAt) hx,
    iteratedDeriv_rescaledExpMarginal]

/-- **Uniform derivative bound on $[0, 1]$**: for $\lambda \ge 0$ and $b \ge 0$, every $n$-th
derivative of `rescaledExpMarginal lam b` on $[0, 1]$ is bounded in absolute value by
$(b \lambda)^{n+1}$. -/
theorem abs_iteratedDerivWithin_rescaledExpMarginal_le (n : ℕ) {lam b : ℝ}
    (hlam : 0 ≤ lam) (hb : 0 ≤ b) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |iteratedDerivWithin n (rescaledExpMarginal lam b) (Set.Icc (0 : ℝ) 1) x| ≤
      (b * lam) ^ (n + 1) := by
  rw [iteratedDerivWithin_rescaledExpMarginal_Icc n lam b hx, abs_mul, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (pow_nonneg (mul_nonneg hb hlam) _),
    abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-b * lam * x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [hx.1, mul_nonneg hb hlam])
  exact mul_le_of_le_one_right (pow_nonneg (mul_nonneg hb hlam) _) hexp

/-- **Asymptotic smoothness decay**: for every $c \in \mathbb{R}$,
$c^{n+1} / (n - 1)^n \to 0$ as $n \to \infty$. -/
theorem tendsto_pow_succ_div_sub_one_pow (c : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ c ^ (n + 1) / ((n - 1 : ℕ) : ℝ) ^ n) Filter.atTop (nhds 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * |c| + 2)
  have hgeom : Filter.Tendsto (fun n : ℕ ↦ |c| * (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).const_mul |c|
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgeom
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((Filter.eventually_ge_atTop (max N₀ 2)).mono fun n hn ↦ ?_)
  have hnN₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hratio : |c| / ((n - 1 : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hn1_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : 2 * |c| + 2 ≤ (n : ℝ) := hN₀.le.trans (Nat.cast_le.mpr hnN₀)
    have h2 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  rw [sub_zero, Real.norm_eq_abs, abs_div, abs_pow, abs_pow,
    abs_of_pos hn1_pos, pow_succ', mul_div_assoc, ← div_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio n) (abs_nonneg c)

/-- **Section 4.1 verification**: for any $\lambda \ge 0$ and $b \ge 0$, the rescaled exponential
marginal $x \mapsto b \lambda e^{-b \lambda x}$ satisfies the derivative bound
$|f_j^{(n)}(\xi)| \le (b \lambda)^{n+1}$ on $[0, 1]$ with $(b \lambda)^{n+1} / (n - 1)^n \to 0$,
and hence its cell-average Lagrange interpolants converge uniformly on $[0, 1]$. -/
theorem tendsto_cellAverage_rescaledExpMarginal {lam b : ℝ} (hlam : 0 ≤ lam) (hb : 0 ≤ b) :
    Filter.Tendsto (fun M : ℕ ↦ sSup ((fun x ↦
      |rescaledExpMarginal lam b x - Lagrange.nodalReconstruct
        (Quadrature.leftEquidistantNodes (M + 1))
        (Quadrature.cellAverageVal (M + 1) (rescaledExpMarginal lam b)) x|) '' Set.Icc (0 : ℝ) 1))
      Filter.atTop (nhds 0) :=
  Lagrange.tendsto_sup_abs_sub_cellAverage_nodalReconstruct
    (contDiff_rescaledExpMarginal lam b).contDiffOn
    (fun n _ _ hξ ↦ abs_iteratedDerivWithin_rescaledExpMarginal_le n hlam hb hξ)
    (tendsto_pow_succ_div_sub_one_pow (b * lam))

end ExponentialVerification

end Papers.arxiv_1911_03045
