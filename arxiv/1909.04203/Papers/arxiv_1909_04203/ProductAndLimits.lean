module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. B. Scott, Eric Mjolsness, "Novel
   diffusion-derived distance measures for graphs", arXiv:1909.04203 (v1),
   https://arxiv.org/abs/1909.04203. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian
public import Papers.arxiv_1909_04203.BoxProducts
public import Papers.arxiv_1909_04203.Defs
public import Papers.arxiv_1909_04203.ProlongationConstraints
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Path-Graph Diffusion Spectrum and Convergence Limits

Formalization of the path-graph Laplacian Neumann cosine (DCT-II) eigendecomposition and the
diffusion-distance limit theorems (Section 5.3.3, Lemma 5 and Theorem 7) from C. B. Scott and
E. Mjolsness, *Novel diffusion-derived distance measures for graphs* (`arXiv:1909.04203v1`,
`GDWEC.tex`). Cartesian (box) product upper bounds (Section 3.3, Theorem 3) are re-exported
from `Papers.arxiv_1909_04203.BoxProducts`.

## Main declarations

* `Papers.arxiv_1909_04203.pathLaplacianEig`, `Papers.arxiv_1909_04203.pathNeumannMode`,
  `Papers.arxiv_1909_04203.paperLaplacian_pathGraph_eq_neg_neumannLaplacian1D`,
  `Papers.arxiv_1909_04203.mulVec_paperLaplacian_pathGraph_pathNeumannMode`,
  `Papers.arxiv_1909_04203.dotProduct_pathNeumannMode_eq_zero`,
  `Papers.arxiv_1909_04203.dotProduct_pathNeumannMode_self`,
  `Papers.arxiv_1909_04203.pathNeumannScale`,
  `Papers.arxiv_1909_04203.pathEigenbasis`,
  `Papers.arxiv_1909_04203.paperLaplacian_pathGraph_eq_pathEigenbasis_mul_diagonal`,
  `Papers.arxiv_1909_04203.lapExpKernel_pathGraph_eq_pathEigenbasis_mul_diagonal`: exact
  Neumann cosine (DCT-II) eigendecomposition of `paperLaplacian (SimpleGraph.pathGraph n)` and
  `lapExpKernel (SimpleGraph.pathGraph n) c`.
* `Papers.arxiv_1909_04203.path_eigen_limit`: Lemma 5 (`lem:path_eigen_limit`,
  `lim_{n → ∞} n (e^{t λ_{n,k}} - e^{t λ_{n+1,k}})^2 = 0`).
* `Papers.arxiv_1909_04203.pathSpectralProlongation`,
  `Papers.arxiv_1909_04203.expDiffObj_pathGraph_pathSpectralProlongation`,
  `Papers.arxiv_1909_04203.pathGraph_expDiffDistAtTime_le_sum`,
  `Papers.arxiv_1909_04203.pathGraph_sum_exp_diff_sq_le`,
  `Papers.arxiv_1909_04203.pathGraph_expDiffDistAtTime_tendsto_zero`,
  `Papers.arxiv_1909_04203.pathGraph_expDiffDistSq_tendsto_zero`: Theorem 7 (`thm:pa_lim_lem`)
  establishing fixed-`t` and optimal-`t` convergence of `D^2(\mathrm{Pa}_n, \mathrm{Pa}_{n+1})`
  to `0`.

## Source correspondence

* `GDWEC.tex:1295-1300`: `pathLaplacianEig`, `pathNeumannMode`,
  `mulVec_paperLaplacian_pathGraph_pathNeumannMode`, `pathEigenbasis`,
  `paperLaplacian_pathGraph_eq_pathEigenbasis_mul_diagonal`.
* `GDWEC.tex:1302-1362`: `path_eigen_limit` (Lemma 5, `lem:path_eigen_limit`).
* `GDWEC.tex:1364-1425`: `pathSpectralProlongation`,
  `expDiffObj_pathGraph_pathSpectralProlongation`, `pathGraph_expDiffDistAtTime_le_sum`,
  `pathGraph_sum_exp_diff_sq_le`, `pathGraph_expDiffDistAtTime_tendsto_zero`,
  `pathGraph_expDiffDistSq_tendsto_zero` (Theorem 7, `thm:pa_lim_lem`).
-/

public section

open Filter Topology
open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_1909_04203

/-! ### 1. Path-Graph Laplacian Spectrum and Neumann Eigenbasis (`GDWEC.tex:1295-1300`) -/

section PathSpectrum

/-- The `k`-th eigenvalue `-2 + 2 cos(k π / n)` of `paperLaplacian (SimpleGraph.pathGraph n)`
(`GDWEC.tex:1306-1309`, `1394-1397`; note that `GDWEC.tex:1297` writes `n - 1` in the denominator
in prose before switching to the exact denominator `n` in Lemma 5 and Theorem 7). -/
noncomputable abbrev pathLaplacianEig (n : ℕ) (k : Fin n) : ℝ :=
  -Matrix.neumannLaplacian1DEig n k

/-- Definitional unfolding of `pathLaplacianEig`. -/
theorem pathLaplacianEig_def (n : ℕ) (k : Fin n) :
    pathLaplacianEig n k = -2 + 2 * Real.cos ((k.1 : ℝ) * Real.pi / (n : ℝ)) := by
  rw [pathLaplacianEig, Matrix.neumannLaplacian1DEig_eq_two_sub_two_cos]
  ring

/-- Discrete cosine / Neumann eigenvector `v^{(k)}_j = cos(k π (2j + 1) / (2n))` of
`paperLaplacian (SimpleGraph.pathGraph n)`. -/
noncomputable abbrev pathNeumannMode (n : ℕ) (k : Fin n) : Fin n → ℝ :=
  Matrix.discreteCosineMode n k

/-- Entrywise formula for `pathNeumannMode`. -/
@[grind =]
theorem pathNeumannMode_apply (n : ℕ) (k j : Fin n) :
    pathNeumannMode n k j =
      Real.cos ((k.1 : ℝ) * Real.pi * (2 * (j.1 : ℝ) + 1) / (2 * (n : ℝ))) := by
  rw [pathNeumannMode, Matrix.discreteCosineMode_apply]
  congr 1
  ring

private lemma degree_pathGraph_eq {n : ℕ} (j : Fin n) :
    (SimpleGraph.pathGraph n).degree j =
      if n ≤ 1 then 0 else if j.1 = 0 ∨ j.1 + 1 = n then 1 else 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hn : n ≤ 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hn).elim), Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro u hu
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj] at hu
    have hj := j.isLt
    have hu_lt := u.isLt
    omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hn h).elim)]
    have hj_lt := j.isLt
    by_cases hj0 : j.1 = 0
    · have hbnd : j.1 = 0 ∨ j.1 + 1 = n := Or.inl hj0
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hbnd).elim)]
      have h1_lt : 1 < n := by omega
      have hset : (SimpleGraph.pathGraph n).neighborFinset j = {⟨1, h1_lt⟩} := by
        ext u
        simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
          Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hset, Finset.card_singleton]
    · by_cases hjn : j.1 + 1 = n
      · have hbnd : j.1 = 0 ∨ j.1 + 1 = n := Or.inr hjn
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hbnd).elim)]
        have hpred_lt : j.1 - 1 < n := by omega
        have hset : (SimpleGraph.pathGraph n).neighborFinset j = {⟨j.1 - 1, hpred_lt⟩} := by
          ext u
          simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
            Finset.mem_singleton, Fin.ext_iff]
          have hu_lt := u.isLt
          omega
        rw [hset, Finset.card_singleton]
      · have hnbnd : ¬ (j.1 = 0 ∨ j.1 + 1 = n) := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ (hnbnd h).elim)]
        have hpred_lt : j.1 - 1 < n := by omega
        have hsucc_lt : j.1 + 1 < n := by omega
        let u₁ : Fin n := ⟨j.1 - 1, hpred_lt⟩
        let u₂ : Fin n := ⟨j.1 + 1, hsucc_lt⟩
        have hne : u₁ ≠ u₂ := by
          intro heq
          have hval : j.1 - 1 = j.1 + 1 := Fin.mk.inj heq
          omega
        have hset : (SimpleGraph.pathGraph n).neighborFinset j = {u₁, u₂} := by
          ext u
          simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
            Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, u₁, u₂]
          omega
        rw [hset, Finset.card_pair hne]

/-- Bridge between `paperLaplacian (SimpleGraph.pathGraph n)` and
`Matrix.neumannLaplacian1D n`: `L(\mathrm{Pa}_n) = -L_n`. -/
theorem paperLaplacian_pathGraph_eq_neg_neumannLaplacian1D (n : ℕ) :
    paperLaplacian (SimpleGraph.pathGraph n) = -Matrix.neumannLaplacian1D n := by
  ext i j
  rw [Matrix.neg_apply, paperLaplacian_apply, Matrix.neumannLaplacian1D_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), degree_pathGraph_eq]
    split_ifs <;> norm_num
  · have hval : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    rw [ite_eq_right_iff.mpr (fun h ↦ (hij h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hval h).elim)]
    simp only [SimpleGraph.pathGraph_adj]
    split_ifs <;> norm_num

/-- **Path-graph eigenvector identity**: `pathNeumannMode n k` is an eigenvector of
`paperLaplacian (SimpleGraph.pathGraph n)` with eigenvalue `pathLaplacianEig n k`. -/
theorem mulVec_paperLaplacian_pathGraph_pathNeumannMode (n : ℕ) (k : Fin n) :
    paperLaplacian (SimpleGraph.pathGraph n) *ᵥ pathNeumannMode n k =
      pathLaplacianEig n k • pathNeumannMode n k := by
  rw [paperLaplacian_pathGraph_eq_neg_neumannLaplacian1D, Matrix.neg_mulVec,
    pathNeumannMode, Matrix.mulVec_neumannLaplacian1D_discreteCosineMode,
    pathLaplacianEig, neg_smul]

/-- Distinct eigenvalues `pathLaplacianEig n k ≠ pathLaplacianEig n l` when `k ≠ l`. -/
theorem pathLaplacianEig_injective (n : ℕ) : Function.Injective (pathLaplacianEig n) :=
  neg_injective.comp (Matrix.strictMono_neumannLaplacian1DEig n).injective

/-- Distinct Neumann cosine modes `pathNeumannMode n k` and `pathNeumannMode n l` (`k ≠ l`) are
orthogonal because `paperLaplacian (SimpleGraph.pathGraph n)` is symmetric with simple spectrum. -/
theorem dotProduct_pathNeumannMode_eq_zero {n : ℕ} {k l : Fin n} (hkl : k ≠ l) :
    dotProduct (pathNeumannMode n k) (pathNeumannMode n l) = 0 :=
  Matrix.dotProduct_discreteCosineMode_eq_zero hkl

/-- Squared Euclidean norm of `pathNeumannMode n k`: equals `n` for `k = 0` and `n / 2` for
`k ≠ 0`. -/
theorem dotProduct_pathNeumannMode_self (n : ℕ) (k : Fin n) :
    dotProduct (pathNeumannMode n k) (pathNeumannMode n k) =
      if k.1 = 0 then (n : ℝ) else (n : ℝ) / 2 :=
  Matrix.dotProduct_discreteCosineMode_self n k

/-- Normalization factor `c_{n,k}` (`√(1 / n)` for `k = 0` and `√(2 / n)` for `k ≠ 0`) turning
`pathNeumannMode n k` into a unit eigenvector. -/
noncomputable abbrev pathNeumannScale (n : ℕ) (k : Fin n) : ℝ :=
  if k.1 = 0 then Real.sqrt (1 / (n : ℝ)) else Real.sqrt (2 / (n : ℝ))

/-- Orthonormal DCT-II / Neumann eigenbasis matrix `U_n : Matrix (Fin n) (Fin n) ℝ` whose `k`-th
column is the normalized eigenvector `pathNeumannScale n k • pathNeumannMode n k`. -/
noncomputable abbrev pathEigenbasis (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.dctTwoMatrix n

/-- Entrywise formula for `pathEigenbasis`. -/
@[grind =]
theorem pathEigenbasis_apply (n : ℕ) (j k : Fin n) :
    pathEigenbasis n j k = pathNeumannScale n k * pathNeumannMode n k j :=
  Matrix.dctTwoMatrix_apply n j k

/-- Column-orthonormality `(pathEigenbasis n)ᵀ * pathEigenbasis n = 1`. -/
theorem pathEigenbasis_transpose_mul_self (n : ℕ) :
    (pathEigenbasis n)ᵀ * pathEigenbasis n = 1 :=
  Matrix.dctTwoMatrix_transpose_mul_self n

/-- `pathEigenbasis n` satisfies `IsOrthoProlongation`. -/
theorem isOrthoProlongation_pathEigenbasis (n : ℕ) :
    IsOrthoProlongation (pathEigenbasis n) := by
  rw [isOrthoProlongation_iff]
  exact pathEigenbasis_transpose_mul_self n

/-- Row-orthonormality `pathEigenbasis n * (pathEigenbasis n)ᵀ = 1`. -/
theorem pathEigenbasis_mul_transpose_self (n : ℕ) :
    pathEigenbasis n * (pathEigenbasis n)ᵀ = 1 :=
  Matrix.dctTwoMatrix_mul_transpose n

/-- `pathEigenbasis n` belongs to the real orthogonal group `O(n)`. -/
theorem pathEigenbasis_mem_orthogonalGroup (n : ℕ) :
    pathEigenbasis n ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  Matrix.dctTwoMatrix_mem_orthogonalGroup n

/-- `pathEigenbasis n` is invertible with inverse `(pathEigenbasis n)ᵀ`. -/
theorem isUnit_pathEigenbasis (n : ℕ) : IsUnit (pathEigenbasis n) :=
  Matrix.isUnit_dctTwoMatrix n

/-- **Exact spectral diagonalization of `paperLaplacian (SimpleGraph.pathGraph n)`**:
`L(\mathrm{Pa}_n) = U_n * \mathrm{diagonal}(\lambda_{n,\bullet}) * U_nᵀ`. -/
theorem paperLaplacian_pathGraph_eq_pathEigenbasis_mul_diagonal (n : ℕ) :
    paperLaplacian (SimpleGraph.pathGraph n) =
      pathEigenbasis n * Matrix.diagonal (pathLaplacianEig n) * (pathEigenbasis n)ᵀ := by
  rw [paperLaplacian_pathGraph_eq_neg_neumannLaplacian1D,
    Matrix.neumannLaplacian1D_eq_dctTwoMatrix_mul_diagonal,
    ← Matrix.neg_mul, ← Matrix.mul_neg, ← Matrix.diagonal_neg]

/-- **Exact spectral diagonalization of `lapExpKernel (SimpleGraph.pathGraph n) c`**:
`exp(c • L(\mathrm{Pa}_n)) = U_n * \mathrm{diagonal}(k ↦ exp(c * \lambda_{n,k})) * U_nᵀ`. -/
theorem lapExpKernel_pathGraph_eq_pathEigenbasis_mul_diagonal (n : ℕ) (c : ℝ) :
    lapExpKernel (SimpleGraph.pathGraph n) c =
      pathEigenbasis n * Matrix.diagonal (fun k ↦ Real.exp (c * pathLaplacianEig n k)) *
        (pathEigenbasis n)ᵀ := by
  have hinv : (pathEigenbasis n)⁻¹ = (pathEigenbasis n)ᵀ :=
    Matrix.inv_eq_right_inv (pathEigenbasis_mul_transpose_self n)
  have hsmul : c • paperLaplacian (SimpleGraph.pathGraph n) =
      pathEigenbasis n * Matrix.diagonal (fun k ↦ c * pathLaplacianEig n k) *
        (pathEigenbasis n)⁻¹ := by
    rw [hinv, paperLaplacian_pathGraph_eq_pathEigenbasis_mul_diagonal,
      ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [lapExpKernel_def, hsmul, Matrix.exp_conj (pathEigenbasis n) _ (isUnit_pathEigenbasis n),
    Matrix.exp_diagonal, hinv]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq]
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.map_exp (Pi.evalRingHom (fun _ : Fin n ↦ ℝ) i) (continuous_apply i) _
  · simp [Matrix.diagonal_apply_ne _ hij]

end PathSpectrum

/-! ### 2. Lemma 5 and Theorem 7: Path-Graph Limit Convergence (`GDWEC.tex:1302-1425`) -/

section PathLimits

/-- Pointwise Lipschitz bound on `x ↦ exp(t * (-2 + 2 cos x))` over `[0, π]`:
`|exp(t * (-2 + 2 cos x)) - exp(t * (-2 + 2 cos y))| ≤ 2 * |t| * exp(4 * |t|) * |x - y|`. -/
private lemma abs_exp_path_eig_sub_le (t x y : ℝ) :
    |Real.exp (t * (-2 + 2 * Real.cos x)) - Real.exp (t * (-2 + 2 * Real.cos y))| ≤
      (2 * |t| * Real.exp (4 * |t|)) * |x - y| := by
  let g : ℝ → ℝ := fun z ↦ Real.exp (t * (-2 + 2 * Real.cos z))
  let g' : ℝ → ℝ := fun z ↦ Real.exp (t * (-2 + 2 * Real.cos z)) * (t * (-2 * Real.sin z))
  have hderiv : ∀ z : ℝ, HasDerivAt g (g' z) z := fun z ↦ by
    have hcos : HasDerivAt (fun w ↦ -2 + 2 * Real.cos w) (-2 * Real.sin z) z := by
      simpa [neg_mul] using ((Real.hasDerivAt_cos z).const_mul 2).const_add (-2)
    have hlin : HasDerivAt (fun w ↦ t * (-2 + 2 * Real.cos w)) (t * (-2 * Real.sin z)) z :=
      hcos.const_mul t
    exact hlin.exp
  have hbound : ∀ z : ℝ, ‖g' z‖ ≤ 2 * |t| * Real.exp (4 * |t|) := fun z ↦ by
    rw [Real.norm_eq_abs]
    dsimp [g']
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hcos_le : |(-2 + 2 * Real.cos z)| ≤ 4 := by
      have hc := Real.abs_cos_le_one z
      rw [abs_le] at hc ⊢
      constructor <;> linarith
    have hexp_le : Real.exp (t * (-2 + 2 * Real.cos z)) ≤ Real.exp (4 * |t|) := by
      apply Real.exp_le_exp.mpr
      calc t * (-2 + 2 * Real.cos z)
          ≤ |t * (-2 + 2 * Real.cos z)| := le_abs_self _
        _ = |t| * |-2 + 2 * Real.cos z| := abs_mul _ _
        _ ≤ |t| * 4 := mul_le_mul_of_nonneg_left hcos_le (abs_nonneg t)
        _ = 4 * |t| := by ring
    have hsin_le : |-2 * Real.sin z| ≤ 2 := by
      rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
      nlinarith [Real.abs_sin_le_one z]
    calc Real.exp (t * (-2 + 2 * Real.cos z)) * (|t| * |-2 * Real.sin z|)
        ≤ Real.exp (4 * |t|) * (|t| * 2) := by
          refine mul_le_mul hexp_le ?_ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hsin_le (abs_nonneg t)
      _ = 2 * |t| * Real.exp (4 * |t|) := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := g') (s := Set.univ)
    (fun z _ ↦ (hderiv z).hasDerivWithinAt)
    (fun z _ ↦ hbound z) convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa only [g, Real.norm_eq_abs] using hmvt

/-- **Lemma 5** (`lem:path_eigen_limit`, `GDWEC.tex:1302-1362`): for every mode index `k : ℕ`
and diffusion time `t : ℝ`,
`lim_{n → ∞} n * (exp(t * (-2 + 2 cos(π k / n))) - exp(t * (-2 + 2 cos(π k / (n + 1)))))^2 = 0`. -/
theorem path_eigen_limit (k : ℕ) (t : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) *
          (Real.exp (t * (-2 + 2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)))) -
            Real.exp (t * (-2 + 2 * Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1))))) ^ 2)
      atTop (nhds 0) := by
  let M : ℝ := 2 * |t| * Real.exp (4 * |t|) * (Real.pi * (k : ℝ))
  have hM_nonneg : 0 ≤ M := by dsimp [M]; positivity
  have hdom : ∀ᶠ n : ℕ in atTop,
      ‖(n : ℝ) *
          (Real.exp (t * (-2 + 2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)))) -
            Real.exp (t * (-2 + 2 * Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1))))) ^ 2‖ ≤
        M ^ 2 * (1 / (n : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hdiff_arg :
        |Real.pi * (k : ℝ) / (n : ℝ) - Real.pi * (k : ℝ) / ((n : ℝ) + 1)| =
          Real.pi * (k : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) := by
      have hsub : Real.pi * (k : ℝ) / (n : ℝ) - Real.pi * (k : ℝ) / ((n : ℝ) + 1) =
          Real.pi * (k : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) := by
        field_simp
        ring
      rw [hsub, abs_of_nonneg (by positivity)]
    have hlip := abs_exp_path_eig_sub_le t
      (Real.pi * (k : ℝ) / (n : ℝ)) (Real.pi * (k : ℝ) / ((n : ℝ) + 1))
    rw [hdiff_arg] at hlip
    have hlip' :
        |Real.exp (t * (-2 + 2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)))) -
            Real.exp (t * (-2 + 2 * Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1))))| ≤
          M / ((n : ℝ) * ((n : ℝ) + 1)) := by
      calc |Real.exp (t * (-2 + 2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)))) -
              Real.exp (t * (-2 + 2 * Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1))))|
          ≤ (2 * |t| * Real.exp (4 * |t|)) *
              (Real.pi * (k : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))) := hlip
        _ = M / ((n : ℝ) * ((n : ℝ) + 1)) := by dsimp [M]; ring
    have hsq_le :
        (Real.exp (t * (-2 + 2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)))) -
            Real.exp (t * (-2 + 2 * Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1))))) ^ 2 ≤
          (M / ((n : ℝ) * ((n : ℝ) + 1))) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hlip' 2
    have hden_ge : (n : ℝ) ^ 2 ≤ ((n : ℝ) * ((n : ℝ) + 1)) ^ 2 := by
      have h1 : (n : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 1) := by nlinarith
      exact pow_le_pow_left₀ hn_pos.le h1 2
    have hdiv_le : (M / ((n : ℝ) * ((n : ℝ) + 1))) ^ 2 ≤ M ^ 2 / (n : ℝ) ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg M) (by positivity) hden_ge
    calc (n : ℝ) *
          (Real.exp (t * (-2 + 2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)))) -
            Real.exp (t * (-2 + 2 * Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1))))) ^ 2
        ≤ (n : ℝ) * (M ^ 2 / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (hsq_le.trans hdiv_le) hn_pos.le
      _ = M ^ 2 * (1 / (n : ℝ)) := by field_simp
  have htend_inv : Tendsto (fun n : ℕ ↦ M ^ 2 * (1 / (n : ℝ))) atTop (nhds 0) := by
    simpa [mul_zero] using
      (tendsto_const_nhds (x := M ^ 2)).mul tendsto_one_div_atTop_nhds_zero_nat
  exact squeeze_zero_norm' hdom htend_inv

/-- Spectral prolongation matrix `P_n = U_{n+1} * S_n * U_nᵀ` aligning the first `n` Neumann
eigenmodes of `\mathrm{Pa}_n` with the first `n` Neumann eigenmodes of `\mathrm{Pa}_{n+1}`
(`GDWEC.tex:1387-1397`). -/
noncomputable def pathSpectralProlongation (n : ℕ) : Matrix (Fin (n + 1)) (Fin n) ℝ :=
  pathEigenbasis (n + 1) * standardEmbeddingProlongation (Nat.le_succ n) * (pathEigenbasis n)ᵀ

/-- `pathSpectralProlongation n` is column-orthonormal (`IsOrthoProlongation`). -/
theorem isOrthoProlongation_pathSpectralProlongation (n : ℕ) :
    IsOrthoProlongation (pathSpectralProlongation n) := by
  rw [pathSpectralProlongation]
  refine IsOrthoProlongation.mul ?_ ?_
  · exact (isOrthoProlongation_pathEigenbasis (n + 1)).mul
      (isOrthoProlongation_standardEmbedding (Nat.le_succ n))
  · rw [isOrthoProlongation_iff, Matrix.transpose_transpose]
    exact pathEigenbasis_mul_transpose_self n

/-- Exact evaluation of `expDiffObj` on `(Pa_n, Pa_{n+1})` at `α = 1` and
`P = pathSpectralProlongation n` (`GDWEC.tex:1391-1397`). -/
theorem expDiffObj_pathGraph_pathSpectralProlongation (n : ℕ) (c : ℝ) :
    expDiffObj (SimpleGraph.pathGraph n) (SimpleGraph.pathGraph (n + 1)) c 1
        (pathSpectralProlongation n) =
      ∑ k : Fin n,
        (Real.exp (c * pathLaplacianEig n k) -
          Real.exp (c * pathLaplacianEig (n + 1) ⟨k.1, Nat.lt_succ_of_lt k.isLt⟩)) ^ 2 := by
  rw [expDiffObj_def, div_one, one_mul,
    lapExpKernel_pathGraph_eq_pathEigenbasis_mul_diagonal,
    lapExpKernel_pathGraph_eq_pathEigenbasis_mul_diagonal,
    pathSpectralProlongation]
  let S := standardEmbeddingProlongation (Nat.le_succ n)
  let D₁ := Matrix.diagonal (fun k : Fin n ↦ Real.exp (c * pathLaplacianEig n k))
  let D₂ := Matrix.diagonal (fun k : Fin (n + 1) ↦ Real.exp (c * pathLaplacianEig (n + 1) k))
  have h1 : pathEigenbasis (n + 1) * S * (pathEigenbasis n)ᵀ *
        (pathEigenbasis n * D₁ * (pathEigenbasis n)ᵀ) =
      pathEigenbasis (n + 1) * (S * D₁) * (pathEigenbasis n)ᵀ := by
    calc pathEigenbasis (n + 1) * S * (pathEigenbasis n)ᵀ *
          (pathEigenbasis n * D₁ * (pathEigenbasis n)ᵀ)
        = pathEigenbasis (n + 1) * S * ((pathEigenbasis n)ᵀ * pathEigenbasis n) * D₁ *
            (pathEigenbasis n)ᵀ := by simp only [Matrix.mul_assoc]
      _ = pathEigenbasis (n + 1) * (S * D₁) * (pathEigenbasis n)ᵀ := by
          rw [pathEigenbasis_transpose_mul_self, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  have h2 : (pathEigenbasis (n + 1) * D₂ * (pathEigenbasis (n + 1))ᵀ) *
        (pathEigenbasis (n + 1) * S * (pathEigenbasis n)ᵀ) =
      pathEigenbasis (n + 1) * (D₂ * S) * (pathEigenbasis n)ᵀ := by
    calc (pathEigenbasis (n + 1) * D₂ * (pathEigenbasis (n + 1))ᵀ) *
          (pathEigenbasis (n + 1) * S * (pathEigenbasis n)ᵀ)
        = pathEigenbasis (n + 1) * D₂ *
            ((pathEigenbasis (n + 1))ᵀ * pathEigenbasis (n + 1)) * S *
            (pathEigenbasis n)ᵀ := by simp only [Matrix.mul_assoc]
      _ = pathEigenbasis (n + 1) * (D₂ * S) * (pathEigenbasis n)ᵀ := by
          rw [pathEigenbasis_transpose_mul_self, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  change ‖pathEigenbasis (n + 1) * S * (pathEigenbasis n)ᵀ *
      (pathEigenbasis n * D₁ * (pathEigenbasis n)ᵀ) -
    (pathEigenbasis (n + 1) * D₂ * (pathEigenbasis (n + 1))ᵀ) *
      (pathEigenbasis (n + 1) * S * (pathEigenbasis n)ᵀ)‖ ^ 2 = _
  rw [h1, h2]
  have hsub : pathEigenbasis (n + 1) * (S * D₁) * (pathEigenbasis n)ᵀ -
      pathEigenbasis (n + 1) * (D₂ * S) * (pathEigenbasis n)ᵀ =
      pathEigenbasis (n + 1) * (S * D₁ - D₂ * S) * (pathEigenbasis n)ᵀ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub]
  have hnorm_right : ‖(S * D₁ - D₂ * S) * (pathEigenbasis n)ᵀ‖ = ‖S * D₁ - D₂ * S‖ := by
    apply le_antisymm
    · refine frobenius_norm_mul_right_le_of_isOrthoProlongation ?_ _
      rw [isOrthoProlongation_iff, Matrix.transpose_transpose]
      exact pathEigenbasis_mul_transpose_self n
    · calc ‖S * D₁ - D₂ * S‖
          = ‖(S * D₁ - D₂ * S) * (pathEigenbasis n)ᵀ * pathEigenbasis n‖ := by
              rw [Matrix.mul_assoc, pathEigenbasis_transpose_mul_self, Matrix.mul_one]
        _ ≤ ‖(S * D₁ - D₂ * S) * (pathEigenbasis n)ᵀ‖ :=
              frobenius_norm_mul_right_le_of_isOrthoProlongation
                (isOrthoProlongation_pathEigenbasis n) _
  rw [Matrix.mul_assoc,
    frobenius_norm_sq_mul_left_of_isOrthoProlongation (isOrthoProlongation_pathEigenbasis (n + 1)),
    hnorm_right, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let i₀ : Fin (n + 1) := ⟨k.1, Nat.lt_succ_of_lt k.isLt⟩
  rw [Finset.sum_eq_single i₀]
  · have hentry : (S * D₁ - D₂ * S) i₀ k =
        Real.exp (c * pathLaplacianEig n k) -
          Real.exp (c * pathLaplacianEig (n + 1) i₀) := by
      simp only [S, D₁, D₂, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        standardEmbeddingProlongation_apply, i₀, ↓reduceIte, one_mul, mul_one]
    rw [hentry, sq]
  · intro i _ hi
    have hne : (i : ℕ) ≠ (k : ℕ) := fun hval ↦ hi (Fin.ext hval)
    have hentry0 : (S * D₁ - D₂ * S) i k = 0 := by
      simp only [S, D₁, D₂, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        standardEmbeddingProlongation_apply, hne, ↓reduceIte, zero_mul, mul_zero, sub_self]
    rw [hentry0, mul_zero]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Fixed-time distance `D^2(Pa_n, Pa_{n+1} | c)` is bounded above by the spectral sum at `α = 1`
(`GDWEC.tex:1384-1397`). -/
theorem pathGraph_expDiffDistAtTime_le_sum (n : ℕ) (c : ℝ) :
    expDiffDistAtTime (fun P ↦ IsOrthoProlongation P)
      (SimpleGraph.pathGraph n) (SimpleGraph.pathGraph (n + 1)) c ≤
      ∑ k : Fin n,
        (Real.exp (c * pathLaplacianEig n k) -
          Real.exp (c * pathLaplacianEig (n + 1) ⟨k.1, Nat.lt_succ_of_lt k.isLt⟩)) ^ 2 := by
  have hle_alpha : expDiffDistAtTime (fun P ↦ IsOrthoProlongation P)
      (SimpleGraph.pathGraph n) (SimpleGraph.pathGraph (n + 1)) c ≤
      expDiffDistAtTimeAlpha (fun P ↦ IsOrthoProlongation P)
        (SimpleGraph.pathGraph n) (SimpleGraph.pathGraph (n + 1)) c 1 := by
    rw [expDiffDistAtTime_def]
    refine csInf_le ⟨0, ?_⟩ ⟨1, zero_lt_one, rfl⟩
    rintro r ⟨α, _, rfl⟩
    rw [expDiffDistAtTimeAlpha_def]
    exact Real.sInf_nonneg fun v ⟨Q, _, hv⟩ ↦ hv ▸ expDiffObj_nonneg _ _ _ _ Q
  have hle_P : expDiffDistAtTimeAlpha (fun P ↦ IsOrthoProlongation P)
      (SimpleGraph.pathGraph n) (SimpleGraph.pathGraph (n + 1)) c 1 ≤
      expDiffObj (SimpleGraph.pathGraph n) (SimpleGraph.pathGraph (n + 1)) c 1
        (pathSpectralProlongation n) := by
    rw [expDiffDistAtTimeAlpha_def]
    refine csInf_le ⟨0, ?_⟩
      ⟨pathSpectralProlongation n, isOrthoProlongation_pathSpectralProlongation n, rfl⟩
    rintro v ⟨Q, _, rfl⟩
    exact expDiffObj_nonneg _ _ _ _ Q
  exact hle_alpha.trans (hle_P.trans (expDiffObj_pathGraph_pathSpectralProlongation n c).le)

/-- Uniform `O(1 / n)` bound on the spectral sum of squared exponential eigenvalue differences
across all `k < n`: since `k < n`, `π k / n - π k / (n + 1) ≤ π / (n + 1)`, so each term is
`O(1 / (n + 1)^2)` uniformly in `k` and their sum over `k ∈ Fin n` is `≤ C(c) / (n + 1)`. -/
theorem pathGraph_sum_exp_diff_sq_le (n : ℕ) (c : ℝ) :
    (∑ k : Fin n,
      (Real.exp (c * pathLaplacianEig n k) -
        Real.exp (c * pathLaplacianEig (n + 1) ⟨k.1, Nat.lt_succ_of_lt k.isLt⟩)) ^ 2) ≤
      (2 * |c| * Real.exp (4 * |c|) * Real.pi) ^ 2 / ((n : ℝ) + 1) := by
  by_cases hn0 : n = 0
  · subst hn0
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let K : ℝ := 2 * |c| * Real.exp (4 * |c|) * Real.pi
  have hterm : ∀ k : Fin n,
      (Real.exp (c * pathLaplacianEig n k) -
        Real.exp (c * pathLaplacianEig (n + 1) ⟨k.1, Nat.lt_succ_of_lt k.isLt⟩)) ^ 2 ≤
        (K / ((n : ℝ) + 1)) ^ 2 := fun k ↦ by
    rw [pathLaplacianEig_def, pathLaplacianEig_def]
    have hlip := abs_exp_path_eig_sub_le c
      ((k.1 : ℝ) * Real.pi / (n : ℝ)) ((k.1 : ℝ) * Real.pi / ((n : ℝ) + 1))
    have hsub : |(k.1 : ℝ) * Real.pi / (n : ℝ) - (k.1 : ℝ) * Real.pi / ((n : ℝ) + 1)| ≤
        Real.pi / ((n : ℝ) + 1) := by
      have heq : (k.1 : ℝ) * Real.pi / (n : ℝ) - (k.1 : ℝ) * Real.pi / ((n : ℝ) + 1) =
          ((k.1 : ℝ) / (n : ℝ)) * (Real.pi / ((n : ℝ) + 1)) := by
        field_simp
        ring
      rw [heq, abs_of_nonneg (by positivity)]
      have hkn : (k.1 : ℝ) / (n : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]
        exact_mod_cast k.isLt.le
      calc ((k.1 : ℝ) / (n : ℝ)) * (Real.pi / ((n : ℝ) + 1))
          ≤ 1 * (Real.pi / ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hkn (by positivity)
        _ = Real.pi / ((n : ℝ) + 1) := one_mul _
    have habs_le :
        |Real.exp (c * (-2 + 2 * Real.cos ((k.1 : ℝ) * Real.pi / (n : ℝ)))) -
          Real.exp (c * (-2 + 2 * Real.cos ((k.1 : ℝ) * Real.pi / ((n : ℝ) + 1))))| ≤
          K / ((n : ℝ) + 1) := by
      calc |Real.exp (c * (-2 + 2 * Real.cos ((k.1 : ℝ) * Real.pi / (n : ℝ)))) -
              Real.exp (c * (-2 + 2 * Real.cos ((k.1 : ℝ) * Real.pi / ((n : ℝ) + 1))))|
          ≤ (2 * |c| * Real.exp (4 * |c|)) * (Real.pi / ((n : ℝ) + 1)) :=
            hlip.trans (mul_le_mul_of_nonneg_left hsub (by positivity))
        _ = K / ((n : ℝ) + 1) := by dsimp [K]; ring
    have hcast : ((⟨k.1, Nat.lt_succ_of_lt k.isLt⟩ : Fin (n + 1)).1 : ℝ) * Real.pi /
        ((n + 1 : ℕ) : ℝ) = (k.1 : ℝ) * Real.pi / ((n : ℝ) + 1) := by
      push_cast; rfl
    rw [hcast, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
  calc (∑ k : Fin n,
        (Real.exp (c * pathLaplacianEig n k) -
          Real.exp (c * pathLaplacianEig (n + 1) ⟨k.1, Nat.lt_succ_of_lt k.isLt⟩)) ^ 2)
      ≤ ∑ _k : Fin n, (K / ((n : ℝ) + 1)) ^ 2 := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (n : ℝ) * (K ^ 2 / ((n : ℝ) + 1) ^ 2) := by
        simp [div_pow]
    _ ≤ ((n : ℝ) + 1) * (K ^ 2 / ((n : ℝ) + 1) ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        linarith
    _ = K ^ 2 / ((n : ℝ) + 1) := by field_simp

private lemma expDiffDistAtTime_nonneg {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (C : Matrix V₂ V₁ ℝ → Prop)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (t : ℝ) :
    0 ≤ expDiffDistAtTime C G₁ G₂ t := by
  rw [expDiffDistAtTime_def]
  refine Real.sInf_nonneg ?_
  rintro r ⟨α, _, rfl⟩
  rw [expDiffDistAtTimeAlpha_def]
  exact Real.sInf_nonneg fun v ⟨Q, _, hv⟩ ↦ hv ▸ expDiffObj_nonneg _ _ _ _ Q

/-- **Theorem 7 (Fixed-Time Convergence)** (`thm:pa_lim_lem`, `GDWEC.tex:1377-1424`): for any fixed
diffusion time `c : ℝ`, `lim_{n → ∞} D^2(\mathrm{Pa}_n, \mathrm{Pa}_{n+1} \mid c) = 0`. -/
theorem pathGraph_expDiffDistAtTime_tendsto_zero (c : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        expDiffDistAtTime (fun P ↦ IsOrthoProlongation P)
          (SimpleGraph.pathGraph n) (SimpleGraph.pathGraph (n + 1)) c)
      atTop (nhds 0) := by
  let C_const : ℝ := (2 * |c| * Real.exp (4 * |c|) * Real.pi) ^ 2
  have hnonneg : ∀ n : ℕ, 0 ≤ expDiffDistAtTime (fun P ↦ IsOrthoProlongation P)
      (SimpleGraph.pathGraph n) (SimpleGraph.pathGraph (n + 1)) c :=
    fun n ↦ expDiffDistAtTime_nonneg _ _ _ c
  have hupper : ∀ n : ℕ, expDiffDistAtTime (fun P ↦ IsOrthoProlongation P)
      (SimpleGraph.pathGraph n) (SimpleGraph.pathGraph (n + 1)) c ≤
      C_const * (1 / ((n : ℝ) + 1)) := fun n ↦ by
    calc expDiffDistAtTime (fun P ↦ IsOrthoProlongation P)
          (SimpleGraph.pathGraph n) (SimpleGraph.pathGraph (n + 1)) c
        ≤ ∑ k : Fin n,
            (Real.exp (c * pathLaplacianEig n k) -
              Real.exp (c * pathLaplacianEig (n + 1) ⟨k.1, Nat.lt_succ_of_lt k.isLt⟩)) ^ 2 :=
          pathGraph_expDiffDistAtTime_le_sum n c
      _ ≤ C_const / ((n : ℝ) + 1) := pathGraph_sum_exp_diff_sq_le n c
      _ = C_const * (1 / ((n : ℝ) + 1)) := by ring
  have htend : Tendsto (fun n : ℕ ↦ C_const * (1 / ((n : ℝ) + 1))) atTop (nhds 0) := by
    simpa [mul_zero] using
      (tendsto_const_nhds (x := C_const)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend hnonneg hupper

/-- **Theorem 7** (`thm:pa_lim_lem`, `GDWEC.tex:1364-1425`): if a sequence of optimal diffusion
times `t_n` attaining `D^2(\mathrm{Pa}_n, \mathrm{Pa}_{n+1}) =
D^2(\mathrm{Pa}_n, \mathrm{Pa}_{n+1} \mid t_n)` converges to a finite limit `t_lim : ℝ`, then
`lim_{n → ∞} D^2(\mathrm{Pa}_n, \mathrm{Pa}_{n+1}) = 0`. -/
theorem pathGraph_expDiffDistSq_tendsto_zero {t_seq : ℕ → ℝ} {t_lim : ℝ}
    (ht_opt : ∀ n,
      expDiffDistSq (fun P ↦ IsOrthoProlongation P)
        (SimpleGraph.pathGraph n) (SimpleGraph.pathGraph (n + 1)) =
      expDiffDistAtTime (fun P ↦ IsOrthoProlongation P)
        (SimpleGraph.pathGraph n) (SimpleGraph.pathGraph (n + 1)) (t_seq n))
    (ht_lim : Tendsto t_seq atTop (nhds t_lim)) :
    Tendsto
      (fun n : ℕ ↦
        expDiffDistSq (fun P ↦ IsOrthoProlongation P)
          (SimpleGraph.pathGraph n) (SimpleGraph.pathGraph (n + 1)))
      atTop (nhds 0) := by
  let B : ℝ := |t_lim| + 1
  let K_B : ℝ := (2 * B * Real.exp (4 * B) * Real.pi) ^ 2
  have hev_t : ∀ᶠ n : ℕ in atTop, |t_seq n| ≤ B := by
    have hball : Metric.ball t_lim 1 ∈ nhds t_lim := Metric.ball_mem_nhds t_lim zero_lt_one
    filter_upwards [ht_lim hball] with n hn
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hn
    have h1 := abs_sub_abs_le_abs_sub (t_seq n) t_lim
    dsimp [B]
    linarith
  have hdom : ∀ᶠ n : ℕ in atTop,
      ‖expDiffDistSq (fun P ↦ IsOrthoProlongation P)
          (SimpleGraph.pathGraph n) (SimpleGraph.pathGraph (n + 1))‖ ≤
        K_B * (1 / ((n : ℝ) + 1)) := by
    filter_upwards [hev_t] with n htn
    rw [ht_opt n, Real.norm_eq_abs, abs_of_nonneg (expDiffDistAtTime_nonneg _ _ _ (t_seq n))]
    have hbase : expDiffDistAtTime (fun P ↦ IsOrthoProlongation P)
        (SimpleGraph.pathGraph n) (SimpleGraph.pathGraph (n + 1)) (t_seq n) ≤
        (2 * |t_seq n| * Real.exp (4 * |t_seq n|) * Real.pi) ^ 2 / ((n : ℝ) + 1) :=
      (pathGraph_expDiffDistAtTime_le_sum n (t_seq n)).trans
        (pathGraph_sum_exp_diff_sq_le n (t_seq n))
    have hK_mono : (2 * |t_seq n| * Real.exp (4 * |t_seq n|) * Real.pi) ^ 2 ≤ K_B := by
      dsimp [K_B]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      refine mul_le_mul_of_nonneg_right ?_ Real.pi_pos.le
      refine mul_le_mul (by linarith) ?_ (by positivity) (by dsimp [B]; positivity)
      exact Real.exp_le_exp.mpr (by linarith)
    calc expDiffDistAtTime (fun P ↦ IsOrthoProlongation P)
          (SimpleGraph.pathGraph n) (SimpleGraph.pathGraph (n + 1)) (t_seq n)
        ≤ (2 * |t_seq n| * Real.exp (4 * |t_seq n|) * Real.pi) ^ 2 / ((n : ℝ) + 1) := hbase
      _ ≤ K_B / ((n : ℝ) + 1) := div_le_div_of_nonneg_right hK_mono (by positivity)
      _ = K_B * (1 / ((n : ℝ) + 1)) := by ring
  have htend : Tendsto (fun n : ℕ ↦ K_B * (1 / ((n : ℝ) + 1))) atTop (nhds 0) := by
    simpa [mul_zero] using
      (tendsto_const_nhds (x := K_B)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  exact squeeze_zero_norm' hdom htend

end PathLimits
end Papers.arxiv_1909_04203
