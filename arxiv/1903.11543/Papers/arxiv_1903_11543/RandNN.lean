module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Heavner, Per-Gunnar Martinsson,
   "Efficient nuclear norm approximation via the randomized UTV algorithm", arXiv:1903.11543,
   https://arxiv.org/abs/1903.11543. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_1903_11543.BlockPerturbation
public import Papers.arxiv_1903_11543.Preliminaries
public import Papers.arxiv_1903_11543.SubspaceStep

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Multi-Step Blocked `randNN` Algorithm, Workspace Invariance, and End-to-End Error Bounds

Multi-step blocked randomized nuclear-norm estimation (`randNN`), independent Gaussian sketch
ensembles, workspace-vs-UTV Frobenius off-diagonal invariance, exact block-diagonal singular-value
and Schatten-norm identification, end-to-end Mirsky–Stewart singular-value and nuclear-norm error
bounds, threshold stopping, general rectangular extension, and concrete `4 × 4` non-degenerate
intended-domain verification from Nathan Heavner and Per-Gunnar Martinsson, *"Efficient nuclear norm
approximation via the randomized UTV algorithm"* (`arXiv:1903.11543v1`), proved in Lean with
standard axioms.

## Main declarations

* **Multi-step Gaussian sketch bundle and probability law**: `numStepCalls`, `numStepCalls_def`,
  `numStepCalls_of_le`, `numStepCalls_of_lt`, `numStepCalls_add_one_eq_ceil_div`, `RandNNSketches`,
  `RandNNSketches.head`, `RandNNSketches.tail`, `RandNNSketches.cast`, `randNNGaussianMeasure`,
  `isProbabilityMeasure_randNNGaussianMeasure`.
* **Descending tuple sorting**: `sortDesc`, `sortDesc_def`, `antitone_sortDesc`, `sum_sortDesc`,
  `sum_comp_sortDesc`, `sortDesc_eq_self_of_antitone`.
* **Blocked `randNN` state, recursion, and workspace invariance**: `blockAssemble`,
  `liftTailOrthogonal`, `RandNNState`, `randNNRun`, `randNNRun_of_le`, `randNNRun_of_lt`,
  `isUTVFactorization_randNNRun`, `randNNRun_utv_eval`, `isUpperTrapezoidal_randNNRun_workspaceT`,
  `isBlockUpperTrapezoidal_randNNRun_utv`, `isBlockUpperTrapezoidal_randNNRun_workspaceT`,
  `card_blockOffDiagPart_randNNRun_workspaceT_le`, `randNNRun_ss_nonneg`,
  `blockDiagPart_randNNRun_workspaceT`, `frobenius_norm_blockOffDiagPart_randNNRun_workspaceT`,
  `rawWorkspaceT_randNNRun_square_singularValues`, `rawWorkspaceT_randNNRun_square_nuclearNorm`,
  `frobenius_norm_blockOffDiagPart_rawWorkspaceT_square`,
  `sortDesc_randNNRun_ss_eq_singularValues_blockDiagPart`,
  `randNNRun_ss_sum_eq_nuclearNorm_blockDiagPart`,
  `randNNRun_ss_rpow_eq_schattenNorm_blockDiagPart`,
  `randNNRun_ss_rpow_eq_schattenNorm_blockDiagPart_square`,
  `randNNRun_ss_sum_rpow_eq_schattenNorm_rpow`.
* **End-to-end Mirsky–Stewart, nuclear-norm, relative, exactness, and rectangular bounds**:
  `randNNRun_mirsky_error_bound`, `randNNRun_abs_singularValues_sub_le`,
  `randNNRun_nuclearNorm_error_bound`, `randNNRun_nuclearNorm_error_bound_le_nuclearNorm`,
  `randNNRun_relative_error_bound`, `randNNRun_exact_of_blockOffDiagPart_eq_zero`,
  `randNNRun_exact_of_le`, `randNNRun_tallSliceCounterexample`, `RandNNRectResult`, `randNNRect`,
  `randNNRect_mirsky_error_bound`, `randNNRect_nuclearNorm_error_bound`.
* **Threshold stopping and `4 × 4` intended-domain witness**: `stoppedNuclearEstimate`,
  `abs_sum_sub_stoppedNuclearEstimate_le`, `abs_sum_sub_stoppedNuclearEstimate_le_mul`,
  `abs_nuclearNorm_sub_stoppedNuclearEstimate_randNNRun_le`, `intendedDomainMatrix4x4`,
  `intendedDomainSketch0`, `intendedDomainSketches4x4`, `intendedDomainMatrix4x4_joint_witness`.

## Source correspondence

Corresponds to `nuc-norm.tex` (`arXiv:1903.11543v1`):
* Remark 1 (lines 178–180): `stoppedNuclearEstimate`, `abs_sum_sub_stoppedNuclearEstimate_le`,
  `abs_nuclearNorm_sub_stoppedNuclearEstimate_randNNRun_le`.
* Figure 1 (`randNN`, lines 189–208): `numStepCalls`,
  `RandNNSketches`, `randNNGaussianMeasure`, `RandNNState`, `randNNRun`, `rawWorkspaceT` square
  equivalence, and `randNNRun_tallSliceCounterexample`.
* Section 4 (lines 258–268 & Equation (2)): `isUTVFactorization_randNNRun`,
  `frobenius_norm_blockOffDiagPart_randNNRun_workspaceT`,
  `sortDesc_randNNRun_ss_eq_singularValues_blockDiagPart`,
  `randNNRun_ss_sum_eq_nuclearNorm_blockDiagPart`, `randNNRun_mirsky_error_bound`,
  `randNNRun_nuclearNorm_error_bound`, `randNNRect_mirsky_error_bound`.
* Section 5.2 (line 315): `randNNRun_relative_error_bound`.

## Formalization notes

In Figure 1 (line 204) of `arXiv:1903.11543v1`, the terminal `else` branch evaluates
`svd(T(I1, J1))` rather than `svd(T([I1 I2], J1))` when `m > n`. In `RandNNState`, `utv` and
`workspaceT` reduce the full `m × n` terminal panel (`qrUpperFactor A`, recovering the exact
singular values and nuclear norm `√17 + √10` on `tallSliceCounterexample`), while `rawWorkspaceT`
omits the terminal-panel QR and is proved spectrally and Frobenius-equivalent on all square inputs
(`m = n`). See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1903_11543

open MeasureTheory TauCeti.Probability
open scoped Matrix InnerProductSpace

/-! ### 1. Multi-Step Gaussian Sketch Bundle & Probability Law -/

section SketchBundleAndMeasure

/-- Number of `stepNN` calls executed by `randNN` on an `m × n` matrix at block size `b`. -/
def numStepCalls (n b : ℕ) : ℕ := (n - 1) / b
/-- Definitional expansion of `numStepCalls`. -/
theorem numStepCalls_def (n b : ℕ) : numStepCalls n b = (n - 1) / b := rfl

/-- When `n ≤ b`, the matrix fits in a single terminal panel and `numStepCalls n b = 0`. -/
@[simp, grind =] theorem numStepCalls_of_le {n b : ℕ} (h : n ≤ b) : numStepCalls n b = 0 := by
  rw [numStepCalls_def]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · exact Nat.div_eq_of_lt (by omega)

/-- For `1 ≤ b` and `b < n`, peeling off `b` columns decreases `numStepCalls` by `1`. -/
theorem numStepCalls_of_lt {n b : ℕ} (hb : 1 ≤ b) (hbn : b < n) :
    numStepCalls n b = numStepCalls (n - b) b + 1 := by
  rw [numStepCalls_def, numStepCalls_def, show n - 1 = (n - b - 1) + b by omega,
    Nat.add_div_right _ hb]

/-- For `1 ≤ n` and `1 ≤ b`, `numStepCalls n b + 1` equals `(n + b - 1) / b` (`= ⌈n / b⌉`). -/
theorem numStepCalls_add_one_eq_ceil_div {n b : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b) :
    numStepCalls n b + 1 = (n + b - 1) / b := by
  rw [numStepCalls_def, show n + b - 1 = (n - 1) + b by omega, Nat.add_div_right _ hb]

/-- Dependent tuple of Gaussian test matrices across the `numStepCalls n b` steps of `randNN`. -/
abbrev RandNNSketches (m n b : ℕ) : Type :=
  (s : Fin (numStepCalls n b)) → Matrix (Fin (m - s.1 * b)) (Fin b) ℝ

/-- Leading `m × b` test matrix `G₀` extracted from `G : RandNNSketches m n b` when `b < n`. -/
def RandNNSketches.head {m n b : ℕ} (hb : 1 ≤ b) (hbn : b < n)
    (G : RandNNSketches m n b) : Matrix (Fin m) (Fin b) ℝ :=
  (G ⟨0, by rw [numStepCalls_of_lt hb hbn]; omega⟩).submatrix (finCongr (by simp)) id
/-- Definitional expansion of `RandNNSketches.head`. -/
theorem RandNNSketches.head_def {m n b : ℕ} (hb : 1 ≤ b) (hbn : b < n)
    (G : RandNNSketches m n b) : RandNNSketches.head hb hbn G =
      (G ⟨0, by rw [numStepCalls_of_lt hb hbn]; omega⟩).submatrix (finCongr (by simp)) id := rfl
/-- Entrywise evaluation of `RandNNSketches.head`. -/
@[simp, grind =] theorem RandNNSketches.head_apply {m n b : ℕ} (hb : 1 ≤ b) (hbn : b < n)
    (G : RandNNSketches m n b) (i : Fin m) (j : Fin b) :
    RandNNSketches.head hb hbn G i j =
      G ⟨0, by rw [numStepCalls_of_lt hb hbn]; omega⟩ (finCongr (by simp) i) j := rfl

/-- Trailing sketch bundle `RandNNSketches (m - b) (n - b) b` for the recursive block step. -/
def RandNNSketches.tail {m n b : ℕ} (hb : 1 ≤ b) (hbn : b < n)
    (G : RandNNSketches m n b) : RandNNSketches (m - b) (n - b) b := fun s' ↦
  (G ⟨s'.1 + 1, by rw [numStepCalls_of_lt hb hbn]; omega⟩).submatrix
    (finCongr (by rw [Nat.sub_sub]; ring_nf)) id
/-- Definitional expansion of `RandNNSketches.tail`. -/
theorem RandNNSketches.tail_def {m n b : ℕ} (hb : 1 ≤ b) (hbn : b < n)
    (G : RandNNSketches m n b) : RandNNSketches.tail hb hbn G = fun s' ↦
      (G ⟨s'.1 + 1, by rw [numStepCalls_of_lt hb hbn]; omega⟩).submatrix
        (finCongr (by rw [Nat.sub_sub]; ring_nf)) id := rfl
/-- Entrywise evaluation of `RandNNSketches.tail`. -/
@[simp, grind =] theorem RandNNSketches.tail_apply {m n b : ℕ} (hb : 1 ≤ b) (hbn : b < n)
    (G : RandNNSketches m n b) (s' : Fin (numStepCalls (n - b) b))
    (i : Fin ((m - b) - s'.1 * b)) (j : Fin b) :
    RandNNSketches.tail hb hbn G s' i j =
      G ⟨s'.1 + 1, by rw [numStepCalls_of_lt hb hbn]; omega⟩
        (finCongr (by rw [Nat.sub_sub]; ring_nf) i) j := rfl

/-- Reindex `RandNNSketches` along dimension equalities `hm : m₁ = m₂` and `hn : n₁ = n₂`. -/
def RandNNSketches.cast {m₁ m₂ n₁ n₂ b : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (G : RandNNSketches m₁ n₁ b) : RandNNSketches m₂ n₂ b := hm ▸ hn ▸ G
/-- Definitional expansion of `RandNNSketches.cast`. -/
theorem RandNNSketches.cast_def {m₁ m₂ n₁ n₂ b : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (G : RandNNSketches m₁ n₁ b) : RandNNSketches.cast hm hn G = hm ▸ hn ▸ G := rfl

/-- Independent standard Gaussian product law on `RandNNSketches m n b`. -/
noncomputable def randNNGaussianMeasure (m n b : ℕ) : Measure (RandNNSketches m n b) :=
  Measure.pi fun s ↦ stdGaussianMatrix (m - s.1 * b) b
/-- Definitional expansion of `randNNGaussianMeasure`. -/
theorem randNNGaussianMeasure_def (m n b : ℕ) :
    randNNGaussianMeasure m n b = Measure.pi fun s ↦ stdGaussianMatrix (m - s.1 * b) b := rfl

/-- `randNNGaussianMeasure m n b` is a probability measure for all `m, n, b`. -/
instance isProbabilityMeasure_randNNGaussianMeasure (m n b : ℕ) :
    IsProbabilityMeasure (randNNGaussianMeasure m n b) := by
  rw [randNNGaussianMeasure_def]; infer_instance

/-- Coordinate projection at step `s` pushes `randNNGaussianMeasure` to `stdGaussianMatrix`. -/
theorem measurePreserving_eval_randNNGaussianMeasure (m n b : ℕ) (s : Fin (numStepCalls n b)) :
    MeasurePreserving (Function.eval s) (randNNGaussianMeasure m n b)
      (stdGaussianMatrix (m - s.1 * b) b) := by
  rw [randNNGaussianMeasure_def]
  exact measurePreserving_eval (fun s ↦ stdGaussianMatrix (m - s.1 * b) b) s

end SketchBundleAndMeasure

/-! ### 2. Descending Tuple Sorting (`sortDesc`) -/

section DescendingSort

/-- Rearranges `v : Fin n → ℝ` into nonincreasing (antitone) order via `Tuple.sort` and
`Fin.revPerm`. -/
noncomputable def sortDesc {n : ℕ} (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ v ((Tuple.sort v) (Fin.revPerm i))
/-- Definitional expansion of `sortDesc`. -/
theorem sortDesc_def {n : ℕ} (v : Fin n → ℝ) :
    sortDesc v = fun i ↦ v ((Tuple.sort v) (Fin.revPerm i)) := rfl
/-- Pointwise evaluation of `sortDesc`. -/
@[simp, grind =] theorem sortDesc_apply {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    sortDesc v i = v ((Tuple.sort v) (Fin.revPerm i)) := rfl

/-- `sortDesc v` is antitone (nonincreasing). -/
theorem antitone_sortDesc {n : ℕ} (v : Fin n → ℝ) : Antitone (sortDesc v) :=
  fun _ _ hab ↦ Tuple.monotone_sort v (Fin.rev_le_rev.mpr hab)

/-- `sortDesc` preserves sums of any function `f` across all entries. -/
theorem sum_comp_sortDesc {n : ℕ} (f : ℝ → ℝ) (v : Fin n → ℝ) :
    ∑ i : Fin n, f (sortDesc v i) = ∑ j : Fin n, f (v j) :=
  Fintype.sum_equiv (Fin.revPerm.trans (Tuple.sort v))
    (fun i ↦ f (sortDesc v i)) (fun j ↦ f (v j)) fun _ ↦ rfl

/-- `sortDesc` preserves the sum of entries `∑ i, sortDesc v i = ∑ j, v j`. -/
@[grind =] theorem sum_sortDesc {n : ℕ} (v : Fin n → ℝ) :
    ∑ i : Fin n, sortDesc v i = ∑ j : Fin n, v j := sum_comp_sortDesc id v

/-- If `v` is already antitone, `sortDesc v = v`. -/
theorem sortDesc_eq_self_of_antitone {n : ℕ} {v : Fin n → ℝ} (hv : Antitone v) :
    sortDesc v = v := by
  change v ∘ ((Tuple.sort v * Fin.revPerm : Equiv.Perm (Fin n)) : Fin n → Fin n) =
    v ∘ (Equiv.refl (Fin n) : Fin n → Fin n)
  exact Tuple.unique_antitone (antitone_sortDesc v) hv

private lemma singularValues_diagonal_eq_sortDesc {n : ℕ} {v : Fin n → ℝ}
    (hv : ∀ j : Fin n, 0 ≤ v j) (i : Fin n) :
    ((Matrix.diagonal v).toEuclideanLin).singularValues i = sortDesc v i := by
  let π : Fin n ≃ Fin n := Fin.revPerm.trans (Tuple.sort v)
  have hnorm (k : Fin n) : ‖v (π k)‖ = sortDesc v k := by
    simp [π, Real.norm_eq_abs, abs_of_nonneg (hv _)]
  have hπ : Antitone fun k : Fin n ↦ ‖v (π k)‖ := fun a c hac ↦ by
    dsimp only; rw [hnorm c, hnorm a]; exact antitone_sortDesc v hac
  simpa only [Matrix.toEuclideanLin_eq_toLin_orthonormal, hnorm i] using
    Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin n) ℝ) v π hπ i

private lemma sortDesc_comp_finCongr {k l : ℕ} (h : k = l) (v : Fin l → ℝ) (i : Fin k) :
    sortDesc (v ∘ finCongr h) i = sortDesc v (finCongr h i) := by subst h; rfl

end DescendingSort

/-! ### 3. Block Assembly & Private Spectral Helpers -/

section BlockAssemblyAndHelpers

/-- Assemble an `m × n` matrix from `2 × 2` blocks at split `b` (`b ≤ m`, `b ≤ n`) via
`finSplitEquiv`. -/
def blockAssemble {m n b : ℕ} (hb_m : b ≤ m) (hb_n : b ≤ n)
    (M₁₁ : Matrix (Fin b) (Fin b) ℝ) (M₁₂ : Matrix (Fin b) (Fin (n - b)) ℝ)
    (M₂₁ : Matrix (Fin (m - b)) (Fin b) ℝ) (M₂₂ : Matrix (Fin (m - b)) (Fin (n - b)) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).submatrix (finSplitEquiv hb_m).symm (finSplitEquiv hb_n).symm

/-- Definitional expansion of `blockAssemble`. -/
theorem blockAssemble_def {m n b : ℕ} (hb_m : b ≤ m) (hb_n : b ≤ n)
    (M₁₁ : Matrix (Fin b) (Fin b) ℝ) (M₁₂ : Matrix (Fin b) (Fin (n - b)) ℝ)
    (M₂₁ : Matrix (Fin (m - b)) (Fin b) ℝ) (M₂₂ : Matrix (Fin (m - b)) (Fin (n - b)) ℝ) :
    blockAssemble hb_m hb_n M₁₁ M₁₂ M₂₁ M₂₂ =
      (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).submatrix
        (finSplitEquiv hb_m).symm (finSplitEquiv hb_n).symm := rfl

/-- Extracting the top-left `b × b` block of `blockAssemble` recovers `M₁₁`. -/
@[simp, grind =] theorem topLeftBlock_blockAssemble {m n b : ℕ} (hb_m : b ≤ m) (hb_n : b ≤ n)
    (M₁₁ : Matrix (Fin b) (Fin b) ℝ) (M₁₂ : Matrix (Fin b) (Fin (n - b)) ℝ)
    (M₂₁ : Matrix (Fin (m - b)) (Fin b) ℝ) (M₂₂ : Matrix (Fin (m - b)) (Fin (n - b)) ℝ) :
    topLeftBlock (blockAssemble hb_m hb_n M₁₁ M₁₂ M₂₁ M₂₂) hb_m hb_n = M₁₁ := by
  ext i j; simp [topLeftBlock_apply, blockAssemble]

/-- Extracting the top-right `b × (n - b)` block of `blockAssemble` recovers `M₁₂`. -/
@[simp, grind =] theorem topRightBlock_blockAssemble {m n b : ℕ} (hb_m : b ≤ m) (hb_n : b ≤ n)
    (M₁₁ : Matrix (Fin b) (Fin b) ℝ) (M₁₂ : Matrix (Fin b) (Fin (n - b)) ℝ)
    (M₂₁ : Matrix (Fin (m - b)) (Fin b) ℝ) (M₂₂ : Matrix (Fin (m - b)) (Fin (n - b)) ℝ) :
    topRightBlock (blockAssemble hb_m hb_n M₁₁ M₁₂ M₂₁ M₂₂) hb_m hb_n = M₁₂ := by
  ext i j; simp [topRightBlock_apply, blockAssemble]

/-- Extracting the bottom-left `(m - b) × b` block of `blockAssemble` recovers `M₂₁`. -/
@[simp, grind =] theorem botLeftBlock_blockAssemble {m n b : ℕ} (hb_m : b ≤ m) (hb_n : b ≤ n)
    (M₁₁ : Matrix (Fin b) (Fin b) ℝ) (M₁₂ : Matrix (Fin b) (Fin (n - b)) ℝ)
    (M₂₁ : Matrix (Fin (m - b)) (Fin b) ℝ) (M₂₂ : Matrix (Fin (m - b)) (Fin (n - b)) ℝ) :
    botLeftBlock (blockAssemble hb_m hb_n M₁₁ M₁₂ M₂₁ M₂₂) hb_m hb_n = M₂₁ := by
  ext i j; simp [botLeftBlock_apply, blockAssemble]

/-- Extracting the bottom-right `(m - b) × (n - b)` block of `blockAssemble` recovers `M₂₂`. -/
@[simp, grind =] theorem botRightBlock_blockAssemble {m n b : ℕ} (hb_m : b ≤ m) (hb_n : b ≤ n)
    (M₁₁ : Matrix (Fin b) (Fin b) ℝ) (M₁₂ : Matrix (Fin b) (Fin (n - b)) ℝ)
    (M₂₁ : Matrix (Fin (m - b)) (Fin b) ℝ) (M₂₂ : Matrix (Fin (m - b)) (Fin (n - b)) ℝ) :
    botRightBlock (blockAssemble hb_m hb_n M₁₁ M₁₂ M₂₁ M₂₂) hb_m hb_n = M₂₂ := by
  ext i j; simp [botRightBlock_apply, blockAssemble]

private lemma eq_blockAssemble_of_botLeftBlock_eq_zero {m n b : ℕ}
    {M : Matrix (Fin m) (Fin n) ℝ} {hb_m : b ≤ m} {hb_n : b ≤ n}
    (h₂₁ : botLeftBlock M hb_m hb_n = 0) :
    M = blockAssemble hb_m hb_n (topLeftBlock M hb_m hb_n) (topRightBlock M hb_m hb_n)
      0 (botRightBlock M hb_m hb_n) := by
  ext i j
  obtain ⟨x, rfl⟩ := (finSplitEquiv hb_m).surjective i
  obtain ⟨y, rfl⟩ := (finSplitEquiv hb_n).surjective j
  have hsub := congrFun (congrFun (submatrix_finSplitEquiv_eq_fromBlocks M hb_m hb_n) x) y
  rw [h₂₁] at hsub; simpa [blockAssemble] using hsub

private lemma blockAssemble_mul {m p n b : ℕ} (hb_m : b ≤ m) (hb_p : b ≤ p) (hb_n : b ≤ n)
    (A₁₁ : Matrix (Fin b) (Fin b) ℝ) (A₁₂ : Matrix (Fin b) (Fin (p - b)) ℝ)
    (A₂₁ : Matrix (Fin (m - b)) (Fin b) ℝ) (A₂₂ : Matrix (Fin (m - b)) (Fin (p - b)) ℝ)
    (B₁₁ : Matrix (Fin b) (Fin b) ℝ) (B₁₂ : Matrix (Fin b) (Fin (n - b)) ℝ)
    (B₂₁ : Matrix (Fin (p - b)) (Fin b) ℝ) (B₂₂ : Matrix (Fin (p - b)) (Fin (n - b)) ℝ) :
    blockAssemble hb_m hb_p A₁₁ A₁₂ A₂₁ A₂₂ * blockAssemble hb_p hb_n B₁₁ B₁₂ B₂₁ B₂₂ =
      blockAssemble hb_m hb_n (A₁₁ * B₁₁ + A₁₂ * B₂₁) (A₁₁ * B₁₂ + A₁₂ * B₂₂)
        (A₂₁ * B₁₁ + A₂₂ * B₂₁) (A₂₁ * B₁₂ + A₂₂ * B₂₂) := by
  rw [blockAssemble, blockAssemble, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]; rfl

private lemma blockAssemble_transpose {m n b : ℕ} (hb_m : b ≤ m) (hb_n : b ≤ n)
    (M₁₁ : Matrix (Fin b) (Fin b) ℝ) (M₁₂ : Matrix (Fin b) (Fin (n - b)) ℝ)
    (M₂₁ : Matrix (Fin (m - b)) (Fin b) ℝ) (M₂₂ : Matrix (Fin (m - b)) (Fin (n - b)) ℝ) :
    (blockAssemble hb_m hb_n M₁₁ M₁₂ M₂₁ M₂₂)ᵀ = blockAssemble hb_n hb_m M₁₁ᵀ M₂₁ᵀ M₁₂ᵀ M₂₂ᵀ := by
  rw [blockAssemble, Matrix.transpose_submatrix, Matrix.fromBlocks_transpose]; rfl

private lemma blockAssemble_one {d b : ℕ} (hb : b ≤ d) :
    blockAssemble hb hb (1 : Matrix (Fin b) (Fin b) ℝ) 0 0
      (1 : Matrix (Fin (d - b)) (Fin (d - b)) ℝ) = 1 := by
  rw [blockAssemble, Matrix.fromBlocks_one]
  ext i j; simp [Matrix.one_apply, (finSplitEquiv hb).symm.injective.eq_iff]

/-- Embed a trailing orthogonal matrix `Q ∈ O(d - b)` into `O(d)` as `diag(I_b, Q)`. -/
def liftTailOrthogonal {d b : ℕ} (hb : b ≤ d)
    (Q : Matrix.orthogonalGroup (Fin (d - b)) ℝ) : Matrix.orthogonalGroup (Fin d) ℝ :=
  ⟨blockAssemble hb hb 1 0 0 (Q : Matrix (Fin (d - b)) (Fin (d - b)) ℝ), by
    rw [Matrix.mem_orthogonalGroup_iff]
    have hQ := (Matrix.mem_orthogonalGroup_iff (Fin (d - b)) ℝ).mp Q.2
    rw [blockAssemble_transpose, blockAssemble_mul]; simp [hQ, blockAssemble_one]⟩

/-- Definitional expansion of `liftTailOrthogonal`. -/
theorem liftTailOrthogonal_def {d b : ℕ} (hb : b ≤ d)
    (Q : Matrix.orthogonalGroup (Fin (d - b)) ℝ) :
    (liftTailOrthogonal hb Q : Matrix (Fin d) (Fin d) ℝ) =
      blockAssemble hb hb 1 0 0 (Q : Matrix (Fin (d - b)) (Fin (d - b)) ℝ) := rfl

private lemma isUpperTrapezoidal_blockAssemble {m n b : ℕ} (hb_m : b ≤ m) (hb_n : b ≤ n)
    {M₁₁ : Matrix (Fin b) (Fin b) ℝ} (h₁₁ : M₁₁.IsUpperTriangular)
    (M₁₂ : Matrix (Fin b) (Fin (n - b)) ℝ)
    {M₂₂ : Matrix (Fin (m - b)) (Fin (n - b)) ℝ} (h₂₂ : M₂₂.IsUpperTrapezoidal) :
    (blockAssemble hb_m hb_n M₁₁ M₁₂ 0 M₂₂).IsUpperTrapezoidal := by
  rw [Matrix.isUpperTrapezoidal_iff]; intro i j hij
  obtain ⟨a | a, rfl⟩ := (finSplitEquiv hb_m).surjective i <;>
    obtain ⟨c | c, rfl⟩ := (finSplitEquiv hb_n).surjective j
  · simp only [finSplitEquiv_inl, val_leadIdx] at hij
    simpa [blockAssemble] using h₁₁ (Fin.lt_def.mpr hij)
  · simp only [finSplitEquiv_inl, finSplitEquiv_inr, val_leadIdx, val_tailIdx] at hij; omega
  · simp [blockAssemble]
  · simp only [finSplitEquiv_inr, val_tailIdx] at hij
    simpa [blockAssemble] using Matrix.isUpperTrapezoidal_iff.mp h₂₂ a c (by omega)

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_mul_orthogonal {p k : ℕ} (M : Matrix (Fin p) (Fin k) ℝ)
    (Q : Matrix.orthogonalGroup (Fin k) ℝ) :
    ‖M * (Q : Matrix (Fin k) (Fin k) ℝ)‖ = ‖M‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hQQ := (Matrix.mem_orthogonalGroup_iff (Fin k) ℝ).mp Q.2
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  have hgram : (M * (Q : Matrix (Fin k) (Fin k) ℝ))ᵀ * (M * (Q : Matrix (Fin k) (Fin k) ℝ)) =
      (Q : Matrix (Fin k) (Fin k) ℝ)ᵀ * (Mᵀ * M) * (Q : Matrix (Fin k) (Fin k) ℝ) := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hgram, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQQ, Matrix.one_mul]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_blockOffDiagPart_blockAssemble {m n b : ℕ}
    (hb_m : b ≤ m) (hb_n : b ≤ n) (M₁₁ : Matrix (Fin b) (Fin b) ℝ)
    (M₁₂ : Matrix (Fin b) (Fin (n - b)) ℝ) (M₂₂ : Matrix (Fin (m - b)) (Fin (n - b)) ℝ) :
    ‖blockOffDiagPart b (blockAssemble hb_m hb_n M₁₁ M₁₂ 0 M₂₂)‖ ^ 2 =
      ‖M₁₂‖ ^ 2 + ‖blockOffDiagPart b M₂₂‖ ^ 2 := by
  have h21 : ∀ (i : Fin (m - b)) (j : Fin b),
      (blockAssemble hb_m hb_n M₁₁ M₁₂ 0 M₂₂) ⟨b + i.1, by omega⟩ ⟨j.1, by omega⟩ = 0 :=
    fun i j ↦ by
      change botLeftBlock (blockAssemble hb_m hb_n M₁₁ M₁₂ 0 M₂₂) hb_m hb_n i j = 0
      rw [botLeftBlock_blockAssemble]; rfl
  rw [frobenius_norm_sq_blockOffDiagPart_split hb_m hb_n h21]
  change ‖topRightBlock (blockAssemble hb_m hb_n M₁₁ M₁₂ 0 M₂₂) hb_m hb_n‖ ^ 2 +
    ‖blockOffDiagPart b (botRightBlock (blockAssemble hb_m hb_n M₁₁ M₁₂ 0 M₂₂) hb_m hb_n)‖ ^ 2 = _
  rw [topRightBlock_blockAssemble, botRightBlock_blockAssemble]

private def liftSplitUnitary {n b : ℕ} (hb_n : b ≤ n)
    (U₁ : Matrix.unitaryGroup (Fin b) ℝ) (U₂ : Matrix.unitaryGroup (Fin (n - b)) ℝ) :
    Matrix.unitaryGroup (Fin n) ℝ :=
  let U_blk : Matrix.unitaryGroup (Fin b ⊕ Fin (n - b)) ℝ :=
    ⟨Matrix.fromBlocks U₁.1 0 0 U₂.1, by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      have h₁ : U₁.1 * U₁.1ᵀ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U₁.2
      have h₂ : U₂.1 * U₂.1ᵀ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U₂.2
      simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, h₁, h₂, Matrix.fromBlocks_one]⟩
  ⟨(U_blk : Matrix _ _ ℝ).submatrix (finSplitEquiv hb_n).symm (finSplitEquiv hb_n).symm,
    Matrix.submatrix_equiv_mem_unitary.mpr U_blk.2⟩

private lemma submatrix_mul_of_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : β ≃ α) (A B : Matrix α α ℝ) :
    (A * B).submatrix e e = A.submatrix e e * B.submatrix e e := by
  ext i j; simp only [Matrix.submatrix_apply, Matrix.mul_apply, ← e.sum_comp]

private lemma submatrix_mul_three_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : β ≃ α) (A B C : Matrix α α ℝ) :
    (A * B * C).submatrix e e = A.submatrix e e * B.submatrix e e * C.submatrix e e := by
  rw [submatrix_mul_of_equiv, submatrix_mul_of_equiv]

private lemma singularValues_qrUpperFactor {p k : ℕ} (M : Matrix (Fin p) (Fin k) ℝ) :
    ((qrUpperFactor M).toEuclideanLin).singularValues = (M.toEuclideanLin).singularValues := by
  rw [qrUpperFactor_def]
  let Qt : Matrix.orthogonalGroup (Fin p) ℝ :=
    ⟨(qrOrthogonalFactor M : Matrix (Fin p) (Fin p) ℝ)ᵀ,
      (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mpr <| by
        simpa using (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp (qrOrthogonalFactor M).2⟩
  exact singularValues_orthogonal_mul Qt M

private lemma singularValues_blockDiagPart_eq_rowSliceIdx_leadIdx {m n : ℕ} (b : ℕ) (hmn : n ≤ m)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    ((blockDiagPart b M).toEuclideanLin).singularValues =
      ((rowSliceIdx (blockDiagPart b M) (leadIdx hmn)).toEuclideanLin).singularValues := by
  refine LinearMap.singularValues_eq_of_norm_apply_eq fun x ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Equiv.sum_comp (finSplitEquiv hmn), Fintype.sum_sum_type]
  have hlead : ∑ a : Fin n,
      ‖(((blockDiagPart b M).toEuclideanLin x).ofLp (finSplitEquiv hmn (Sum.inl a)))‖ ^ 2 =
      ∑ a : Fin n,
      ‖(((rowSliceIdx (blockDiagPart b M) (leadIdx hmn)).toEuclideanLin x).ofLp a)‖ ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ by congr 2
  have htail : ∑ c : Fin (m - n),
      ‖(((blockDiagPart b M).toEuclideanLin x).ofLp (finSplitEquiv hmn (Sum.inr c)))‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun c _ ↦ by
      have hc0 : (((blockDiagPart b M).toEuclideanLin x).ofLp (tailIdx hmn c)) = 0 := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          show ¬ n + c.1 < n by omega]
      simp [finSplitEquiv_inr, hc0]
  rw [hlead, htail, add_zero]

private lemma shift_div_eq_iff {b : ℕ} (hb : 1 ≤ b) (i j : ℕ) :
    (b + i) / b = (b + j) / b ↔ i / b = j / b := by
  rw [add_comm b i, Nat.add_div_right i hb, add_comm b j, Nat.add_div_right j hb]; omega

private lemma blockDiagPart_blockAssemble_eq {m n b : ℕ} (hb : 1 ≤ b) (hb_m : b ≤ m) (hb_n : b ≤ n)
    (T₁₁ : Matrix (Fin b) (Fin b) ℝ) (M₁₂ N₁₂ : Matrix (Fin b) (Fin (n - b)) ℝ)
    {M₂₂ N₂₂ : Matrix (Fin (m - b)) (Fin (n - b)) ℝ}
    (h₂₂ : blockDiagPart b M₂₂ = blockDiagPart b N₂₂) :
    blockDiagPart b (blockAssemble hb_m hb_n T₁₁ M₁₂ 0 M₂₂) =
      blockDiagPart b (blockAssemble hb_m hb_n T₁₁ N₁₂ 0 N₂₂) := by
  ext i j
  obtain ⟨a | a, rfl⟩ := (finSplitEquiv hb_m).surjective i <;>
    obtain ⟨c | c, rfl⟩ := (finSplitEquiv hb_n).surjective j
  · simp [blockDiagPart_apply, blockAssemble]
  · have hne : a.1 / b ≠ (b + c.1) / b := by
      rw [Nat.div_eq_of_lt a.2, add_comm b, Nat.add_div_right _ hb]; simp
    simp [blockDiagPart_apply, hne]
  · simp [blockDiagPart_apply, blockAssemble]
  · have hentry := congrFun (congrFun h₂₂ a) c
    simp only [blockDiagPart_apply, finSplitEquiv_inr, val_tailIdx, shift_div_eq_iff hb] at hentry ⊢
    split_ifs with h1
    · have h2 : a.1 < n - b ∧ a.1 / b = c.1 / b := ⟨by omega, h1.2⟩
      simp only [h2, and_self, ↓reduceIte] at hentry
      simpa [blockAssemble] using hentry
    · rfl

private lemma submatrix_rowSliceIdx_blockDiagPart_blockAssemble {m n b : ℕ}
    (hb : 1 ≤ b) (hmn : n ≤ m) (hb_n : b ≤ n)
    (T₁₁ : Matrix (Fin b) (Fin b) ℝ) (M₁₂ : Matrix (Fin b) (Fin (n - b)) ℝ)
    (M₂₂ : Matrix (Fin (m - b)) (Fin (n - b)) ℝ) :
    (rowSliceIdx (blockDiagPart b (blockAssemble (hb_n.trans hmn) hb_n T₁₁ M₁₂ 0 M₂₂))
        (leadIdx hmn)).submatrix (finSplitEquiv hb_n) (finSplitEquiv hb_n) =
      Matrix.fromBlocks T₁₁ 0 0
        (rowSliceIdx (blockDiagPart b M₂₂) (leadIdx (Nat.sub_le_sub_right hmn b))) := by
  let hb_m : b ≤ m := hb_n.trans hmn
  let hmn_tail : n - b ≤ m - b := Nat.sub_le_sub_right hmn b
  ext (a | a) (c | c)
  · simp only [Matrix.submatrix_apply, finSplitEquiv_inl, rowSliceIdx_apply,
      show leadIdx hmn (leadIdx hb_n a) = leadIdx hb_m a from Fin.ext rfl]
    simp [blockDiagPart_apply, blockAssemble, lt_of_lt_of_le a.2 hb_n,
      Nat.div_eq_of_lt a.2, Nat.div_eq_of_lt c.2]
  · have hne : a.1 / b ≠ (b + c.1) / b := by
      rw [Nat.div_eq_of_lt a.2, add_comm b, Nat.add_div_right _ hb]; simp
    simp [rowSliceIdx_apply, blockDiagPart_apply, hne]
  · have hne : (b + a.1) / b ≠ c.1 / b := by
      rw [Nat.div_eq_of_lt c.2, add_comm b, Nat.add_div_right _ hb]; simp
    simp [rowSliceIdx_apply, blockDiagPart_apply, hne]
  · simp only [Matrix.submatrix_apply, finSplitEquiv_inr, rowSliceIdx_apply,
      show leadIdx hmn (tailIdx hb_n a) = tailIdx hb_m (leadIdx hmn_tail a) from Fin.ext rfl]
    simp [blockDiagPart_apply, blockAssemble, shift_div_eq_iff hb,
      show b + a.1 < n by omega, a.2]

end BlockAssemblyAndHelpers

/-! ### 4. Blocked `randNN` Recursion, UTV Equivalence, and Workspace Invariance -/

section RandNNRecursion

/-- Execution state of blocked `randNN` on an `m × n` matrix (`n ≤ m`), storing the full orthogonal
UTV factorization `utv`, the `randNN` workspace `workspaceT` (omitting right-multiplication of
completed upper row blocks `T₁₂` by `V_tail`), the unreduced terminal-panel workspace
`rawWorkspaceT`, and the `n` singular-value estimates `ss`. -/
@[ext]
structure RandNNState (m n : ℕ) where
  /-- Full orthogonal UTV factorization `A = U * T * Vᵀ`. -/
  utv : UTVFactorization m n
  /-- Workspace matrix omitting post-multiplication of completed `T₁₂` panels by `V_tail`. -/
  workspaceT : Matrix (Fin m) (Fin n) ℝ
  /-- Workspace matrix additionally leaving the final `≤ b`-column panel unreduced. -/
  rawWorkspaceT : Matrix (Fin m) (Fin n) ℝ
  /-- Estimated singular values concatenated across blocks. -/
  ss : Fin n → ℝ

/-- Multi-step blocked randomized nuclear-norm algorithm `randNN` on `A : Matrix (Fin m) (Fin n) ℝ`
for block size `1 ≤ b`, aspect ratio `n ≤ m`, power-iteration count `q`, and sketch bundle `G`. -/
noncomputable def randNNRun {m n b : ℕ} (hb : 1 ≤ b) (hmn : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) (G : RandNNSketches m n b) : RandNNState m n :=
  if hbn : b < n then
    let hb_n : b ≤ n := hbn.le
    let hb_m : b ≤ m := hb_n.trans hmn
    let S := stepNN A hb_n (RandNNSketches.head hb hbn G) q
    let T₁₁ := topLeftBlock S.T hb_m hb_n
    let T₁₂ := topRightBlock S.T hb_m hb_n
    let A₂₂ := botRightBlock S.T hb_m hb_n
    let R_tail := randNNRun hb (Nat.sub_le_sub_right hmn b) A₂₂ q (RandNNSketches.tail hb hbn G)
    { utv :=
        { U := S.U * liftTailOrthogonal hb_m R_tail.utv.U
          T := blockAssemble hb_m hb_n T₁₁ (T₁₂ * (R_tail.utv.V : Matrix _ _ ℝ)) 0 R_tail.utv.T
          V := S.V * liftTailOrthogonal hb_n R_tail.utv.V }
      workspaceT := blockAssemble hb_m hb_n T₁₁ T₁₂ 0 R_tail.workspaceT
      rawWorkspaceT := blockAssemble hb_m hb_n T₁₁ T₁₂ 0 R_tail.rawWorkspaceT
      ss := Sum.elim S.ssPart R_tail.ss ∘ (finSplitEquiv hb_n).symm }
  else
    { utv := ⟨qrOrthogonalFactor A, qrUpperFactor A, 1⟩
      workspaceT := qrUpperFactor A
      rawWorkspaceT := A
      ss := fun j ↦ (A.toEuclideanLin).singularValues j }
termination_by n
decreasing_by omega

/-- Base-case unfolding of `randNNRun` when `n ≤ b` (single terminal `m × n` panel). -/
theorem randNNRun_of_le {m n b : ℕ} (hb : 1 ≤ b) (hmn : n ≤ m) (hnb : n ≤ b)
    (A : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) (G : RandNNSketches m n b) :
    randNNRun hb hmn A q G =
      { utv := ⟨qrOrthogonalFactor A, qrUpperFactor A, 1⟩
        workspaceT := qrUpperFactor A
        rawWorkspaceT := A
        ss := fun j ↦ (A.toEuclideanLin).singularValues j } := by
  rw [randNNRun, dite_eq_right (not_lt.mpr hnb)]

/-- Recursive-step unfolding of `randNNRun` when `b < n`. -/
theorem randNNRun_of_lt {m n b : ℕ} (hb : 1 ≤ b) (hmn : n ≤ m) (hbn : b < n)
    (A : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) (G : RandNNSketches m n b) :
    let hb_n : b ≤ n := hbn.le
    let hb_m : b ≤ m := hb_n.trans hmn
    let S := stepNN A hb_n (RandNNSketches.head hb hbn G) q
    let R_tail := randNNRun hb (Nat.sub_le_sub_right hmn b) (botRightBlock S.T hb_m hb_n) q
      (RandNNSketches.tail hb hbn G)
    (randNNRun hb hmn A q G).workspaceT =
        blockAssemble hb_m hb_n (topLeftBlock S.T hb_m hb_n) (topRightBlock S.T hb_m hb_n)
          0 R_tail.workspaceT ∧
      (randNNRun hb hmn A q G).rawWorkspaceT =
        blockAssemble hb_m hb_n (topLeftBlock S.T hb_m hb_n) (topRightBlock S.T hb_m hb_n)
          0 R_tail.rawWorkspaceT ∧
      (randNNRun hb hmn A q G).utv.T =
        blockAssemble hb_m hb_n (topLeftBlock S.T hb_m hb_n)
          (topRightBlock S.T hb_m hb_n * (R_tail.utv.V : Matrix _ _ ℝ)) 0 R_tail.utv.T ∧
      (randNNRun hb hmn A q G).ss =
        Sum.elim S.ssPart R_tail.ss ∘ (finSplitEquiv hb_n).symm := by
  intro hb_n hb_m S R_tail
  have h : randNNRun hb hmn A q G =
      { utv :=
          { U := S.U * liftTailOrthogonal hb_m R_tail.utv.U
            T := blockAssemble hb_m hb_n (topLeftBlock S.T hb_m hb_n)
              (topRightBlock S.T hb_m hb_n * (R_tail.utv.V : Matrix _ _ ℝ)) 0 R_tail.utv.T
            V := S.V * liftTailOrthogonal hb_n R_tail.utv.V }
        workspaceT := blockAssemble hb_m hb_n (topLeftBlock S.T hb_m hb_n)
          (topRightBlock S.T hb_m hb_n) 0 R_tail.workspaceT
        rawWorkspaceT := blockAssemble hb_m hb_n (topLeftBlock S.T hb_m hb_n)
          (topRightBlock S.T hb_m hb_n) 0 R_tail.rawWorkspaceT
        ss := Sum.elim S.ssPart R_tail.ss ∘ (finSplitEquiv hb_n).symm } := by
    conv_lhs => rw [randNNRun]
    rw [dite_eq_left hbn]
  rw [h]; exact ⟨rfl, rfl, rfl, rfl⟩

/-- `randNNRun` produces a genuine orthogonal UTV factorization `A = U * T * Vᵀ`. -/
theorem isUTVFactorization_randNNRun {m n b : ℕ} (hb : 1 ≤ b) (hmn : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) (G : RandNNSketches m n b) :
    (randNNRun hb hmn A q G).utv.IsUTVFactorization A := by
  by_cases hbn : b < n
  · let hb_n : b ≤ n := hbn.le
    let hb_m : b ≤ m := hb_n.trans hmn
    let S := stepNN A hb_n (RandNNSketches.head hb hbn G) q
    let A₂₂ := botRightBlock S.T hb_m hb_n
    let R_tail := randNNRun hb (Nat.sub_le_sub_right hmn b) A₂₂ q (RandNNSketches.tail hb hbn G)
    have ih := isUTVFactorization_randNNRun hb (Nat.sub_le_sub_right hmn b) A₂₂ q
      (RandNNSketches.tail hb hbn G)
    rcases UTVFactorization.isUTVFactorization_iff.mp ih with ⟨hT_tail, hA₂₂⟩
    rw [UTVFactorization.eval_def] at hA₂₂
    conv_lhs => rw [randNNRun]
    rw [dite_eq_left hbn, UTVFactorization.isUTVFactorization_iff]
    refine ⟨isUpperTrapezoidal_blockAssemble hb_m hb_n
        (isUpperTriangular_topLeftBlock_stepNN_T A hb_m hb_n _ q) _ hT_tail, ?_⟩
    rw [UTVFactorization.eval_def]
    dsimp only [Submonoid.coe_mul, liftTailOrthogonal]
    have hV_orth := (Matrix.mem_orthogonalGroup_iff (Fin (n - b)) ℝ).mp R_tail.utv.V.2
    have hmid :
        blockAssemble hb_m hb_m 1 0 0 (R_tail.utv.U : Matrix _ _ ℝ) *
          blockAssemble hb_m hb_n (topLeftBlock S.T hb_m hb_n)
            (topRightBlock S.T hb_m hb_n * (R_tail.utv.V : Matrix _ _ ℝ)) 0 R_tail.utv.T *
          (blockAssemble hb_n hb_n 1 0 0 (R_tail.utv.V : Matrix _ _ ℝ))ᵀ = S.T := by
      rw [blockAssemble_transpose, blockAssemble_mul, blockAssemble_mul]
      simp only [Matrix.transpose_one, Matrix.transpose_zero, Matrix.one_mul, Matrix.mul_one,
        Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_assoc, hV_orth]
      rw [← Matrix.mul_assoc (R_tail.utv.U : Matrix (Fin (m - b)) (Fin (m - b)) ℝ), ← hA₂₂]
      exact (eq_blockAssemble_of_botLeftBlock_eq_zero
        (botLeftBlock_stepNN_T A hb_m hb_n _ q)).symm
    calc A = (S.U : Matrix _ _ ℝ) * S.T * (S.V : Matrix _ _ ℝ)ᵀ := stepNN_eval A hb_n _ q
      _ = (S.U : Matrix _ _ ℝ) *
            (blockAssemble hb_m hb_m 1 0 0 (R_tail.utv.U : Matrix _ _ ℝ) *
              blockAssemble hb_m hb_n (topLeftBlock S.T hb_m hb_n)
                (topRightBlock S.T hb_m hb_n * (R_tail.utv.V : Matrix _ _ ℝ)) 0 R_tail.utv.T *
              (blockAssemble hb_n hb_n 1 0 0 (R_tail.utv.V : Matrix _ _ ℝ))ᵀ) *
            (S.V : Matrix _ _ ℝ)ᵀ := by rw [hmid]
      _ = ((S.U : Matrix _ _ ℝ) * blockAssemble hb_m hb_m 1 0 0 (R_tail.utv.U : Matrix _ _ ℝ)) *
            blockAssemble hb_m hb_n (topLeftBlock S.T hb_m hb_n)
              (topRightBlock S.T hb_m hb_n * (R_tail.utv.V : Matrix _ _ ℝ)) 0 R_tail.utv.T *
            ((S.V : Matrix _ _ ℝ) *
              blockAssemble hb_n hb_n 1 0 0 (R_tail.utv.V : Matrix _ _ ℝ))ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  · rw [randNNRun_of_le hb hmn (not_lt.mp hbn), UTVFactorization.isUTVFactorization_iff,
      UTVFactorization.eval_def]
    exact ⟨isUpperTrapezoidal_qrUpperFactor A,
      by simpa using eq_qrOrthogonalFactor_mul_qrUpperFactor A⟩
termination_by n
decreasing_by omega

/-- Explicit orthogonal reconstruction `A = U * T * Vᵀ` for `(randNNRun hb hmn A q G).utv`. -/
theorem randNNRun_utv_eval {m n b : ℕ} (hb : 1 ≤ b) (hmn : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) (G : RandNNSketches m n b) :
    A = ((randNNRun hb hmn A q G).utv.U : Matrix (Fin m) (Fin m) ℝ) *
      (randNNRun hb hmn A q G).utv.T *
      ((randNNRun hb hmn A q G).utv.V : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  simpa only [UTVFactorization.eval_def] using
    (UTVFactorization.isUTVFactorization_iff.mp (isUTVFactorization_randNNRun hb hmn A q G)).2

/-- The `randNN` workspace matrix `workspaceT` is upper trapezoidal. -/
theorem isUpperTrapezoidal_randNNRun_workspaceT {m n b : ℕ} (hb : 1 ≤ b) (hmn : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) (G : RandNNSketches m n b) :
    (randNNRun hb hmn A q G).workspaceT.IsUpperTrapezoidal := by
  by_cases hbn : b < n
  · obtain ⟨hws, -, -, -⟩ := randNNRun_of_lt hb hmn hbn A q G
    rw [hws]
    exact isUpperTrapezoidal_blockAssemble (hbn.le.trans hmn) hbn.le
      (isUpperTriangular_topLeftBlock_stepNN_T A (hbn.le.trans hmn) hbn.le _ q) _
      (isUpperTrapezoidal_randNNRun_workspaceT hb (Nat.sub_le_sub_right hmn b) _ q _)
  · rw [randNNRun_of_le hb hmn (not_lt.mp hbn)]; exact isUpperTrapezoidal_qrUpperFactor A
termination_by n
decreasing_by omega

/-- `(randNNRun hb hmn A q G).utv.T` is block upper trapezoidal at block size `b`. -/
theorem isBlockUpperTrapezoidal_randNNRun_utv {m n b : ℕ} (hb : 1 ≤ b) (hmn : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) (G : RandNNSketches m n b) :
    IsBlockUpperTrapezoidal b (randNNRun hb hmn A q G).utv.T :=
  isBlockUpperTrapezoidal_of_isUpperTrapezoidal b
    (UTVFactorization.isUTVFactorization_iff.mp (isUTVFactorization_randNNRun hb hmn A q G)).1

/-- `(randNNRun hb hmn A q G).workspaceT` is block upper trapezoidal at block size `b`. -/
theorem isBlockUpperTrapezoidal_randNNRun_workspaceT {m n b : ℕ} (hb : 1 ≤ b) (hmn : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) (G : RandNNSketches m n b) :
    IsBlockUpperTrapezoidal b (randNNRun hb hmn A q G).workspaceT :=
  isBlockUpperTrapezoidal_of_isUpperTrapezoidal b
    (isUpperTrapezoidal_randNNRun_workspaceT hb hmn A q G)

/-- `blockOffDiagPart b R.workspaceT` has at most `n * (n - 1) / 2` nonzero entries. -/
theorem card_blockOffDiagPart_randNNRun_workspaceT_le {m n b : ℕ} (hb : 1 ≤ b) (hmn : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) (G : RandNNSketches m n b) :
    (Finset.univ.filter fun p : Fin m × Fin n ↦
        blockOffDiagPart b (randNNRun hb hmn A q G).workspaceT p.1 p.2 ≠ 0).card ≤
      n * (n - 1) / 2 :=
  (isBlockUpperTrapezoidal_randNNRun_workspaceT hb hmn A q G).card_blockOffDiagPart_ne_zero_le

/-- Every singular-value estimate returned in `(randNNRun hb hmn A q G).ss` is nonnegative. -/
theorem randNNRun_ss_nonneg {m n b : ℕ} (hb : 1 ≤ b) (hmn : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) (G : RandNNSketches m n b) (j : Fin n) :
    0 ≤ (randNNRun hb hmn A q G).ss j := by
  by_cases hbn : b < n
  · obtain ⟨-, -, -, hss⟩ := randNNRun_of_lt hb hmn hbn A q G
    rw [hss]
    obtain ⟨a | c, rfl⟩ := (finSplitEquiv hbn.le).surjective j
    · simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, stepNN_ssPart_apply]
      exact LinearMap.singularValues_nonneg _ a
    · simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
      exact randNNRun_ss_nonneg hb (Nat.sub_le_sub_right hmn b) _ q _ c
  · rw [randNNRun_of_le hb hmn (not_lt.mp hbn)]; exact (A.toEuclideanLin).singularValues_nonneg j
termination_by n
decreasing_by omega

/-- Exact block-diagonal agreement between `workspaceT` and `utv.T`. -/
theorem blockDiagPart_randNNRun_workspaceT {m n b : ℕ} (hb : 1 ≤ b) (hmn : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) (G : RandNNSketches m n b) :
    blockDiagPart b (randNNRun hb hmn A q G).workspaceT =
      blockDiagPart b (randNNRun hb hmn A q G).utv.T := by
  by_cases hbn : b < n
  · obtain ⟨hws, -, hutv, -⟩ := randNNRun_of_lt hb hmn hbn A q G
    rw [hws, hutv]
    exact blockDiagPart_blockAssemble_eq hb (hbn.le.trans hmn) hbn.le _ _ _
      (blockDiagPart_randNNRun_workspaceT hb (Nat.sub_le_sub_right hmn b) _ q _)
  · rw [randNNRun_of_le hb hmn (not_lt.mp hbn)]
termination_by n
decreasing_by omega

open scoped Matrix.Norms.Frobenius in
/-- **Workspace Frobenius invariance**: omitting right-multiplication of completed upper row panels
`T₁₂` by subsequent orthogonal factors `V_tail` preserves `‖blockOffDiagPart b ·‖_F` identically. -/
theorem frobenius_norm_blockOffDiagPart_randNNRun_workspaceT {m n b : ℕ} (hb : 1 ≤ b)
    (hmn : n ≤ m) (A : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) (G : RandNNSketches m n b) :
    ‖blockOffDiagPart b (randNNRun hb hmn A q G).workspaceT‖ =
      ‖blockOffDiagPart b (randNNRun hb hmn A q G).utv.T‖ := by
  by_cases hbn : b < n
  · obtain ⟨hws, -, hutv, -⟩ := randNNRun_of_lt hb hmn hbn A q G
    have ih := frobenius_norm_blockOffDiagPart_randNNRun_workspaceT hb
      (Nat.sub_le_sub_right hmn b)
      (botRightBlock (stepNN A hbn.le (RandNNSketches.head hb hbn G) q).T
        (hbn.le.trans hmn) hbn.le) q (RandNNSketches.tail hb hbn G)
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [hws, hutv, frobenius_norm_sq_blockOffDiagPart_blockAssemble,
      frobenius_norm_sq_blockOffDiagPart_blockAssemble, frobenius_norm_mul_orthogonal, ih]
  · rw [randNNRun_of_le hb hmn (not_lt.mp hbn)]
termination_by n
decreasing_by omega

/-! ### 5. Square-Matrix Equivalence of `rawWorkspaceT` and Exact `sortDesc` Identification -/

/-- On square `n × n` matrices (`m = n`), `blockDiagPart b R.rawWorkspaceT` and
`blockDiagPart b R.utv.T` have identical singular values. -/
theorem rawWorkspaceT_randNNRun_square_singularValues {n b : ℕ} (hb : 1 ≤ b)
    (A : Matrix (Fin n) (Fin n) ℝ) (q : ℕ) (G : RandNNSketches n n b) :
    ((blockDiagPart b (randNNRun hb le_rfl A q G).rawWorkspaceT).toEuclideanLin).singularValues =
      ((blockDiagPart b (randNNRun hb le_rfl A q G).utv.T).toEuclideanLin).singularValues := by
  rw [← blockDiagPart_randNNRun_workspaceT]
  by_cases hbn : b < n
  · let hb_n : b ≤ n := hbn.le
    let S := stepNN A hb_n (RandNNSketches.head hb hbn G) q
    let R_tail := randNNRun hb le_rfl (botRightBlock S.T hb_n hb_n) q (RandNNSketches.tail hb hbn G)
    obtain ⟨hws, hraw, -, -⟩ := randNNRun_of_lt hb le_rfl hbn A q G
    have ih := rawWorkspaceT_randNNRun_square_singularValues hb (botRightBlock S.T hb_n hb_n) q
      (RandNNSketches.tail hb hbn G)
    rw [← blockDiagPart_randNNRun_workspaceT] at ih
    obtain ⟨U₂, V₂, hUV₂⟩ :=
      (Matrix.exists_unitary_mul_mul_unitary_iff_singularValues_eq _ _).mpr ih
    change blockDiagPart b R_tail.workspaceT =
      (U₂ : Matrix _ _ ℝ) * blockDiagPart b R_tail.rawWorkspaceT * (V₂ : Matrix _ _ ℝ) at hUV₂
    have hlead_id : ∀ {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ), rowSliceIdx M (leadIdx le_rfl) = M :=
      fun M ↦ by ext; rfl
    have hsub_raw := submatrix_rowSliceIdx_blockDiagPart_blockAssemble hb le_rfl hb_n
      (topLeftBlock S.T hb_n hb_n) (topRightBlock S.T hb_n hb_n) R_tail.rawWorkspaceT
    have hsub_ws := submatrix_rowSliceIdx_blockDiagPart_blockAssemble hb le_rfl hb_n
      (topLeftBlock S.T hb_n hb_n) (topRightBlock S.T hb_n hb_n) R_tail.workspaceT
    rw [hlead_id, hlead_id] at hsub_raw hsub_ws
    refine (Matrix.exists_unitary_mul_mul_unitary_iff_singularValues_eq _ _).mp
      ⟨liftSplitUnitary hb_n 1 U₂, liftSplitUnitary hb_n 1 V₂, ?_⟩
    rw [hraw, hws]
    have hrel : (blockDiagPart b (blockAssemble hb_n hb_n (topLeftBlock S.T hb_n hb_n)
        (topRightBlock S.T hb_n hb_n) 0 R_tail.workspaceT)).submatrix
          (finSplitEquiv hb_n) (finSplitEquiv hb_n) =
        Matrix.fromBlocks (1 : Matrix (Fin b) (Fin b) ℝ) 0 0 U₂.1 *
          (blockDiagPart b (blockAssemble hb_n hb_n (topLeftBlock S.T hb_n hb_n)
            (topRightBlock S.T hb_n hb_n) 0 R_tail.rawWorkspaceT)).submatrix
              (finSplitEquiv hb_n) (finSplitEquiv hb_n) *
          Matrix.fromBlocks (1 : Matrix (Fin b) (Fin b) ℝ) 0 0 V₂.1 := by
      rw [hsub_ws, hsub_raw, hUV₂, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; simp
    have hrel' := congrArg
      (fun X ↦ X.submatrix (finSplitEquiv hb_n).symm (finSplitEquiv hb_n).symm) hrel
    rw [submatrix_mul_three_equiv] at hrel'
    simpa [liftSplitUnitary, S, R_tail] using hrel'
  · have hnb : n ≤ b := not_lt.mp hbn
    rw [randNNRun_of_le hb le_rfl hnb]; dsimp only
    rw [blockDiagPart_eq_self_of_le hnb (fun i _ hi ↦ absurd hi (not_le.mpr i.2)),
      blockDiagPart_eq_self_of_le hnb (fun i _ hi ↦ absurd hi (not_le.mpr i.2)),
      singularValues_qrUpperFactor]
termination_by n
decreasing_by omega

/-- On square `n × n` matrices (`m = n`), `blockDiagPart b R.rawWorkspaceT` and
`blockDiagPart b R.utv.T` have equal nuclear norms. -/
theorem rawWorkspaceT_randNNRun_square_nuclearNorm {n b : ℕ} (hb : 1 ≤ b)
    (A : Matrix (Fin n) (Fin n) ℝ) (q : ℕ) (G : RandNNSketches n n b) :
    Matrix.nuclearNorm (blockDiagPart b (randNNRun hb le_rfl A q G).rawWorkspaceT) =
      Matrix.nuclearNorm (blockDiagPart b (randNNRun hb le_rfl A q G).utv.T) := by
  rw [nuclearNorm_eq_sum_fin_min, nuclearNorm_eq_sum_fin_min,
    rawWorkspaceT_randNNRun_square_singularValues]

open scoped Matrix.Norms.Frobenius in
/-- On square `n × n` matrices (`m = n`), `blockOffDiagPart b R.rawWorkspaceT` has the exact same
Frobenius norm as `blockOffDiagPart b R.utv.T`. -/
theorem frobenius_norm_blockOffDiagPart_rawWorkspaceT_square {n b : ℕ} (hb : 1 ≤ b)
    (A : Matrix (Fin n) (Fin n) ℝ) (q : ℕ) (G : RandNNSketches n n b) :
    ‖blockOffDiagPart b (randNNRun hb le_rfl A q G).rawWorkspaceT‖ =
      ‖blockOffDiagPart b (randNNRun hb le_rfl A q G).utv.T‖ := by
  rw [← frobenius_norm_blockOffDiagPart_randNNRun_workspaceT]
  by_cases hbn : b < n
  · obtain ⟨hws, hraw, -, -⟩ := randNNRun_of_lt hb le_rfl hbn A q G
    have ih := frobenius_norm_blockOffDiagPart_rawWorkspaceT_square hb
      (botRightBlock (stepNN A hbn.le (RandNNSketches.head hb hbn G) q).T hbn.le hbn.le) q
      (RandNNSketches.tail hb hbn G)
    rw [← frobenius_norm_blockOffDiagPart_randNNRun_workspaceT] at ih
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [hraw, hws, frobenius_norm_sq_blockOffDiagPart_blockAssemble,
      frobenius_norm_sq_blockOffDiagPart_blockAssemble, ih]
  · have hnb : n ≤ b := not_lt.mp hbn
    rw [randNNRun_of_le hb le_rfl hnb]; dsimp only
    rw [blockOffDiagPart_eq_zero_of_le hnb (fun i _ hi ↦ absurd hi (not_le.mpr i.2)),
      blockOffDiagPart_eq_zero_of_le hnb (fun i _ hi ↦ absurd hi (not_le.mpr i.2))]
termination_by n
decreasing_by omega

private lemma exists_unitary_mul_diagonal_ss_blockDiagPart {m n b : ℕ} (hb : 1 ≤ b) (hmn : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) (G : RandNNSketches m n b) :
    ∃ U V : Matrix.unitaryGroup (Fin n) ℝ,
      rowSliceIdx (blockDiagPart b (randNNRun hb hmn A q G).workspaceT) (leadIdx hmn) =
        (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (randNNRun hb hmn A q G).ss *
          (V : Matrix (Fin n) (Fin n) ℝ) := by
  by_cases hbn : b < n
  · let hb_n : b ≤ n := hbn.le
    let hb_m : b ≤ m := hb_n.trans hmn
    let S := stepNN A hb_n (RandNNSketches.head hb hbn G) q
    let T₁₁ := topLeftBlock S.T hb_m hb_n
    let R_tail := randNNRun hb (Nat.sub_le_sub_right hmn b) (botRightBlock S.T hb_m hb_n) q
      (RandNNSketches.tail hb hbn G)
    obtain ⟨hws, -, -, hss⟩ := randNNRun_of_lt hb hmn hbn A q G
    obtain ⟨U₁, V₁, hUV₁⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary T₁₁
    have hT₁₁_ss : (fun i : Fin b ↦ (T₁₁.toEuclideanLin).singularValues i) = S.ssPart :=
      funext fun i ↦ (stepNN_ssPart_eq_topLeftBlock_singularValues A hb_m hb_n _ q i).symm
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hUV₁
    rw [hT₁₁_ss] at hUV₁
    obtain ⟨U₂, V₂, hUV₂⟩ := exists_unitary_mul_diagonal_ss_blockDiagPart hb
      (Nat.sub_le_sub_right hmn b) (botRightBlock S.T hb_m hb_n) q
      (RandNNSketches.tail hb hbn G)
    change rowSliceIdx (blockDiagPart b R_tail.workspaceT)
      (leadIdx (Nat.sub_le_sub_right hmn b)) =
      (U₂ : Matrix _ _ ℝ) * Matrix.diagonal R_tail.ss * (V₂ : Matrix _ _ ℝ) at hUV₂
    refine ⟨liftSplitUnitary hb_n U₁ U₂, liftSplitUnitary hb_n V₁ V₂, ?_⟩
    rw [hws, hss]
    have hsub := submatrix_rowSliceIdx_blockDiagPart_blockAssemble hb hmn hb_n
      T₁₁ (topRightBlock S.T hb_m hb_n) R_tail.workspaceT
    have hdiag_sum : Matrix.fromBlocks (Matrix.diagonal S.ssPart) 0 0
        (Matrix.diagonal R_tail.ss) = Matrix.diagonal (Sum.elim S.ssPart R_tail.ss) := by
      ext (i | i) (j | j) <;> simp [Matrix.diagonal]
    have hblk_eq :
        (rowSliceIdx (blockDiagPart b (blockAssemble hb_m hb_n T₁₁
          (topRightBlock S.T hb_m hb_n) 0 R_tail.workspaceT)) (leadIdx hmn)).submatrix
            (finSplitEquiv hb_n) (finSplitEquiv hb_n) =
        Matrix.fromBlocks U₁.1 0 0 U₂.1 * Matrix.diagonal (Sum.elim S.ssPart R_tail.ss) *
          Matrix.fromBlocks V₁.1 0 0 V₂.1 := by
      rw [hsub, hUV₁, hUV₂, ← hdiag_sum, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp
    have hblk' := congrArg
      (fun X ↦ X.submatrix (finSplitEquiv hb_n).symm (finSplitEquiv hb_n).symm) hblk_eq
    have hdiag_sub :
        (Matrix.diagonal (Sum.elim S.ssPart R_tail.ss)).submatrix
          (finSplitEquiv hb_n).symm (finSplitEquiv hb_n).symm =
        Matrix.diagonal (Sum.elim S.ssPart R_tail.ss ∘ (finSplitEquiv hb_n).symm) := by
      ext i j; simp [Matrix.diagonal, (finSplitEquiv hb_n).symm.injective.eq_iff]
    rw [submatrix_mul_three_equiv, hdiag_sub] at hblk'
    simpa [liftSplitUnitary, S, T₁₁, R_tail] using hblk'
  · have hnb : n ≤ b := not_lt.mp hbn
    rw [randNNRun_of_le hb hmn hnb]; dsimp only
    have hbot : ∀ (i : Fin m) (j : Fin n), n ≤ i.1 → qrUpperFactor A i j = 0 := fun i j hi ↦
      Matrix.isUpperTrapezoidal_iff.mp (isUpperTrapezoidal_qrUpperFactor A) i j
        (lt_of_lt_of_le j.2 hi)
    rw [blockDiagPart_eq_self_of_le hnb hbot]
    obtain ⟨U, V, hUV⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary
      (rowSliceIdx (qrUpperFactor A) (leadIdx hmn))
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hUV
    have hsv_eq : (fun i : Fin n ↦
        ((rowSliceIdx (qrUpperFactor A) (leadIdx hmn)).toEuclideanLin).singularValues i) =
        fun j : Fin n ↦ (A.toEuclideanLin).singularValues j := by
      funext j
      rw [← singularValues_qrUpperFactor_eq A hmn j, singularValues_qrUpperFactor]
    rw [hsv_eq] at hUV; exact ⟨U, V, hUV⟩
termination_by n
decreasing_by omega

/-- **Exact singular-value identification**: sorting `(randNNRun hb hmn A q G).ss` into descending
order recovers the exact ordered singular values of `blockDiagPart b R.workspaceT`. -/
theorem sortDesc_randNNRun_ss_eq_singularValues_blockDiagPart {m n b : ℕ} (hb : 1 ≤ b)
    (hmn : n ≤ m) (A : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) (G : RandNNSketches m n b)
    (i : Fin n) :
    sortDesc (randNNRun hb hmn A q G).ss i =
      ((blockDiagPart b (randNNRun hb hmn A q G).workspaceT).toEuclideanLin).singularValues i := by
  obtain ⟨U, V, hUV⟩ := exists_unitary_mul_diagonal_ss_blockDiagPart hb hmn A q G
  rw [singularValues_blockDiagPart_eq_rowSliceIdx_leadIdx b hmn, hUV,
    Matrix.singularValues_toEuclideanLin_mul_unitary,
    Matrix.singularValues_toEuclideanLin_unitary_mul,
    singularValues_diagonal_eq_sortDesc (randNNRun_ss_nonneg hb hmn A q G)]

/-- Sorting `(randNNRun hb hmn A q G).ss` into descending order equals the ordered singular values
of `blockDiagPart b (randNNRun hb hmn A q G).utv.T`. -/
theorem sortDesc_randNNRun_ss_eq_singularValues_blockDiagPart_utv {m n b : ℕ} (hb : 1 ≤ b)
    (hmn : n ≤ m) (A : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) (G : RandNNSketches m n b)
    (i : Fin n) :
    sortDesc (randNNRun hb hmn A q G).ss i =
      ((blockDiagPart b (randNNRun hb hmn A q G).utv.T).toEuclideanLin).singularValues i := by
  rw [← blockDiagPart_randNNRun_workspaceT, sortDesc_randNNRun_ss_eq_singularValues_blockDiagPart]

/-- **Exact nuclear-norm identification**: `∑ j, R.ss j` equals both
`Matrix.nuclearNorm (blockDiagPart b R.workspaceT)` and
`Matrix.nuclearNorm (blockDiagPart b R.utv.T)`. -/
theorem randNNRun_ss_sum_eq_nuclearNorm_blockDiagPart {m n b : ℕ} (hb : 1 ≤ b) (hmn : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) (G : RandNNSketches m n b) :
    ∑ j : Fin n, (randNNRun hb hmn A q G).ss j =
        Matrix.nuclearNorm (blockDiagPart b (randNNRun hb hmn A q G).workspaceT) ∧
      ∑ j : Fin n, (randNNRun hb hmn A q G).ss j =
        Matrix.nuclearNorm (blockDiagPart b (randNNRun hb hmn A q G).utv.T) := by
  have h1 : ∑ j : Fin n, (randNNRun hb hmn A q G).ss j =
      Matrix.nuclearNorm (blockDiagPart b (randNNRun hb hmn A q G).workspaceT) := by
    rw [← sum_sortDesc, nuclearNorm_eq_sum_fin_min]
    refine Fintype.sum_equiv (finCongr (min_eq_right hmn).symm) _ _ fun i ↦ ?_
    exact sortDesc_randNNRun_ss_eq_singularValues_blockDiagPart hb hmn A q G i
  exact ⟨h1, h1.trans (by rw [blockDiagPart_randNNRun_workspaceT])⟩

/-- **Exact Schatten-`p` norm identification** (`n ≤ m`):
`(∑ j, (R.ss j) ^ p) ^ (1 / p) = Matrix.schattenNorm p (blockDiagPart b R.workspaceT)`. -/
theorem randNNRun_ss_rpow_eq_schattenNorm_blockDiagPart {m n b : ℕ} (hb : 1 ≤ b) (hmn : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) (G : RandNNSketches m n b) (p : ℝ) :
    (∑ j : Fin n, ((randNNRun hb hmn A q G).ss j) ^ p) ^ (1 / p) =
      Matrix.schattenNorm p (blockDiagPart b (randNNRun hb hmn A q G).workspaceT) := by
  rw [Matrix.schattenNorm_def, ← sum_comp_sortDesc (fun x : ℝ ↦ x ^ p)]
  congr 1
  refine Fintype.sum_equiv (finCongr (Fintype.card_fin n).symm) _ _ fun i ↦ ?_
  rw [sortDesc_randNNRun_ss_eq_singularValues_blockDiagPart]; rfl

/-- Square-matrix Schatten-`p` norm identity (`m = n`). -/
theorem randNNRun_ss_rpow_eq_schattenNorm_blockDiagPart_square {n b : ℕ} (hb : 1 ≤ b)
    (A : Matrix (Fin n) (Fin n) ℝ) (q : ℕ) (G : RandNNSketches n n b) (p : ℝ) :
    (∑ j : Fin n, ((randNNRun hb le_rfl A q G).ss j) ^ p) ^ (1 / p) =
      Matrix.schattenNorm p (blockDiagPart b (randNNRun hb le_rfl A q G).workspaceT) :=
  randNNRun_ss_rpow_eq_schattenNorm_blockDiagPart hb le_rfl A q G p

/-- Schatten-`p` `p`-th power identity (`0 < p`, `n ≤ m`):
`∑ j, (R.ss j) ^ p = Matrix.schattenNorm p (blockDiagPart b R.workspaceT) ^ p`. -/
theorem randNNRun_ss_sum_rpow_eq_schattenNorm_rpow {m n b : ℕ} (hb : 1 ≤ b) (hmn : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) (G : RandNNSketches m n b) {p : ℝ} (hp : 0 < p) :
    ∑ j : Fin n, ((randNNRun hb hmn A q G).ss j) ^ p =
      Matrix.schattenNorm p (blockDiagPart b (randNNRun hb hmn A q G).workspaceT) ^ p := by
  have hnonneg : 0 ≤ ∑ j : Fin n, ((randNNRun hb hmn A q G).ss j) ^ p :=
    Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (randNNRun_ss_nonneg hb hmn A q G j) p
  rw [← randNNRun_ss_rpow_eq_schattenNorm_blockDiagPart hb hmn A q G p,
    ← Real.rpow_mul hnonneg, one_div_mul_cancel hp.ne', Real.rpow_one]

end RandNNRecursion

/-! ### 6. End-to-End `randNN` Mirsky–Stewart & Nuclear-Norm Error Bounds -/

section EndToEndBounds

open scoped Matrix.Norms.Frobenius

/-- **End-to-end Mirsky–Stewart singular-value error bound for `randNN`**: the Euclidean distance
between `σ(A)` and `sortDesc R.ss` is bounded above by `‖blockOffDiagPart b R.workspaceT‖_F`. -/
theorem randNNRun_mirsky_error_bound {m n b : ℕ} (hb : 1 ≤ b) (hmn : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) (G : RandNNSketches m n b) :
    Real.sqrt (∑ i : Fin n,
      ((A.toEuclideanLin).singularValues i -
        sortDesc (randNNRun hb hmn A q G).ss i) ^ 2) ≤
      ‖blockOffDiagPart b (randNNRun hb hmn A q G).workspaceT‖ := by
  let R := randNNRun hb hmn A q G
  have hmir := sqrt_sum_sq_singularValues_sub_blockDiagPart_le b A R.utv.T R.utv.U R.utv.V
    (randNNRun_utv_eval hb hmn A q G)
  rw [← frobenius_norm_blockOffDiagPart_randNNRun_workspaceT] at hmir
  have hsum : ∑ i : Fin n, ((A.toEuclideanLin).singularValues i - sortDesc R.ss i) ^ 2 =
      ∑ k : Fin (min m n),
        ((A.toEuclideanLin).singularValues k -
          ((blockDiagPart b R.utv.T).toEuclideanLin).singularValues k) ^ 2 := by
    refine Fintype.sum_equiv (finCongr (min_eq_right hmn).symm) _ _ fun i ↦ ?_
    rw [sortDesc_randNNRun_ss_eq_singularValues_blockDiagPart_utv]; rfl
  rw [hsum]; exact hmir

/-- Pointwise singular-value error bound for `randNN`:
`|σ_i(A) - sortDesc R.ss i| ≤ ‖blockOffDiagPart b R.workspaceT‖_F`. -/
theorem randNNRun_abs_singularValues_sub_le {m n b : ℕ} (hb : 1 ≤ b) (hmn : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) (G : RandNNSketches m n b) (i : Fin n) :
    |(A.toEuclideanLin).singularValues i - sortDesc (randNNRun hb hmn A q G).ss i| ≤
      ‖blockOffDiagPart b (randNNRun hb hmn A q G).workspaceT‖ := by
  let R := randNNRun hb hmn A q G
  let i' : Fin (min m n) := finCongr (min_eq_right hmn).symm i
  have hpt := abs_singularValues_sub_blockDiagPart_le b A R.utv.T R.utv.U R.utv.V
    (randNNRun_utv_eval hb hmn A q G) i'
  rw [← frobenius_norm_blockOffDiagPart_randNNRun_workspaceT] at hpt
  rw [sortDesc_randNNRun_ss_eq_singularValues_blockDiagPart_utv]
  exact hpt

/-- **End-to-end nuclear-norm estimation error bound (Frobenius form)**:
`|nuclearNorm A - ∑ j, R.ss j| ≤ √n * ‖blockOffDiagPart b R.workspaceT‖_F`. -/
theorem randNNRun_nuclearNorm_error_bound {m n b : ℕ} (hb : 1 ≤ b) (hmn : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) (G : RandNNSketches m n b) :
    |Matrix.nuclearNorm A - ∑ j : Fin n, (randNNRun hb hmn A q G).ss j| ≤
      Real.sqrt (n : ℝ) * ‖blockOffDiagPart b (randNNRun hb hmn A q G).workspaceT‖ := by
  let R := randNNRun hb hmn A q G
  have hcs := abs_nuclearNorm_sub_blockDiagPart_le_sqrt_min_mul_frobenius
    b A R.utv.T R.utv.U R.utv.V (randNNRun_utv_eval hb hmn A q G)
  rw [min_eq_right (Nat.cast_le.mpr hmn),
    ← frobenius_norm_blockOffDiagPart_randNNRun_workspaceT] at hcs
  rwa [(randNNRun_ss_sum_eq_nuclearNorm_blockDiagPart hb hmn A q G).2]

/-- **End-to-end nuclear-norm estimation error bound (nuclear-norm form)**:
`|nuclearNorm A - ∑ j, R.ss j| ≤ nuclearNorm (blockOffDiagPart b R.utv.T)`. -/
theorem randNNRun_nuclearNorm_error_bound_le_nuclearNorm {m n b : ℕ} (hb : 1 ≤ b) (hmn : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) (G : RandNNSketches m n b) :
    |Matrix.nuclearNorm A - ∑ j : Fin n, (randNNRun hb hmn A q G).ss j| ≤
      Matrix.nuclearNorm (blockOffDiagPart b (randNNRun hb hmn A q G).utv.T) := by
  rw [(randNNRun_ss_sum_eq_nuclearNorm_blockDiagPart hb hmn A q G).2]
  exact abs_nuclearNorm_sub_blockDiagPart_le_nuclearNorm b A _ _ _
    (randNNRun_utv_eval hb hmn A q G)

/-- **Guarded relative singular-value error bound for `randNN`**: for `0 < σ_i(A)`,
`|σ_i(A) - sortDesc R.ss i| / |σ_i(A)| ≤ ‖blockOffDiagPart b R.workspaceT‖_F / σ_i(A)`. -/
theorem randNNRun_relative_error_bound {m n b : ℕ} (hb : 1 ≤ b) (hmn : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) (G : RandNNSketches m n b)
    (i : Fin n) (hσ : 0 < (A.toEuclideanLin).singularValues i) :
    |(A.toEuclideanLin).singularValues i - sortDesc (randNNRun hb hmn A q G).ss i| /
        |(A.toEuclideanLin).singularValues i| ≤
      ‖blockOffDiagPart b (randNNRun hb hmn A q G).workspaceT‖ /
        (A.toEuclideanLin).singularValues i := by
  rw [abs_of_pos hσ]
  exact div_le_div_of_nonneg_right (randNNRun_abs_singularValues_sub_le hb hmn A q G i) hσ.le

/-- Exactness of `randNN` whenever `blockOffDiagPart b R.workspaceT = 0`. -/
theorem randNNRun_exact_of_blockOffDiagPart_eq_zero {m n b : ℕ} (hb : 1 ≤ b) (hmn : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) (G : RandNNSketches m n b)
    (h0 : blockOffDiagPart b (randNNRun hb hmn A q G).workspaceT = 0) :
    (∑ j : Fin n, (randNNRun hb hmn A q G).ss j = Matrix.nuclearNorm A) ∧
      (∀ i : Fin n, sortDesc (randNNRun hb hmn A q G).ss i =
        (A.toEuclideanLin).singularValues i) := by
  have hnorm0 : ‖blockOffDiagPart b (randNNRun hb hmn A q G).workspaceT‖ = 0 := by simp [h0]
  refine ⟨?_, fun i ↦ ?_⟩
  · have hnn := randNNRun_nuclearNorm_error_bound hb hmn A q G
    rw [hnorm0, mul_zero, abs_le] at hnn; linarith
  · have hpt := randNNRun_abs_singularValues_sub_le hb hmn A q G i
    rw [hnorm0, abs_le] at hpt; linarith

/-- Single-panel exactness: whenever `n ≤ b`, `blockOffDiagPart b R.workspaceT = 0` and `randNNRun`
recovers `Matrix.nuclearNorm A` and all singular values of `A` with zero error. -/
theorem randNNRun_exact_of_le {m n b : ℕ} (hb : 1 ≤ b) (hmn : n ≤ m) (hnb : n ≤ b)
    (A : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) (G : RandNNSketches m n b) :
    blockOffDiagPart b (randNNRun hb hmn A q G).workspaceT = 0 ∧
      (∑ j : Fin n, (randNNRun hb hmn A q G).ss j = Matrix.nuclearNorm A) ∧
      (∀ i : Fin n, sortDesc (randNNRun hb hmn A q G).ss i =
        (A.toEuclideanLin).singularValues i) := by
  have h0 : blockOffDiagPart b (randNNRun hb hmn A q G).workspaceT = 0 :=
    blockOffDiagPart_eq_zero_of_le hnb
      (isBlockUpperTrapezoidal_randNNRun_workspaceT hb hmn A q G).1
  exact ⟨h0, (randNNRun_exact_of_blockOffDiagPart_eq_zero hb hmn A q G h0).1,
    (randNNRun_exact_of_blockOffDiagPart_eq_zero hb hmn A q G h0).2⟩

/-- Verification on `tallSliceCounterexample` (`4 × 2`, `b = 2`): `randNNRun` produces `0`
off-diagonal error and recovers `√17`, `√10`, and nuclear norm `√17 + √10`. -/
theorem randNNRun_tallSliceCounterexample (q : ℕ) (G : RandNNSketches 4 2 2) :
    let R := randNNRun (by decide : 1 ≤ 2) (by decide : 2 ≤ 4) tallSliceCounterexample q G
    blockOffDiagPart 2 R.workspaceT = 0 ∧
      R.ss 0 = Real.sqrt 17 ∧
      R.ss 1 = Real.sqrt 10 ∧
      ∑ j : Fin 2, R.ss j = Matrix.nuclearNorm tallSliceCounterexample ∧
      ∑ j : Fin 2, R.ss j = Real.sqrt 17 + Real.sqrt 10 := by
  intro R
  have hex := randNNRun_exact_of_le (by decide : 1 ≤ 2) (by decide : 2 ≤ 4) (le_rfl : 2 ≤ 2)
    tallSliceCounterexample q G
  have hle : R = randNNRun (by decide : 1 ≤ 2) (by decide : 2 ≤ 4) tallSliceCounterexample q G :=
    rfl
  have hss0 : R.ss 0 = Real.sqrt 17 := by
    rw [hle, randNNRun_of_le (by decide) (by decide) (le_rfl : 2 ≤ 2)]
    exact tallSliceCounterexample_singularValues_zero
  have hss1 : R.ss 1 = Real.sqrt 10 := by
    rw [hle, randNNRun_of_le (by decide) (by decide) (le_rfl : 2 ≤ 2)]
    exact tallSliceCounterexample_singularValues_one
  exact ⟨hex.1, hss0, hss1, hex.2.1, hex.2.1.trans nuclearNorm_tallSliceCounterexample⟩

/-! ### 7. General Rectangular Extension (`randNNRect`, Arbitrary `m, n : ℕ`) -/

/-- Output of the aspect-ratio-agnostic rectangular wrapper `randNNRect` on an arbitrary `m × n`
real matrix, storing `min m n` singular-value estimates and the workspace Frobenius error bound. -/
@[ext]
structure RandNNRectResult (m n : ℕ) where
  /-- Estimated `min m n` singular values of `A`. -/
  ss : Fin (min m n) → ℝ
  /-- Certified Frobenius upper bound on the Euclidean singular-value estimation error. -/
  errBound : ℝ

/-- Aspect-ratio-agnostic `randNN` algorithm for arbitrary `m, n : ℕ` (`1 ≤ b`), applying
`randNNRun` to `A` when `n ≤ m` and to `Aᵀ` when `m < n`. -/
noncomputable def randNNRect {m n b : ℕ} (hb : 1 ≤ b) (A : Matrix (Fin m) (Fin n) ℝ) (q : ℕ)
    (G : RandNNSketches (max m n) (min m n) b) : RandNNRectResult m n :=
  if hnm : n ≤ m then
    let R := randNNRun hb hnm A q (RandNNSketches.cast (max_eq_left hnm) (min_eq_right hnm) G)
    { ss := R.ss ∘ finCongr (min_eq_right hnm)
      errBound := ‖blockOffDiagPart b R.workspaceT‖ }
  else
    let hmn : m ≤ n := (not_le.mp hnm).le
    let R := randNNRun hb hmn Aᵀ q (RandNNSketches.cast (max_eq_right hmn) (min_eq_left hmn) G)
    { ss := R.ss ∘ finCongr (min_eq_left hmn)
      errBound := ‖blockOffDiagPart b R.workspaceT‖ }

/-- Definitional expansion of `randNNRect`. -/
theorem randNNRect_def {m n b : ℕ} (hb : 1 ≤ b) (A : Matrix (Fin m) (Fin n) ℝ) (q : ℕ)
    (G : RandNNSketches (max m n) (min m n) b) :
    randNNRect hb A q G =
      if hnm : n ≤ m then
        let R := randNNRun hb hnm A q (RandNNSketches.cast (max_eq_left hnm) (min_eq_right hnm) G)
        { ss := R.ss ∘ finCongr (min_eq_right hnm)
          errBound := ‖blockOffDiagPart b R.workspaceT‖ }
      else
        let hmn : m ≤ n := (not_le.mp hnm).le
        let R := randNNRun hb hmn Aᵀ q (RandNNSketches.cast (max_eq_right hmn) (min_eq_left hmn) G)
        { ss := R.ss ∘ finCongr (min_eq_left hmn)
          errBound := ‖blockOffDiagPart b R.workspaceT‖ } := rfl

/-- Nonnegativity of `ss` and `errBound` returned by `randNNRect`. -/
theorem randNNRect_nonneg {m n b : ℕ} (hb : 1 ≤ b) (A : Matrix (Fin m) (Fin n) ℝ) (q : ℕ)
    (G : RandNNSketches (max m n) (min m n) b) :
    (∀ i : Fin (min m n), 0 ≤ (randNNRect hb A q G).ss i) ∧
      0 ≤ (randNNRect hb A q G).errBound := by
  rw [randNNRect_def]; split_ifs with hnm
  · exact ⟨fun _ ↦ randNNRun_ss_nonneg hb hnm A q _ _, norm_nonneg _⟩
  · exact ⟨fun _ ↦ randNNRun_ss_nonneg hb (not_le.mp hnm).le Aᵀ q _ _, norm_nonneg _⟩

/-- **General rectangular Mirsky–Stewart bound (`randNNRect`, arbitrary `m, n`)**. -/
theorem randNNRect_mirsky_error_bound {m n b : ℕ} (hb : 1 ≤ b) (A : Matrix (Fin m) (Fin n) ℝ)
    (q : ℕ) (G : RandNNSketches (max m n) (min m n) b) :
    Real.sqrt (∑ i : Fin (min m n),
      ((A.toEuclideanLin).singularValues i - sortDesc (randNNRect hb A q G).ss i) ^ 2) ≤
      (randNNRect hb A q G).errBound := by
  rw [randNNRect_def]; split_ifs with hnm
  · let G' := RandNNSketches.cast (max_eq_left hnm) (min_eq_right hnm) G
    dsimp only
    have hsum : ∑ i : Fin (min m n),
        ((A.toEuclideanLin).singularValues i -
          sortDesc ((randNNRun hb hnm A q G').ss ∘ finCongr (min_eq_right hnm)) i) ^ 2 =
        ∑ j : Fin n,
          ((A.toEuclideanLin).singularValues j - sortDesc (randNNRun hb hnm A q G').ss j) ^ 2 := by
      refine Fintype.sum_equiv (finCongr (min_eq_right hnm)) _ _ fun i ↦ ?_
      rw [sortDesc_comp_finCongr]; rfl
    rw [hsum]; exact randNNRun_mirsky_error_bound hb hnm A q G'
  · let hmn : m ≤ n := (not_le.mp hnm).le
    let G' := RandNNSketches.cast (max_eq_right hmn) (min_eq_left hmn) G
    dsimp only
    have hadj : (Aᵀ.toEuclideanLin).singularValues = (A.toEuclideanLin).singularValues := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
    have hsum : ∑ i : Fin (min m n),
        ((A.toEuclideanLin).singularValues i -
          sortDesc ((randNNRun hb hmn Aᵀ q G').ss ∘ finCongr (min_eq_left hmn)) i) ^ 2 =
        ∑ j : Fin m,
          ((Aᵀ.toEuclideanLin).singularValues j -
            sortDesc (randNNRun hb hmn Aᵀ q G').ss j) ^ 2 := by
      refine Fintype.sum_equiv (finCongr (min_eq_left hmn)) _ _ fun i ↦ ?_
      rw [sortDesc_comp_finCongr, ← hadj]; rfl
    rw [hsum]; exact randNNRun_mirsky_error_bound hb hmn Aᵀ q G'

/-- **General rectangular nuclear-norm bound (`randNNRect`, arbitrary `m, n`)**. -/
theorem randNNRect_nuclearNorm_error_bound {m n b : ℕ} (hb : 1 ≤ b) (A : Matrix (Fin m) (Fin n) ℝ)
    (q : ℕ) (G : RandNNSketches (max m n) (min m n) b) :
    |Matrix.nuclearNorm A - ∑ j : Fin (min m n), (randNNRect hb A q G).ss j| ≤
      Real.sqrt (min m n : ℝ) * (randNNRect hb A q G).errBound := by
  rw [randNNRect_def]; split_ifs with hnm
  · simp only [Function.comp_apply]
    have hsum : ∑ j : Fin (min m n),
        (randNNRun hb hnm A q (RandNNSketches.cast (max_eq_left hnm) (min_eq_right hnm) G)).ss
          (finCongr (min_eq_right hnm) j) =
        ∑ j : Fin n,
          (randNNRun hb hnm A q
            (RandNNSketches.cast (max_eq_left hnm) (min_eq_right hnm) G)).ss j :=
      Fintype.sum_equiv (finCongr (min_eq_right hnm)) _ _ fun _ ↦ rfl
    rw [hsum, min_eq_right (Nat.cast_le.mpr hnm)]
    exact randNNRun_nuclearNorm_error_bound hb hnm A q _
  · let hmn : m ≤ n := (not_le.mp hnm).le
    simp only [Function.comp_apply]
    have hadj : (Aᵀ.toEuclideanLin).singularValues = (A.toEuclideanLin).singularValues := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
    have hnn_tr : Matrix.nuclearNorm A = Matrix.nuclearNorm Aᵀ := by
      rw [nuclearNorm_eq_sum_fin_min A, nuclearNorm_eq_sum_fin_min Aᵀ, hadj]
      exact Fintype.sum_equiv (finCongr (min_comm m n)) _ _ fun _ ↦ rfl
    have hsum : ∑ j : Fin (min m n),
        (randNNRun hb hmn Aᵀ q (RandNNSketches.cast (max_eq_right hmn) (min_eq_left hmn) G)).ss
          (finCongr (min_eq_left hmn) j) =
        ∑ j : Fin m,
          (randNNRun hb hmn Aᵀ q
            (RandNNSketches.cast (max_eq_right hmn) (min_eq_left hmn) G)).ss j :=
      Fintype.sum_equiv (finCongr (min_eq_left hmn)) _ _ fun _ ↦ rfl
    rw [hnn_tr, hsum, min_eq_left (Nat.cast_le.mpr hmn)]
    exact randNNRun_nuclearNorm_error_bound hb hmn Aᵀ q _

end EndToEndBounds

/-! ### 8. Threshold Stopping & Concrete `4 × 4` Non-Degenerate Intended-Domain Witness -/

section StoppingAndIntendedDomain

open scoped Matrix.Norms.Frobenius

/-- Thresholded nuclear-norm estimate retaining only estimated singular values strictly exceeding
`tol`. -/
noncomputable def stoppedNuclearEstimate {n : ℕ} (ss : Fin n → ℝ) (tol : ℝ) : ℝ :=
  ∑ j : Fin n, if tol < ss j then ss j else 0
/-- Definitional expansion of `stoppedNuclearEstimate`. -/
theorem stoppedNuclearEstimate_def {n : ℕ} (ss : Fin n → ℝ) (tol : ℝ) :
    stoppedNuclearEstimate ss tol = ∑ j : Fin n, if tol < ss j then ss j else 0 := rfl

/-- Exact discrepancy formula between `∑ j, ss j` and `stoppedNuclearEstimate ss tol`. -/
theorem sum_sub_stoppedNuclearEstimate_eq {n : ℕ} (ss : Fin n → ℝ) (tol : ℝ) :
    (∑ j : Fin n, ss j) - stoppedNuclearEstimate ss tol =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ss j ≤ tol), ss j := by
  classical
  rw [stoppedNuclearEstimate_def, ← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h1 h2 <;> linarith

/-- Truncation bound for `stoppedNuclearEstimate`: for nonnegative `ss`, discarding all estimates
`≤ tol` changes the sum by at most `#{j | ss j ≤ tol} * tol`. -/
theorem abs_sum_sub_stoppedNuclearEstimate_le {n : ℕ} {ss : Fin n → ℝ} {tol : ℝ}
    (hss : ∀ j : Fin n, 0 ≤ ss j) :
    |(∑ j : Fin n, ss j) - stoppedNuclearEstimate ss tol| ≤
      ((Finset.univ.filter fun j : Fin n ↦ ss j ≤ tol).card : ℝ) * tol := by
  classical
  rw [sum_sub_stoppedNuclearEstimate_eq]
  rw [abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ hss j)]
  calc ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ss j ≤ tol), ss j
      ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ ss j ≤ tol), tol :=
        Finset.sum_le_sum fun j hj ↦ (Finset.mem_filter.mp hj).2
    _ = ((Finset.univ.filter fun j : Fin n ↦ ss j ≤ tol).card : ℝ) * tol := by simp

/-- Coarse dimension-level truncation bound for `0 ≤ tol`:
`|(∑ j, ss j) - stoppedNuclearEstimate ss tol| ≤ n * tol`. -/
theorem abs_sum_sub_stoppedNuclearEstimate_le_mul {n : ℕ} {ss : Fin n → ℝ} {tol : ℝ}
    (htol : 0 ≤ tol) (hss : ∀ j : Fin n, 0 ≤ ss j) :
    |(∑ j : Fin n, ss j) - stoppedNuclearEstimate ss tol| ≤ (n : ℝ) * tol := by
  classical
  refine (abs_sum_sub_stoppedNuclearEstimate_le hss).trans
    (mul_le_mul_of_nonneg_right ?_ htol)
  exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- Combined nuclear-norm error bound for `randNNRun` with threshold stopping at `tol`. -/
theorem abs_nuclearNorm_sub_stoppedNuclearEstimate_randNNRun_le {m n b : ℕ} (hb : 1 ≤ b)
    (hmn : n ≤ m) (A : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) (G : RandNNSketches m n b) (tol : ℝ) :
    |Matrix.nuclearNorm A - stoppedNuclearEstimate (randNNRun hb hmn A q G).ss tol| ≤
      Real.sqrt (n : ℝ) * ‖blockOffDiagPart b (randNNRun hb hmn A q G).workspaceT‖ +
        ((Finset.univ.filter fun j : Fin n ↦ (randNNRun hb hmn A q G).ss j ≤ tol).card : ℝ) *
          tol :=
  (abs_sub_le (Matrix.nuclearNorm A) (∑ j : Fin n, (randNNRun hb hmn A q G).ss j)
    (stoppedNuclearEstimate (randNNRun hb hmn A q G).ss tol)).trans
    (add_le_add (randNNRun_nuclearNorm_error_bound hb hmn A q G)
      (abs_sum_sub_stoppedNuclearEstimate_le (randNNRun_ss_nonneg hb hmn A q G)))

/-- Concrete full-rank non-diagonal `4 × 4` block-coupled test matrix for joint intended-domain
verification of multi-step `randNN` at `b = 2` and `q = 1`. -/
def intendedDomainMatrix4x4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦
    match i.1, j.1 with
    | 0, 0 => 4 | 0, 1 => 1 | 0, 2 => 1
    | 1, 1 => 3 | 1, 3 => 1
    | 2, 2 => 2 | 2, 3 => 1
    | 3, 3 => 1
    | _, _ => 0
/-- Definitional expansion of `intendedDomainMatrix4x4`. -/
theorem intendedDomainMatrix4x4_def :
    intendedDomainMatrix4x4 = Matrix.of fun i j : Fin 4 ↦
      match i.1, j.1 with
      | 0, 0 => 4 | 0, 1 => 1 | 0, 2 => 1
      | 1, 1 => 3 | 1, 3 => 1
      | 2, 2 => 2 | 2, 3 => 1
      | 3, 3 => 1
      | _, _ => 0 := rfl

/-- Explicit full-column-rank `4 × 2` test matrix `G₀` for the two-block `4 × 4` execution. -/
def intendedDomainSketch0 : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun (i : Fin 4) (j : Fin 2) ↦
    match i.1, j.1 with
    | 0, 0 => 1 | 1, 1 => 1 | 2, 0 => 1 | 3, 1 => 1 | _, _ => 0
/-- Definitional expansion of `intendedDomainSketch0`. -/
theorem intendedDomainSketch0_def :
    intendedDomainSketch0 = Matrix.of fun (i : Fin 4) (j : Fin 2) ↦
      match i.1, j.1 with
      | 0, 0 => 1 | 1, 1 => 1 | 2, 0 => 1 | 3, 1 => 1 | _, _ => 0 := rfl

/-- Sketch bundle `RandNNSketches 4 4 2` wrapping `intendedDomainSketch0` (`numStepCalls 4 2 = 1`).
-/
def intendedDomainSketches4x4 : RandNNSketches 4 4 2 :=
  fun s ↦ intendedDomainSketch0.submatrix
    (finCongr (by have hs := s.2; simp [numStepCalls] at hs; omega)) id
/-- Definitional expansion of `intendedDomainSketches4x4`. -/
theorem intendedDomainSketches4x4_def :
    intendedDomainSketches4x4 = fun s ↦ intendedDomainSketch0.submatrix
      (finCongr (by have hs := s.2; simp [numStepCalls] at hs; omega)) id := rfl

/-- `intendedDomainMatrix4x4` has determinant `24`, full rank `4`, and is non-diagonal. -/
theorem intendedDomainMatrix4x4_rank_and_not_isDiag :
    intendedDomainMatrix4x4.det = 24 ∧
      intendedDomainMatrix4x4.rank = 4 ∧
      ¬ intendedDomainMatrix4x4.IsDiag := by
  have htri : intendedDomainMatrix4x4.IsUpperTriangular := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [intendedDomainMatrix4x4] at hij ⊢
  have hdet : intendedDomainMatrix4x4.det = 24 := by
    rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_four]
    norm_num [intendedDomainMatrix4x4]
  have hinj : Function.Injective intendedDomainMatrix4x4.mulVecLin := fun x y hxy ↦ by
    have hadj := congrArg intendedDomainMatrix4x4.adjugate.mulVec hxy
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.adjugate_mul, hdet,
      Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
    ext k; have hk := congrFun hadj k; simp only [Pi.smul_apply, smul_eq_mul] at hk; linarith
  refine ⟨hdet, ?_, fun h ↦ ?_⟩
  · rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  · have h02 := h (by decide : (0 : Fin 4) ≠ 2); norm_num [intendedDomainMatrix4x4] at h02

/-- `intendedDomainSketch0` has full column rank `2`. -/
theorem intendedDomainSketch0_rank : intendedDomainSketch0.rank = 2 := by
  have hgram : intendedDomainSketch0ᵀ * intendedDomainSketch0 =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext a c
    fin_cases a <;> fin_cases c <;>
      simp [intendedDomainSketch0, Matrix.mul_apply, Function.swap, Fin.sum_univ_four] <;>
        norm_num
  have hinj : Function.Injective intendedDomainSketch0.mulVecLin := fun x y hxy ↦ by
    have hmul : (intendedDomainSketch0ᵀ * intendedDomainSketch0) *ᵥ x =
        (intendedDomainSketch0ᵀ * intendedDomainSketch0) *ᵥ y := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact congrArg intendedDomainSketch0ᵀ.mulVec hxy
    rw [hgram, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.one_mulVec] at hmul
    ext k; have hk := congrFun hmul k; simp only [Pi.smul_apply, smul_eq_mul] at hk; linarith
  rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

/-- **Joint `4 × 4` non-degenerate intended-domain witness**: on `intendedDomainMatrix4x4` with
block size `b = 2` (`numStepCalls 4 2 = 1`), `q = 1`, and full-rank `4 × 2` sketch
`intendedDomainSketch0`, `randNNRun` jointly yields a valid orthogonal UTV factorization, workspace
Frobenius invariance, and end-to-end Mirsky–Stewart and nuclear-norm error bounds. -/
theorem intendedDomainMatrix4x4_joint_witness :
    let R := randNNRun (by decide : 1 ≤ 2) (le_rfl : 4 ≤ 4)
      intendedDomainMatrix4x4 1 intendedDomainSketches4x4
    intendedDomainMatrix4x4.rank = 4 ∧
      ¬ intendedDomainMatrix4x4.IsDiag ∧
      intendedDomainSketch0.rank = 2 ∧
      numStepCalls 4 2 = 1 ∧
      R.utv.IsUTVFactorization intendedDomainMatrix4x4 ∧
      IsBlockUpperTrapezoidal 2 R.workspaceT ∧
      ‖blockOffDiagPart 2 R.workspaceT‖ = ‖blockOffDiagPart 2 R.utv.T‖ ∧
      Real.sqrt (∑ i : Fin 4,
        ((intendedDomainMatrix4x4.toEuclideanLin).singularValues i - sortDesc R.ss i) ^ 2) ≤
        ‖blockOffDiagPart 2 R.workspaceT‖ ∧
      |Matrix.nuclearNorm intendedDomainMatrix4x4 - ∑ j : Fin 4, R.ss j| ≤
        2 * ‖blockOffDiagPart 2 R.workspaceT‖ := by
  intro R
  obtain ⟨-, hrank, hndiag⟩ := intendedDomainMatrix4x4_rank_and_not_isDiag
  have hsqrt4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hnn := randNNRun_nuclearNorm_error_bound (by decide : 1 ≤ 2) (le_rfl : 4 ≤ 4)
    intendedDomainMatrix4x4 1 intendedDomainSketches4x4
  rw [hsqrt4] at hnn
  exact ⟨hrank, hndiag, intendedDomainSketch0_rank, rfl,
    isUTVFactorization_randNNRun (by decide) le_rfl intendedDomainMatrix4x4 1
      intendedDomainSketches4x4,
    isBlockUpperTrapezoidal_randNNRun_workspaceT (by decide) le_rfl intendedDomainMatrix4x4 1
      intendedDomainSketches4x4,
    frobenius_norm_blockOffDiagPart_randNNRun_workspaceT (by decide) le_rfl intendedDomainMatrix4x4
      1 intendedDomainSketches4x4,
    randNNRun_mirsky_error_bound (by decide) le_rfl intendedDomainMatrix4x4 1
      intendedDomainSketches4x4,
    hnn⟩

end StoppingAndIntendedDomain

end Papers.arxiv_1903_11543
