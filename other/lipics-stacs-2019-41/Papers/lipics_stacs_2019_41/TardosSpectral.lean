module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stasys Jukna and Andrzej Lingas, "Lower Bounds
   for DeMorgan Circuits of Bounded Negation Width", lipics-stacs-2019-41, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2019.41. Original paper copyright (c) Stasys Jukna and
   Andrzej Lingas, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Clique
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Convex Sandwich Function and Inexact Projected Subgradient Convergence

This module develops the real-analytic core for Tardos's polynomial-time monotone sandwich function
between the clique number `ω(G)` and the chromatic number `χ(G)`:

1. **Box domain `BoxDomain G`**: symmetric `v × v` real matrices with `1` on the diagonal and on
   edges of `G`, and entries in `[-v, v]` on non-edges, together with entrywise projection
   `projBox G` (non-expansive in Frobenius norm).
2. **Sandwich invariant `psi G`**: `inf_{M ∈ BoxDomain G} λ_max(M)`. It is monotone in `G` and
   satisfies `ω(G) ≤ psi G ≤ χ(G)` (for `1 ≤ χ(G) ≤ v`).
3. **Power-method subgradient `subgradExact v p M`**: `A ^ p / tr(A ^ p)` for
   `A = M + (v ^ 2 + 1) • 1`. Using only the spectral theorem and `1 + x ≤ exp x`, we prove
   `‖G‖_F ≤ 1`, `⟨G, Y⟩_F ≤ λ_max(Y)`, and `⟨G, M⟩_F ≥ λ_max(M) - 1 / (32 * v ^ 2)` for
   `p ≥ 2000 * v ^ 5`.
4. **Inexact projected subgradient convergence**: for any sequence of symmetric approximate
   subgradients `G_t` within Frobenius distance `1 / (512 * v ^ 4)` of `subgradExact v p (M t)`,
   the Cesàro average `(1 / T) ∑_{t < T} ⟨G_t, M_t⟩_F` approximates `psi G` within
   `1 / (8 * v ^ 2)`.
-/

public section

namespace Papers.lipics_stacs_2019_41

open Cslib Cslib.Circuits Cslib.Circuits.Clique Cslib.BitString.Graph Matrix Finset

section SpectralCore

variable {v : ℕ}

/-- Frobenius inner product of two `v × v` real matrices. -/
@[expose] def frobInner (A B : Matrix (Fin v) (Fin v) ℝ) : ℝ :=
  ∑ i : Fin v, ∑ j : Fin v, A i j * B i j

theorem frobInner_eq (A B : Matrix (Fin v) (Fin v) ℝ) :
    frobInner A B = ∑ i : Fin v, ∑ j : Fin v, A i j * B i j := rfl

/-- Squared Frobenius norm of a `v × v` real matrix. -/
@[expose] def frobNormSq (A : Matrix (Fin v) (Fin v) ℝ) : ℝ :=
  frobInner A A

theorem frobNormSq_eq (A : Matrix (Fin v) (Fin v) ℝ) :
    frobNormSq A = frobInner A A := rfl

theorem frobInner_comm (A B : Matrix (Fin v) (Fin v) ℝ) : frobInner A B = frobInner B A := by
  simp only [frobInner, mul_comm]

theorem frobInner_add_left (A B C : Matrix (Fin v) (Fin v) ℝ) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  simp only [frobInner, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

theorem frobInner_add_right (A B C : Matrix (Fin v) (Fin v) ℝ) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  rw [frobInner_comm, frobInner_add_left, frobInner_comm, frobInner_comm C]

theorem frobInner_sub_left (A B C : Matrix (Fin v) (Fin v) ℝ) :
    frobInner (A - B) C = frobInner A C - frobInner B C := by
  simp only [frobInner, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem frobInner_sub_right (A B C : Matrix (Fin v) (Fin v) ℝ) :
    frobInner A (B - C) = frobInner A B - frobInner A C := by
  rw [frobInner_comm, frobInner_sub_left, frobInner_comm, frobInner_comm C]

theorem frobInner_smul_left (c : ℝ) (A B : Matrix (Fin v) (Fin v) ℝ) :
    frobInner (c • A) B = c * frobInner A B := by
  simp only [frobInner, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

theorem frobInner_smul_right (c : ℝ) (A B : Matrix (Fin v) (Fin v) ℝ) :
    frobInner A (c • B) = c * frobInner A B := by
  rw [frobInner_comm, frobInner_smul_left, frobInner_comm]

theorem frobNormSq_smul (c : ℝ) (A : Matrix (Fin v) (Fin v) ℝ) :
    frobNormSq (c • A) = c ^ 2 * frobNormSq A := by
  simp only [frobNormSq, frobInner_smul_left, frobInner_smul_right]
  ring

theorem frobNormSq_nonneg (A : Matrix (Fin v) (Fin v) ℝ) : 0 ≤ frobNormSq A := by
  unfold frobNormSq frobInner
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem frobNormSq_sub (A B : Matrix (Fin v) (Fin v) ℝ) :
    frobNormSq (A - B) = frobNormSq A - 2 * frobInner A B + frobNormSq B := by
  simp only [frobNormSq, frobInner_sub_left, frobInner_sub_right, frobInner_comm B A]
  ring

/-- Cauchy–Schwarz for the Frobenius inner product. -/
theorem frobInner_sq_le (A B : Matrix (Fin v) (Fin v) ℝ) :
    (frobInner A B) ^ 2 ≤ frobNormSq A * frobNormSq B := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin v × Fin v))
    (fun p => A p.1 p.2) (fun p => B p.1 p.2)
  simpa only [frobInner, frobNormSq, sq, Fintype.sum_prod_type] using hcs

theorem abs_frobInner_le {A B : Matrix (Fin v) (Fin v) ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : frobNormSq A ≤ a ^ 2) (hB : frobNormSq B ≤ b ^ 2) :
    |frobInner A B| ≤ a * b := by
  have hsq : (frobInner A B) ^ 2 ≤ (a * b) ^ 2 := by
    calc (frobInner A B) ^ 2 ≤ frobNormSq A * frobNormSq B := frobInner_sq_le A B
      _ ≤ a ^ 2 * b ^ 2 := mul_le_mul hA hB (frobNormSq_nonneg B) (sq_nonneg a)
      _ = (a * b) ^ 2 := by ring
  nlinarith [sq_abs (frobInner A B), abs_nonneg (frobInner A B), mul_nonneg ha hb]

/-- For symmetric real matrices `A`, `frobInner A B = (A * B).trace`. -/
theorem frobInner_eq_trace_mul {A : Matrix (Fin v) (Fin v) ℝ} (hA : A.IsHermitian)
    (B : Matrix (Fin v) (Fin v) ℝ) : frobInner A B = (A * B).trace := by
  simp only [frobInner, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hij : A i j = A j i := by
    have h := congrFun (congrFun hA j) i
    simpa [Matrix.conjTranspose_apply] using h
  rw [hij]

/-- A real matrix is Hermitian iff it is symmetric (`A j i = A i j`). -/
theorem isHermitian_iff_symm (A : Matrix (Fin v) (Fin v) ℝ) :
    A.IsHermitian ↔ ∀ i j, A j i = A i j := by
  constructor
  · intro h i j
    have := congrFun (congrFun h i) j
    simpa [Matrix.conjTranspose_apply] using this
  · intro h
    ext i j
    simpa [Matrix.conjTranspose_apply] using h i j

/-- The box domain `BoxDomain G` of symmetric `v × v` matrices with `1` on the diagonal and on
edges of `G`, and all entries in `[-v, v]`. -/
@[expose] def BoxDomain (G : BitString (edgeCount v)) : Set (Matrix (Fin v) (Fin v) ℝ) :=
  {M | M.IsHermitian ∧ (∀ i, M i i = 1) ∧ (∀ i j, (graph G).Adj i j → M i j = 1) ∧
    (∀ i j, -(v : ℝ) ≤ M i j ∧ M i j ≤ (v : ℝ))}

theorem boxDomain_antitone {G₁ G₂ : BitString (edgeCount v)} (h : G₁ ≤ G₂) :
    BoxDomain G₂ ⊆ BoxDomain G₁ := by
  rintro M ⟨hH, hdiag, hadj, hbox⟩
  refine ⟨hH, hdiag, fun i j hij => hadj i j ?_, hbox⟩
  have hne : i ≠ j := (graph G₁).ne_of_adj hij
  rw [graph_adj hne] at hij ⊢
  exact Bool.eq_true_of_true_le (hij ▸ h _)

/-- The all-ones matrix lies in `BoxDomain G` whenever `1 ≤ v`. -/
theorem allOnes_mem_boxDomain (hv : 1 ≤ v) (G : BitString (edgeCount v)) :
    (Matrix.of fun _ _ : Fin v => (1 : ℝ)) ∈ BoxDomain G := by
  refine ⟨(isHermitian_iff_symm _).mpr fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl,
    fun _ _ => ?_⟩
  have hvR : (1 : ℝ) ≤ v := by exact_mod_cast hv
  simp only [Matrix.of_apply]
  exact ⟨by linarith, hvR⟩

/-- Entrywise Frobenius projection of a symmetric matrix onto `BoxDomain G`. -/
@[expose] noncomputable def projBox (G : BitString (edgeCount v))
    (M : Matrix (Fin v) (Fin v) ℝ) : Matrix (Fin v) (Fin v) ℝ :=
  Matrix.of fun i j =>
    if h : i = j then 1
    else if G (edgeEquiv v ⟨s(i, j), by simp [h]⟩) = true then 1
    else max (-(v : ℝ)) (min (v : ℝ) ((M i j + M j i) / 2))

theorem projBox_apply (G : BitString (edgeCount v)) (M : Matrix (Fin v) (Fin v) ℝ)
    (i j : Fin v) :
    projBox G M i j =
      if h : i = j then 1
      else if G (edgeEquiv v ⟨s(i, j), by simp [h]⟩) = true then 1
      else max (-(v : ℝ)) (min (v : ℝ) ((M i j + M j i) / 2)) := rfl

theorem projBox_mem (hv : 1 ≤ v) (G : BitString (edgeCount v)) (M : Matrix (Fin v) (Fin v) ℝ) :
    projBox G M ∈ BoxDomain G := by
  have hvR : (1 : ℝ) ≤ v := by exact_mod_cast hv
  refine ⟨(isHermitian_iff_symm _).mpr fun i j => ?_, fun i => ?_, fun i j hij => ?_,
    fun i j => ?_⟩
  · simp only [projBox, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceDIte]
      have hpair : (⟨s(j, i), by simp [hji]⟩ : Edge v) =
          ⟨s(i, j), by simp [hij]⟩ := Subtype.ext Sym2.eq_swap
      rw [hpair]
      split_ifs
      · rfl
      · rw [add_comm]
  · simp [projBox]
  · have hne : i ≠ j := (graph G).ne_of_adj hij
    have hGe : G (edgeEquiv v ⟨s(i, j), by simp [hne]⟩) = true := by
      simpa [edge] using (graph_adj hne).mp hij
    simp [projBox, hne, hGe]
  · simp only [projBox, Matrix.of_apply]
    split_ifs
    · exact ⟨by linarith, hvR⟩
    · exact ⟨by linarith, hvR⟩
    · exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Entrywise clamping to `[-v, v]` is non-expansive toward any point in `[-v, v]`. -/
private theorem clamp_dist_sq_le {vR x y : ℝ} (hy1 : -vR ≤ y) (hy2 : y ≤ vR) :
    (max (-vR) (min vR x) - y) ^ 2 ≤ (x - y) ^ 2 := by
  by_cases h1 : x < -vR
  · have hmin : min vR x = x := min_eq_right (by linarith)
    rw [hmin, max_eq_left h1.le]
    nlinarith
  · by_cases h2 : vR < x
    · have hmin : min vR x = vR := min_eq_left h2.le
      rw [hmin, max_eq_right (by linarith)]
      nlinarith
    · have hmin : min vR x = x := min_eq_right (not_lt.mp h2)
      rw [hmin, max_eq_right (not_lt.mp h1)]

/-- `projBox G` is non-expansive in Frobenius norm for symmetric `M` and `Y ∈ BoxDomain G`. -/
theorem frobNormSq_projBox_sub_le {G : BitString (edgeCount v)}
    {M Y : Matrix (Fin v) (Fin v) ℝ} (hM : M.IsHermitian) (hY : Y ∈ BoxDomain G) :
    frobNormSq (projBox G M - Y) ≤ frobNormSq (M - Y) := by
  obtain ⟨_, hYdiag, hYadj, hYbox⟩ := hY
  have hMsym := (isHermitian_iff_symm M).mp hM
  simp only [frobNormSq, frobInner, Matrix.sub_apply]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  simp only [projBox, Matrix.of_apply, ← sq]
  split_ifs with hij hGe
  · subst hij; rw [hYdiag]; simp [sq_nonneg]
  · have hadj : (graph G).Adj i j := by
      simpa [edge] using (graph_adj hij).mpr hGe
    rw [hYadj i j hadj]; simp [sq_nonneg]
  · rw [hMsym i j, show (M i j + M i j) / 2 = M i j by ring]
    exact clamp_dist_sq_le (hYbox i j).1 (hYbox i j).2

theorem frobNormSq_le_of_mem_boxDomain {G : BitString (edgeCount v)}
    {M : Matrix (Fin v) (Fin v) ℝ} (hM : M ∈ BoxDomain G) :
    frobNormSq M ≤ (v : ℝ) ^ 4 := by
  obtain ⟨_, _, _, hbox⟩ := hM
  calc frobNormSq M = ∑ i : Fin v, ∑ j : Fin v, (M i j) ^ 2 := by
        simp only [frobNormSq, frobInner, sq]
    _ ≤ ∑ _i : Fin v, ∑ _j : Fin v, (v : ℝ) ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          have ⟨h1, h2⟩ := hbox i j
          nlinarith
    _ = (v : ℝ) ^ 4 := by simp; ring

theorem frobNormSq_sub_le_of_mem_boxDomain {G : BitString (edgeCount v)}
    {M Y : Matrix (Fin v) (Fin v) ℝ} (hM : M ∈ BoxDomain G) (hY : Y ∈ BoxDomain G) :
    frobNormSq (M - Y) ≤ 4 * (v : ℝ) ^ 4 := by
  obtain ⟨_, _, _, hMbox⟩ := hM
  obtain ⟨_, _, _, hYbox⟩ := hY
  calc frobNormSq (M - Y) = ∑ i : Fin v, ∑ j : Fin v, (M i j - Y i j) ^ 2 := by
        simp only [frobNormSq, frobInner, Matrix.sub_apply, sq]
    _ ≤ ∑ _i : Fin v, ∑ _j : Fin v, (2 * (v : ℝ)) ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          have ⟨h1, h2⟩ := hMbox i j
          have ⟨h3, h4⟩ := hYbox i j
          nlinarith
    _ = 4 * (v : ℝ) ^ 4 := by simp; ring

/-- Largest eigenvalue of a real Hermitian `v × v` matrix (`1 ≤ v`). -/
@[expose] noncomputable def maxEig (hv : 1 ≤ v) {M : Matrix (Fin v) (Fin v) ℝ}
    (hM : M.IsHermitian) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hv⟩, Finset.mem_univ _⟩ hM.eigenvalues

theorem eigenvalues_le_maxEig (hv : 1 ≤ v) {M : Matrix (Fin v) (Fin v) ℝ}
    (hM : M.IsHermitian) (i : Fin v) : hM.eigenvalues i ≤ maxEig hv hM :=
  Finset.le_sup' hM.eigenvalues (Finset.mem_univ i)

theorem exists_eigenvalues_eq_maxEig (hv : 1 ≤ v) {M : Matrix (Fin v) (Fin v) ℝ}
    (hM : M.IsHermitian) : ∃ i : Fin v, hM.eigenvalues i = maxEig hv hM := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hv⟩, Finset.mem_univ _⟩ hM.eigenvalues
  exact ⟨i, hi.symm⟩

/-- Rayleigh quotient upper bound: `xᵀ M x ≤ maxEig hM * ‖x‖²`. -/
theorem dotProduct_mulVec_le_maxEig (hv : 1 ≤ v) {M : Matrix (Fin v) (Fin v) ℝ}
    (hM : M.IsHermitian) (x : Fin v → ℝ) :
    dotProduct x (M *ᵥ x) ≤ maxEig hv hM * dotProduct x x := by
  let U : Matrix (Fin v) (Fin v) ℝ := hM.eigenvectorUnitary
  have hU_mul' : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hM.eigenvectorUnitary
  let y : Fin v → ℝ := Uᵀ *ᵥ x
  have hspec : M = U * diagonal hM.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hM.spectral_theorem
  have hquad : dotProduct x (M *ᵥ x) = ∑ i : Fin v, hM.eigenvalues i * (y i) ^ 2 := by
    conv_lhs => rw [hspec]
    rw [mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp only [y, dotProduct, Matrix.mulVec_diagonal, sq]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hnorm : dotProduct x x = ∑ i : Fin v, (y i) ^ 2 := by
    have h1 : dotProduct y y = dotProduct x x := by
      dsimp only [y]
      rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hU_mul', one_mulVec]
    rw [← h1]
    simp only [dotProduct, sq]
  rw [hquad, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (eigenvalues_le_maxEig hv hM i) (sq_nonneg _)

/-- Conversely, if `xᵀ M x ≤ c * ‖x‖²` for all `x`, then `maxEig hM ≤ c`. -/
theorem maxEig_le_of_forall_quad (hv : 1 ≤ v) {M : Matrix (Fin v) (Fin v) ℝ}
    (hM : M.IsHermitian) {c : ℝ} (h : ∀ x : Fin v → ℝ, dotProduct x (M *ᵥ x) ≤ c * dotProduct x x) :
    maxEig hv hM ≤ c := by
  obtain ⟨i, hi⟩ := exists_eigenvalues_eq_maxEig hv hM
  rw [← hi]
  let u : Fin v → ℝ := ⇑(hM.eigenvectorBasis i)
  have hu_norm : dotProduct u u = 1 := by
    have h1 := EuclideanSpace.inner_eq_star_dotProduct (hM.eigenvectorBasis i)
      (hM.eigenvectorBasis i)
    rw [real_inner_self_eq_norm_sq, hM.eigenvectorBasis.orthonormal.1 i, one_pow] at h1
    simpa [u, dotProduct_comm] using h1.symm
  have heig : hM.eigenvalues i = dotProduct u (M *ᵥ u) := by
    simpa [u] using hM.eigenvalues_eq i
  have hle := h u
  rw [← heig, hu_norm, mul_one] at hle
  exact hle

/-- Every eigenvalue of a matrix in `BoxDomain G` lies in `[-v², v²]`. -/
theorem abs_eigenvalues_le_sq_of_mem_boxDomain {G : BitString (edgeCount v)}
    {M : Matrix (Fin v) (Fin v) ℝ} (hM_box : M ∈ BoxDomain G) (hM : M.IsHermitian) (i : Fin v) :
    |hM.eigenvalues i| ≤ (v : ℝ) ^ 2 := by
  have hsq : ∑ j : Fin v, (hM.eigenvalues j) ^ 2 = frobNormSq M := by
    rw [frobNormSq, frobInner_eq_trace_mul hM]
    let U : Matrix (Fin v) (Fin v) ℝ := hM.eigenvectorUnitary
    have hspec : M = U * diagonal hM.eigenvalues * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
        using hM.spectral_theorem
    have hU : Uᵀ * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hM.eigenvectorUnitary
    have hM2 : M * M = U * diagonal (fun j => (hM.eigenvalues j) ^ 2) * Uᵀ := by
      conv_lhs => rw [hspec]
      calc U * diagonal hM.eigenvalues * Uᵀ * (U * diagonal hM.eigenvalues * Uᵀ)
          = U * diagonal hM.eigenvalues * (Uᵀ * U) * diagonal hM.eigenvalues * Uᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U * (diagonal hM.eigenvalues * diagonal hM.eigenvalues) * Uᵀ := by
            rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * diagonal (fun j => (hM.eigenvalues j) ^ 2) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]; simp [sq]
    rw [hM2, Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]
  have hle : (hM.eigenvalues i) ^ 2 ≤ (v : ℝ) ^ 4 := by
    calc (hM.eigenvalues i) ^ 2
        ≤ ∑ j : Fin v, (hM.eigenvalues j) ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      _ = frobNormSq M := hsq
      _ ≤ (v : ℝ) ^ 4 := frobNormSq_le_of_mem_boxDomain hM_box
  have hv2 : (0 : ℝ) ≤ (v : ℝ) ^ 2 := sq_nonneg _
  nlinarith [sq_abs (hM.eigenvalues i), abs_nonneg (hM.eigenvalues i)]

/-- Clique lower bound on `maxEig hM` for every `M ∈ BoxDomain G`. -/
theorem clique_le_maxEig (hv : 1 ≤ v) {G : BitString (edgeCount v)} {k : ℕ} (hk : 1 ≤ k)
    (hclq : clique v k G = true) {M : Matrix (Fin v) (Fin v) ℝ} (hM_box : M ∈ BoxDomain G)
    (hM : M.IsHermitian) : (k : ℝ) ≤ maxEig hv hM := by
  rw [clique_eq_true_iff] at hclq
  obtain ⟨s, hs_clq, hs_card⟩ := hclq
  obtain ⟨_, hdiag, hadj, _⟩ := hM_box
  let x : Fin v → ℝ := fun i => if i ∈ s then 1 else 0
  have hray := dotProduct_mulVec_le_maxEig hv hM x
  have hnorm : dotProduct x x = (k : ℝ) := by
    calc dotProduct x x = ∑ i : Fin v, if i ∈ s then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun i _ => by dsimp only [x]; split_ifs <;> simp
      _ = (k : ℝ) := by
          simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hs_card]
  have hquad : dotProduct x (M *ᵥ x) = (k : ℝ) * (k : ℝ) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, x]
    have hinner : ∀ i : Fin v,
        ∑ j : Fin v, (if i ∈ s then (1 : ℝ) else 0) * (M i j * if j ∈ s then 1 else 0) =
          if i ∈ s then (k : ℝ) else 0 := by
      intro i
      by_cases hi : i ∈ s
      · simp only [hi, ↓reduceIte, one_mul]
        calc ∑ j : Fin v, M i j * (if j ∈ s then (1 : ℝ) else 0)
            = ∑ j : Fin v, if j ∈ s then M i j else 0 :=
              Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
          _ = ∑ j ∈ s, M i j := by simp [Finset.sum_ite_mem]
          _ = ∑ _j ∈ s, (1 : ℝ) := Finset.sum_congr rfl fun j hj => by
              by_cases hij : i = j
              · subst hij; exact hdiag i
              · exact hadj i j (hs_clq hi hj hij)
          _ = (k : ℝ) := by simp [hs_card]
      · simp [hi]
    simp_rw [hinner, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      hs_card]
  rw [hquad, hnorm] at hray
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  nlinarith

/-- Coloring upper bound: if `graph G` is `r`-colorable with `1 ≤ r ≤ v`, there exists
`M ∈ BoxDomain G` with `maxEig hM ≤ r`. -/
theorem exists_boxDomain_maxEig_le_of_colorable (hv : 1 ≤ v) {G : BitString (edgeCount v)}
    {r : ℕ} (hr1 : 1 ≤ r) (hrv : r ≤ v) (hcol : (graph G).Colorable r) :
    ∃ M ∈ BoxDomain G, ∃ hM : M.IsHermitian, maxEig hv hM ≤ (r : ℝ) := by
  obtain ⟨c⟩ := hcol
  let M : Matrix (Fin v) (Fin v) ℝ := Matrix.of fun i j =>
    if i = j then 1
    else if c i = c j then 1 - (r : ℝ)
    else 1
  have hM_sym : M.IsHermitian := (isHermitian_iff_symm M).mpr fun i j => by
    simp only [M, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij, eq_comm]
  have hrR1 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hrRv : (r : ℝ) ≤ v := by exact_mod_cast hrv
  have hM_box : M ∈ BoxDomain G := by
    refine ⟨hM_sym, fun i => by simp [M], fun i j hij => ?_, fun i j => ?_⟩
    · simp [M, (graph G).ne_of_adj hij, c.valid hij]
    · simp only [M, Matrix.of_apply]
      split_ifs <;> constructor <;> linarith
  refine ⟨M, hM_box, hM_sym, maxEig_le_of_forall_quad hv hM_sym fun x => ?_⟩
  have hquad : dotProduct x (M *ᵥ x) =
      (r : ℝ) * dotProduct x x + (∑ i : Fin v, x i) ^ 2 -
        (r : ℝ) * ∑ a : Fin r, (∑ i ∈ Finset.univ.filter (fun i => c i = a), x i) ^ 2 := by
    have hM_eq : ∀ i j : Fin v,
        M i j = (if i = j then (r : ℝ) else 0) + 1 - (if c i = c j then (r : ℝ) else 0) := by
      intro i j
      simp only [M, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij; simp
      · by_cases hc : c i = c j
        · simp [hij, hc]
        · simp [hij, hc]
    have h1 : dotProduct x (M *ᵥ x) =
        ∑ i : Fin v, ∑ j : Fin v, x i * M i j * x j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    simp_rw [hM_eq, mul_sub, mul_add, sub_mul, add_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    have hdiag : ∑ i : Fin v, ∑ j : Fin v, x i * (if i = j then (r : ℝ) else 0) * x j =
        (r : ℝ) * dotProduct x x := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : ∑ j : Fin v, x i * (if i = j then (r : ℝ) else 0) * x j =
          ∑ j : Fin v, if j = i then (r : ℝ) * (x i * x i) else 0 :=
        Finset.sum_congr rfl fun j _ => by
          by_cases hij : i = j
          · subst hij; simp; ring
          · simp [hij, Ne.symm hij]
      rw [this, Finset.sum_ite_eq']
      simp
    have hones : ∑ i : Fin v, ∑ j : Fin v, x i * 1 * x j = (∑ i : Fin v, x i) ^ 2 := by
      simp only [mul_one, sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    have hblocks : ∑ i : Fin v, ∑ j : Fin v, x i * (if c i = c j then (r : ℝ) else 0) * x j =
        (r : ℝ) * ∑ a : Fin r, (∑ i ∈ Finset.univ.filter (fun i => c i = a), x i) ^ 2 := by
      calc ∑ i : Fin v, ∑ j : Fin v, x i * (if c i = c j then (r : ℝ) else 0) * x j
          = ∑ a : Fin r, ∑ i ∈ Finset.univ.filter (fun i => c i = a),
              ∑ j : Fin v, x i * (if c i = c j then (r : ℝ) else 0) * x j := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := c) (t := Finset.univ)
              (fun _ _ => Finset.mem_univ _)]
        _ = ∑ a : Fin r, (r : ℝ) * (∑ i ∈ Finset.univ.filter (fun i => c i = a), x i) ^ 2 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            have hstep : ∀ i ∈ Finset.univ.filter (fun i => c i = a),
                ∑ j : Fin v, x i * (if c i = c j then (r : ℝ) else 0) * x j =
                  (r : ℝ) * (x i * ∑ j ∈ Finset.univ.filter (fun j => c j = a), x j) := by
              intro i hi
              have hci : c i = a := (Finset.mem_filter.mp hi).2
              calc ∑ j : Fin v, x i * (if c i = c j then (r : ℝ) else 0) * x j
                  = ∑ j : Fin v, if c j = a then (r : ℝ) * (x i * x j) else 0 :=
                    Finset.sum_congr rfl fun j _ => by
                      by_cases hcj : c j = a
                      · simp [hci, hcj]; ring
                      · have hne : c i ≠ c j := by rw [hci]; exact Ne.symm hcj
                        simp [hne, hcj]
                _ = ∑ j ∈ Finset.univ.filter (fun j => c j = a), (r : ℝ) * (x i * x j) := by
                    rw [← Finset.sum_filter]
                _ = (r : ℝ) * (x i * ∑ j ∈ Finset.univ.filter (fun j => c j = a), x j) := by
                    rw [← Finset.mul_sum, ← Finset.mul_sum]
            rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, ← Finset.sum_mul, sq]
        _ = (r : ℝ) * ∑ a : Fin r, (∑ i ∈ Finset.univ.filter (fun i => c i = a), x i) ^ 2 := by
            rw [Finset.mul_sum]
    linarith
  have hcs : (∑ i : Fin v, x i) ^ 2 ≤
      (r : ℝ) * ∑ a : Fin r, (∑ i ∈ Finset.univ.filter (fun i => c i = a), x i) ^ 2 := by
    have hpart : ∑ i : Fin v, x i =
        ∑ a : Fin r, ∑ i ∈ Finset.univ.filter (fun i => c i = a), x i := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := c) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
    rw [hpart]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r))
      (fun _ => (1 : ℝ)) (fun a => ∑ i ∈ Finset.univ.filter (fun i => c i = a), x i)
    simpa [Finset.card_univ, Fintype.card_fin] using hsq
  linarith

/-- The convex spectral sandwich invariant `psi hv G = inf_{M ∈ BoxDomain G} λ_max(M)`. -/
@[expose] noncomputable def psi (hv : 1 ≤ v) (G : BitString (edgeCount v)) : ℝ :=
  sInf {lam : ℝ | ∃ M ∈ BoxDomain G, ∃ hM : M.IsHermitian, maxEig hv hM = lam}

theorem bddBelow_maxEig_boxDomain (hv : 1 ≤ v) (G : BitString (edgeCount v)) :
    BddBelow {lam : ℝ | ∃ M ∈ BoxDomain G, ∃ hM : M.IsHermitian, maxEig hv hM = lam} := by
  refine ⟨1, ?_⟩
  rintro lam ⟨M, ⟨_, hdiag, _, _⟩, hM, rfl⟩
  let e0 : Fin v → ℝ := Pi.single ⟨0, hv⟩ 1
  have hray := dotProduct_mulVec_le_maxEig hv hM e0
  have hnorm : dotProduct e0 e0 = 1 := by simp [e0]
  have hquad : dotProduct e0 (M *ᵥ e0) = 1 := by
    simp [e0, hdiag]
  rw [hquad, hnorm, mul_one] at hray
  exact hray

theorem nonempty_maxEig_boxDomain (hv : 1 ≤ v) (G : BitString (edgeCount v)) :
    {lam : ℝ | ∃ M ∈ BoxDomain G, ∃ hM : M.IsHermitian, maxEig hv hM = lam}.Nonempty := by
  let J : Matrix (Fin v) (Fin v) ℝ := Matrix.of fun _ _ => 1
  have hJ := allOnes_mem_boxDomain hv G
  exact ⟨_, J, hJ, hJ.1, rfl⟩

theorem psi_le_maxEig (hv : 1 ≤ v) {G : BitString (edgeCount v)}
    {M : Matrix (Fin v) (Fin v) ℝ} (hM_box : M ∈ BoxDomain G) (hM : M.IsHermitian) :
    psi hv G ≤ maxEig hv hM :=
  csInf_le (bddBelow_maxEig_boxDomain hv G) ⟨M, hM_box, hM, rfl⟩

theorem le_psi_iff (hv : 1 ≤ v) (G : BitString (edgeCount v)) (c : ℝ) :
    c ≤ psi hv G ↔ ∀ M ∈ BoxDomain G, ∀ hM : M.IsHermitian, c ≤ maxEig hv hM := by
  rw [psi, le_csInf_iff (bddBelow_maxEig_boxDomain hv G) (nonempty_maxEig_boxDomain hv G)]
  constructor
  · intro h M hM_box hM
    exact h _ ⟨M, hM_box, hM, rfl⟩
  · rintro h _ ⟨M, hM_box, hM, rfl⟩
    exact h M hM_box hM

/-- `psi` is monotone in the graph `G`. -/
theorem psi_mono (hv : 1 ≤ v) {G₁ G₂ : BitString (edgeCount v)} (h : G₁ ≤ G₂) :
    psi hv G₁ ≤ psi hv G₂ :=
  csInf_le_csInf (bddBelow_maxEig_boxDomain hv G₁) (nonempty_maxEig_boxDomain hv G₂)
    fun _ ⟨M, hM_box, hM, hlam⟩ => ⟨M, boxDomain_antitone h hM_box, hM, hlam⟩

/-- Clique lower bound: `k ≤ psi G` whenever `G` contains a `k`-clique (`1 ≤ k`). -/
theorem le_psi_of_clique (hv : 1 ≤ v) {G : BitString (edgeCount v)} {k : ℕ} (hk : 1 ≤ k)
    (hclq : clique v k G = true) : (k : ℝ) ≤ psi hv G :=
  (le_psi_iff hv G k).mpr fun _ hM_box hM => clique_le_maxEig hv hk hclq hM_box hM

/-- Coloring upper bound: `psi G ≤ r` whenever `graph G` is `r`-colorable (`1 ≤ r ≤ v`). -/
theorem psi_le_of_colorable (hv : 1 ≤ v) {G : BitString (edgeCount v)} {r : ℕ}
    (hr1 : 1 ≤ r) (hrv : r ≤ v) (hcol : (graph G).Colorable r) : psi hv G ≤ (r : ℝ) := by
  obtain ⟨M, hM_box, hM, hle⟩ := exists_boxDomain_maxEig_le_of_colorable hv hr1 hrv hcol
  exact (psi_le_maxEig hv hM_box hM).trans hle

/-! ### Power-Method Subgradient for `maxEig` -/

/-- Positive shift `v ^ 2 + 1` making `M + shift • 1` strictly positive definite on
`BoxDomain G`. -/
@[expose] def spectralShift (v : ℕ) : ℝ := (v : ℝ) ^ 2 + 1

theorem spectralShift_eq (v : ℕ) : spectralShift v = (v : ℝ) ^ 2 + 1 := rfl

/-- Exact power-method approximate subgradient `A ^ p / tr(A ^ p)` for `A = M + (v^2 + 1) • 1`. -/
@[expose] noncomputable def subgradExact (v p : ℕ) (M : Matrix (Fin v) (Fin v) ℝ) :
    Matrix (Fin v) (Fin v) ℝ :=
  let P := (M + spectralShift v • (1 : Matrix (Fin v) (Fin v) ℝ)) ^ p
  (P.trace)⁻¹ • P

theorem subgradExact_eq (v p : ℕ) (M : Matrix (Fin v) (Fin v) ℝ) :
    subgradExact v p M =
      (((M + spectralShift v • (1 : Matrix (Fin v) (Fin v) ℝ)) ^ p).trace)⁻¹ •
        ((M + spectralShift v • (1 : Matrix (Fin v) (Fin v) ℝ)) ^ p) := rfl

private theorem pow_shifted_spectral {M : Matrix (Fin v) (Fin v) ℝ} (hM : M.IsHermitian)
    (s : ℝ) (p : ℕ) :
    (M + s • (1 : Matrix (Fin v) (Fin v) ℝ)) ^ p =
      (hM.eigenvectorUnitary : Matrix (Fin v) (Fin v) ℝ) *
        diagonal (fun i => (hM.eigenvalues i + s) ^ p) *
        (hM.eigenvectorUnitary : Matrix (Fin v) (Fin v) ℝ)ᵀ := by
  let U : Matrix (Fin v) (Fin v) ℝ := hM.eigenvectorUnitary
  have hU_l : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hU_r : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hspec : M = U * diagonal hM.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hM.spectral_theorem
  have hA : M + s • (1 : Matrix (Fin v) (Fin v) ℝ) =
      U * diagonal (fun i => hM.eigenvalues i + s) * Uᵀ := by
    have hdiag_s : diagonal (fun _ : Fin v => s) = s • (1 : Matrix (Fin v) (Fin v) ℝ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    have h1 : s • (1 : Matrix (Fin v) (Fin v) ℝ) = U * diagonal (fun _ => s) * Uᵀ := by
      rw [hdiag_s, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU_r]
    conv_lhs => rw [hspec, h1]
    rw [← Matrix.add_mul, ← Matrix.mul_add]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hA]
  induction p with
  | zero => simp [U, hU_r]
  | succ p ih =>
    rw [pow_succ, ih]
    calc U * diagonal (fun i => (hM.eigenvalues i + s) ^ p) * Uᵀ *
            (U * diagonal (fun i => hM.eigenvalues i + s) * Uᵀ)
        = U * diagonal (fun i => (hM.eigenvalues i + s) ^ p) * (Uᵀ * U) *
            diagonal (fun i => hM.eigenvalues i + s) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (diagonal (fun i => (hM.eigenvalues i + s) ^ p) *
            diagonal (fun i => hM.eigenvalues i + s)) * Uᵀ := by
          rw [hU_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun i => (hM.eigenvalues i + s) ^ (p + 1)) * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          simp only [pow_succ]

theorem subgradExact_properties (hv : 2 ≤ v) {G : BitString (edgeCount v)}
    {M : Matrix (Fin v) (Fin v) ℝ} (hM_box : M ∈ BoxDomain G) (hM : M.IsHermitian)
    {p : ℕ} (hp : 2000 * v ^ 5 ≤ p) :
    (subgradExact v p M).IsHermitian ∧
    frobNormSq (subgradExact v p M) ≤ 1 ∧
    (∀ (Y : Matrix (Fin v) (Fin v) ℝ) (hY : Y.IsHermitian),
      frobInner (subgradExact v p M) Y ≤ maxEig (by omega) hY) ∧
    maxEig (by omega) hM - 1 / (32 * (v : ℝ) ^ 2) ≤ frobInner (subgradExact v p M) M := by
  have hv1 : 1 ≤ v := by omega
  let U : Matrix (Fin v) (Fin v) ℝ := hM.eigenvectorUnitary
  have hU_l : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hM.eigenvectorUnitary
  let s := spectralShift v
  let μ : Fin v → ℝ := fun i => hM.eigenvalues i + s
  have hμ_ge1 : ∀ i, 1 ≤ μ i := fun i => by
    have h := abs_eigenvalues_le_sq_of_mem_boxDomain hM_box hM i
    have h1 := (abs_le.mp h).1
    dsimp only [μ, s, spectralShift]; linarith
  have hμ_le : ∀ i, μ i ≤ 3 * (v : ℝ) ^ 2 := fun i => by
    have h := abs_eigenvalues_le_sq_of_mem_boxDomain hM_box hM i
    have h2 := (abs_le.mp h).2
    have hvR : (2 : ℝ) ≤ v := by exact_mod_cast hv
    dsimp only [μ, s, spectralShift]; nlinarith
  let P := (M + s • (1 : Matrix (Fin v) (Fin v) ℝ)) ^ p
  have hP_eq : P = U * diagonal (fun i => (μ i) ^ p) * Uᵀ := pow_shifted_spectral hM s p
  have hP_tr : P.trace = ∑ i : Fin v, (μ i) ^ p := by
    rw [hP_eq, Matrix.trace_mul_cycle, hU_l, Matrix.one_mul, Matrix.trace_diagonal]
  have hP_tr_pos : 0 < P.trace := by
    rw [hP_tr]
    exact Finset.sum_pos (fun i _ => pow_pos (by linarith [hμ_ge1 i]) p)
      ⟨⟨0, hv1⟩, Finset.mem_univ _⟩
  let w : Fin v → ℝ := fun i => (μ i) ^ p / P.trace
  have hw_nn : ∀ i, 0 ≤ w i := fun i =>
    div_nonneg (pow_nonneg (by linarith [hμ_ge1 i]) p) hP_tr_pos.le
  have hw_sum : ∑ i : Fin v, w i = 1 := by
    simp only [w, ← Finset.sum_div, ← hP_tr]
    exact div_self hP_tr_pos.ne'
  have hG_eq : subgradExact v p M = U * diagonal w * Uᵀ := by
    dsimp only [subgradExact]
    change P.trace⁻¹ • P = U * diagonal w * Uᵀ
    conv_lhs => arg 2; rw [hP_eq]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij, w, div_eq_inv_mul]
  have hG_herm : (subgradExact v p M).IsHermitian := by
    rw [hG_eq, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  refine ⟨hG_herm, ?_, ?_, ?_⟩
  · -- frobNormSq G = ∑ w_i^2 ≤ (∑ w_i)^2 = 1
    rw [frobNormSq, frobInner_eq_trace_mul hG_herm, hG_eq]
    have hG2 : U * diagonal w * Uᵀ * (U * diagonal w * Uᵀ) =
        U * diagonal (fun i => (w i) ^ 2) * Uᵀ := by
      calc U * diagonal w * Uᵀ * (U * diagonal w * Uᵀ)
          = U * diagonal w * (Uᵀ * U) * diagonal w * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (diagonal w * diagonal w) * Uᵀ := by
            rw [hU_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * diagonal (fun i => (w i) ^ 2) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]; simp [sq]
    rw [hG2, Matrix.trace_mul_cycle, hU_l, Matrix.one_mul, Matrix.trace_diagonal]
    have hle : ∑ i : Fin v, (w i) ^ 2 ≤ (∑ i : Fin v, w i) ^ 2 := by
      have hterm_sq : ∀ i : Fin v, (w i) ^ 2 ≤ w i * (∑ j : Fin v, w j) := fun i => by
        rw [sq]
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ => hw_nn j) (Finset.mem_univ i)) (hw_nn i)
      calc ∑ i : Fin v, (w i) ^ 2 ≤ ∑ i : Fin v, w i * (∑ j : Fin v, w j) :=
            Finset.sum_le_sum fun i _ => hterm_sq i
        _ = (∑ i : Fin v, w i) ^ 2 := by rw [← Finset.sum_mul, sq]
    rw [hw_sum, one_pow] at hle
    exact hle
  · -- frobInner G Y ≤ maxEig hY
    intro Y hY
    rw [frobInner_eq_trace_mul hG_herm, hG_eq]
    have hcyc : (U * diagonal w * Uᵀ * Y).trace = (diagonal w * (Uᵀ * (Y * U))).trace := by
      calc (U * diagonal w * Uᵀ * Y).trace
          = (U * (diagonal w * Uᵀ * Y)).trace := by simp only [Matrix.mul_assoc]
        _ = (diagonal w * Uᵀ * Y * U).trace := Matrix.trace_mul_comm _ _
        _ = (diagonal w * (Uᵀ * (Y * U))).trace := by simp only [Matrix.mul_assoc]
    rw [hcyc]
    have htr : (diagonal w * (Uᵀ * (Y * U))).trace =
        ∑ i : Fin v, w i * dotProduct (⇑(hM.eigenvectorBasis i))
          (Y *ᵥ ⇑(hM.eigenvectorBasis i)) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
    rw [htr]
    calc ∑ i : Fin v, w i * dotProduct (⇑(hM.eigenvectorBasis i))
            (Y *ᵥ ⇑(hM.eigenvectorBasis i))
        ≤ ∑ i : Fin v, w i * maxEig hv1 hY := Finset.sum_le_sum fun i _ => by
          refine mul_le_mul_of_nonneg_left ?_ (hw_nn i)
          have hu_norm : dotProduct (⇑(hM.eigenvectorBasis i)) (⇑(hM.eigenvectorBasis i)) = 1 := by
            have h1 := EuclideanSpace.inner_eq_star_dotProduct (hM.eigenvectorBasis i)
              (hM.eigenvectorBasis i)
            rw [real_inner_self_eq_norm_sq, hM.eigenvectorBasis.orthonormal.1 i, one_pow] at h1
            simpa [dotProduct_comm] using h1.symm
          simpa [hu_norm] using dotProduct_mulVec_le_maxEig hv1 hY ⇑(hM.eigenvectorBasis i)
      _ = maxEig hv1 hY := by rw [← Finset.sum_mul, hw_sum, one_mul]
  · -- frobInner G M ≥ maxEig hM - 1 / (32 * v^2)
    rw [frobInner_eq_trace_mul hG_herm, hG_eq]
    have hspec : M = U * diagonal hM.eigenvalues * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
        using hM.spectral_theorem
    have hGM : (U * diagonal w * Uᵀ * M).trace = ∑ i : Fin v, w i * hM.eigenvalues i := by
      conv_lhs => rw [hspec]
      have hprod : U * diagonal w * Uᵀ * (U * diagonal hM.eigenvalues * Uᵀ) =
          U * diagonal (fun i => w i * hM.eigenvalues i) * Uᵀ := by
        calc U * diagonal w * Uᵀ * (U * diagonal hM.eigenvalues * Uᵀ)
            = U * diagonal w * (Uᵀ * U) * diagonal hM.eigenvalues * Uᵀ := by
              simp only [Matrix.mul_assoc]
          _ = U * (diagonal w * diagonal hM.eigenvalues) * Uᵀ := by
              rw [hU_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = U * diagonal (fun i => w i * hM.eigenvalues i) * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
      rw [hprod, Matrix.trace_mul_cycle, hU_l, Matrix.one_mul, Matrix.trace_diagonal]
    rw [hGM]
    let μmax : ℝ := maxEig hv1 hM + s
    obtain ⟨i₀, hi₀⟩ := exists_eigenvalues_eq_maxEig hv1 hM
    have hμmax_eq : μmax = μ i₀ := by simp [μmax, μ, hi₀]
    have hμmax_ge1 : 1 ≤ μmax := hμmax_eq ▸ hμ_ge1 i₀
    have hμmax_le : μmax ≤ 3 * (v : ℝ) ^ 2 := hμmax_eq ▸ hμ_le i₀
    have htr_ge : (μmax) ^ p ≤ P.trace := by
      rw [hP_tr, hμmax_eq]
      have hμ_nn : ∀ j, 0 ≤ μ j := fun j => by linarith [hμ_ge1 j]
      exact Finset.single_le_sum (fun j _ => pow_nonneg (hμ_nn j) p) (Finset.mem_univ i₀)
    have hgap : maxEig hv1 hM - ∑ i : Fin v, w i * hM.eigenvalues i =
        ∑ i : Fin v, w i * (μmax - μ i) := by
      have h1 : maxEig hv1 hM = ∑ i : Fin v, w i * maxEig hv1 hM := by
        rw [← Finset.sum_mul, hw_sum, one_mul]
      rw [h1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [μmax, μ]; ring
    suffices hbound : ∑ i : Fin v, w i * (μmax - μ i) ≤ 1 / (32 * (v : ℝ) ^ 2) by linarith
    let δ : ℝ := 1 / (64 * (v : ℝ) ^ 2)
    have hvR : (2 : ℝ) ≤ v := by exact_mod_cast hv
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    have hδ_lt_1 : δ < 1 := by
      dsimp only [δ]
      rw [div_lt_one (by positivity)]
      nlinarith
    have hterm : ∀ i : Fin v,
        w i * (μmax - μ i) ≤ w i * δ + (μmax - δ) ^ p / μmax ^ p * μmax := by
      intro i
      have hμi_le : μ i ≤ μmax := by
        dsimp only [μ, μmax]; linarith [eigenvalues_le_maxEig hv1 hM i]
      by_cases hclose : μmax - μ i ≤ δ
      · have hnn : 0 ≤ (μmax - δ) ^ p / μmax ^ p * μmax := by
          have : 0 ≤ μmax - δ := by linarith
          positivity
        nlinarith [mul_le_mul_of_nonneg_left hclose (hw_nn i)]
      · push Not at hclose
        have hμi_lt : μ i ≤ μmax - δ := by linarith
        have hwi_le : w i ≤ (μmax - δ) ^ p / μmax ^ p := by
          dsimp only [w]
          calc (μ i) ^ p / P.trace ≤ (μmax - δ) ^ p / P.trace :=
                div_le_div_of_nonneg_right
                  (pow_le_pow_left₀ (by linarith [hμ_ge1 i]) hμi_lt p) hP_tr_pos.le
            _ ≤ (μmax - δ) ^ p / μmax ^ p :=
                div_le_div_of_nonneg_left (pow_nonneg (by linarith) p)
                  (pow_pos (by linarith) p) htr_ge
        have hdiff_le : μmax - μ i ≤ μmax := by linarith [hμ_ge1 i]
        have h1 : w i * (μmax - μ i) ≤ (μmax - δ) ^ p / μmax ^ p * μmax :=
          mul_le_mul hwi_le hdiff_le (by linarith) (by
            have : 0 ≤ μmax - δ := by linarith
            positivity)
        have h2 : 0 ≤ w i * δ := mul_nonneg (hw_nn i) hδ_pos.le
        linarith
    have hsum_le : ∑ i : Fin v, w i * (μmax - μ i) ≤
        δ + (v : ℝ) * ((μmax - δ) ^ p / μmax ^ p * μmax) := by
      calc ∑ i : Fin v, w i * (μmax - μ i)
          ≤ ∑ i : Fin v, (w i * δ + (μmax - δ) ^ p / μmax ^ p * μmax) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = (∑ i : Fin v, w i) * δ + (v : ℝ) * ((μmax - δ) ^ p / μmax ^ p * μmax) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
        _ = δ + (v : ℝ) * ((μmax - δ) ^ p / μmax ^ p * μmax) := by rw [hw_sum, one_mul]
    have hratio : (μmax - δ) ^ p / μmax ^ p ≤ Real.exp (-(10 * (v : ℝ))) := by
      rw [← div_pow, show (μmax - δ) / μmax = -(δ / μmax) + 1 by
        field_simp [show μmax ≠ 0 by linarith]; ring]
      have hbase_nn : 0 ≤ -(δ / μmax) + 1 := by
        rw [show -(δ / μmax) + 1 = (μmax - δ) / μmax by
          field_simp [show μmax ≠ 0 by linarith]; ring]
        exact div_nonneg (by linarith) (by linarith)
      calc (-(δ / μmax) + 1) ^ p
          ≤ (Real.exp (-(δ / μmax))) ^ p :=
            pow_le_pow_left₀ hbase_nn (Real.add_one_le_exp _) p
        _ = Real.exp ((p : ℝ) * -(δ / μmax)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (-(10 * (v : ℝ))) := by
            apply Real.exp_le_exp.mpr
            have hpR : 2000 * (v : ℝ) ^ 5 ≤ p := by exact_mod_cast hp
            have h1 : 10 * (v : ℝ) * μmax ≤ (p : ℝ) * δ := by
              dsimp only [δ]
              have hvpos : (0 : ℝ) < v := by linarith
              rw [mul_one_div, le_div_iff₀ (by positivity)]
              calc 10 * (v : ℝ) * μmax * (64 * (v : ℝ) ^ 2)
                  ≤ 10 * (v : ℝ) * (3 * (v : ℝ) ^ 2) * (64 * (v : ℝ) ^ 2) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hμmax_le (by positivity)) (by positivity)
                _ = 1920 * (v : ℝ) ^ 5 := by ring
                _ ≤ 2000 * (v : ℝ) ^ 5 := by nlinarith [pow_pos hvpos 5]
                _ ≤ p := hpR
            have h2 : 10 * (v : ℝ) ≤ (p : ℝ) * (δ / μmax) := by
              rw [mul_div_assoc', le_div_iff₀ (by linarith)]
              exact h1
            linarith
    have hexp_tail : (v : ℝ) * (Real.exp (-(10 * (v : ℝ))) * μmax) ≤ δ := by
      have hvpos : (0 : ℝ) < v := by linarith
      have hexp_ge : (10 * (v : ℝ)) ^ 6 / 720 ≤ Real.exp (10 * (v : ℝ)) := by
        have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 10 * (v : ℝ)) 7
        have hterm6 : (10 * (v : ℝ)) ^ 6 / (Nat.factorial 6 : ℝ) ≤
            ∑ k ∈ Finset.range 7, (10 * (v : ℝ)) ^ k / (Nat.factorial k : ℝ) :=
          Finset.single_le_sum
            (f := fun k => (10 * (v : ℝ)) ^ k / (Nat.factorial k : ℝ))
            (fun k _ => by positivity) (Finset.mem_range.mpr (by omega : 6 < 7))
        have hfac : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
        rw [hfac] at hterm6
        exact hterm6.trans h
      have hexp_inv : Real.exp (-(10 * (v : ℝ))) ≤ 720 / (10 * (v : ℝ)) ^ 6 := by
        rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
        rw [div_le_iff₀ (by norm_num)] at hexp_ge
        linarith
      calc (v : ℝ) * (Real.exp (-(10 * (v : ℝ))) * μmax)
          ≤ (v : ℝ) * ((720 / (10 * (v : ℝ)) ^ 6) * (3 * (v : ℝ) ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ hvpos.le
            exact mul_le_mul hexp_inv hμmax_le (by linarith) (by positivity)
        _ = 2160 / (1000000 * (v : ℝ) ^ 3) := by field_simp [hvpos.ne']; ring
        _ ≤ 1 / (64 * (v : ℝ) ^ 2) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [sq_nonneg (v : ℝ)]
    have htail : (v : ℝ) * ((μmax - δ) ^ p / μmax ^ p * μmax) ≤ δ := by
      calc (v : ℝ) * ((μmax - δ) ^ p / μmax ^ p * μmax)
          ≤ (v : ℝ) * (Real.exp (-(10 * (v : ℝ))) * μmax) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hratio (by linarith)) (by positivity)
        _ ≤ δ := hexp_tail
    dsimp only [δ] at hsum_le htail ⊢
    have hsum_d : 1 / (64 * (v : ℝ) ^ 2) + 1 / (64 * (v : ℝ) ^ 2) = 1 / (32 * (v : ℝ) ^ 2) := by
      field_simp [show (v : ℝ) ≠ 0 by linarith]; ring
    linarith

/-! ### Inexact Projected Subgradient Descent Convergence -/

private theorem sum_range_sub_succ (f : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, (f t - f (t + 1)) = f 0 - f T := by
  induction T with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Exact telescoping convergence of inexact projected subgradient descent on `BoxDomain G`.
If `M 0 ∈ BoxDomain G`, `M (t + 1) = projBox G (M t - η • Gt t)` with symmetric `Gt t` within
Frobenius distance `1 / (512 * v ^ 4)` of `subgradExact v p (M t)`, `p ≥ 2000 * v ^ 5`,
`η ∈ [1 / (128 * v ^ 2), 1 / (64 * v ^ 2)]`, and `T ≥ 4096 * v ^ 8`, then the Cesàro average
`(1 / T) ∑_{t < T} ⟨Gt t, M t⟩_F` approximates `psi G` within `1 / (8 * v ^ 2)`. -/
theorem inexact_pgd_approx (hv : 2 ≤ v) {G : BitString (edgeCount v)}
    {p T : ℕ} (hp : 2000 * v ^ 5 ≤ p) (hT : 4096 * v ^ 8 ≤ T)
    {η : ℝ} (hη_lo : 1 / (128 * (v : ℝ) ^ 2) ≤ η) (hη_hi : η ≤ 1 / (64 * (v : ℝ) ^ 2))
    (M Gt : ℕ → Matrix (Fin v) (Fin v) ℝ)
    (hM0 : M 0 ∈ BoxDomain G)
    (hstep : ∀ t < T, M (t + 1) = projBox G (M t - η • Gt t))
    (hGt_sym : ∀ t < T, (Gt t).IsHermitian)
    (hGt_err : ∀ t < T, frobNormSq (Gt t - subgradExact v p (M t)) ≤
      (1 / (512 * (v : ℝ) ^ 4)) ^ 2) :
    |(1 / (T : ℝ)) * (∑ t ∈ Finset.range T, frobInner (Gt t) (M t)) - psi (by omega) G| ≤
      1 / (8 * (v : ℝ) ^ 2) := by
  have hv1 : 1 ≤ v := by omega
  have hvR : (2 : ℝ) ≤ v := by exact_mod_cast hv
  have hvpos : (0 : ℝ) < v := by linarith
  have hTpos : (0 : ℝ) < T := by
    have : 1 ≤ T := by
      have : 1 ≤ v ^ 8 := Nat.one_le_pow 8 v (by omega)
      omega
    exact_mod_cast this
  have hηpos : 0 < η := lt_of_lt_of_le (by positivity) hη_lo
  have hM_mem : ∀ t ≤ T, M t ∈ BoxDomain G := by
    intro t ht
    induction t with
    | zero => exact hM0
    | succ t _ =>
      rw [hstep t (by omega)]
      exact projBox_mem hv1 G _
  have hGt_norm : ∀ t < T, frobNormSq (Gt t) ≤ 2 := by
    intro t ht
    have hMt := hM_mem t ht.le
    have hprop := subgradExact_properties hv hMt hMt.1 hp
    set E := Gt t - subgradExact v p (M t)
    set S := subgradExact v p (M t)
    have hGt_eq : Gt t = S + E := by simp [E, S]
    have hE_sq : frobNormSq E ≤ (1 / (512 * (v : ℝ) ^ 4)) ^ 2 := hGt_err t ht
    have hv4 : (1 : ℝ) ≤ (v : ℝ) ^ 4 := one_le_pow₀ (by linarith)
    have hE_le : frobNormSq E ≤ 1 / 4 := by
      refine hE_sq.trans ?_
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hSE : |frobInner S E| ≤ 1 / 4 := by
      have h := abs_frobInner_le (a := 1) (b := 1 / (512 * (v : ℝ) ^ 4))
        (by norm_num) (by positivity) (by simpa using hprop.2.1) hE_sq
      refine h.trans ?_
      rw [one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hexp : frobNormSq (Gt t) = frobNormSq S + 2 * frobInner S E + frobNormSq E := by
      rw [hGt_eq, frobNormSq, frobInner_add_left, frobInner_add_right, frobInner_add_right,
        frobInner_comm E S]
      simp only [frobNormSq]; ring
    linarith [hprop.2.1, (abs_le.mp hSE).2]
  have havg_lo : psi hv1 G - 1 / (8 * (v : ℝ) ^ 2) ≤
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, frobInner (Gt t) (M t) := by
    have hterm : ∀ t ∈ Finset.range T,
        psi hv1 G - 1 / (8 * (v : ℝ) ^ 2) ≤ frobInner (Gt t) (M t) := by
      intro t ht
      have ht' : t < T := Finset.mem_range.mp ht
      have hMt := hM_mem t ht'.le
      have hprop := subgradExact_properties hv hMt hMt.1 hp
      have hpsi_le := psi_le_maxEig hv1 hMt hMt.1
      have herr := abs_frobInner_le (A := Gt t - subgradExact v p (M t)) (B := M t)
        (a := 1 / (512 * (v : ℝ) ^ 4)) (b := (v : ℝ) ^ 2)
        (by positivity) (by positivity) (hGt_err t ht')
        (by convert frobNormSq_le_of_mem_boxDomain hMt using 1; ring)
      have herr_simp : 1 / (512 * (v : ℝ) ^ 4) * (v : ℝ) ^ 2 = 1 / (512 * (v : ℝ) ^ 2) := by
        field_simp [hvpos.ne']
      rw [herr_simp, frobInner_sub_left] at herr
      have h1 := (abs_le.mp herr).1
      have h32 : 1 / (32 * (v : ℝ) ^ 2) + 1 / (512 * (v : ℝ) ^ 2) = 17 / (512 * (v : ℝ) ^ 2) := by
        field_simp [hvpos.ne']; ring
      have h8 : 17 / (512 * (v : ℝ) ^ 2) ≤ 1 / (8 * (v : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_pos_of_pos hvpos]
      linarith [hprop.2.2.2]
    calc psi hv1 G - 1 / (8 * (v : ℝ) ^ 2)
        = (1 / (T : ℝ)) * ∑ _t ∈ Finset.range T, (psi hv1 G - 1 / (8 * (v : ℝ) ^ 2)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hTpos.ne']
      _ ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, frobInner (Gt t) (M t) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
  have havg_hi : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, frobInner (Gt t) (M t) ≤
      psi hv1 G + 1 / (8 * (v : ℝ) ^ 2) := by
    suffices hle_all : ∀ Y ∈ BoxDomain G, ∀ hY : Y.IsHermitian,
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, frobInner (Gt t) (M t) - 1 / (8 * (v : ℝ) ^ 2) ≤
          maxEig hv1 hY by
      have hpsi := (le_psi_iff hv1 G _).mpr hle_all
      linarith
    intro Y hY_box hY
    have htele_step : ∀ t < T,
        2 * η * frobInner (Gt t) (M t - Y) ≤
          frobNormSq (M t - Y) - frobNormSq (M (t + 1) - Y) + η ^ 2 * 2 := by
      intro t ht
      have hMt := hM_mem t ht.le
      have hsub_herm : (M t - η • Gt t).IsHermitian := by
        rw [isHermitian_iff_symm]
        intro i j
        have h1 := (isHermitian_iff_symm (M t)).mp hMt.1 i j
        have h2 := (isHermitian_iff_symm (Gt t)).mp (hGt_sym t ht) i j
        simp [h1, h2]
      have hproj : frobNormSq (M (t + 1) - Y) ≤ frobNormSq ((M t - Y) - η • Gt t) := by
        rw [hstep t ht]
        have heq : (M t - η • Gt t) - Y = (M t - Y) - η • Gt t := by abel
        rw [← heq]
        exact frobNormSq_projBox_sub_le hsub_herm hY_box
      conv_rhs at hproj =>
        rw [frobNormSq_sub, frobInner_smul_right, frobNormSq_smul]
      rw [frobInner_comm (M t - Y) (Gt t)] at hproj
      have hgn := hGt_norm t ht
      nlinarith [sq_nonneg η]
    have htele_sum : 2 * η * ∑ t ∈ Finset.range T, frobInner (Gt t) (M t - Y) ≤
        frobNormSq (M 0 - Y) + (T : ℝ) * (2 * η ^ 2) := by
      have hsum := Finset.sum_le_sum fun t (ht : t ∈ Finset.range T) =>
        htele_step t (Finset.mem_range.mp ht)
      rw [← Finset.mul_sum] at hsum
      have htelescope := sum_range_sub_succ (fun t => frobNormSq (M t - Y)) T
      rw [Finset.sum_add_distrib, htelescope, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul] at hsum
      linarith [frobNormSq_nonneg (M T - Y)]
    -- Relate frobInner (Gt t) (M t) - maxEig hY ≤ frobInner (Gt t) (M t - Y) + 1 / (512 * v^2)
    have hstep_gap : ∀ t ∈ Finset.range T,
        frobInner (Gt t) (M t) - maxEig hv1 hY ≤
          frobInner (Gt t) (M t - Y) + 1 / (512 * (v : ℝ) ^ 2) := by
      intro t ht
      have ht' : t < T := Finset.mem_range.mp ht
      have hMt := hM_mem t ht'.le
      have hprop := subgradExact_properties hv hMt hMt.1 hp
      have hsub := hprop.2.2.1 Y hY
      have herr := abs_frobInner_le (A := Gt t - subgradExact v p (M t)) (B := Y)
        (a := 1 / (512 * (v : ℝ) ^ 4)) (b := (v : ℝ) ^ 2)
        (by positivity) (by positivity) (hGt_err t ht')
        (by convert frobNormSq_le_of_mem_boxDomain hY_box using 1; ring)
      have herr_simp : 1 / (512 * (v : ℝ) ^ 4) * (v : ℝ) ^ 2 = 1 / (512 * (v : ℝ) ^ 2) := by
        field_simp [hvpos.ne']
      rw [herr_simp, frobInner_sub_left] at herr
      rw [frobInner_sub_right]
      linarith [(abs_le.mp herr).2]
    have hsum_gap : ∑ t ∈ Finset.range T, (frobInner (Gt t) (M t) - maxEig hv1 hY) ≤
        (∑ t ∈ Finset.range T, frobInner (Gt t) (M t - Y)) +
          (T : ℝ) * (1 / (512 * (v : ℝ) ^ 2)) := by
      calc ∑ t ∈ Finset.range T, (frobInner (Gt t) (M t) - maxEig hv1 hY)
          ≤ ∑ t ∈ Finset.range T, (frobInner (Gt t) (M t - Y) + 1 / (512 * (v : ℝ) ^ 2)) :=
            Finset.sum_le_sum hstep_gap
        _ = (∑ t ∈ Finset.range T, frobInner (Gt t) (M t - Y)) +
              (T : ℝ) * (1 / (512 * (v : ℝ) ^ 2)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hdiv_tele : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, frobInner (Gt t) (M t - Y) ≤
        frobNormSq (M 0 - Y) / (2 * η * (T : ℝ)) + η := by
      have h1 : (∑ t ∈ Finset.range T, frobInner (Gt t) (M t - Y)) ≤
          (frobNormSq (M 0 - Y) + (T : ℝ) * (2 * η ^ 2)) / (2 * η) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      calc (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, frobInner (Gt t) (M t - Y)
          ≤ (1 / (T : ℝ)) * ((frobNormSq (M 0 - Y) + (T : ℝ) * (2 * η ^ 2)) / (2 * η)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = frobNormSq (M 0 - Y) / (2 * η * (T : ℝ)) + η := by
            field_simp [hTpos.ne', hηpos.ne']
    have hterm_D : frobNormSq (M 0 - Y) / (2 * η * (T : ℝ)) ≤ 1 / (16 * (v : ℝ) ^ 2) := by
      have hD := frobNormSq_sub_le_of_mem_boxDomain hM0 hY_box
      have hTR : 4096 * (v : ℝ) ^ 8 ≤ (T : ℝ) := by exact_mod_cast hT
      have hden : 64 * (v : ℝ) ^ 6 ≤ 2 * η * (T : ℝ) := by
        calc 64 * (v : ℝ) ^ 6
            = 2 * (1 / (128 * (v : ℝ) ^ 2)) * (4096 * (v : ℝ) ^ 8) := by
              field_simp [hvpos.ne']; ring
          _ ≤ 2 * η * (T : ℝ) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hη_lo (by norm_num)) hTR
                (by positivity) (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc frobNormSq (M 0 - Y) * (16 * (v : ℝ) ^ 2)
          ≤ (4 * (v : ℝ) ^ 4) * (16 * (v : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hD (by positivity)
        _ = 1 * (64 * (v : ℝ) ^ 6) := by ring
        _ ≤ 1 * (2 * η * (T : ℝ)) := by linarith
    have hsum_lhs : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          (frobInner (Gt t) (M t) - maxEig hv1 hY) =
        (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, frobInner (Gt t) (M t)) - maxEig hv1 hY := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub]
      congr 1
      field_simp [hTpos.ne']
    have hsum_scaled : (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, frobInner (Gt t) (M t)) -
          maxEig hv1 hY ≤
        (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, frobInner (Gt t) (M t - Y)) +
          1 / (512 * (v : ℝ) ^ 2) := by
      rw [← hsum_lhs]
      have h1 := mul_le_mul_of_nonneg_left hsum_gap (by positivity : (0 : ℝ) ≤ 1 / (T : ℝ))
      have h2 : (1 / (T : ℝ)) * ((T : ℝ) * (1 / (512 * (v : ℝ) ^ 2))) =
          1 / (512 * (v : ℝ) ^ 2) := by field_simp [hTpos.ne']
      rw [mul_add, h2] at h1
      exact h1
    have hfrac_sum : 1 / (16 * (v : ℝ) ^ 2) + 1 / (64 * (v : ℝ) ^ 2) + 1 / (512 * (v : ℝ) ^ 2) ≤
        1 / (8 * (v : ℝ) ^ 2) := by
      have heq : 1 / (16 * (v : ℝ) ^ 2) + 1 / (64 * (v : ℝ) ^ 2) + 1 / (512 * (v : ℝ) ^ 2) =
          41 / (512 * (v : ℝ) ^ 2) := by field_simp [hvpos.ne']; ring
      rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_pos_of_pos hvpos]
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end SpectralCore

end Papers.lipics_stacs_2019_41
