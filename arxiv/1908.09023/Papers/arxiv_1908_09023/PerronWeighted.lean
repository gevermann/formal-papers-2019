module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Grabner, "Purity results for some
   arithmetically defined measures", arXiv:1908.09023 (v3), https://arxiv.org/abs/1908.09023.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_1908_09023.AutomataShifts

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Primitive

/-!
# Perron–Frobenius Asymptotics and Convergent Infinite Weighted Matrix Products

This module formalizes the Perron–Frobenius spectral data and asymptotic power limit for finite
edge-labelled automata with irreducible or primitive transition matrices, the resulting asymptotic
prefix-counting ratios for recognized walks and deterministic languages, and the weighted Fourier
transition matrix together with the convergence of its infinite matrix product in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_1908_09023.perronEigenvalue`,
  `Papers.arxiv_1908_09023.rightPerronVec`,
  `Papers.arxiv_1908_09023.leftPerronVec`: Perron–Frobenius root $\lambda > 0$ and normalized
  strictly positive right and left eigenvectors $\mathbf{v}_R, \mathbf{v}_L$ satisfying
  $\mathbf{v}_L^{\mathsf{T}} \mathbf{v}_R = 1$, together with scaling-invariant characterization
  lemmas `eq_perronEigenvalue_of_mulVec_pos`, `vecMul_dotProduct_eq_of_perron_pair`,
  `vecMul_dotProduct_complex_eq_of_perron_pair`, `vecMul_div_dotProduct_eq_of_right_eigenvec`, and
  `vecMul_div_dotProduct_complex_eq_of_right_eigenvec`.
* `Papers.arxiv_1908_09023.tendsto_perronEigenvalue_inv_pow_mul_transitionMatrixReal`,
  `Papers.arxiv_1908_09023.tendsto_perronEigenvalue_inv_pow_smul_transitionMatrixReal`:
  Perron–Frobenius asymptotic rank-one limit
  $\lambda^{-n} M^n \to \mathbf{v}_R \mathbf{v}_L^{\mathsf{T}}$ for primitive transition matrices
  via Doeblin contraction.
* `Papers.arxiv_1908_09023.tendsto_acceptingPrefixWalk_ratio`,
  `Papers.arxiv_1908_09023.IsDeterministicAutomaton.tendsto_recognizedFinsetOfLen_prefix_ratio`:
  asymptotic prefix-counting ratios converging to
  $\lambda^{-|w|} (\mathbf{v}_I^{\mathsf{T}} M_w \mathbf{v}_R) /
  (\mathbf{v}_I^{\mathsf{T}} \mathbf{v}_R)$.
* `Papers.arxiv_1908_09023.weightedMatrix`,
  `Papers.arxiv_1908_09023.partialWeightedProduct`,
  `Papers.arxiv_1908_09023.infiniteWeightedProduct`,
  `Papers.arxiv_1908_09023.partialWeightedProduct_eq_sum_words`,
  `Papers.arxiv_1908_09023.tendsto_partialWeightedProduct`,
  `Papers.arxiv_1908_09023.infiniteWeightedProduct_mul_self`,
  `Papers.arxiv_1908_09023.infiniteWeightedProduct_zero_right`,
  `Papers.arxiv_1908_09023.continuous_infiniteWeightedProduct`: the weighted Fourier transition
  matrix $W(t) = \lambda^{-1} \sum_{a \in \mathcal{A}} e^{-2\pi i a t} M_a$, finite left-to-right
  matrix products $\prod_{k=1}^N W(\beta^{-k} t)$, word-sum expansion, convergence, multiplicative
  self-similarity, and continuity of $\prod_{n=1}^\infty W(\beta^{-n} t)$ for $\beta > 1$ and
  primitive $M$.

## Source correspondence

* Peter J. Grabner, *Purity results for some arithmetically defined measures*, `arXiv:1908.09023v3`,
  Section 3 (`Sofic.tex`, lines 290–317) and Section 6 (`Sofic.tex`, lines 712–749).
-/

public section

open scoped Matrix
open Filter

namespace Papers.arxiv_1908_09023

/-! ### 1. Perron–Frobenius root and normalized left and right eigenvectors -/

section PerronVectors

variable {V : Type*} (A : LabeledAutomaton V)

private theorem exists_perron_triple [Fintype V] [Nonempty V]
    (hirr : (transitionMatrixReal A).IsIrreducible) :
    ∃ (r : ℝ) (v u : V → ℝ),
      0 < r ∧ (∀ i, 0 < v i) ∧ (∀ i, 0 < u i) ∧
        transitionMatrixReal A *ᵥ v = r • v ∧
        u ᵥ* transitionMatrixReal A = r • u ∧
        u ⬝ᵥ v = 1 := by
  obtain ⟨r, hr, v, hv, hMv⟩ := hirr.exists_mulVec_eq_smul
  obtain ⟨s, _, u₀, hu₀, hMu₀⟩ := hirr.transpose.exists_mulVec_eq_smul
  rw [Matrix.mulVec_transpose] at hMu₀
  have huv₀ : 0 < u₀ ⬝ᵥ v :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hu₀ i) (hv i)) Finset.univ_nonempty
  have hpair := Matrix.dotProduct_mulVec u₀ (transitionMatrixReal A) v
  rw [hMu₀, hMv, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hpair
  have hsr : s = r := mul_right_cancel₀ huv₀.ne' hpair.symm
  rw [hsr] at hMu₀
  let u : V → ℝ := (u₀ ⬝ᵥ v)⁻¹ • u₀
  refine ⟨r, v, u, hr, hv, fun i ↦ mul_pos (inv_pos.mpr huv₀) (hu₀ i), hMv, ?_, ?_⟩
  · dsimp only [u]
    rw [Matrix.smul_vecMul, hMu₀, smul_comm]
  · simp [u, smul_dotProduct, inv_mul_cancel₀ huv₀.ne']

/-- The Perron–Frobenius eigenvalue `λ` of the real transition matrix `transitionMatrixReal A`
when it is irreducible on a nonempty state set, and `0` otherwise. -/
noncomputable def perronEigenvalue [Fintype V] : ℝ := by
  classical
  exact if h : (transitionMatrixReal A).IsIrreducible ∧ Nonempty V then
    let _ : Nonempty V := h.2
    (exists_perron_triple A h.1).choose
  else 0

/-- A strictly positive right Perron–Frobenius eigenvector `v_R` of `transitionMatrixReal A` when
it is irreducible on a nonempty state set, and `0` otherwise. -/
noncomputable def rightPerronVec [Fintype V] : V → ℝ := by
  classical
  exact if h : (transitionMatrixReal A).IsIrreducible ∧ Nonempty V then
    let _ : Nonempty V := h.2
    (exists_perron_triple A h.1).choose_spec.choose
  else 0

/-- The normalized strictly positive left Perron–Frobenius eigenvector `v_L` of
`transitionMatrixReal A` satisfying `v_L ⬝ᵥ v_R = 1` when `transitionMatrixReal A` is irreducible
on a nonempty state set, and `0` otherwise. -/
noncomputable def leftPerronVec [Fintype V] : V → ℝ := by
  classical
  exact if h : (transitionMatrixReal A).IsIrreducible ∧ Nonempty V then
    let _ : Nonempty V := h.2
    (exists_perron_triple A h.1).choose_spec.choose_spec.choose
  else 0

private theorem perron_triple_spec [Fintype V] [Nonempty V]
    (hirr : (transitionMatrixReal A).IsIrreducible) :
    0 < perronEigenvalue A ∧
      (∀ i, 0 < rightPerronVec A i) ∧
      (∀ i, 0 < leftPerronVec A i) ∧
      transitionMatrixReal A *ᵥ rightPerronVec A = perronEigenvalue A • rightPerronVec A ∧
      leftPerronVec A ᵥ* transitionMatrixReal A = perronEigenvalue A • leftPerronVec A ∧
      leftPerronVec A ⬝ᵥ rightPerronVec A = 1 := by
  classical
  have hcond : (transitionMatrixReal A).IsIrreducible ∧ Nonempty V := ⟨hirr, ‹Nonempty V›⟩
  have hspec := (exists_perron_triple A hirr).choose_spec.choose_spec.choose_spec
  have h1 : perronEigenvalue A = (exists_perron_triple A hirr).choose := by
    simp only [perronEigenvalue]
    split_ifs
    rfl
  have h2 : rightPerronVec A = (exists_perron_triple A hirr).choose_spec.choose := by
    simp only [rightPerronVec]
    split_ifs
    rfl
  have h3 : leftPerronVec A =
      (exists_perron_triple A hirr).choose_spec.choose_spec.choose := by
    simp only [leftPerronVec]
    split_ifs
    rfl
  rwa [h1, h2, h3]

/-- For an irreducible transition matrix on a nonempty vertex set, `perronEigenvalue A` is strictly
positive. -/
theorem perronEigenvalue_pos [Fintype V] [Nonempty V]
    (hirr : (transitionMatrixReal A).IsIrreducible) :
    0 < perronEigenvalue A :=
  (perron_triple_spec A hirr).1

/-- For an irreducible transition matrix, every coordinate of `rightPerronVec A` is strictly
positive. -/
theorem rightPerronVec_pos [Fintype V] (hirr : (transitionMatrixReal A).IsIrreducible) (i : V) :
    0 < rightPerronVec A i := by
  let _ : Nonempty V := ⟨i⟩
  exact (perron_triple_spec A hirr).2.1 i

/-- For an irreducible transition matrix, every coordinate of `leftPerronVec A` is strictly
positive. -/
theorem leftPerronVec_pos [Fintype V] (hirr : (transitionMatrixReal A).IsIrreducible) (i : V) :
    0 < leftPerronVec A i := by
  let _ : Nonempty V := ⟨i⟩
  exact (perron_triple_spec A hirr).2.2.1 i

/-- `rightPerronVec A` is a right eigenvector of `transitionMatrixReal A` with eigenvalue
`perronEigenvalue A`. -/
theorem mulVec_rightPerronVec [Fintype V] (hirr : (transitionMatrixReal A).IsIrreducible) :
    transitionMatrixReal A *ᵥ rightPerronVec A = perronEigenvalue A • rightPerronVec A := by
  rcases isEmpty_or_nonempty V with hE | hN
  · exact Subsingleton.elim _ _
  · exact (perron_triple_spec A hirr).2.2.2.1

/-- `leftPerronVec A` is a left eigenvector of `transitionMatrixReal A` with eigenvalue
`perronEigenvalue A`. -/
theorem vecMul_leftPerronVec [Fintype V] (hirr : (transitionMatrixReal A).IsIrreducible) :
    leftPerronVec A ᵥ* transitionMatrixReal A = perronEigenvalue A • leftPerronVec A := by
  rcases isEmpty_or_nonempty V with hE | hN
  · exact Subsingleton.elim _ _
  · exact (perron_triple_spec A hirr).2.2.2.2.1

/-- The left and right Perron–Frobenius eigenvectors are normalized by
`leftPerronVec A ⬝ᵥ rightPerronVec A = 1`. -/
theorem leftPerronVec_dotProduct_rightPerronVec [Fintype V] [Nonempty V]
    (hirr : (transitionMatrixReal A).IsIrreducible) :
    leftPerronVec A ⬝ᵥ rightPerronVec A = 1 :=
  (perron_triple_spec A hirr).2.2.2.2.2

/-- If `A.initial` is nonempty and `transitionMatrixReal A` is irreducible, then
`initialVec A ⬝ᵥ rightPerronVec A > 0`. -/
theorem initialVec_dotProduct_rightPerronVec_pos [Fintype V]
    (hirr : (transitionMatrixReal A).IsIrreducible) (hI : A.initial.Nonempty) :
    0 < initialVec A ⬝ᵥ rightPerronVec A := by
  obtain ⟨i₀, hi₀⟩ := hI
  exact Finset.sum_pos'
    (fun i _ ↦ mul_nonneg (initialVec_nonneg A i) (rightPerronVec_pos A hirr i).le)
    ⟨i₀, Finset.mem_univ i₀,
      mul_pos ((initialVec_pos_iff A i₀).mpr hi₀) (rightPerronVec_pos A hirr i₀)⟩

/-- If `A.terminal` is nonempty and `transitionMatrixReal A` is irreducible, then
`leftPerronVec A ⬝ᵥ terminalVec A > 0`. -/
theorem leftPerronVec_dotProduct_terminalVec_pos [Fintype V]
    (hirr : (transitionMatrixReal A).IsIrreducible) (hT : A.terminal.Nonempty) :
    0 < leftPerronVec A ⬝ᵥ terminalVec A := by
  obtain ⟨j₀, hj₀⟩ := hT
  exact Finset.sum_pos'
    (fun j _ ↦ mul_nonneg (leftPerronVec_pos A hirr j).le (terminalVec_nonneg A j))
    ⟨j₀, Finset.mem_univ j₀,
      mul_pos (leftPerronVec_pos A hirr j₀) ((terminalVec_pos_iff A j₀).mpr hj₀)⟩

/-- Spectral dominance for primitive transition matrices: every complex eigenvalue
`μ ≠ perronEigenvalue A` of `transitionMatrixReal A` has modulus strictly smaller than
`perronEigenvalue A`. -/
theorem norm_lt_perronEigenvalue_of_mulVec_eq_smul [Fintype V] [DecidableEq V]
    (hprim : (transitionMatrixReal A).IsPrimitive) {μ : ℂ} {z : V → ℂ} (hz : z ≠ 0)
    (hMz : (transitionMatrixReal A).map (↑) *ᵥ z = μ • z) (hμ : μ ≠ perronEigenvalue A) :
    ‖μ‖ < perronEigenvalue A :=
  hprim.norm_lt_of_mulVec_eq_smul (rightPerronVec_pos A hprim.isIrreducible)
    (mulVec_rightPerronVec A hprim.isIrreducible) hz hMz hμ

/-- Uniqueness of the Perron–Frobenius root and positive right eigenvector up to positive scaling:
if `v` has strictly positive entries and `transitionMatrixReal A *ᵥ v = r • v`, then
`r = perronEigenvalue A` and `v = c • rightPerronVec A` for some `c > 0`. -/
theorem eq_perronEigenvalue_of_mulVec_pos [Fintype V] [Nonempty V]
    (hirr : (transitionMatrixReal A).IsIrreducible) {r : ℝ} {v : V → ℝ}
    (hv : ∀ i, 0 < v i) (hMv : transitionMatrixReal A *ᵥ v = r • v) :
    r = perronEigenvalue A ∧ ∃ c : ℝ, 0 < c ∧ v = c • rightPerronVec A := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hv0 : v ≠ 0 := fun h ↦ (hv i₀).ne' (congrFun h i₀)
  exact ⟨hirr.eq_of_mulVec_eq_smul_of_nonneg (rightPerronVec_pos A hirr)
      (mulVec_rightPerronVec A hirr) (fun i ↦ (hv i).le) hv0 hMv,
    hirr.exists_pos_eq_smul_of_mulVec_eq_smul (rightPerronVec_pos A hirr)
      (mulVec_rightPerronVec A hirr) (fun i ↦ (hv i).le) hv0 hMv⟩

/-- Scaling invariance of bilinear forms against normalized Perron pairs: for any positive right
eigenvector `v` and left eigenvector `u` for the same eigenvalue `r` satisfying `u ⬝ᵥ v = 1`,
`(u ᵥ* B) ⬝ᵥ v` agrees with `(leftPerronVec A ᵥ* B) ⬝ᵥ rightPerronVec A` for every real matrix `B`.
-/
theorem vecMul_dotProduct_eq_of_perron_pair [Fintype V]
    (hirr : (transitionMatrixReal A).IsIrreducible) {r : ℝ} {u v : V → ℝ}
    (hv : ∀ i, 0 < v i) (hMv : transitionMatrixReal A *ᵥ v = r • v)
    (hMu : u ᵥ* transitionMatrixReal A = r • u) (huv : u ⬝ᵥ v = 1) (B : Matrix V V ℝ) :
    (u ᵥ* B) ⬝ᵥ v = (leftPerronVec A ᵥ* B) ⬝ᵥ rightPerronVec A := by
  have hne : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [dotProduct] at huv
  obtain ⟨rfl, cR, _, rfl⟩ := eq_perronEigenvalue_of_mulVec_pos A hirr hv hMv
  have hMu' : (transitionMatrixReal A)ᵀ *ᵥ u = perronEigenvalue A • u := by
    rwa [Matrix.mulVec_transpose]
  have hL' : (transitionMatrixReal A)ᵀ *ᵥ leftPerronVec A =
      perronEigenvalue A • leftPerronVec A := by
    rw [Matrix.mulVec_transpose]
    exact vecMul_leftPerronVec A hirr
  obtain ⟨cL, rfl⟩ := hirr.transpose.exists_eq_smul_of_mulVec_eq_smul
    (leftPerronVec_pos A hirr) hL' hMu'
  have hcLR : cL * cR = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      leftPerronVec_dotProduct_rightPerronVec A hirr, mul_one] at huv
    exact huv
  rw [Matrix.smul_vecMul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    hcLR, one_mul]

/-- Complex matrix version of `vecMul_dotProduct_eq_of_perron_pair`: for any normalized Perron pair
`(u, v)`, casting `u` and `v` to `V → ℂ` evaluates `(u ᵥ* B) ⬝ᵥ v` identically to
`(leftPerronVec A, rightPerronVec A)` for every `B : Matrix V V ℂ`. -/
theorem vecMul_dotProduct_complex_eq_of_perron_pair [Fintype V]
    (hirr : (transitionMatrixReal A).IsIrreducible) {r : ℝ} {u v : V → ℝ}
    (hv : ∀ i, 0 < v i) (hMv : transitionMatrixReal A *ᵥ v = r • v)
    (hMu : u ᵥ* transitionMatrixReal A = r • u) (huv : u ⬝ᵥ v = 1) (B : Matrix V V ℂ) :
    ((fun i ↦ (u i : ℂ)) ᵥ* B) ⬝ᵥ (fun i ↦ (v i : ℂ)) =
      ((fun i ↦ (leftPerronVec A i : ℂ)) ᵥ* B) ⬝ᵥ (fun i ↦ (rightPerronVec A i : ℂ)) := by
  have hne : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [dotProduct] at huv
  obtain ⟨rfl, cR, _, rfl⟩ := eq_perronEigenvalue_of_mulVec_pos A hirr hv hMv
  have hMu' : (transitionMatrixReal A)ᵀ *ᵥ u = perronEigenvalue A • u := by
    rwa [Matrix.mulVec_transpose]
  have hL' : (transitionMatrixReal A)ᵀ *ᵥ leftPerronVec A =
      perronEigenvalue A • leftPerronVec A := by
    rw [Matrix.mulVec_transpose]
    exact vecMul_leftPerronVec A hirr
  obtain ⟨cL, rfl⟩ := hirr.transpose.exists_eq_smul_of_mulVec_eq_smul
    (leftPerronVec_pos A hirr) hL' hMu'
  have hcLR_real : cL * cR = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      leftPerronVec_dotProduct_rightPerronVec A hirr, mul_one] at huv
    exact huv
  have hcLR : (cL : ℂ) * (cR : ℂ) = 1 := by exact_mod_cast hcLR_real
  have hcastL : (fun i ↦ ((cL • leftPerronVec A) i : ℂ)) =
      (cL : ℂ) • fun i ↦ (leftPerronVec A i : ℂ) := by ext i; simp
  have hcastR : (fun i ↦ ((cR • rightPerronVec A) i : ℂ)) =
      (cR : ℂ) • fun i ↦ (rightPerronVec A i : ℂ) := by ext i; simp
  rw [hcastL, hcastR, Matrix.smul_vecMul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, hcLR, one_mul]

/-- Scaling invariance of normalized right-eigenvector ratios: for any positive right eigenvector
`v` of `transitionMatrixReal A`, `((u ᵥ* B) ⬝ᵥ v) / (u ⬝ᵥ v)` is independent of the positive scalar
normalization of `v`. -/
theorem vecMul_div_dotProduct_eq_of_right_eigenvec [Fintype V]
    (hirr : (transitionMatrixReal A).IsIrreducible) {r : ℝ} {v : V → ℝ}
    (hv : ∀ i, 0 < v i) (hMv : transitionMatrixReal A *ᵥ v = r • v)
    (u : V → ℝ) (B : Matrix V V ℝ) :
    ((u ᵥ* B) ⬝ᵥ v) / (u ⬝ᵥ v) =
      ((u ᵥ* B) ⬝ᵥ rightPerronVec A) / (u ⬝ᵥ rightPerronVec A) := by
  rcases isEmpty_or_nonempty V with hE | hN
  · simp [dotProduct]
  · obtain ⟨_, c, hc, rfl⟩ := eq_perronEigenvalue_of_mulVec_pos A hirr hv hMv
    rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact mul_div_mul_left _ _ hc.ne'

/-- Complex matrix version of `vecMul_div_dotProduct_eq_of_right_eigenvec`. -/
theorem vecMul_div_dotProduct_complex_eq_of_right_eigenvec [Fintype V]
    (hirr : (transitionMatrixReal A).IsIrreducible) {r : ℝ} {v : V → ℝ}
    (hv : ∀ i, 0 < v i) (hMv : transitionMatrixReal A *ᵥ v = r • v)
    (u : V → ℝ) (B : Matrix V V ℂ) :
    (((fun i ↦ (u i : ℂ)) ᵥ* B) ⬝ᵥ (fun i ↦ (v i : ℂ))) /
        ((fun i ↦ (u i : ℂ)) ⬝ᵥ (fun i ↦ (v i : ℂ))) =
      (((fun i ↦ (u i : ℂ)) ᵥ* B) ⬝ᵥ (fun i ↦ (rightPerronVec A i : ℂ))) /
        ((fun i ↦ (u i : ℂ)) ⬝ᵥ (fun i ↦ (rightPerronVec A i : ℂ))) := by
  rcases isEmpty_or_nonempty V with hE | hN
  · simp [dotProduct]
  · obtain ⟨_, c, hc, rfl⟩ := eq_perronEigenvalue_of_mulVec_pos A hirr hv hMv
    have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    have hcast : (fun i ↦ ((c • rightPerronVec A) i : ℂ)) =
        (c : ℂ) • fun i ↦ (rightPerronVec A i : ℂ) := by ext i; simp
    rw [hcast, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact mul_div_mul_left _ _ hcC

end PerronVectors

/-! ### 2. Doeblin contraction and Perron–Frobenius asymptotic limit -/

section DoeblinAsymptotics

variable {V : Type*}

private noncomputable def vecOsc [Fintype V] [Nonempty V] (x : V → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty x - Finset.univ.inf' Finset.univ_nonempty x

private theorem vecOsc_mulVec_le_of_minorized [Fintype V] [Nonempty V]
    {Q : Matrix V V ℝ} {δ : ℝ} (hδ : ∀ i j, δ ≤ Q i j) (hrow : ∀ i, ∑ j, Q i j = 1)
    (x : V → ℝ) :
    vecOsc (Q *ᵥ x) ≤ (1 - (Fintype.card V : ℝ) * δ) * vecOsc x := by
  let R : Matrix V V ℝ := Matrix.of fun i j ↦ Q i j - δ
  have hR_nonneg : ∀ i j, 0 ≤ R i j := fun i j ↦ sub_nonneg.mpr (hδ i j)
  let ρ : ℝ := 1 - (Fintype.card V : ℝ) * δ
  have hR_row : ∀ i, ∑ j, R i j = ρ := fun i ↦ by
    simp [R, ρ, Finset.sum_sub_distrib, hrow i]
  let supX := Finset.univ.sup' Finset.univ_nonempty x
  let infX := Finset.univ.inf' Finset.univ_nonempty x
  have hupper : ∀ i, (Q *ᵥ x) i ≤ ρ * supX + δ * ∑ j, x j := fun i ↦ by
    have hQx : (Q *ᵥ x) i = (∑ j, R i j * x j) + δ * ∑ j, x j := by
      simp [Matrix.mulVec, dotProduct, R, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hQx]
    gcongr
    calc
      ∑ j, R i j * x j ≤ ∑ j, R i j * supX :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (Finset.le_sup' x (Finset.mem_univ j)) (hR_nonneg i j)
      _ = ρ * supX := by rw [← Finset.sum_mul, hR_row i]
  have hlower : ∀ i, ρ * infX + δ * ∑ j, x j ≤ (Q *ᵥ x) i := fun i ↦ by
    have hQx : (Q *ᵥ x) i = (∑ j, R i j * x j) + δ * ∑ j, x j := by
      simp [Matrix.mulVec, dotProduct, R, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hQx]
    gcongr
    calc
      ρ * infX = ∑ j, R i j * infX := by rw [← Finset.sum_mul, hR_row i]
      _ ≤ ∑ j, R i j * x j :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (Finset.inf'_le x (Finset.mem_univ j)) (hR_nonneg i j)
  have hsup : Finset.univ.sup' Finset.univ_nonempty (Q *ᵥ x) ≤ ρ * supX + δ * ∑ j, x j :=
    Finset.sup'_le _ _ fun i _ ↦ hupper i
  have hinf : ρ * infX + δ * ∑ j, x j ≤ Finset.univ.inf' Finset.univ_nonempty (Q *ᵥ x) :=
    Finset.le_inf' _ _ fun i _ ↦ hlower i
  dsimp only [vecOsc]
  linarith

private theorem vecOsc_pow_mulVec_le [Fintype V] [DecidableEq V] [Nonempty V]
    {Q : Matrix V V ℝ} {δ : ℝ} (hδ : ∀ i j, δ ≤ Q i j) (hrow : ∀ i, ∑ j, Q i j = 1)
    (q : ℕ) (x : V → ℝ) :
    vecOsc ((Q ^ q) *ᵥ x) ≤ (1 - (Fintype.card V : ℝ) * δ) ^ q * vecOsc x := by
  have hρ_nonneg : 0 ≤ 1 - (Fintype.card V : ℝ) * δ := by
    obtain ⟨i₀⟩ := ‹Nonempty V›
    have hsum : (Fintype.card V : ℝ) * δ ≤ ∑ j, Q i₀ j := by
      simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hδ i₀ j
    linarith [hrow i₀]
  induction q generalizing x with
  | zero => simp
  | succ q ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ', mul_assoc]
    exact (vecOsc_mulVec_le_of_minorized hδ hrow ((Q ^ q) *ᵥ x)).trans
      (mul_le_mul_of_nonneg_left (ih x) hρ_nonneg)

private noncomputable def doobMatrix [Fintype V] (A : LabeledAutomaton V) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    (perronEigenvalue A)⁻¹ * transitionMatrixReal A i j *
      (rightPerronVec A j / rightPerronVec A i)

private theorem doobMatrix_nonneg [Fintype V] [Nonempty V] (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible) (i j : V) :
    0 ≤ doobMatrix A i j :=
  mul_nonneg
    (mul_nonneg (inv_nonneg.mpr (perronEigenvalue_pos A hirr).le)
      (transitionMatrixReal_nonneg A i j))
    (div_nonneg (rightPerronVec_pos A hirr j).le (rightPerronVec_pos A hirr i).le)

private theorem doobMatrix_pow_apply [Fintype V] [DecidableEq V]
    (A : LabeledAutomaton V) (hirr : (transitionMatrixReal A).IsIrreducible)
    (n : ℕ) (i j : V) :
    (doobMatrix A ^ n) i j =
      (perronEigenvalue A)⁻¹ ^ n * (transitionMatrixReal A ^ n) i j *
        (rightPerronVec A j / rightPerronVec A i) := by
  induction n generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, one_mul]
    split_ifs with h
    · subst h; simp [(rightPerronVec_pos A hirr i).ne']
    · ring
  | succ n ih =>
    rw [pow_succ (doobMatrix A) n, pow_succ (transitionMatrixReal A) n, Matrix.mul_apply,
      Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [ih i l]
    have hl : rightPerronVec A l ≠ 0 := (rightPerronVec_pos A hirr l).ne'
    have hi : rightPerronVec A i ≠ 0 := (rightPerronVec_pos A hirr i).ne'
    dsimp only [doobMatrix, Matrix.of_apply]
    rw [pow_succ ((perronEigenvalue A)⁻¹) n]
    field_simp

private theorem doobMatrix_pow_row_sum [Fintype V] [DecidableEq V] [Nonempty V]
    (A : LabeledAutomaton V) (hirr : (transitionMatrixReal A).IsIrreducible)
    (n : ℕ) (i : V) :
    ∑ j, (doobMatrix A ^ n) i j = 1 := by
  have hpow : (transitionMatrixReal A ^ n) *ᵥ rightPerronVec A =
      perronEigenvalue A ^ n • rightPerronVec A :=
    Matrix.pow_mulVec_eq_pow_smul (mulVec_rightPerronVec A hirr) n
  have hi := congrFun hpow i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
  simp_rw [doobMatrix_pow_apply A hirr n i, div_eq_mul_inv, mul_comm (rightPerronVec A _),
    ← mul_assoc]
  have hfactor : ∀ j : V,
      (perronEigenvalue A)⁻¹ ^ n * (transitionMatrixReal A ^ n) i j * (rightPerronVec A i)⁻¹ *
          rightPerronVec A j =
        (perronEigenvalue A)⁻¹ ^ n * (rightPerronVec A i)⁻¹ *
          ((transitionMatrixReal A ^ n) i j * rightPerronVec A j) := fun _ ↦ by ring
  simp_rw [hfactor, ← Finset.mul_sum, hi]
  have hlam : perronEigenvalue A ≠ 0 := (perronEigenvalue_pos A hirr).ne'
  have hvR : rightPerronVec A i ≠ 0 := (rightPerronVec_pos A hirr i).ne'
  rw [inv_pow]
  field_simp

private theorem stationary_vecMul_doobMatrix_pow [Fintype V] [DecidableEq V] [Nonempty V]
    (A : LabeledAutomaton V) (hirr : (transitionMatrixReal A).IsIrreducible) (n : ℕ) :
    (fun i ↦ leftPerronVec A i * rightPerronVec A i) ᵥ* (doobMatrix A ^ n) =
      fun i ↦ leftPerronVec A i * rightPerronVec A i := by
  have hpowT : (transitionMatrixReal A ^ n)ᵀ *ᵥ leftPerronVec A =
      perronEigenvalue A ^ n • leftPerronVec A := by
    rw [Matrix.transpose_pow]
    exact Matrix.pow_mulVec_eq_pow_smul
      (by rw [Matrix.mulVec_transpose]; exact vecMul_leftPerronVec A hirr) n
  ext j
  have hj := congrFun hpowT j
  rw [Matrix.mulVec_transpose] at hj
  simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at hj ⊢
  have hterm : ∀ i : V,
      leftPerronVec A i * rightPerronVec A i * (doobMatrix A ^ n) i j =
        (perronEigenvalue A)⁻¹ ^ n * rightPerronVec A j *
          (leftPerronVec A i * (transitionMatrixReal A ^ n) i j) := fun i ↦ by
    rw [doobMatrix_pow_apply A hirr n i j]
    have hi : rightPerronVec A i ≠ 0 := (rightPerronVec_pos A hirr i).ne'
    field_simp
  simp_rw [hterm, ← Finset.mul_sum, hj]
  have hlam : perronEigenvalue A ≠ 0 := (perronEigenvalue_pos A hirr).ne'
  rw [inv_pow]
  field_simp

private theorem tendsto_doobMatrix_pow_apply [Fintype V] [DecidableEq V] [Nonempty V]
    (A : LabeledAutomaton V) (hprim : (transitionMatrixReal A).IsPrimitive) (i j : V) :
    Tendsto (fun n : ℕ ↦ (doobMatrix A ^ n) i j) atTop
      (nhds (leftPerronVec A j * rightPerronVec A j)) := by
  have hirr : (transitionMatrixReal A).IsIrreducible := hprim.isIrreducible
  obtain ⟨k, hk_pos, hk_all⟩ := hprim.exists_pos_pow
  let Q : Matrix V V ℝ := doobMatrix A ^ k
  have hQ_pos : ∀ u v : V, 0 < Q u v := fun u v ↦ by
    dsimp only [Q]
    rw [doobMatrix_pow_apply A hirr k u v]
    exact mul_pos
      (mul_pos (pow_pos (inv_pos.mpr (perronEigenvalue_pos A hirr)) k) (hk_all u v))
      (div_pos (rightPerronVec_pos A hirr v) (rightPerronVec_pos A hirr u))
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun p : V × V ↦ Q p.1 p.2)
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun p _ ↦ hQ_pos p.1 p.2
  have hδ_le : ∀ u v : V, δ ≤ Q u v := fun u v ↦
    Finset.inf'_le (fun p : V × V ↦ Q p.1 p.2) (Finset.mem_univ (u, v))
  have hQ_row : ∀ u : V, ∑ v, Q u v = 1 := doobMatrix_pow_row_sum A hirr k
  let ρ : ℝ := 1 - (Fintype.card V : ℝ) * δ
  have hρ_nonneg : 0 ≤ ρ := by
    obtain ⟨i₀⟩ := ‹Nonempty V›
    have hsum : (Fintype.card V : ℝ) * δ ≤ ∑ v, Q i₀ v := by
      simpa using Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ hδ_le i₀ v
    linarith [hQ_row i₀]
  have hρ_lt_one : ρ < 1 := by
    have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    linarith [mul_pos hcard hδ_pos]
  let ej : V → ℝ := Pi.single j 1
  let π : V → ℝ := fun u ↦ leftPerronVec A u * rightPerronVec A u
  have hπ_nonneg : ∀ u, 0 ≤ π u := fun u ↦
    mul_nonneg (leftPerronVec_pos A hirr u).le (rightPerronVec_pos A hirr u).le
  have hπ_sum : ∑ u, π u = 1 := leftPerronVec_dotProduct_rightPerronVec A hirr
  have hbound : ∀ n : ℕ,
      ‖(doobMatrix A ^ n) i j - (leftPerronVec A j * rightPerronVec A j)‖ ≤
        ρ ^ (n / k) * vecOsc ej := by
    intro n
    let zn : V → ℝ := (doobMatrix A ^ n) *ᵥ ej
    have hzn_apply : zn i = (doobMatrix A ^ n) i j := by simp [zn, ej]
    have hπ_zn : π ⬝ᵥ zn = leftPerronVec A j * rightPerronVec A j := by
      dsimp only [zn]
      rw [Matrix.dotProduct_mulVec, stationary_vecMul_doobMatrix_pow A hirr n]
      simp [ej]
    have hsup_ge : π ⬝ᵥ zn ≤ Finset.univ.sup' Finset.univ_nonempty zn := by
      calc
        π ⬝ᵥ zn = ∑ u, π u * zn u := rfl
        _ ≤ ∑ u, π u * Finset.univ.sup' Finset.univ_nonempty zn :=
          Finset.sum_le_sum fun u _ ↦
            mul_le_mul_of_nonneg_left (Finset.le_sup' zn (Finset.mem_univ u)) (hπ_nonneg u)
        _ = Finset.univ.sup' Finset.univ_nonempty zn := by rw [← Finset.sum_mul, hπ_sum, one_mul]
    have hinf_le : Finset.univ.inf' Finset.univ_nonempty zn ≤ π ⬝ᵥ zn := by
      calc
        Finset.univ.inf' Finset.univ_nonempty zn =
            ∑ u, π u * Finset.univ.inf' Finset.univ_nonempty zn := by
          rw [← Finset.sum_mul, hπ_sum, one_mul]
        _ ≤ ∑ u, π u * zn u :=
          Finset.sum_le_sum fun u _ ↦
            mul_le_mul_of_nonneg_left (Finset.inf'_le zn (Finset.mem_univ u)) (hπ_nonneg u)
        _ = π ⬝ᵥ zn := rfl
    have habs : ‖(doobMatrix A ^ n) i j - (leftPerronVec A j * rightPerronVec A j)‖ ≤
        vecOsc zn := by
      rw [← hzn_apply, ← hπ_zn, Real.norm_eq_abs, abs_le]
      have h1 := Finset.inf'_le zn (Finset.mem_univ i)
      have h2 := Finset.le_sup' zn (Finset.mem_univ i)
      dsimp only [vecOsc]
      constructor <;> linarith
    have hdecomp : zn = (Q ^ (n / k)) *ᵥ ((doobMatrix A ^ (n % k)) *ᵥ ej) := by
      dsimp only [zn, Q]
      rw [Matrix.mulVec_mulVec, ← pow_mul, ← pow_add, Nat.div_add_mod]
    have hosc_rem : vecOsc ((doobMatrix A ^ (n % k)) *ᵥ ej) ≤ vecOsc ej := by
      have h0 := vecOsc_mulVec_le_of_minorized
        (Matrix.pow_apply_nonneg (doobMatrix_nonneg A hirr) (n % k))
        (doobMatrix_pow_row_sum A hirr (n % k)) ej
      linarith
    refine habs.trans ?_
    rw [hdecomp]
    exact (vecOsc_pow_mulVec_le hδ_le hQ_row (n / k) _).trans
      (mul_le_mul_of_nonneg_left hosc_rem (pow_nonneg hρ_nonneg _))
  have hdiv_atTop : Tendsto (fun n : ℕ ↦ n / k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦
      ⟨b * k, fun n hn ↦ (Nat.le_div_iff_mul_le hk_pos).mpr hn⟩
  have hzero : Tendsto (fun n : ℕ ↦ ρ ^ (n / k) * vecOsc ej) atTop (nhds 0) := by
    simpa using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt_one).comp hdiv_atTop).mul_const
        (vecOsc ej)
  rw [← tendsto_sub_nhds_zero_iff]
  exact squeeze_zero_norm hbound hzero

/-- Entrywise Perron–Frobenius asymptotic limit: for a primitive transition matrix on a nonempty
vertex set, `(perronEigenvalue A)⁻¹ ^ n * (transitionMatrixReal A ^ n) i j` converges as `n → ∞`
to `rightPerronVec A i * leftPerronVec A j`. -/
theorem tendsto_perronEigenvalue_inv_pow_mul_transitionMatrixReal
    [Fintype V] [DecidableEq V] [Nonempty V] (A : LabeledAutomaton V)
    (hprim : (transitionMatrixReal A).IsPrimitive) (i j : V) :
    Tendsto (fun n : ℕ ↦ (perronEigenvalue A)⁻¹ ^ n * (transitionMatrixReal A ^ n) i j) atTop
      (nhds (rightPerronVec A i * leftPerronVec A j)) := by
  have hirr : (transitionMatrixReal A).IsIrreducible := hprim.isIrreducible
  have heq : ∀ n : ℕ,
      (perronEigenvalue A)⁻¹ ^ n * (transitionMatrixReal A ^ n) i j =
        (rightPerronVec A i / rightPerronVec A j) * (doobMatrix A ^ n) i j := fun n ↦ by
    rw [doobMatrix_pow_apply A hirr n i j]
    have hi : rightPerronVec A i ≠ 0 := (rightPerronVec_pos A hirr i).ne'
    have hj : rightPerronVec A j ≠ 0 := (rightPerronVec_pos A hirr j).ne'
    field_simp
  simp_rw [heq]
  have hlim :
      (rightPerronVec A i / rightPerronVec A j) * (leftPerronVec A j * rightPerronVec A j) =
        rightPerronVec A i * leftPerronVec A j := by
    have hj : rightPerronVec A j ≠ 0 := (rightPerronVec_pos A hirr j).ne'
    field_simp
  rw [← hlim]
  exact (tendsto_doobMatrix_pow_apply A hprim i j).const_mul _

/-- Matrix-level Perron–Frobenius asymptotic limit: `((perronEigenvalue A)⁻¹ ^ n) • M^n` converges
to the rank-one matrix `(i, j) ↦ rightPerronVec A i * leftPerronVec A j`. -/
theorem tendsto_perronEigenvalue_inv_pow_smul_transitionMatrixReal
    [Fintype V] [DecidableEq V] [Nonempty V] (A : LabeledAutomaton V)
    (hprim : (transitionMatrixReal A).IsPrimitive) :
    Tendsto (fun n : ℕ ↦ ((perronEigenvalue A)⁻¹ ^ n) • (transitionMatrixReal A ^ n)) atTop
      (nhds (Matrix.of fun i j ↦ rightPerronVec A i * leftPerronVec A j)) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
    tendsto_perronEigenvalue_inv_pow_mul_transitionMatrixReal A hprim i j

/-- Asymptotic prefix-counting ratio for accepting walks: if `transitionMatrixReal A` is primitive
and both `A.initial` and `A.terminal` are nonempty, then the fraction of accepting walks of length
`n` whose traced word starts with `w` converges to
`λ^{-|w|} ((v_Iᵀ M_w) ⬝ᵥ v_R) / (v_I ⬝ᵥ v_R)`. -/
theorem tendsto_acceptingPrefixWalk_ratio [Fintype V] [DecidableEq V] (A : LabeledAutomaton V)
    (hprim : (transitionMatrixReal A).IsPrimitive) (hI : A.initial.Nonempty)
    (hT : A.terminal.Nonempty) (w : List ℤ) :
    Tendsto
      (fun n : ℕ ↦
        ((acceptingPrefixWalkFinset A w n).card : ℝ) /
          ((acceptingPrefixWalkFinset A [] n).card : ℝ))
      atTop
      (nhds
        ((perronEigenvalue A)⁻¹ ^ w.length *
          (((initialVec A ᵥ* wordMatrixReal A w) ⬝ᵥ rightPerronVec A) /
            (initialVec A ⬝ᵥ rightPerronVec A)))) := by
  let _ : Nonempty V := ⟨hI.choose⟩
  have hirr : (transitionMatrixReal A).IsIrreducible := hprim.isIrreducible
  let Lmat : Matrix V V ℝ := Matrix.of fun i j ↦ rightPerronVec A i * leftPerronVec A j
  have hbilin : ∀ u : V → ℝ,
      (u ᵥ* Lmat) ⬝ᵥ terminalVec A =
        (u ⬝ᵥ rightPerronVec A) * (leftPerronVec A ⬝ᵥ terminalVec A) := fun u ↦ by
    simp only [Lmat, Matrix.vecMul, dotProduct, Matrix.of_apply]
    simp_rw [← mul_assoc, ← Finset.sum_mul, Finset.mul_sum, mul_assoc]
  have hmat := tendsto_perronEigenvalue_inv_pow_smul_transitionMatrixReal A hprim
  have hlin : ∀ u : V → ℝ,
      Continuous fun B : Matrix V V ℝ ↦ (u ᵥ* B) ⬝ᵥ terminalVec A := fun u ↦
    (continuous_const.matrix_vecMul continuous_id).dotProduct continuous_const
  have hden_lim :
      Tendsto
        (fun n : ℕ ↦
          (initialVec A ᵥ* (((perronEigenvalue A)⁻¹ ^ n) • (transitionMatrixReal A ^ n))) ⬝ᵥ
            terminalVec A)
        atTop
        (nhds ((initialVec A ⬝ᵥ rightPerronVec A) * (leftPerronVec A ⬝ᵥ terminalVec A))) := by
    rw [← hbilin (initialVec A)]
    exact (hlin (initialVec A)).continuousAt.tendsto.comp hmat
  have hnum_lim :
      Tendsto
        (fun n : ℕ ↦
          (perronEigenvalue A)⁻¹ ^ w.length *
            (((initialVec A ᵥ* wordMatrixReal A w) ᵥ*
                (((perronEigenvalue A)⁻¹ ^ (n - w.length)) •
                  (transitionMatrixReal A ^ (n - w.length)))) ⬝ᵥ
              terminalVec A))
        atTop
        (nhds
          ((perronEigenvalue A)⁻¹ ^ w.length *
            (((initialVec A ᵥ* wordMatrixReal A w) ⬝ᵥ rightPerronVec A) *
              (leftPerronVec A ⬝ᵥ terminalVec A)))) := by
    rw [← hbilin (initialVec A ᵥ* wordMatrixReal A w)]
    exact ((hlin (initialVec A ᵥ* wordMatrixReal A w)).continuousAt.tendsto.comp
      (hmat.comp (tendsto_sub_atTop_nat w.length))).const_mul _
  have hIR_pos : 0 < initialVec A ⬝ᵥ rightPerronVec A :=
    initialVec_dotProduct_rightPerronVec_pos A hirr hI
  have hLT_pos : 0 < leftPerronVec A ⬝ᵥ terminalVec A :=
    leftPerronVec_dotProduct_terminalVec_pos A hirr hT
  have hden_ne :
      (initialVec A ⬝ᵥ rightPerronVec A) * (leftPerronVec A ⬝ᵥ terminalVec A) ≠ 0 :=
    (mul_pos hIR_pos hLT_pos).ne'
  have hquot := hnum_lim.div hden_lim hden_ne
  have htarget_eq :
      ((perronEigenvalue A)⁻¹ ^ w.length *
          (((initialVec A ᵥ* wordMatrixReal A w) ⬝ᵥ rightPerronVec A) *
            (leftPerronVec A ⬝ᵥ terminalVec A))) /
        ((initialVec A ⬝ᵥ rightPerronVec A) * (leftPerronVec A ⬝ᵥ terminalVec A)) =
      (perronEigenvalue A)⁻¹ ^ w.length *
        (((initialVec A ᵥ* wordMatrixReal A w) ⬝ᵥ rightPerronVec A) /
          (initialVec A ⬝ᵥ rightPerronVec A)) := by
    have hLT_ne : leftPerronVec A ⬝ᵥ terminalVec A ≠ 0 := hLT_pos.ne'
    have hIR_ne : initialVec A ⬝ᵥ rightPerronVec A ≠ 0 := hIR_pos.ne'
    field_simp
  rw [htarget_eq] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop (max 1 w.length)] with n hn
  dsimp only [Pi.div_apply]
  have hn1 : 1 ≤ n := (le_max_left 1 w.length).trans hn
  have hwn : w.length ≤ n := (le_max_right 1 w.length).trans hn
  have hnum_eq :
      (perronEigenvalue A)⁻¹ ^ w.length *
          (((initialVec A ᵥ* wordMatrixReal A w) ᵥ*
              (((perronEigenvalue A)⁻¹ ^ (n - w.length)) •
                (transitionMatrixReal A ^ (n - w.length)))) ⬝ᵥ
            terminalVec A) =
        (perronEigenvalue A)⁻¹ ^ n * ((acceptingPrefixWalkFinset A w n).card : ℝ) := by
    rw [← vecMul_wordMatrixReal_mul_pow_dotProduct_terminalVec A hn1 hwn,
      Matrix.vecMul_smul, smul_dotProduct, smul_eq_mul, Matrix.vecMul_vecMul, ← mul_assoc,
      ← pow_add, Nat.add_sub_of_le hwn]
  have hden_eq :
      (initialVec A ᵥ* (((perronEigenvalue A)⁻¹ ^ n) • (transitionMatrixReal A ^ n))) ⬝ᵥ
          terminalVec A =
        (perronEigenvalue A)⁻¹ ^ n * ((acceptingPrefixWalkFinset A [] n).card : ℝ) := by
    have h0 := vecMul_wordMatrixReal_mul_pow_dotProduct_terminalVec A (w := []) hn1 (Nat.zero_le n)
    simp only [List.length_nil, Nat.sub_zero, wordMatrixReal_nil, one_mul] at h0
    rw [← h0, Matrix.vecMul_smul, smul_dotProduct, smul_eq_mul]
  rw [hnum_eq, hden_eq]
  have hlam_pow_ne : (perronEigenvalue A)⁻¹ ^ n ≠ 0 :=
    pow_ne_zero n (inv_ne_zero (perronEigenvalue_pos A hirr).ne')
  exact mul_div_mul_left _ _ hlam_pow_ne

/-- Asymptotic cylinder-frequency limit for deterministic automata: if `A` is deterministic with
primitive transition matrix and nonempty initial and terminal state sets, then the proportion of
recognized words of length `n` starting with prefix `w` converges to
`λ^{-|w|} ((v_Iᵀ M_w) ⬝ᵥ v_R) / (v_I ⬝ᵥ v_R)`. -/
theorem IsDeterministicAutomaton.tendsto_recognizedFinsetOfLen_prefix_ratio
    [Fintype V] [DecidableEq V] (A : LabeledAutomaton V) (hdet : IsDeterministicAutomaton A)
    (hprim : (transitionMatrixReal A).IsPrimitive) (hI : A.initial.Nonempty)
    (hT : A.terminal.Nonempty) (w : List ℤ) :
    Tendsto
      (fun n : ℕ ↦
        (((recognizedFinsetOfLen A n).filter (fun u ↦ w <+: u)).card : ℝ) /
          ((recognizedFinsetOfLen A n).card : ℝ))
      atTop
      (nhds
        ((perronEigenvalue A)⁻¹ ^ w.length *
          (((initialVec A ᵥ* wordMatrixReal A w) ⬝ᵥ rightPerronVec A) /
            (initialVec A ⬝ᵥ rightPerronVec A)))) := by
  refine (tendsto_acceptingPrefixWalk_ratio A hprim hI hT w).congr' ?_
  filter_upwards [eventually_ge_atTop (max 1 w.length)] with n hn
  have hn1 : 1 ≤ n := (le_max_left 1 w.length).trans hn
  have hwn : w.length ≤ n := (le_max_right 1 w.length).trans hn
  have h1 := vecMul_wordMatrixReal_mul_pow_dotProduct_terminalVec A hn1 hwn
  rw [IsDeterministicAutomaton.vecMul_wordMatrixReal_mul_pow_eq_card_filter A hdet hn1 hwn] at h1
  have h2 := vecMul_wordMatrixReal_mul_pow_dotProduct_terminalVec A (w := []) hn1 (Nat.zero_le n)
  simp only [List.length_nil, Nat.sub_zero, wordMatrixReal_nil, one_mul] at h2
  rw [IsDeterministicAutomaton.vecMul_pow_transitionMatrixReal_eq_card_recognizedFinsetOfLen A hdet
    hn1] at h2
  rw [← h1, ← h2]

end DoeblinAsymptotics

/-! ### 3. Weighted Fourier transition matrix and convergent infinite matrix product -/

section WeightedProduct

variable {V : Type*} (A : LabeledAutomaton V)

/-- The weighted Fourier transition matrix
`W(t) = λ⁻¹ ∑_{a ∈ 𝒜} exp(-2π i a t) M_a` associated to `A`. -/
noncomputable def weightedMatrix [Fintype V] (t : ℝ) : Matrix V V ℂ :=
  ((perronEigenvalue A : ℂ)⁻¹) •
    ∑ a ∈ A.alphabet,
      Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (t : ℂ)) •
        (letterMatrix A a).map Nat.cast

/-- Definitional expansion of `weightedMatrix`. -/
theorem weightedMatrix_def [Fintype V] (t : ℝ) :
    weightedMatrix A t =
      ((perronEigenvalue A : ℂ)⁻¹) •
        ∑ a ∈ A.alphabet,
          Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (t : ℂ)) •
            (letterMatrix A a).map Nat.cast := by rfl

/-- At `t = 0`, `weightedMatrix A 0` reduces to `λ⁻¹` times the total transition matrix of `A`. -/
@[simp, grind =]
theorem weightedMatrix_zero [Fintype V] :
    weightedMatrix A 0 = ((perronEigenvalue A : ℂ)⁻¹) • (transitionMatrix A).map Nat.cast := by
  ext i j
  rw [weightedMatrix_def, transitionMatrix_def]
  simp [Matrix.sum_apply]

/-- Since all edge labels lie in `ℤ`, `weightedMatrix A` is `1`-periodic:
`weightedMatrix A (t + k) = weightedMatrix A t` for every `k : ℤ`. -/
theorem weightedMatrix_add_int [Fintype V] (t : ℝ) (k : ℤ) :
    weightedMatrix A (t + k) = weightedMatrix A t := by
  simp only [weightedMatrix]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hexp :
      Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * ((t + (k : ℝ) : ℝ) : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (t : ℂ)) := by
    have hsplit :
        -2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * ((t + (k : ℝ) : ℝ) : ℂ) =
          -2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (t : ℂ) +
            ((-(a * k) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp]

/-- Entrywise modulus bound on `weightedMatrix`: every entry of `weightedMatrix A t` is bounded in
norm by `|(perronEigenvalue A)⁻¹| * transitionMatrixReal A i j`. -/
theorem norm_weightedMatrix_apply_le [Fintype V] (t : ℝ) (i j : V) :
    ‖weightedMatrix A t i j‖ ≤ |(perronEigenvalue A)⁻¹| * transitionMatrixReal A i j := by
  simp only [weightedMatrix, Matrix.smul_apply, Matrix.sum_apply, Matrix.map_apply, smul_eq_mul]
  rw [norm_mul, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  rw [transitionMatrixReal_def, Matrix.sum_apply]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [norm_mul]
  have hunit : ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (t : ℂ))‖ = 1 := by
    have harg :
        -2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (t : ℂ) =
          ((-2 * Real.pi * (a : ℝ) * t : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [hunit, one_mul, Complex.norm_natCast, letterMatrixReal_apply]

private theorem norm_exp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  rw [mul_comm (θ : ℂ) Complex.I, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- Entrywise Lipschitz perturbation bound around `t = 0`: every entry of
`weightedMatrix A s - weightedMatrix A 0` is bounded in norm by a constant multiple of `|s|`. -/
theorem norm_weightedMatrix_sub_zero_apply_le [Fintype V] (s : ℝ) (i j : V) :
    ‖weightedMatrix A s i j - weightedMatrix A 0 i j‖ ≤
      (|(perronEigenvalue A)⁻¹| * (2 * Real.pi * ∑ a ∈ A.alphabet, |(a : ℝ)|)) * |s| := by
  have hdiff :
      weightedMatrix A s i j - weightedMatrix A 0 i j =
        ((perronEigenvalue A : ℂ)⁻¹) *
          ∑ a ∈ A.alphabet,
            (Complex.exp (((-2 * Real.pi * (a : ℝ) * s : ℝ) : ℂ) * Complex.I) - 1) *
              (letterMatrix A a i j : ℂ) := by
    simp only [weightedMatrix_def, Matrix.smul_apply, Matrix.sum_apply, Matrix.map_apply,
      smul_eq_mul, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have harg :
        -2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (s : ℂ) =
          ((-2 * Real.pi * (a : ℝ) * s : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg]
    simp [sub_mul]
  rw [hdiff, norm_mul, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [norm_mul, Complex.norm_natCast]
  have hle1 : (letterMatrix A a i j : ℝ) ≤ 1 := by exact_mod_cast letterMatrix_apply_le_one A a i j
  have hexp := norm_exp_ofReal_mul_I_sub_one_le (-2 * Real.pi * (a : ℝ) * s)
  have habs_arg : |-2 * Real.pi * (a : ℝ) * s| = 2 * Real.pi * |(a : ℝ)| * |s| := by
    have h2pi : |-2 * Real.pi| = 2 * Real.pi := by
      rw [show (-2 : ℝ) * Real.pi = -(2 * Real.pi) by ring, abs_neg,
        abs_of_pos (mul_pos zero_lt_two Real.pi_pos)]
    rw [abs_mul, abs_mul, h2pi]
  rw [habs_arg] at hexp
  calc
    ‖Complex.exp (((-2 * Real.pi * (a : ℝ) * s : ℝ) : ℂ) * Complex.I) - 1‖ *
        (letterMatrix A a i j : ℝ)
      ≤ (2 * Real.pi * |(a : ℝ)| * |s|) * 1 :=
        mul_le_mul hexp hle1 (Nat.cast_nonneg _) (by positivity)
    _ = 2 * Real.pi * |(a : ℝ)| * |s| := mul_one _

/-- The finite left-to-right weighted matrix product
`∏_{k=1}^N W(β^{-k} t) = W(β⁻¹ t) W(β⁻² t) ⋯ W(β⁻ᴺ t)`. -/
noncomputable def partialWeightedProduct [Fintype V] [DecidableEq V] (β t : ℝ) (N : ℕ) :
    Matrix V V ℂ :=
  (List.ofFn fun k : Fin N ↦ weightedMatrix A (β ^ (-((k : ℕ) + 1 : ℤ)) * t)).prod

/-- Definitional expansion of `partialWeightedProduct`. -/
theorem partialWeightedProduct_def [Fintype V] [DecidableEq V] (β t : ℝ) (N : ℕ) :
    partialWeightedProduct A β t N =
      (List.ofFn fun k : Fin N ↦ weightedMatrix A (β ^ (-((k : ℕ) + 1 : ℤ)) * t)).prod := by rfl

/-- At `N = 0`, `partialWeightedProduct A β t 0` is the identity matrix `1`. -/
@[simp, grind =]
theorem partialWeightedProduct_zero [Fintype V] [DecidableEq V] (β t : ℝ) :
    partialWeightedProduct A β t 0 = 1 := by
  simp [partialWeightedProduct]

/-- Right-step recursion for `partialWeightedProduct`:
`partialWeightedProduct A β t (N + 1) = partialWeightedProduct A β t N * W(β^{-(N+1)} t)`. -/
theorem partialWeightedProduct_succ [Fintype V] [DecidableEq V] (β t : ℝ) (N : ℕ) :
    partialWeightedProduct A β t (N + 1) =
      partialWeightedProduct A β t N * weightedMatrix A (β ^ (-((N : ℕ) + 1 : ℤ)) * t) := by
  rw [partialWeightedProduct_def, List.ofFn_succ']
  simp [partialWeightedProduct_def]

/-- Left-step scaling recursion for `partialWeightedProduct`: when `β ≠ 0`,
`partialWeightedProduct A β (β * t) (N + 1) = weightedMatrix A t * partialWeightedProduct A β t N`.
-/
theorem partialWeightedProduct_mul_self [Fintype V] [DecidableEq V] {β : ℝ} (hβ : β ≠ 0)
    (t : ℝ) (N : ℕ) :
    partialWeightedProduct A β (β * t) (N + 1) =
      weightedMatrix A t * partialWeightedProduct A β t N := by
  simp only [partialWeightedProduct, List.ofFn_succ, List.prod_cons, Fin.val_zero,
    CharP.cast_eq_zero, zero_add, Fin.val_succ]
  congr 1
  · congr 1
    rw [zpow_neg_one, ← mul_assoc, inv_mul_cancel₀ hβ, one_mul]
  · congr 2
    funext k
    congr 1
    rw [Nat.cast_add, Nat.cast_one]
    have hexp : -(((k : ℕ) : ℤ) + 1 + 1) = -(((k : ℕ) : ℤ) + 1) - 1 := by ring
    rw [hexp, zpow_sub₀ hβ, zpow_one, div_eq_mul_inv, mul_assoc, inv_mul_cancel_left₀ hβ]

private def vectorSnocEquiv (α : Type*) (N : ℕ) :
    List.Vector α N × α ≃ List.Vector α (N + 1) where
  toFun p := ⟨p.1.toList ++ [p.2], by simp⟩
  invFun v :=
    (⟨v.toList.dropLast, by simp⟩,
     v.toList.getLast (by intro h; have hl := v.toList_length; simp [h] at hl))
  left_inv p := by
    ext1
    · apply List.Vector.toList_injective
      simp
    · simp
  right_inv v := by
    apply List.Vector.toList_injective
    exact List.dropLast_append_getLast
      (by intro h; have hl := v.toList_length; simp [h] at hl)

private theorem vectorSnocEquiv_get_castSucc {α : Type*} {N : ℕ}
    (u : List.Vector α N) (a : α) (k : Fin N) :
    (vectorSnocEquiv α N (u, a)).get k.castSucc = u.get k := by
  simp only [List.Vector.get_eq_get_toList, List.get_eq_getElem]
  change (u.toList ++ [a])[k.1] = u.toList[k.1]
  exact List.getElem_append_left (by simp [k.isLt])

private theorem vectorSnocEquiv_get_last {α : Type*} {N : ℕ}
    (u : List.Vector α N) (a : α) :
    (vectorSnocEquiv α N (u, a)).get (Fin.last N) = a := by
  simp only [List.Vector.get_eq_get_toList, List.get_eq_getElem]
  change (u.toList ++ [a])[N] = a
  rw [List.getElem_append_right (by simp)]
  simp

/-- Word-sum expansion of `partialWeightedProduct`: expanding the product of `N` weighted
transition matrices sums over all digit words of length `N` in `A.alphabet`. -/
theorem partialWeightedProduct_eq_sum_words [Fintype V] [DecidableEq V] (β t : ℝ) (N : ℕ) :
    partialWeightedProduct A β t N =
      ((perronEigenvalue A : ℂ)⁻¹ ^ N) •
        ∑ v : List.Vector A.alphabet N,
          Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) *
              ∑ k : Fin N, ((v.get k : ℤ) : ℂ) * (β : ℂ) ^ (-((k : ℕ) + 1 : ℤ))) •
            (wordMatrix A (v.toList.map Subtype.val)).map Nat.cast := by
  induction N with
  | zero =>
    have h1 : ((1 : Matrix V V ℕ).map (Nat.cast : ℕ → ℂ)) = (1 : Matrix V V ℂ) := by
      ext i j; simp [Matrix.one_apply]
    simp [h1]
  | succ N ih =>
    rw [partialWeightedProduct_succ, ih, weightedMatrix_def, smul_mul_smul_comm, ← pow_succ]
    congr 1
    have halph :
        (∑ a ∈ A.alphabet,
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) *
                ((β ^ (-((N : ℕ) + 1 : ℤ)) * t : ℝ) : ℂ)) •
              (letterMatrix A a).map (Nat.cast : ℕ → ℂ)) =
          ∑ a : A.alphabet,
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a.1 : ℂ) *
                ((β ^ (-((N : ℕ) + 1 : ℤ)) * t : ℝ) : ℂ)) •
              (letterMatrix A a.1).map (Nat.cast : ℕ → ℂ) := by
      rw [Finset.univ_eq_attach]
      exact (Finset.sum_attach A.alphabet _).symm
    have hrhs :
        (∑ v : List.Vector A.alphabet (N + 1),
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) *
                ∑ k : Fin (N + 1), ((v.get k : ℤ) : ℂ) * (β : ℂ) ^ (-((k : ℕ) + 1 : ℤ))) •
              (wordMatrix A (v.toList.map Subtype.val)).map (Nat.cast : ℕ → ℂ)) =
          ∑ p : List.Vector A.alphabet N × A.alphabet,
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) *
                ∑ k : Fin (N + 1),
                  (((vectorSnocEquiv A.alphabet N p).get k : ℤ) : ℂ) *
                    (β : ℂ) ^ (-((k : ℕ) + 1 : ℤ))) •
              (wordMatrix A ((vectorSnocEquiv A.alphabet N p).toList.map Subtype.val)).map
                (Nat.cast : ℕ → ℂ) :=
      (Fintype.sum_equiv (vectorSnocEquiv A.alphabet N) _ _ fun _ ↦ rfl).symm
    rw [halph, hrhs, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [smul_mul_smul_comm, ← Complex.exp_add]
    congr 1
    · congr 1
      rw [Fin.sum_univ_castSucc]
      simp_rw [vectorSnocEquiv_get_castSucc, vectorSnocEquiv_get_last, Fin.val_castSucc,
        Fin.val_last]
      push_cast
      ring
    · have htoList : (vectorSnocEquiv A.alphabet N (u, a)).toList.map Subtype.val =
          u.toList.map Subtype.val ++ [a.1] := by
        change (u.toList ++ [a]).map Subtype.val = u.toList.map Subtype.val ++ [a.1]
        rw [List.map_append, List.map_singleton]
      rw [htoList, wordMatrix_append, wordMatrix_singleton]
      ext i j
      simp [Matrix.mul_apply]

/-- The infinite left-to-right weighted matrix product `∏_{n=1}^∞ W(β^{-n} t)`, defined as the
limit of `partialWeightedProduct A β t N` as `N → ∞`. -/
noncomputable def infiniteWeightedProduct [Fintype V] [DecidableEq V] (β t : ℝ) : Matrix V V ℂ :=
  limUnder atTop (partialWeightedProduct A β t)

/-- Definitional expansion of `infiniteWeightedProduct`. -/
theorem infiniteWeightedProduct_def [Fintype V] [DecidableEq V] (β t : ℝ) :
    infiniteWeightedProduct A β t = limUnder atTop (partialWeightedProduct A β t) := by rfl

private noncomputable def tailWeightedProduct [Fintype V] [DecidableEq V] (β t : ℝ) (K : ℕ) :
    ℕ → Matrix V V ℂ
  | 0 => 1
  | m + 1 =>
    tailWeightedProduct β t K m * weightedMatrix A (β ^ (-((K + m : ℕ) + 1 : ℤ)) * t)

private theorem partialWeightedProduct_add [Fintype V] [DecidableEq V] (β t : ℝ) (K m : ℕ) :
    partialWeightedProduct A β t (K + m) =
      partialWeightedProduct A β t K * tailWeightedProduct A β t K m := by
  induction m with
  | zero => simp [tailWeightedProduct]
  | succ m ih =>
    rw [← Nat.add_assoc, partialWeightedProduct_succ, ih, tailWeightedProduct, mul_assoc]

private theorem norm_mul_apply_le [Fintype V] {X Y : Matrix V V ℂ} {cX cY : ℝ}
    (hcX : 0 ≤ cX) (hX : ∀ i j, ‖X i j‖ ≤ cX) (hY : ∀ i j, ‖Y i j‖ ≤ cY) (i j : V) :
    ‖(X * Y) i j‖ ≤ (Fintype.card V : ℝ) * cX * cY := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ l : V, ‖X i l * Y l j‖ ≤ ∑ _l : V, cX * cY :=
      Finset.sum_le_sum fun l _ ↦ by
        rw [norm_mul]
        exact mul_le_mul (hX i l) (hY l j) (norm_nonneg _) hcX
    _ = (Fintype.card V : ℝ) * cX * cY := by simp [mul_assoc]

private theorem norm_tailWeightedProduct_apply_le [Fintype V] [DecidableEq V] [Nonempty V]
    (hirr : (transitionMatrixReal A).IsIrreducible) (β t : ℝ) (K m : ℕ) (i j : V) :
    ‖tailWeightedProduct A β t K m i j‖ ≤
      (((perronEigenvalue A)⁻¹ • transitionMatrixReal A) ^ m) i j := by
  have hlam : 0 < perronEigenvalue A := perronEigenvalue_pos A hirr
  induction m generalizing i j with
  | zero =>
    simp only [tailWeightedProduct, pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ m ih =>
    rw [tailWeightedProduct, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    rw [norm_mul]
    have hW := norm_weightedMatrix_apply_le A (β ^ (-((K + m : ℕ) + 1 : ℤ)) * t) l j
    rw [abs_of_pos (inv_pos.mpr hlam)] at hW
    exact mul_le_mul (ih i l) hW (norm_nonneg _)
      (by
        rw [smul_pow]
        exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hlam.le) m)
          (Matrix.pow_apply_nonneg (transitionMatrixReal_nonneg A) m i l))

private theorem tailWeightedProduct_sub_pow_zero [Fintype V] [DecidableEq V] (β t : ℝ) (K m : ℕ) :
    tailWeightedProduct A β t K m - weightedMatrix A 0 ^ m =
      ∑ r ∈ Finset.range m,
        tailWeightedProduct A β t K r *
          (weightedMatrix A (β ^ (-((K + r : ℕ) + 1 : ℤ)) * t) - weightedMatrix A 0) *
          weightedMatrix A 0 ^ (m - 1 - r) := by
  induction m with
  | zero => simp [tailWeightedProduct]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hsplit : ∀ r ∈ Finset.range m,
        tailWeightedProduct A β t K r *
            (weightedMatrix A (β ^ (-((K + r : ℕ) + 1 : ℤ)) * t) - weightedMatrix A 0) *
            weightedMatrix A 0 ^ (m + 1 - 1 - r) =
          (tailWeightedProduct A β t K r *
            (weightedMatrix A (β ^ (-((K + r : ℕ) + 1 : ℤ)) * t) - weightedMatrix A 0) *
            weightedMatrix A 0 ^ (m - 1 - r)) * weightedMatrix A 0 := by
      intro r hr
      have hlt : r < m := Finset.mem_range.mp hr
      have hexp : m + 1 - 1 - r = m - 1 - r + 1 := by omega
      simp only [hexp, pow_succ, mul_assoc]
    rw [Finset.sum_congr rfl hsplit, ← Finset.sum_mul, ← ih]
    have hlast : m + 1 - 1 - m = 0 := by omega
    rw [hlast, pow_zero, mul_one, tailWeightedProduct, pow_succ]
    noncomm_ring

private theorem weightedMatrix_zero_pow_apply [Fintype V] [DecidableEq V] (m : ℕ) (i j : V) :
    (weightedMatrix A 0 ^ m) i j =
      ((((perronEigenvalue A)⁻¹ • transitionMatrixReal A) ^ m) i j : ℂ) := by
  have h0 : weightedMatrix A 0 =
      (((perronEigenvalue A)⁻¹ • transitionMatrixReal A).map Complex.ofRealHom) := by
    ext u v
    rw [weightedMatrix_zero]
    simp only [transitionMatrixReal_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Complex.ofRealHom_eq_coe, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [h0, ← Matrix.map_pow]
  rfl

private theorem exists_tail_error_bound [Fintype V] [DecidableEq V] [Nonempty V]
    (hprim : (transitionMatrixReal A).IsPrimitive) {β : ℝ} (hβ : 1 < β) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (t : ℝ) (K m : ℕ) (i j : V),
        ‖(partialWeightedProduct A β t (K + m) -
            partialWeightedProduct A β t K * weightedMatrix A 0 ^ m) i j‖ ≤
          D * |t| * (β⁻¹) ^ (K + 1) := by
  have hirr : (transitionMatrixReal A).IsIrreducible := hprim.isIrreducible
  have hlam : 0 < perronEigenvalue A := perronEigenvalue_pos A hirr
  let M₀ : Matrix V V ℝ := (perronEigenvalue A)⁻¹ • transitionMatrixReal A
  let A₀ : Matrix V V ℂ := weightedMatrix A 0
  have hM₀_tendsto : ∀ i j : V,
      Tendsto (fun m : ℕ ↦ (M₀ ^ m) i j) atTop
        (nhds (rightPerronVec A i * leftPerronVec A j)) := fun i j ↦ by
    simpa [M₀, smul_pow] using
      tendsto_perronEigenvalue_inv_pow_mul_transitionMatrixReal A hprim i j
  have hM₀_bdd : ∀ i j : V, ∃ C : ℝ, ∀ m : ℕ, (M₀ ^ m) i j ≤ C := fun i j ↦ by
    obtain ⟨C, hC⟩ := (hM₀_tendsto i j).bddAbove_range
    exact ⟨C, fun m ↦ hC ⟨m, rfl⟩⟩
  choose B_ij hB_ij using fun p : V × V ↦ hM₀_bdd p.1 p.2
  let B₀ : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty B_ij)
  have hB₀_pos : 0 ≤ B₀ := zero_le_one.trans (le_max_left _ _)
  have hM₀_le : ∀ (m : ℕ) (i j : V), (M₀ ^ m) i j ≤ B₀ := fun m i j ↦
    (hB_ij (i, j) m).trans
      ((Finset.le_sup' B_ij (Finset.mem_univ (i, j))).trans (le_max_right _ _))
  have hQ_le : ∀ (t : ℝ) (K m : ℕ) (i j : V), ‖tailWeightedProduct A β t K m i j‖ ≤ B₀ :=
    fun t K m i j ↦ (norm_tailWeightedProduct_apply_le A hirr β t K m i j).trans (hM₀_le m i j)
  have hP_le : ∀ (t : ℝ) (K : ℕ) (i j : V), ‖partialWeightedProduct A β t K i j‖ ≤ B₀ :=
    fun t K i j ↦ by
      have h0 := partialWeightedProduct_add A β t 0 K
      simp only [zero_add, partialWeightedProduct_zero, one_mul] at h0
      rw [h0]
      exact hQ_le t 0 K i j
  have hA₀_le : ∀ (m : ℕ) (i j : V), ‖(A₀ ^ m) i j‖ ≤ B₀ := fun m i j ↦ by
    have hnonneg : 0 ≤ (M₀ ^ m) i j := by
      dsimp only [M₀]
      rw [smul_pow]
      exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hlam.le) m)
        (Matrix.pow_apply_nonneg (transitionMatrixReal_nonneg A) m i j)
    dsimp only [A₀]
    rw [weightedMatrix_zero_pow_apply, Complex.norm_real, Real.norm_of_nonneg hnonneg]
    exact hM₀_le m i j
  let q : ℝ := β⁻¹
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  have hq_nonneg : 0 ≤ q := inv_nonneg.mpr hβ_pos.le
  have hq_lt_one : q < 1 := inv_lt_one_of_one_lt₀ hβ
  have hgeom : ∀ m : ℕ, ∑ r ∈ Finset.range m, q ^ r ≤ (1 - q)⁻¹ := fun m ↦ by
    rw [geom_sum_eq hq_lt_one.ne, ← neg_sub 1 (q ^ m), ← neg_sub 1 q, neg_div_neg_eq,
      div_eq_mul_inv]
    have h1 : 1 - q ^ m ≤ 1 := sub_le_self 1 (pow_nonneg hq_nonneg m)
    have h2 : 0 ≤ (1 - q)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hq_lt_one.le)
    simpa using mul_le_mul_of_nonneg_right h1 h2
  let Clip : ℝ := |(perronEigenvalue A)⁻¹| * (2 * Real.pi * ∑ a ∈ A.alphabet, |(a : ℝ)|)
  have hClip_nonneg : 0 ≤ Clip := by positivity
  let D₁ : ℝ := (Fintype.card V : ℝ) ^ 2 * B₀ ^ 2 * Clip
  let D : ℝ := (Fintype.card V : ℝ) * B₀ * (D₁ * (1 - q)⁻¹)
  have hD_nonneg : 0 ≤ D := by
    have : 0 ≤ 1 - q := sub_nonneg.mpr hq_lt_one.le
    positivity
  refine ⟨D, hD_nonneg, fun t K m i j ↦ ?_⟩
  have hdiff_P :
      partialWeightedProduct A β t (K + m) - partialWeightedProduct A β t K * A₀ ^ m =
        partialWeightedProduct A β t K * (tailWeightedProduct A β t K m - A₀ ^ m) := by
    rw [partialWeightedProduct_add, mul_sub]
  have hsub_le : ∀ u v : V,
      ‖(tailWeightedProduct A β t K m - A₀ ^ m) u v‖ ≤
        (D₁ * |t|) * (1 - q)⁻¹ * q ^ (K + 1) := fun u v ↦ by
    dsimp only [A₀]
    rw [tailWeightedProduct_sub_pow_zero, Matrix.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ r ∈ Finset.range m,
        ‖(tailWeightedProduct A β t K r *
            (weightedMatrix A (β ^ (-((K + r : ℕ) + 1 : ℤ)) * t) - weightedMatrix A 0) *
            weightedMatrix A 0 ^ (m - 1 - r)) u v‖ ≤ (D₁ * |t|) * q ^ (K + r + 1) := by
      intro r _
      have hW_sub : ∀ x y : V,
          ‖(weightedMatrix A (β ^ (-((K + r : ℕ) + 1 : ℤ)) * t) - weightedMatrix A 0) x y‖ ≤
            Clip * |t| * q ^ (K + r + 1) := fun x y ↦ by
        have hb := norm_weightedMatrix_sub_zero_apply_le A
          (β ^ (-((K + r : ℕ) + 1 : ℤ)) * t) x y
        have hzpow : |β ^ (-((K + r : ℕ) + 1 : ℤ)) * t| = |t| * q ^ (K + r + 1) := by
          have heq : β ^ (-((K + r : ℕ) + 1 : ℤ)) = q ^ (K + r + 1) := by
            dsimp only [q]
            rw [← Nat.cast_one, ← Nat.cast_add, zpow_neg, zpow_natCast, inv_pow]
          rw [heq, abs_mul, abs_of_nonneg (pow_nonneg hq_nonneg _), mul_comm]
        rw [hzpow] at hb
        exact hb.trans_eq (by dsimp only [Clip]; ring)
      have hstep1 := norm_mul_apply_le hB₀_pos (hQ_le t K r) hW_sub
      have hc1_nonneg : 0 ≤ (Fintype.card V : ℝ) * B₀ * (Clip * |t| * q ^ (K + r + 1)) := by
        positivity
      have hstep2 := norm_mul_apply_le hc1_nonneg hstep1 (hA₀_le (m - 1 - r)) u v
      exact hstep2.trans_eq (by dsimp only [D₁]; ring)
    refine (Finset.sum_le_sum hterm).trans ?_
    have hfactor : ∀ r : ℕ,
        (D₁ * |t|) * q ^ (K + r + 1) = (D₁ * |t|) * q ^ (K + 1) * q ^ r := fun r ↦ by
      rw [show K + r + 1 = (K + 1) + r by omega, pow_add]
      ring
    simp_rw [hfactor, ← Finset.mul_sum]
    calc
      (D₁ * |t|) * q ^ (K + 1) * ∑ r ∈ Finset.range m, q ^ r
        ≤ (D₁ * |t|) * q ^ (K + 1) * (1 - q)⁻¹ := by
          refine mul_le_mul_of_nonneg_left (hgeom m) ?_
          have : 0 ≤ D₁ := by positivity
          positivity
      _ = (D₁ * |t|) * (1 - q)⁻¹ * q ^ (K + 1) := by ring
  rw [hdiff_P]
  exact (norm_mul_apply_le hB₀_pos (hP_le t K) hsub_le i j).trans_eq
    (by dsimp only [D, q]; ring)

/-- Convergence of the infinite weighted matrix product: if `transitionMatrixReal A` is primitive on
a nonempty vertex set and `β > 1`, then `partialWeightedProduct A β t N` converges as `N → ∞` to
`infiniteWeightedProduct A β t`. -/
theorem tendsto_partialWeightedProduct [Fintype V] [DecidableEq V] [Nonempty V]
    (hprim : (transitionMatrixReal A).IsPrimitive) {β : ℝ} (hβ : 1 < β) (t : ℝ) :
    Tendsto (partialWeightedProduct A β t) atTop (nhds (infiniteWeightedProduct A β t)) := by
  obtain ⟨D, hD_nonneg, htail_err⟩ := exists_tail_error_bound A hprim hβ
  let A₀ : Matrix V V ℂ := weightedMatrix A 0
  let q : ℝ := β⁻¹
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  have hq_nonneg : 0 ≤ q := inv_nonneg.mpr hβ_pos.le
  have hq_lt_one : q < 1 := inv_lt_one_of_one_lt₀ hβ
  let C₂ : ℝ := D * |t|
  have hC₂_nonneg : 0 ≤ C₂ := mul_nonneg hD_nonneg (abs_nonneg t)
  have hA₀_tendsto :
      Tendsto (fun m : ℕ ↦ A₀ ^ m) atTop
        (nhds (Matrix.of fun i j ↦ ((rightPerronVec A i * leftPerronVec A j : ℝ) : ℂ))) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    dsimp only [A₀]
    simp_rw [weightedMatrix_zero_pow_apply, smul_pow, Matrix.smul_apply, smul_eq_mul]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_perronEigenvalue_inv_pow_mul_transitionMatrixReal A hprim i j)
  have hcauchy : ∀ i j : V, CauchySeq (fun N : ℕ ↦ partialWeightedProduct A β t N i j) := by
    intro i j
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hq_tendsto : Tendsto (fun K : ℕ ↦ C₂ * q ^ (K + 1)) atTop (nhds 0) := by
      simpa using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).comp
          (tendsto_add_atTop_nat 1)).const_mul C₂
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hq_tendsto (ε / 3) (by linarith)
    have hK_lt : C₂ * q ^ (K + 1) < ε / 3 := by
      have h := hK K le_rfl
      rw [Real.dist_0_eq_abs, abs_of_nonneg (mul_nonneg hC₂_nonneg (pow_nonneg hq_nonneg _))] at h
      exact h
    have hPK_tendsto :
        Tendsto (fun m : ℕ ↦ (partialWeightedProduct A β t K * A₀ ^ m) i j) atTop
          (nhds ((partialWeightedProduct A β t K *
            Matrix.of fun u v ↦ ((rightPerronVec A u * leftPerronVec A v : ℝ) : ℂ)) i j)) := by
      have hcont : Continuous fun B : Matrix V V ℂ ↦
          (partialWeightedProduct A β t K * B) i j :=
        (continuous_const.matrix_mul continuous_id).matrix_elem i j
      exact hcont.continuousAt.tendsto.comp hA₀_tendsto
    obtain ⟨M_idx, hM_idx⟩ := Metric.cauchySeq_iff.mp hPK_tendsto.cauchySeq (ε / 3) (by linarith)
    refine ⟨K + M_idx, fun n₁ hn₁ n₂ hn₂ ↦ ?_⟩
    let m₁ := n₁ - K
    let m₂ := n₂ - K
    have hn₁_eq : n₁ = K + m₁ := (Nat.add_sub_of_le ((Nat.le_add_right K M_idx).trans hn₁)).symm
    have hn₂_eq : n₂ = K + m₂ := (Nat.add_sub_of_le ((Nat.le_add_right K M_idx).trans hn₂)).symm
    have hm₁ : M_idx ≤ m₁ := by omega
    have hm₂ : M_idx ≤ m₂ := by omega
    have hd1 : dist (partialWeightedProduct A β t n₁ i j)
        ((partialWeightedProduct A β t K * A₀ ^ m₁) i j) < ε / 3 := by
      rw [hn₁_eq, dist_eq_norm]
      exact (htail_err t K m₁ i j).trans_lt hK_lt
    have hd2 : dist ((partialWeightedProduct A β t K * A₀ ^ m₁) i j)
        ((partialWeightedProduct A β t K * A₀ ^ m₂) i j) < ε / 3 :=
      hM_idx m₁ hm₁ m₂ hm₂
    have hd3 : dist ((partialWeightedProduct A β t K * A₀ ^ m₂) i j)
        (partialWeightedProduct A β t n₂ i j) < ε / 3 := by
      rw [hn₂_eq, dist_comm, dist_eq_norm]
      exact (htail_err t K m₂ i j).trans_lt hK_lt
    have htri1 := dist_triangle (partialWeightedProduct A β t n₁ i j)
      ((partialWeightedProduct A β t K * A₀ ^ m₁) i j) (partialWeightedProduct A β t n₂ i j)
    have htri2 := dist_triangle ((partialWeightedProduct A β t K * A₀ ^ m₁) i j)
      ((partialWeightedProduct A β t K * A₀ ^ m₂) i j) (partialWeightedProduct A β t n₂ i j)
    linarith
  choose L_ij hL_ij using fun p : V × V ↦ cauchySeq_tendsto_of_complete (hcauchy p.1 p.2)
  let L : Matrix V V ℂ := Matrix.of fun i j ↦ L_ij (i, j)
  have hL : Tendsto (partialWeightedProduct A β t) atTop (nhds L) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hL_ij (i, j)
  rwa [infiniteWeightedProduct, hL.limUnder_eq]

/-- Multiplicative self-similarity of `infiniteWeightedProduct`: for a primitive transition matrix
on a nonempty vertex set and `β > 1`,
`infiniteWeightedProduct A β (β * t) = weightedMatrix A t * infiniteWeightedProduct A β t`. -/
theorem infiniteWeightedProduct_mul_self [Fintype V] [DecidableEq V] [Nonempty V]
    (hprim : (transitionMatrixReal A).IsPrimitive) {β : ℝ} (hβ : 1 < β) (t : ℝ) :
    infiniteWeightedProduct A β (β * t) =
      weightedMatrix A t * infiniteWeightedProduct A β t := by
  have hβ_ne : β ≠ 0 := (zero_lt_one.trans hβ).ne'
  have hlhs :
      Tendsto (fun N : ℕ ↦ partialWeightedProduct A β (β * t) (N + 1)) atTop
        (nhds (infiniteWeightedProduct A β (β * t))) :=
    (tendsto_partialWeightedProduct A hprim hβ (β * t)).comp (tendsto_add_atTop_nat 1)
  simp_rw [partialWeightedProduct_mul_self A hβ_ne t] at hlhs
  have hrhs :
      Tendsto (fun N : ℕ ↦ weightedMatrix A t * partialWeightedProduct A β t N) atTop
        (nhds (weightedMatrix A t * infiniteWeightedProduct A β t)) :=
    (continuous_const.matrix_mul continuous_id).continuousAt.tendsto.comp
      (tendsto_partialWeightedProduct A hprim hβ t)
  exact tendsto_nhds_unique hlhs hrhs

/-- At `t = 0`, `infiniteWeightedProduct A β 0` equals the complex rank-one Perron projection
`(i, j) ↦ (rightPerronVec A i * leftPerronVec A j : ℂ)` for every `β : ℝ`. -/
theorem infiniteWeightedProduct_zero_right [Fintype V] [DecidableEq V] [Nonempty V]
    (hprim : (transitionMatrixReal A).IsPrimitive) (β : ℝ) :
    infiniteWeightedProduct A β 0 =
      Matrix.of fun i j ↦ ((rightPerronVec A i * leftPerronVec A j : ℝ) : ℂ) := by
  have hpow : ∀ N : ℕ, partialWeightedProduct A β 0 N = weightedMatrix A 0 ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [partialWeightedProduct_succ, mul_zero, ih, pow_succ]
  have htend :
      Tendsto (partialWeightedProduct A β 0) atTop
        (nhds (Matrix.of fun i j ↦ ((rightPerronVec A i * leftPerronVec A j : ℝ) : ℂ))) := by
    change Tendsto (fun N : ℕ ↦ partialWeightedProduct A β 0 N) atTop _
    simp_rw [hpow]
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    simp_rw [weightedMatrix_zero_pow_apply, smul_pow, Matrix.smul_apply, smul_eq_mul]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_perronEigenvalue_inv_pow_mul_transitionMatrixReal A hprim i j)
  exact htend.limUnder_eq

/-- Continuity of the weighted Fourier transition matrix `t ↦ weightedMatrix A t`. -/
theorem continuous_weightedMatrix [Fintype V] : Continuous (weightedMatrix A) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [weightedMatrix_def, Matrix.smul_apply, Matrix.sum_apply, Matrix.map_apply,
    smul_eq_mul]
  exact continuous_const.mul (continuous_finsetSum A.alphabet fun a _ ↦
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      continuous_const)

/-- Continuity of each finite weighted matrix product `t ↦ partialWeightedProduct A β t N`. -/
theorem continuous_partialWeightedProduct [Fintype V] [DecidableEq V] (β : ℝ) (N : ℕ) :
    Continuous fun t : ℝ ↦ partialWeightedProduct A β t N := by
  induction N with
  | zero => simp [continuous_const]
  | succ N ih =>
    simp_rw [partialWeightedProduct_succ]
    exact ih.matrix_mul ((continuous_weightedMatrix A).comp (continuous_const.mul continuous_id))

/-- Continuity of the infinite weighted matrix product `t ↦ infiniteWeightedProduct A β t` for a
primitive transition matrix on a nonempty vertex set and `β > 1`. -/
theorem continuous_infiniteWeightedProduct [Fintype V] [DecidableEq V] [Nonempty V]
    (hprim : (transitionMatrixReal A).IsPrimitive) {β : ℝ} (hβ : 1 < β) :
    Continuous (infiniteWeightedProduct A β) := by
  obtain ⟨D, hD_nonneg, htail_err⟩ := exists_tail_error_bound A hprim hβ
  let q : ℝ := β⁻¹
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  have hq_nonneg : 0 ≤ q := inv_nonneg.mpr hβ_pos.le
  have hq_lt_one : q < 1 := inv_lt_one_of_one_lt₀ hβ
  have hA₀_tendsto :
      Tendsto (fun m : ℕ ↦ weightedMatrix A 0 ^ m) atTop
        (nhds (infiniteWeightedProduct A β 0)) := by
    rw [infiniteWeightedProduct_zero_right A hprim β]
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    simp_rw [weightedMatrix_zero_pow_apply, smul_pow, Matrix.smul_apply, smul_eq_mul]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_perronEigenvalue_inv_pow_mul_transitionMatrixReal A hprim i j)
  have hlim_err : ∀ (t : ℝ) (K : ℕ) (i j : V),
      ‖(infiniteWeightedProduct A β t -
          partialWeightedProduct A β t K * infiniteWeightedProduct A β 0) i j‖ ≤
        D * |t| * q ^ (K + 1) := fun t K i j ↦ by
    have hdiff_tendsto :
        Tendsto
          (fun m : ℕ ↦
            ‖(partialWeightedProduct A β t (K + m) -
                partialWeightedProduct A β t K * weightedMatrix A 0 ^ m) i j‖)
          atTop
          (nhds
            ‖(infiniteWeightedProduct A β t -
                partialWeightedProduct A β t K * infiniteWeightedProduct A β 0) i j‖) := by
      have h1 :
          Tendsto (fun m : ℕ ↦ partialWeightedProduct A β t (K + m)) atTop
            (nhds (infiniteWeightedProduct A β t)) := by
        simp_rw [Nat.add_comm K]
        exact (tendsto_partialWeightedProduct A hprim hβ t).comp (tendsto_add_atTop_nat K)
      have h2 :
          Tendsto (fun m : ℕ ↦ partialWeightedProduct A β t K * weightedMatrix A 0 ^ m) atTop
            (nhds (partialWeightedProduct A β t K * infiniteWeightedProduct A β 0)) :=
        (continuous_const.matrix_mul continuous_id).continuousAt.tendsto.comp hA₀_tendsto
      have hsub := h1.sub h2
      have helem : Continuous fun B : Matrix V V ℂ ↦ ‖B i j‖ :=
        continuous_norm.comp (continuous_id.matrix_elem i j)
      exact helem.continuousAt.tendsto.comp hsub
    exact le_of_tendsto hdiff_tendsto (Eventually.of_forall fun m ↦ htail_err t K m i j)
  refine continuous_matrix fun i j ↦ continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M_rad : ℝ := D * (|t₀| + 1)
  have hM_rad_nonneg : 0 ≤ M_rad := mul_nonneg hD_nonneg (by positivity)
  have hq_tendsto : Tendsto (fun K : ℕ ↦ M_rad * q ^ (K + 1)) atTop (nhds 0) := by
    simpa using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).comp
        (tendsto_add_atTop_nat 1)).const_mul M_rad
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hq_tendsto (ε / 3) (by linarith)
  have hK_lt : M_rad * q ^ (K + 1) < ε / 3 := by
    have h := hK K le_rfl
    rw [Real.dist_0_eq_abs, abs_of_nonneg (mul_nonneg hM_rad_nonneg (pow_nonneg hq_nonneg _))] at h
    exact h
  let FK : ℝ → ℂ := fun t ↦ (partialWeightedProduct A β t K * infiniteWeightedProduct A β 0) i j
  have hFK_cont : Continuous FK :=
    ((continuous_partialWeightedProduct A β K).matrix_mul continuous_const).matrix_elem i j
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
    Metric.continuousAt_iff.mp hFK_cont.continuousAt (ε / 3) (by linarith)
  refine ⟨min δ₀ 1, lt_min hδ₀_pos zero_lt_one, fun {t} ht ↦ ?_⟩
  have ht_δ₀ : dist t t₀ < δ₀ := ht.trans_le (min_le_left _ _)
  have ht_one : dist t t₀ < 1 := ht.trans_le (min_le_right _ _)
  have habs_t : |t| ≤ |t₀| + 1 := by
    have htri := abs_sub_abs_le_abs_sub t t₀
    rw [Real.dist_eq] at ht_one
    linarith
  have hd1 : dist (infiniteWeightedProduct A β t i j) (FK t) < ε / 3 := by
    rw [dist_eq_norm]
    exact (hlim_err t K i j).trans_lt <|
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left habs_t hD_nonneg) (pow_nonneg hq_nonneg _)).trans_lt hK_lt
  have hd2 : dist (FK t) (FK t₀) < ε / 3 := hδ₀ ht_δ₀
  have hd3 : dist (FK t₀) (infiniteWeightedProduct A β t₀ i j) < ε / 3 := by
    rw [dist_comm, dist_eq_norm]
    have ht₀_le : |t₀| ≤ |t₀| + 1 := by linarith
    exact (hlim_err t₀ K i j).trans_lt <|
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht₀_le hD_nonneg) (pow_nonneg hq_nonneg _)).trans_lt hK_lt
  have htri1 := dist_triangle (infiniteWeightedProduct A β t i j) (FK t)
    (infiniteWeightedProduct A β t₀ i j)
  have htri2 := dist_triangle (FK t) (FK t₀) (infiniteWeightedProduct A β t₀ i j)
  linarith

end WeightedProduct

end Papers.arxiv_1908_09023
