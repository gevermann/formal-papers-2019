module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Szalay, "k-stretchability of
   entanglement, and the duality of k-separability and k-producibility", Quantum 3, 204 (2019)
   (accepted 2019-11-05; DOI: https://doi.org/10.22331/q-2019-12-02-204; arXiv:1906.10798,
   https://arxiv.org/abs/1906.10798). Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Papers.arxiv_1906_10798.CorrelationMeasuresI
public import Papers.arxiv_1906_10798.LevelIStates
public import Papers.arxiv_1906_10798.LocalOperations
public import Papers.arxiv_1906_10798.PartitionHierarchy
public import Papers.arxiv_1906_10798.QuantumChannels
public import Papers.arxiv_1906_10798.QuantumDataProcessing
public import TauCeti.Analysis.Matrix.Entropy

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Pure-State Ensembles and Convex Roof Entanglement of Formation

This module formalizes pure-state ensembles, compactness of the pure-state manifold, the convex roof
extension `\mathrm{conv}(f)` over pure decompositions, and the Level I `ξ`-entanglement of formation
`E_\xi(\rho) := \mathrm{conv}(C_\xi|_{\mathrm{pure}})(\rho)` from Szilárd Szalay,
*"k-stretchability of entanglement, and the duality of k-separability and k-producibility"*
(*Quantum* 3, 204 (2019); `arXiv:1906.10798`, Section 2.2, Eq. (5b)–Eq. (6)).

## Main declarations

- `PureStateSpace`, `isCompact_pureStateSpace`, `convexHull_pureStateSpace_eq`,
  `exists_spectral_pure_decomposition`, `isPureState_mem_convexHull_iff`: the compact set of pure
  density matrices, spectral pure-state decompositions of mixed states, and extremality of pure
  states in convex hulls.
- `convexRoof`, `exists_isLeast_convexRoof`, `convexRoof_eq_of_isPureState`, `convexOn_convexRoof`,
  `convexRoof_eq_zero_iff_mem_convexHull`, `convexRoof_mono`: Carathéodory attainment, pure-state
  coincidence, convexity, zero-locus characterization (`\mathrm{conv}(f)(\rho) = 0 \iff \rho \in
  \mathrm{Conv}\{π \mid f(π) = 0\}`), and pointwise monotonicity of convex roofs.
- `xiEntanglement`, `xiEntanglement_eq_xiCorrelation_of_isPureState`, `xiEntanglement_pure_eq_sum`,
  `xiRelEntEntanglement_le_xiEntanglement`, `xiEntanglement_eq_zero_iff`,
  `convexOn_xiEntanglement`, `xiEntanglement_strong_monotonicity`, `xiEntanglement_xiLOCC_le`,
  `xiCorrelation_anti_iff`, `xiEntanglement_anti_iff`: Level I `ξ`-entanglement of formation
  (Eq. (5b), Eq. (5c)), faithfulness, convexity, strong monotonicity under selective
  `ξ-LOCC` instruments, and biconditional multipartite monotonicity (Eq. (6a),
  Eq. (6b)).

## Source correspondence

- `dualPP.tex` (*Quantum* 3, 204 (2019), accepted 2019-11-05; `arXiv:1906.10798`):
  - Section 2.2: Eq. (5b), Eq. (5c), Eq. (6a),
    Eq. (6b).

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1906_10798

open Filter Matrix Topology
open scoped BigOperators ComplexOrder CStarAlgebra Kronecker MatrixOrder Matrix.Norms.L2Operator

section ConvexRoof

/-! ### Pure-State Manifold, Spectral Decompositions, and Extremality -/

/-- The set of pure states (rank-one density-matrix projectors) on `Matrix m m ℂ`. -/
def PureStateSpace (m : Type*) [Fintype m] : Set (Matrix m m ℂ) :=
  {π | IsPureState π}

/-- Definitional expansion of `PureStateSpace`. -/
theorem pureStateSpace_def (m : Type*) [Fintype m] :
    PureStateSpace m = {π : Matrix m m ℂ | IsPureState π} := rfl

@[simp, grind =]
theorem mem_pureStateSpace_iff {m : Type*} [Fintype m] {π : Matrix m m ℂ} :
    π ∈ PureStateSpace m ↔ IsPureState π := Iff.rfl

/-- `PureStateSpace m` is compact: closed subset (`π * π = π`) of the compact set of density
matrices. -/
theorem isCompact_pureStateSpace (m : Type*) [Fintype m] :
    IsCompact (PureStateSpace m) := by
  classical
  let β : Unit → Type _ := fun _ => m
  let e : (∀ i : (Finset.univ : Finset Unit), β i.1) ≃ m :=
    { toFun := fun f => f ⟨(), Finset.mem_univ ()⟩
      invFun := fun x _ => x
      left_inv := fun f => funext fun ⟨(), _⟩ => rfl
      right_inv := fun _ => rfl }
  have hcomp_dm : IsCompact {ρ : Matrix m m ℂ | ρ.IsDensityMatrix} := by
    have himg :
        {ρ : Matrix m m ℂ | ρ.IsDensityMatrix} =
          (fun M : H_X β Finset.univ => M.submatrix e.symm e.symm) ''
            StateSpace β Finset.univ := by
      ext ρ
      simp only [Set.mem_ofPred_eq, Set.mem_image, mem_stateSpace_iff]
      refine ⟨fun hρ => ⟨ρ.submatrix e e, (isDensityMatrix_submatrix_equiv e).mpr hρ, ?_⟩, ?_⟩
      · ext i j; simp [submatrix_apply]
      · rintro ⟨M, hM, rfl⟩
        exact (isDensityMatrix_submatrix_equiv e.symm).mpr hM
    rw [himg]
    have hcont : Continuous fun M : H_X β Finset.univ => M.submatrix e.symm e.symm :=
      continuous_pi fun i => continuous_pi fun j => continuous_id.matrix_elem (e.symm i) (e.symm j)
    exact (isCompact_stateSpace β Finset.univ).image hcont
  have heq :
      PureStateSpace m =
        {ρ : Matrix m m ℂ | ρ.IsDensityMatrix} ∩ {ρ : Matrix m m ℂ | ρ * ρ = ρ} := by
    ext ρ; rfl
  rw [heq]
  have hcont_sq : Continuous fun ρ : Matrix m m ℂ => ρ * ρ := by fun_prop
  exact hcomp_dm.inter_right (isClosed_eq hcont_sq continuous_id)

/-- Spectral pure-state decomposition: every density matrix `ρ : Matrix m m ℂ` decomposes as
`ρ = ∑ i : m, p i • π i` with `p i ≥ 0`, `∑ i, p i = 1`, and `IsPureState (π i)`. -/
theorem exists_spectral_pure_decomposition {m : Type*} [Fintype m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    ∃ (p : m → ℝ) (π : m → Matrix m m ℂ),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ (∀ i, IsPureState (π i)) ∧
        ρ = ∑ i : m, p i • π i := by
  classical
  let hH := hρ.isHermitian
  let U : Matrix m m ℂ := hH.eigenvectorUnitary
  let d : m → ℝ := hH.eigenvalues
  have hspec : ρ = U * diagonal (RCLike.ofReal ∘ d) * Uᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hH.spectral_theorem
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  let π : m → Matrix m m ℂ := fun k => Matrix.of fun i j => U i k * star (U j k)
  have hπ_pure (k : m) : IsPureState (π k) := by
    rw [isPureState_iff_exists_vec]
    refine ⟨fun i => U i k, ?_, rfl⟩
    have hcol := congr_fun₂ hU2 k k
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq] at hcol
    have hre := congrArg RCLike.re hcol
    simp only [map_sum, RCLike.re_to_complex, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hd_nn (k : m) : 0 ≤ d k := hρ.posSemidef.eigenvalues_nonneg k
  have hd_sum : ∑ k : m, d k = 1 := by
    have := congrArg RCLike.re hρ.trace
    simpa [hH.trace_eq_sum_eigenvalues] using this
  refine ⟨d, π, hd_nn, hd_sum, hπ_pure, ?_⟩
  rw [hspec]
  ext i j
  simp only [Matrix.mul_apply, diagonal_apply, Function.comp_apply,
    conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, π, Matrix.of_apply, Complex.real_smul,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun k _ => ?_
  change U i k * (d k : ℂ) * star (U j k) = (d k : ℂ) * (U i k * star (U j k))
  ring

/-- The convex hull of pure states equals the set of all density matrices. -/
theorem convexHull_pureStateSpace_eq (m : Type*) [Fintype m] :
    convexHull ℝ (PureStateSpace m) = {ρ : Matrix m m ℂ | ρ.IsDensityMatrix} := by
  apply Set.Subset.antisymm
  · exact convexHull_min (fun _ hπ => hπ.isDensityMatrix) Matrix.convex_setOf_isDensityMatrix
  · intro ρ hρ
    obtain ⟨p, π, hp_nn, hp_sum, hπ_pure, rfl⟩ := exists_spectral_pure_decomposition hρ
    exact (convex_convexHull ℝ (PureStateSpace m)).sum_mem (fun i _ => hp_nn i) hp_sum
      fun i _ => subset_convexHull ℝ (PureStateSpace m) (hπ_pure i)

/-- Extremality of pure states: if `π` is a pure state and `π = ∑ k ∈ s, w k • z k` is a convex
combination of density matrices `z k` (`w k ≥ 0`, `∑ w k = 1`), then `z k = π` for every `k ∈ s`
with `0 < w k`. -/
theorem eq_of_isPureState_eq_sum_smul {m : Type*} [Fintype m]
    {π : Matrix m m ℂ} (hπ : IsPureState π)
    {ι : Type*} (s : Finset ι) {w : ι → ℝ} {z : ι → Matrix m m ℂ}
    (hw_nn : ∀ k ∈ s, 0 ≤ w k) (hzk : ∀ k ∈ s, (z k).IsDensityMatrix)
    (hcomb : π = ∑ k ∈ s, w k • z k) :
    ∀ k ∈ s, 0 < w k → z k = π := by
  classical
  obtain ⟨ψ, _, hπ_eq⟩ := (isPureState_iff_exists_vec π).mp hπ
  have h1π_idem : (1 - π) * (1 - π) = 1 - π := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, hπ.mul_self]
    abel
  have h1π_herm : (1 - π).IsHermitian :=
    Matrix.isHermitian_one.sub hπ.isDensityMatrix.isHermitian
  have h1π_psd : (1 - π).PosSemidef := by
    rw [show 1 - π = (1 - π)ᴴ * (1 - π) by rw [h1π_herm.eq, h1π_idem]]
    exact Matrix.posSemidef_conjTranspose_mul_self (1 - π)
  have htr_zero : ((1 - π) * π).trace = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, hπ.mul_self, sub_self, Matrix.trace_zero]
  have hsum_tr : ∑ k ∈ s, w k * RCLike.re ((1 - π) * z k).trace = 0 := by
    have h2 := congrArg (fun M => RCLike.re ((1 - π) * M).trace) hcomb
    rw [htr_zero, map_zero, Matrix.mul_sum, Matrix.trace_sum, map_sum] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, RCLike.re_to_complex,
      RCLike.re_to_complex, Complex.re_ofReal_mul]
  have hterm_nn (k : ι) (hk : k ∈ s) : 0 ≤ w k * RCLike.re ((1 - π) * z k).trace := by
    refine mul_nonneg (hw_nn k hk) ?_
    let S := CFC.sqrt (1 - π)
    let T := CFC.sqrt (z k)
    have hS : S * S = 1 - π := CFC.sqrt_mul_sqrt_self (1 - π) h1π_psd.nonneg
    have hT : T * T = z k := CFC.sqrt_mul_sqrt_self (z k) (hzk k hk).posSemidef.nonneg
    have hSh : S.IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1 - π))).isHermitian
    have hTh : T.IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (z k))).isHermitian
    have htr_eq : ((1 - π) * z k).trace = ((S * T)ᴴ * (S * T)).trace := by
      rw [conjTranspose_mul, hTh.eq, hSh.eq, Matrix.mul_assoc T S (S * T),
        ← Matrix.mul_assoc S S T, hS, Matrix.trace_mul_comm T, Matrix.mul_assoc, hT]
    rw [htr_eq]
    exact (RCLike.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self (S * T)).trace_nonneg).1
  intro k₀ hk₀ hwk₀
  have hk₀_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_tr k₀ hk₀
  have htr_k₀_re : RCLike.re ((1 - π) * z k₀).trace = 0 :=
    (mul_eq_zero.mp hk₀_zero).resolve_left hwk₀.ne'
  have htr_k₀ : ((1 - π) * z k₀).trace = 0 := by
    have him0 : ((1 - π) * z k₀).trace.im = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, (hzk k₀ hk₀).trace]
      have hconj : star (π * z k₀).trace = (π * z k₀).trace := by
        rw [← Matrix.trace_conjTranspose, conjTranspose_mul,
          (hzk k₀ hk₀).isHermitian.eq, hπ.isDensityMatrix.isHermitian.eq,
          Matrix.trace_mul_comm]
      have him_πz : (π * z k₀).trace.im = 0 := by
        have := congrArg Complex.im hconj
        simp only [Complex.star_def, Complex.conj_im] at this
        linarith
      simp [him_πz]
    exact Complex.ext htr_k₀_re him0
  have hmul0 : (1 - π) * z k₀ = 0 := by
    let S := CFC.sqrt (1 - π)
    let T := CFC.sqrt (z k₀)
    have hS : S * S = 1 - π := CFC.sqrt_mul_sqrt_self (1 - π) h1π_psd.nonneg
    have hT : T * T = z k₀ := CFC.sqrt_mul_sqrt_self (z k₀) (hzk k₀ hk₀).posSemidef.nonneg
    have hSh : S.IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1 - π))).isHermitian
    have hTh : T.IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (z k₀))).isHermitian
    have hM0 : S * T = 0 := trace_mul_conjTranspose_self_eq_zero_iff.mp <| by
      rw [conjTranspose_mul, hTh.eq, hSh.eq, ← Matrix.mul_assoc, Matrix.mul_assoc S T T,
        trace_mul_cycle, hS, hT, htr_k₀]
    rw [← hS, ← hT, Matrix.mul_assoc, ← Matrix.mul_assoc S T T, hM0,
      Matrix.zero_mul, Matrix.mul_zero]
  have hπz : π * z k₀ = z k₀ := by
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hmul0
    exact hmul0.symm
  have hzπ : z k₀ * π = z k₀ := by
    have := congrArg conjTranspose hπz
    rwa [conjTranspose_mul, (hzk k₀ hk₀).isHermitian.eq, hπ.isDensityMatrix.isHermitian.eq] at this
  have hsandwich : π * z k₀ * π = z k₀ := by rw [hπz, hzπ]
  let c : ℂ := ∑ r, ∑ t, star (ψ r) * z k₀ r t * ψ t
  have hπzπ_c : π * z k₀ * π = c • π := by
    rw [hπ_eq]
    ext a b
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, c,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => by ring
  rw [hsandwich] at hπzπ_c
  have htr_c := congrArg Matrix.trace hπzπ_c
  rw [(hzk k₀ hk₀).trace, Matrix.trace_smul, hπ.isDensityMatrix.trace,
    smul_eq_mul, mul_one] at htr_c
  rw [hπzπ_c, ← htr_c, one_smul]

/-- For any subset `S` of density matrices, a pure state `π` belongs to `convexHull ℝ S` if and
only if `π ∈ S`. -/
theorem isPureState_mem_convexHull_iff {m : Type*} [Fintype m]
    {S : Set (Matrix m m ℂ)} (hS : ∀ σ ∈ S, σ.IsDensityMatrix)
    {π : Matrix m m ℂ} (hπ : IsPureState π) :
    π ∈ convexHull ℝ S ↔ π ∈ S := by
  refine ⟨fun hmem => ?_, fun hmem => subset_convexHull ℝ S hmem⟩
  rw [convexHull_eq] at hmem
  obtain ⟨ι, t, w, z, hw_nn, hsum_w, hz_mem, hcomb⟩ := hmem
  obtain ⟨k₀, hk₀_mem, hwk₀_pos⟩ : ∃ k₀ ∈ t, 0 < w k₀ := by
    by_contra hall
    push Not at hall
    have h0 : ∑ k ∈ t, w k = 0 :=
      Finset.sum_eq_zero fun k hk => le_antisymm (hall k hk) (hw_nn k hk)
    linarith
  have hcomb' : π = ∑ k ∈ t, w k • z k := by
    simpa [Finset.centerMass_eq_of_sum_1 _ _ hsum_w] using hcomb.symm
  have hzk₀ := eq_of_isPureState_eq_sum_smul hπ t hw_nn (fun k hk => hS (z k) (hz_mem k hk))
    hcomb' k₀ hk₀_mem hwk₀_pos
  exact hzk₀ ▸ hz_mem k₀ hk₀_mem

/-! ### General Convex Roof Extension over Pure Decompositions -/

/-- Set of ensemble-average values `\sum_j p_j f(\pi_j)` over all finite pure-state decompositions
`\sum_j p_j \pi_j = \rho` (indexed by `ℕ` to avoid universe bump; equivalent to arbitrary finite
index types). -/
def pureDecompositionValues {m : Type*} [Fintype m]
    (f : Matrix m m ℂ → ℝ) (ρ : Matrix m m ℂ) : Set ℝ :=
  {v : ℝ | ∃ (N : ℕ) (p : Fin N → ℝ) (π : Fin N → Matrix m m ℂ),
    (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧ (∀ j, IsPureState (π j)) ∧
      (∑ j, p j • π j = ρ) ∧ v = ∑ j, p j * f (π j)}

/-- Reindexing equivalence: any `Fintype`-indexed pure-state decomposition of `ρ` yields a value in
`pureDecompositionValues f ρ`. -/
theorem mem_pureDecompositionValues_of_fintype {m : Type*} [Fintype m]
    (f : Matrix m m ℂ → ℝ) {ρ : Matrix m m ℂ}
    {ι : Type*} [Fintype ι] (p : ι → ℝ) (π : ι → Matrix m m ℂ)
    (hp_nn : ∀ j, 0 ≤ p j) (hp_sum : ∑ j, p j = 1) (hπ : ∀ j, IsPureState (π j))
    (hcomb : ∑ j, p j • π j = ρ) :
    (∑ j, p j * f (π j)) ∈ pureDecompositionValues f ρ := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, p ∘ e, π ∘ e, fun j => hp_nn (e j), ?_, fun j => hπ (e j), ?_, ?_⟩
  · exact (Equiv.sum_comp e p).trans hp_sum
  · exact (Equiv.sum_comp e fun j => p j • π j).trans hcomb
  · exact (Equiv.sum_comp e fun j => p j * f (π j)).symm

/-- Convex roof extension `\mathrm{conv}(f|_{\mathrm{pure}})(\rho)` (Eq. (5c),
Eq. (10c)): infimum of `\sum_j p_j f(\pi_j)` over all pure decompositions
`\sum_j p_j \pi_j = \rho`. -/
def convexRoof {m : Type*} [Fintype m] (f : Matrix m m ℂ → ℝ) (ρ : Matrix m m ℂ) : ℝ :=
  sInf (pureDecompositionValues f ρ)

/-- Definitional expansion of `convexRoof`. -/
theorem convexRoof_def {m : Type*} [Fintype m] (f : Matrix m m ℂ → ℝ) (ρ : Matrix m m ℂ) :
    convexRoof f ρ = sInf (pureDecompositionValues f ρ) := rfl

/-- Upper bound on `convexRoof f ρ` from any finite pure-state decomposition of `ρ` (when `f ≥ 0`
on pure states). -/
theorem convexRoof_le_of_decomposition {m : Type*} [Fintype m]
    {f : Matrix m m ℂ → ℝ} (hf_nn : ∀ π, IsPureState π → 0 ≤ f π)
    {ρ : Matrix m m ℂ} {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (π : ι → Matrix m m ℂ)
    (hp_nn : ∀ j, 0 ≤ p j) (hp_sum : ∑ j, p j = 1) (hπ : ∀ j, IsPureState (π j))
    (hcomb : ∑ j, p j • π j = ρ) :
    convexRoof f ρ ≤ ∑ j, p j * f (π j) := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro v ⟨N, q, σ, hq_nn, _, hσ, _, rfl⟩
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hq_nn j) (hf_nn (σ j) (hσ j))
  · exact mem_pureDecompositionValues_of_fintype f p π hp_nn hp_sum hπ hcomb

/-- Carathéodory attainment for `convexRoof`: if `f` is continuous and nonnegative on
`PureStateSpace m`, then for every density matrix `ρ`, the infimum in `convexRoof f ρ` is a minimum
attained by a finite pure-state decomposition. -/
theorem exists_isLeast_convexRoof {m : Type*} [Fintype m]
    {f : Matrix m m ℂ → ℝ} (hf_cont : ContinuousOn f (PureStateSpace m))
    (hf_nn : ∀ π, IsPureState π → 0 ≤ f π)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    IsLeast (pureDecompositionValues f ρ) (convexRoof f ρ) ∧
      ∃ (N : ℕ) (p : Fin N → ℝ) (π : Fin N → Matrix m m ℂ),
        (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧ (∀ j, IsPureState (π j)) ∧
          (∑ j, p j • π j = ρ) ∧ convexRoof f ρ = ∑ j, p j * f (π j) := by
  classical
  let G : Set (Matrix m m ℂ × ℝ) := (fun π => (π, f π)) '' PureStateSpace m
  have hG_comp : IsCompact G :=
    (isCompact_pureStateSpace m).image_of_continuousOn
      (continuousOn_id.prodMk hf_cont)
  have hconvG_comp : IsCompact (convexHull ℝ G) := hG_comp.convexHull
  have hmem_iff (v : ℝ) : (ρ, v) ∈ convexHull ℝ G ↔ v ∈ pureDecompositionValues f ρ := by
    constructor
    · intro hmem
      rw [convexHull_eq] at hmem
      obtain ⟨ι, s, w, z, hw_nn, hsum_w, hz_G, hcomb⟩ := hmem
      have hcomb' : ∑ k ∈ s, w k • z k = (ρ, v) := by
        simpa [Finset.centerMass_eq_of_sum_1 _ _ hsum_w] using hcomb
      let π_sub : s → Matrix m m ℂ := fun k => Classical.choose (hz_G k.1 k.2)
      have hπ_spec (k : s) : π_sub k ∈ PureStateSpace m ∧ (π_sub k, f (π_sub k)) = z k.1 :=
        Classical.choose_spec (hz_G k.1 k.2)
      have hw_sum_sub : ∑ k : s, w k.1 = 1 := by
        simpa [Finset.sum_attach] using hsum_w
      have hρ_eq : ∑ k : s, w k.1 • π_sub k = ρ := by
        have hfst := congrArg Prod.fst hcomb'
        simp only [Prod.fst_sum, Prod.smul_fst] at hfst
        rw [← hfst, ← Finset.sum_attach s (fun k => w k • (z k).1)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← (hπ_spec k).2]
      have hv_eq : ∑ k : s, w k.1 * f (π_sub k) = v := by
        have hsnd := congrArg Prod.snd hcomb'
        simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul] at hsnd
        rw [← hsnd, ← Finset.sum_attach s (fun k => w k * (z k).2)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← (hπ_spec k).2]
      rw [← hv_eq]
      exact mem_pureDecompositionValues_of_fintype f (fun k : s => w k.1) π_sub
        (fun k => hw_nn k.1 k.2) hw_sum_sub (fun k => (hπ_spec k).1) hρ_eq
    · rintro ⟨N, p, π, hp_nn, hp_sum, hπ, hcomb, rfl⟩
      have hterm_G (j : Fin N) : (π j, f (π j)) ∈ G := ⟨π j, hπ j, rfl⟩
      have hsum_mem :=
        (convex_convexHull ℝ G).sum_mem (fun j (_ : j ∈ Finset.univ) => hp_nn j) hp_sum
          fun j _ => subset_convexHull ℝ G (hterm_G j)
      have hprod_eq :
          (∑ j : Fin N, p j • (π j, f (π j))) = (ρ, ∑ j : Fin N, p j * f (π j)) := by
        refine Prod.ext ?_ ?_
        · simpa only [Prod.fst_sum, Prod.smul_fst] using hcomb
        · simp [Prod.snd_sum, smul_eq_mul]
      rwa [hprod_eq] at hsum_mem
  have hval_eq : pureDecompositionValues f ρ = (fun v : ℝ => (ρ, v)) ⁻¹' convexHull ℝ G := by
    ext v; exact (hmem_iff v).symm
  have hval_closed : IsClosed (pureDecompositionValues f ρ) := by
    rw [hval_eq]
    exact hconvG_comp.isClosed.preimage (Continuous.prodMk_right ρ)
  obtain ⟨p₀, π₀, hp₀_nn, hp₀_sum, hπ₀, hρ₀⟩ := exists_spectral_pure_decomposition hρ
  have hval_ne : (pureDecompositionValues f ρ).Nonempty :=
    ⟨_, mem_pureDecompositionValues_of_fintype f p₀ π₀ hp₀_nn hp₀_sum hπ₀ hρ₀.symm⟩
  have hval_bdd : BddBelow (pureDecompositionValues f ρ) := by
    refine ⟨0, ?_⟩
    rintro v ⟨N, p, π, hp_nn, _, hπ, _, rfl⟩
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hp_nn j) (hf_nn (π j) (hπ j))
  have hmin_mem : convexRoof f ρ ∈ pureDecompositionValues f ρ :=
    hval_closed.csInf_mem hval_ne hval_bdd
  refine ⟨⟨hmin_mem, fun v hv => csInf_le hval_bdd hv⟩, ?_⟩
  obtain ⟨N, p, π, hp_nn, hp_sum, hπ, hcomb, heq⟩ := hmin_mem
  exact ⟨N, p, π, hp_nn, hp_sum, hπ, hcomb, heq⟩

/-- Nonnegativity of `convexRoof f ρ` on density matrices when `f ≥ 0` on pure states. -/
theorem convexRoof_nonneg {m : Type*} [Fintype m]
    {f : Matrix m m ℂ → ℝ} (hf_nn : ∀ π, IsPureState π → 0 ≤ f π)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    0 ≤ convexRoof f ρ := by
  obtain ⟨p₀, π₀, hp₀_nn, hp₀_sum, hπ₀, hρ₀⟩ := exists_spectral_pure_decomposition hρ
  refine le_csInf ⟨_, mem_pureDecompositionValues_of_fintype f p₀ π₀ hp₀_nn hp₀_sum hπ₀ hρ₀.symm⟩ ?_
  rintro v ⟨N, p, π, hp_nn, _, hπ, _, rfl⟩
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hp_nn j) (hf_nn (π j) (hπ j))

/-- On any pure state `π`, `convexRoof f π = f π` (Eq. (5b), Eq. (10b)):
every pure decomposition of an extreme point `π` is supported exclusively on `π`. -/
theorem convexRoof_eq_of_isPureState {m : Type*} [Fintype m]
    (f : Matrix m m ℂ → ℝ) {π : Matrix m m ℂ} (hπ : IsPureState π) :
    convexRoof f π = f π := by
  have hset : pureDecompositionValues f π = {f π} := by
    apply Set.Subset.antisymm
    · rintro v ⟨N, p, σ, hp_nn, hp_sum, hσ, hcomb, rfl⟩
      have hterm (j : Fin N) : p j * f (σ j) = p j * f π := by
        by_cases hpj : p j = 0
        · simp [hpj]
        · have hpos : 0 < p j := lt_of_le_of_ne (hp_nn j) (Ne.symm hpj)
          have hσj := eq_of_isPureState_eq_sum_smul hπ Finset.univ (fun k _ => hp_nn k)
            (fun k _ => (hσ k).isDensityMatrix) hcomb.symm j (Finset.mem_univ j) hpos
          rw [hσj]
      simp_rw [hterm, ← Finset.sum_mul, hp_sum, one_mul, Set.mem_singleton_iff]
    · intro v hv
      rw [Set.mem_singleton_iff] at hv
      subst hv
      refine ⟨1, fun _ => 1, fun _ => π, fun _ => zero_le_one, by simp, fun _ => hπ,
        by simp, by simp⟩
  rw [convexRoof_def, hset, csInf_singleton]

/-- Convexity of `convexRoof f` on the state space of density matrices. -/
theorem convexOn_convexRoof {m : Type*} [Fintype m]
    {f : Matrix m m ℂ → ℝ} (hf_cont : ContinuousOn f (PureStateSpace m))
    (hf_nn : ∀ π, IsPureState π → 0 ≤ f π) :
    ConvexOn ℝ {ρ : Matrix m m ℂ | ρ.IsDensityMatrix} (convexRoof f) := by
  refine ⟨Matrix.convex_setOf_isDensityMatrix, ?_⟩
  intro ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb hab
  obtain ⟨_, N₁, p₁, π₁, hp₁_nn, hp₁_sum, hπ₁, hcomb₁, heq₁⟩ :=
    exists_isLeast_convexRoof hf_cont hf_nn hρ₁
  obtain ⟨_, N₂, p₂, π₂, hp₂_nn, hp₂_sum, hπ₂, hcomb₂, heq₂⟩ :=
    exists_isLeast_convexRoof hf_cont hf_nn hρ₂
  let p : Fin N₁ ⊕ Fin N₂ → ℝ := Sum.elim (fun i => a * p₁ i) (fun j => b * p₂ j)
  let π : Fin N₁ ⊕ Fin N₂ → Matrix m m ℂ := Sum.elim π₁ π₂
  have hp_nn : ∀ k, 0 ≤ p k := by
    rintro (i | j)
    · exact mul_nonneg ha (hp₁_nn i)
    · exact mul_nonneg hb (hp₂_nn j)
  have hp_sum : ∑ k, p k = 1 := by
    simp [p, Fintype.sum_sum_type, ← Finset.mul_sum, hp₁_sum, hp₂_sum, hab]
  have hπ_pure : ∀ k, IsPureState (π k) := by
    rintro (i | j)
    · exact hπ₁ i
    · exact hπ₂ j
  have hcomb : ∑ k, p k • π k = a • ρ₁ + b • ρ₂ := by
    simp only [p, π, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    have h1 : (∑ x : Fin N₁, (a * p₁ x) • π₁ x) = a • ∑ x : Fin N₁, p₁ x • π₁ x := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun x _ => mul_smul a (p₁ x) (π₁ x)
    have h2 : (∑ x : Fin N₂, (b * p₂ x) • π₂ x) = b • ∑ x : Fin N₂, p₂ x • π₂ x := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun x _ => mul_smul b (p₂ x) (π₂ x)
    rw [h1, h2, hcomb₁, hcomb₂]
  have hle := convexRoof_le_of_decomposition hf_nn p π hp_nn hp_sum hπ_pure hcomb
  have hval :
      (∑ k, p k * f (π k)) = a * convexRoof f ρ₁ + b * convexRoof f ρ₂ := by
    simp only [p, π, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_assoc,
      ← Finset.mul_sum, ← heq₁, ← heq₂]
  simp only [smul_eq_mul]
  linarith

/-- Finite Jensen inequality for `convexRoof f`. -/
theorem convexRoof_sum_smul_le {m : Type*} [Fintype m]
    {f : Matrix m m ℂ → ℝ} (hf_cont : ContinuousOn f (PureStateSpace m))
    (hf_nn : ∀ π, IsPureState π → 0 ≤ f π)
    {ι : Type*} (s : Finset ι) {w : ι → ℝ} {ρ : ι → Matrix m m ℂ}
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (hρ : ∀ i ∈ s, (ρ i).IsDensityMatrix) :
    convexRoof f (∑ i ∈ s, w i • ρ i) ≤ ∑ i ∈ s, w i * convexRoof f (ρ i) :=
  (convexOn_convexRoof hf_cont hf_nn).map_sum_le hw_nn hw_sum hρ

/-- Faithfulness of `convexRoof f`: for continuous nonnegative `f` on `PureStateSpace m`,
`convexRoof f ρ = 0` if and only if `ρ` belongs to the convex hull of `{π ∈ PureStateSpace m |
f π = 0}`! -/
theorem convexRoof_eq_zero_iff_mem_convexHull {m : Type*} [Fintype m]
    {f : Matrix m m ℂ → ℝ} (hf_cont : ContinuousOn f (PureStateSpace m))
    (hf_nn : ∀ π, IsPureState π → 0 ≤ f π)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    convexRoof f ρ = 0 ↔ ρ ∈ convexHull ℝ {π : Matrix m m ℂ | IsPureState π ∧ f π = 0} := by
  classical
  constructor
  · intro hzero
    obtain ⟨_, N, p, π, hp_nn, hp_sum, hπ, hcomb, heq⟩ :=
      exists_isLeast_convexRoof hf_cont hf_nn hρ
    have hsum0 : ∑ j : Fin N, p j * f (π j) = 0 := heq.symm.trans hzero
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (hp_nn j) (hf_nn (π j) (hπ j))).mp hsum0
    let s : Finset (Fin N) := Finset.univ.filter fun j => 0 < p j
    have hs_sum : ∑ j ∈ s, p j = 1 := by
      rw [← hp_sum]
      refine Finset.sum_subset (Finset.subset_univ s) fun j _ hj => ?_
      rw [Finset.mem_filter] at hj
      push Not at hj
      exact le_antisymm (hj (Finset.mem_univ j)) (hp_nn j)
    have hs_comb : ∑ j ∈ s, p j • π j = ρ := by
      rw [← hcomb]
      refine Finset.sum_subset (Finset.subset_univ s) fun j _ hj => ?_
      rw [Finset.mem_filter] at hj
      push Not at hj
      have hp0 : p j = 0 := le_antisymm (hj (Finset.mem_univ j)) (hp_nn j)
      simp [hp0]
    rw [← hs_comb]
    refine (convex_convexHull ℝ _).sum_mem (fun j hj => (Finset.mem_filter.mp hj).2.le) hs_sum
      fun j hj => subset_convexHull ℝ _ ⟨hπ j, ?_⟩
    have hj_pos : 0 < p j := (Finset.mem_filter.mp hj).2
    exact (mul_eq_zero.mp (hterm0 j (Finset.mem_univ j))).resolve_left hj_pos.ne'
  · intro hmem
    rw [convexHull_eq] at hmem
    obtain ⟨ι, s, w, z, hw_nn, hsum_w, hz_mem, hcomb⟩ := hmem
    have hρ_eq : ∑ k ∈ s, w k • z k = ρ := by
      simpa [Finset.centerMass_eq_of_sum_1 _ _ hsum_w] using hcomb
    have hw_sub : ∑ k : s, w k.1 = 1 := by
      change ∑ k ∈ s.attach, w k.1 = 1
      rw [Finset.sum_attach]
      exact hsum_w
    have hcomb_sub : ∑ k : s, w k.1 • z k.1 = ρ := by
      change ∑ k ∈ s.attach, w k.1 • z k.1 = ρ
      rw [Finset.sum_attach s fun k => w k • z k]
      exact hρ_eq
    have hle := convexRoof_le_of_decomposition hf_nn (fun k : s => w k.1) (fun k : s => z k.1)
      (fun k => hw_nn k.1 k.2) hw_sub (fun k => (hz_mem k.1 k.2).1) hcomb_sub
    have hsum0 : ∑ k : s, w k.1 * f (z k.1) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [(hz_mem k.1 k.2).2, mul_zero]
    exact le_antisymm (hle.trans_eq hsum0) (convexRoof_nonneg hf_nn hρ)

/-- Pointwise monotonicity of `convexRoof`: if `0 ≤ f ≤ g` on `PureStateSpace m`, then
`convexRoof f ρ ≤ convexRoof g ρ` for every density matrix `ρ`. -/
theorem convexRoof_mono {m : Type*} [Fintype m]
    {f g : Matrix m m ℂ → ℝ}
    (hf_nn : ∀ π, IsPureState π → 0 ≤ f π)
    (hg_cont : ContinuousOn g (PureStateSpace m))
    (hfg : ∀ π, IsPureState π → f π ≤ g π)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    convexRoof f ρ ≤ convexRoof g ρ := by
  have hg_nn : ∀ π, IsPureState π → 0 ≤ g π := fun π hπ => (hf_nn π hπ).trans (hfg π hπ)
  obtain ⟨_, N, p, π, hp_nn, hp_sum, hπ, hcomb, heq⟩ :=
    exists_isLeast_convexRoof hg_cont hg_nn hρ
  calc convexRoof f ρ
      ≤ ∑ j : Fin N, p j * f (π j) :=
        convexRoof_le_of_decomposition hf_nn p π hp_nn hp_sum hπ hcomb
    _ ≤ ∑ j : Fin N, p j * g (π j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hfg (π j) (hπ j)) (hp_nn j)
    _ = convexRoof g ρ := heq.symm

/-! ### Level I `ξ`-Entanglement of Formation (Eq. (5b), Eq. (5c)) -/

/-- Continuity of `xiCorrelation α ξ` on `FullStateSpace α` (since `C_\xi(\rho) =
\sum_{X \in \xi} S(\rho_X) - S(\rho)` on density matrices). -/
theorem continuousOn_xiCorrelation {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξ : SetPart L) :
    ContinuousOn (xiCorrelation α ξ) (FullStateSpace α) := by
  let g : H_L α → ℝ := fun ρ =>
    (∑ X : ξ.parts, (subsystemMarginal α X.1 ρ).vonNeumannEntropy) - ρ.vonNeumannEntropy
  have hg_eq : Set.EqOn (xiCorrelation α ξ) g (FullStateSpace α) :=
    fun ρ hρ => xiCorrelation_eq_mutualInfo α ξ hρ
  refine ContinuousOn.congr ?_ hg_eq
  have hcont_S : ContinuousOn (Matrix.vonNeumannEntropy : H_L α → ℝ) (FullStateSpace α) :=
    continuousOn_vonNeumannEntropy.mono fun ρ hρ => hρ.isHermitian
  have hcont_marg (X : ξ.parts) :
      ContinuousOn (fun ρ : H_L α => (subsystemMarginal α X.1 ρ).vonNeumannEntropy)
        (FullStateSpace α) := by
    have hlin_cont : Continuous (subsystemMarginal α X.1) := by
      refine continuous_pi fun a => continuous_pi fun b => ?_
      have heq :
          (fun ρ : H_L α => subsystemMarginal α X.1 ρ a b) =
            fun ρ => ∑ τ : ∀ j : {j : L // j ∉ X.1}, α j.1,
              ρ ((subsystemSplit α X.1).symm (a, τ)) ((subsystemSplit α X.1).symm (b, τ)) :=
        funext fun ρ => subsystemMarginal_apply α X.1 ρ a b
      rw [heq]
      exact continuous_finsetSum _ fun τ _ =>
        continuous_id.matrix_elem ((subsystemSplit α X.1).symm (a, τ))
          ((subsystemSplit α X.1).symm (b, τ))
    exact continuousOn_vonNeumannEntropy.comp hlin_cont.continuousOn fun ρ hρ =>
      (isDensityMatrix_subsystemMarginal α X.1 hρ).isHermitian
  have hcont_sum :
      ContinuousOn (fun ρ : H_L α =>
        ∑ X : ξ.parts, (subsystemMarginal α X.1 ρ).vonNeumannEntropy) (FullStateSpace α) := by
    classical
    have hind : ∀ (t : Finset ξ.parts),
        ContinuousOn (fun ρ : H_L α =>
          ∑ X ∈ t, (subsystemMarginal α X.1 ρ).vonNeumannEntropy) (FullStateSpace α) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert a t ha ih =>
        have h : (fun ρ : H_L α =>
            ∑ X ∈ insert a t, (subsystemMarginal α X.1 ρ).vonNeumannEntropy) =
            fun ρ => (subsystemMarginal α a.1 ρ).vonNeumannEntropy +
              ∑ X ∈ t, (subsystemMarginal α X.1 ρ).vonNeumannEntropy :=
          funext fun ρ => Finset.sum_insert ha
        rw [h]; exact (hcont_marg a).add ih
    exact hind Finset.univ
  exact hcont_sum.sub hcont_S

/-- Level I `ξ`-entanglement of formation (Eq. (5c)):
`E_\xi(\rho) := \mathrm{conv}(C_\xi|_{\mathrm{pure}})(\rho)`. -/
def xiEntanglement {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξ : SetPart L) (ρ : H_L α) : ℝ :=
  convexRoof (xiCorrelation α ξ) ρ

/-- Definitional expansion of `xiEntanglement`. -/
theorem xiEntanglement_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξ : SetPart L) (ρ : H_L α) :
    xiEntanglement α ξ ρ = convexRoof (xiCorrelation α ξ) ρ := rfl

/-- Pure-state coincidence (Eq. (5b)): `E_\xi(\pi) = C_\xi(\pi)` for every pure state `π`.
-/
theorem xiEntanglement_eq_xiCorrelation_of_isPureState {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξ : SetPart L) {π : H_L α} (hπ : IsPureState π) :
    xiEntanglement α ξ π = xiCorrelation α ξ π :=
  convexRoof_eq_of_isPureState (xiCorrelation α ξ) hπ

/-- Pure-state marginal-entropy formula (Eq. (5b)):
`E_\xi(\pi) = \sum_{X \in \xi} S(\pi_X)` for every pure state `π`. -/
theorem xiEntanglement_pure_eq_sum {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξ : SetPart L) {π : H_L α} (hπ : IsPureState π) :
    xiEntanglement α ξ π = ∑ X : ξ.parts, (subsystemMarginal α X.1 π).vonNeumannEntropy := by
  rw [xiEntanglement_eq_xiCorrelation_of_isPureState α ξ hπ,
    xiCorrelation_eq_mutualInfo α ξ hπ.isDensityMatrix,
    (vonNeumannEntropy_eq_zero_iff_isPureState hπ.isDensityMatrix).mpr hπ, sub_zero]

/-- Nonnegativity of `C_\xi` on pure states (and all density matrices). -/
theorem xiCorrelation_nonneg {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (ξ : SetPart L) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    0 ≤ xiCorrelation α ξ ρ :=
  (xiRelEntEntanglement_le_xiCorrelation α ξ hρ).1.trans
    (xiRelEntEntanglement_le_xiCorrelation α ξ hρ).2

/-- Convexity of `E_\xi` on density matrices. -/
theorem convexOn_xiEntanglement {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (ξ : SetPart L) :
    ConvexOn ℝ (FullStateSpace α) (xiEntanglement α ξ) :=
  convexOn_convexRoof
    ((continuousOn_xiCorrelation α ξ).mono fun _ hπ => hπ.isDensityMatrix)
    fun _ hπ => xiCorrelation_nonneg α ξ hπ.isDensityMatrix

/-- Relative entropy of entanglement is bounded above by the convex-roof entanglement of formation:
`0 ≤ xiRelEntEntanglement α ξ ρ ≤ xiEntanglement α ξ ρ`. -/
theorem xiRelEntEntanglement_le_xiEntanglement {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (ξ : SetPart L) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    0 ≤ xiRelEntEntanglement α ξ ρ ∧ xiRelEntEntanglement α ξ ρ ≤ xiEntanglement α ξ ρ := by
  refine ⟨(xiRelEntEntanglement_le_xiCorrelation α ξ hρ).1, ?_⟩
  obtain ⟨_, N, p, π, hp_nn, hp_sum, hπ, hcomb, heq⟩ :=
    exists_isLeast_convexRoof
      ((continuousOn_xiCorrelation α ξ).mono fun _ h => h.isDensityMatrix)
      (fun _ h => xiCorrelation_nonneg α ξ h.isDensityMatrix) hρ
  rw [xiEntanglement_def, heq, ← hcomb]
  calc xiRelEntEntanglement α ξ (∑ j : Fin N, p j • π j)
      ≤ ∑ j : Fin N, p j * xiRelEntEntanglement α ξ (π j) :=
        (convexOn_xiRelEntEntanglement α ξ).map_sum_le (fun j _ => hp_nn j) hp_sum
          fun j _ => (hπ j).isDensityMatrix
    _ ≤ ∑ j : Fin N, p j * xiCorrelation α ξ (π j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (xiRelEntEntanglement_le_xiCorrelation α ξ (hπ j).isDensityMatrix).2 (hp_nn j)

/-- Pure states in `XiUncorrStateSet α ξ` are exactly the tensor products of pure states across
`X ∈ ξ.parts`, so `XiSepStateSet α ξ` equals the convex hull of pure `ξ`-uncorrelated states! -/
theorem xiSepStateSet_eq_convexHull_pure_uncorr {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)]
    (ξ : SetPart L) :
    XiSepStateSet α ξ = convexHull ℝ {π : H_L α | IsPureState π ∧ π ∈ XiUncorrStateSet α ξ} := by
  classical
  apply Set.Subset.antisymm
  · rw [xiSepStateSet_def]
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro ρ ⟨σs, hσs, rfl⟩
    choose pX πX hspecX using fun X : ξ.parts => exists_spectral_pure_decomposition (hσs X)
    let Idx := ∀ X : ξ.parts, ∀ i : X.1, α i.1
    let w : Idx → ℝ := fun f => ∏ X : ξ.parts, pX X (f X)
    let Z : Idx → H_L α := fun f => partitionTensor α ξ fun X => πX X (f X)
    have hw_nn (f : Idx) : 0 ≤ w f :=
      Finset.prod_nonneg fun X _ => (hspecX X).1 (f X)
    have hw_sum : ∑ f : Idx, w f = 1 := by
      dsimp only [w]
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun X _ => (hspecX X).2.1
    have hZ_pure_uncorr (f : Idx) : IsPureState (Z f) ∧ Z f ∈ XiUncorrStateSet α ξ := by
      have hdm : ∀ X : ξ.parts, (πX X (f X)).IsDensityMatrix :=
        fun X => ((hspecX X).2.2.1 (f X)).isDensityMatrix
      have hZ_dm : (Z f).IsDensityMatrix := isDensityMatrix_partitionTensor α ξ hdm
      have hent0 : (Z f).vonNeumannEntropy = 0 := by
        rw [vonNeumannEntropy_partitionTensor α ξ hdm]
        exact Finset.sum_eq_zero fun X _ =>
          (vonNeumannEntropy_eq_zero_iff_isPureState (hdm X)).mpr ((hspecX X).2.2.1 (f X))
      exact ⟨(vonNeumannEntropy_eq_zero_iff_isPureState hZ_dm).mp hent0,
        ⟨fun X => πX X (f X), hdm, rfl⟩⟩
    have hpt_eq : partitionTensor α ξ σs = ∑ f : Idx, w f • Z f := by
      ext a b
      simp only [partitionTensor_apply, Matrix.sum_apply, Matrix.smul_apply, Z, w,
        Complex.real_smul, Complex.ofReal_prod]
      have hfactor (X : ξ.parts) :
          σs X (fun i : X.1 => a i.1) (fun i : X.1 => b i.1) =
            ∑ u : (∀ i : X.1, α i.1),
              (pX X u : ℂ) * πX X u (fun i : X.1 => a i.1) (fun i : X.1 => b i.1) := by
        conv_lhs => rw [(hspecX X).2.2.2]
        simp [Matrix.sum_apply, Complex.real_smul]
      simp_rw [hfactor]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib]
    rw [hpt_eq]
    exact (convex_convexHull ℝ _).sum_mem (fun f _ => hw_nn f) hw_sum
      fun f _ => subset_convexHull ℝ _ (hZ_pure_uncorr f)
  · exact convexHull_mono fun _ h => h.2

/-- Faithfulness of Level I `ξ`-entanglement of formation (`E_\xi(\rho) = 0 ↔
\rho \in \mathcal{D}_{\xi\text{-sep}}`). -/
theorem xiEntanglement_eq_zero_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (ξ : SetPart L) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    xiEntanglement α ξ ρ = 0 ↔ ρ ∈ XiSepStateSet α ξ := by
  rw [xiEntanglement_def,
    convexRoof_eq_zero_iff_mem_convexHull
      ((continuousOn_xiCorrelation α ξ).mono fun _ h => h.isDensityMatrix)
      (fun _ h => xiCorrelation_nonneg α ξ h.isDensityMatrix) hρ,
    xiSepStateSet_eq_convexHull_pure_uncorr α ξ]
  have hset :
      {π : H_L α | IsPureState π ∧ xiCorrelation α ξ π = 0} =
        {π : H_L α | IsPureState π ∧ π ∈ XiUncorrStateSet α ξ} := by
    ext π
    exact and_congr_right fun hπ => xiCorrelation_eq_zero_iff α ξ hπ.isDensityMatrix
  rw [hset]

/-- Nonnegativity of `xiEntanglement α ξ ρ` on density matrices. -/
theorem xiEntanglement_nonneg {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (ξ : SetPart L) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    0 ≤ xiEntanglement α ξ ρ :=
  (xiRelEntEntanglement_le_xiEntanglement α ξ hρ).1.trans
    (xiRelEntEntanglement_le_xiEntanglement α ξ hρ).2

/-! ### Strong `ξ-LOCC` Monotonicity of `E_\xi` (Vidal / Bennett et al. Concavity Proof) -/

private lemma singlePartInstrument_pure_xiEntanglement_le {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (ξ : SetPart L) (X₀ : ξ.parts) {Ω : Type*} [Fintype Ω]
    (ℰ₀ : QuantumInstrument (∀ i : X₀.1, α i.1) Ω)
    {π : H_L α} (hπ : IsPureState π) :
    ∑ ω : Ω, (singlePartInstrument α ξ X₀ ℰ₀).prob ω π *
        xiEntanglement α ξ ((singlePartInstrument α ξ X₀ ℰ₀).postState ω π) ≤
      xiEntanglement α ξ π := by
  classical
  set ℰ := singlePartInstrument α ξ X₀ ℰ₀
  let mRest := ∀ j : {j : L // j ∉ X₀.1}, α j.1
  let eSplit := subsystemSplit α X₀.1
  let K₀ (ω : Ω) : ((∀ i : X₀.1, α i.1) × (∀ i : X₀.1, α i.1)) →
      CStarMatrix (∀ i : X₀.1, α i.1) (∀ i : X₀.1, α i.1) ℂ :=
    Classical.choose (ℰ₀.op ω).exists_kraus
  let L₀ (ω : Ω) (s : (∀ i : X₀.1, α i.1) × (∀ i : X₀.1, α i.1)) : H_X α X₀.1 :=
    (CStarMatrix.ofMatrix.symm (K₀ ω s))ᴴ
  let ePart := partitionPiEquiv α ξ
  let L_glob (ω : Ω) (s : (∀ i : X₀.1, α i.1) × (∀ i : X₀.1, α i.1)) : H_L α :=
    (Matrix.piKronecker fun X : ξ.parts => if h : X = X₀ then h ▸ L₀ ω s else 1).submatrix
      ePart ePart
  have happly_kraus (ω : Ω) :
      ℰ.apply ω π = ∑ s, L_glob ω s * π * (L_glob ω s)ᴴ :=
    singlePartCPMap_apply α ξ X₀ (ℰ₀.op ω) π
  have hL_split (ω : Ω) (s : (∀ i : X₀.1, α i.1) × (∀ i : X₀.1, α i.1)) :
      (L_glob ω s).submatrix eSplit.symm eSplit.symm =
        Matrix.kroneckerMap (· * ·) (L₀ ω s) (1 : Matrix mRest mRest ℂ) := by
    ext ⟨u₁, τ₁⟩ ⟨u₂, τ₂⟩
    simp only [submatrix_apply, L_glob, Matrix.piKronecker_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    have he_X₀ (u : ∀ i : X₀.1, α i.1) (τ : mRest) :
        ePart (eSplit.symm (u, τ)) X₀ = u := by
      ext ⟨i, hi⟩
      change eSplit.symm (u, τ) i = u ⟨i, hi⟩
      exact subsystemSplit_symm_apply_mem α X₀.1 u τ hi
    have he_ne {X : ξ.parts} (hX : X ≠ X₀) (u : ∀ i : X₀.1, α i.1) (τ : mRest) (i : X.1) :
        ePart (eSplit.symm (u, τ)) X i =
          τ ⟨i.1, fun hi₀ => hX (Subtype.ext (ξ.eq_of_mem_parts X.2 X₀.2 i.2 hi₀))⟩ := by
      have hi_not : i.1 ∉ X₀.1 := fun hi₀ => hX (Subtype.ext (ξ.eq_of_mem_parts X.2 X₀.2 i.2 hi₀))
      exact subsystemSplit_symm_apply_notMem α X₀.1 u τ hi_not
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ X₀)]
    simp only [↓reduceDIte, he_X₀]
    by_cases hτ : τ₁ = τ₂
    · subst hτ
      simp only [↓reduceIte, mul_one]
      have hrest1 :
          (∏ x ∈ Finset.univ.erase X₀,
              (if h : x = X₀ then h ▸ L₀ ω s else (1 : H_X α x.1))
                (ePart (eSplit.symm (u₁, τ₁)) x) (ePart (eSplit.symm (u₂, τ₁)) x)) = 1 := by
        refine Finset.prod_eq_one fun X hX => ?_
        have hne : X ≠ X₀ := (Finset.mem_erase.mp hX).1
        rw [dite_eq_right_iff.mpr fun h => absurd h hne]
        have heq_arg : ePart (eSplit.symm (u₁, τ₁)) X = ePart (eSplit.symm (u₂, τ₁)) X :=
          funext fun i => (he_ne hne u₁ τ₁ i).trans (he_ne hne u₂ τ₁ i).symm
        rw [heq_arg, Matrix.one_apply_eq]
      rw [hrest1, mul_one]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hτ, mul_zero]
      obtain ⟨⟨k, hk_not⟩, hk_ne⟩ := Function.ne_iff.mp hτ
      let Xk : ξ.parts := ⟨ξ.part k, ξ.part_mem.2 (Finset.mem_univ k)⟩
      have hXk_ne : Xk ≠ X₀ := fun heq => hk_not (heq ▸ ξ.mem_part_self.2 (Finset.mem_univ k))
      have harg_ne : ePart (eSplit.symm (u₁, τ₁)) Xk ≠ ePart (eSplit.symm (u₂, τ₂)) Xk := by
        intro heq
        have hk_mem : k ∈ Xk.1 := ξ.mem_part_self.2 (Finset.mem_univ k)
        have h1 := congrFun heq ⟨k, hk_mem⟩
        rw [he_ne hXk_ne u₁ τ₁ ⟨k, hk_mem⟩, he_ne hXk_ne u₂ τ₂ ⟨k, hk_mem⟩] at h1
        exact hk_ne h1
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hXk_ne, Finset.mem_univ Xk⟩)]
      · ring
      · rw [dite_eq_right_iff.mpr fun h => absurd h hXk_ne, Matrix.one_apply_ne harg_ne]
  obtain ⟨ψ, hψ_norm, hπ_vec⟩ := (isPureState_iff_exists_vec π).mp hπ
  let φ (ω : Ω) (s : (∀ i : X₀.1, α i.1) × (∀ i : X₀.1, α i.1)) : (∀ i : L, α i) → ℂ :=
    (L_glob ω s).mulVec ψ
  let q (ω : Ω) (s : (∀ i : X₀.1, α i.1) × (∀ i : X₀.1, α i.1)) : ℝ := ∑ x, ‖φ ω s x‖ ^ 2
  have hM_outer (ω : Ω) (s : (∀ i : X₀.1, α i.1) × (∀ i : X₀.1, α i.1)) :
      L_glob ω s * π * (L_glob ω s)ᴴ = Matrix.of fun a b => φ ω s a * star (φ ω s b) := by
    rw [hπ_vec]
    ext a b
    simp only [Matrix.mul_apply, Matrix.of_apply, conjTranspose_apply, φ, Matrix.mulVec,
      dotProduct, Finset.sum_mul, Finset.mul_sum, star_sum, star_mul']
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    ring
  have hq_nn (ω : Ω) (s : (∀ i : X₀.1, α i.1) × (∀ i : X₀.1, α i.1)) : 0 ≤ q ω s :=
    Finset.sum_nonneg fun x _ => sq_nonneg _
  have hM_tr (ω : Ω) (s : (∀ i : X₀.1, α i.1) × (∀ i : X₀.1, α i.1)) :
      RCLike.re (L_glob ω s * π * (L_glob ω s)ᴴ).trace = q ω s := by
    rw [hM_outer]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact Complex.ofReal_re _
  let π_sub (ω : Ω) (s : (∀ i : X₀.1, α i.1) × (∀ i : X₀.1, α i.1)) : H_L α :=
    if q ω s = 0 then π else (q ω s)⁻¹ • (L_glob ω s * π * (L_glob ω s)ᴴ)
  have hπ_sub_pure (ω : Ω) (s : (∀ i : X₀.1, α i.1) × (∀ i : X₀.1, α i.1)) :
      IsPureState (π_sub ω s) ∧ L_glob ω s * π * (L_glob ω s)ᴴ = q ω s • π_sub ω s := by
    dsimp only [π_sub]
    by_cases hq0 : q ω s = 0
    · rw [ite_eq_left_iff.mpr fun h => absurd hq0 h, hq0, zero_smul]
      refine ⟨hπ, ?_⟩
      have hφ0 (x : ∀ i : L, α i) : φ ω s x = 0 := by
        have hx0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => sq_nonneg ‖φ ω s y‖).mp hq0 x
          (Finset.mem_univ x)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx0)
      rw [hM_outer]
      ext a b; simp [hφ0]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hq0]
      have hq_pos : 0 < q ω s := lt_of_le_of_ne (hq_nn ω s) (Ne.symm hq0)
      refine ⟨?_, by rw [smul_smul, mul_inv_cancel₀ hq0, one_smul]⟩
      rw [isPureState_iff_exists_vec]
      let c : ℝ := (Real.sqrt (q ω s))⁻¹
      refine ⟨fun x => (c : ℂ) * φ ω s x, ?_, ?_⟩
      · have hterm (x : ∀ i : L, α i) :
            ‖(c : ℂ) * φ ω s x‖ ^ 2 = (q ω s)⁻¹ * ‖φ ω s x‖ ^ 2 := by
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
            mul_pow, inv_pow, Real.sq_sqrt hq_pos.le]
        simp_rw [hterm, ← Finset.mul_sum]
        exact inv_mul_cancel₀ hq0
      · rw [hM_outer]
        ext a b
        simp only [Matrix.smul_apply, Matrix.of_apply, Complex.real_smul, star_mul',
          Complex.star_def, Complex.conj_ofReal]
        have hc2 : (c : ℂ) * (c : ℂ) = (((q ω s)⁻¹ : ℝ) : ℂ) := by
          norm_cast
          dsimp only [c]
          rw [← mul_inv, Real.mul_self_sqrt hq_pos.le]
        calc (((q ω s)⁻¹ : ℝ) : ℂ) * (φ ω s a * (starRingEnd ℂ) (φ ω s b))
            = ((c : ℂ) * (c : ℂ)) * (φ ω s a * (starRingEnd ℂ) (φ ω s b)) := by rw [← hc2]
          _ = (c : ℂ) * φ ω s a * ((c : ℂ) * (starRingEnd ℂ) (φ ω s b)) := by ring
  have hprob_sum_q (ω : Ω) : ℰ.prob ω π = ∑ s, q ω s := by
    rw [QuantumInstrument.prob_def, happly_kraus ω, Matrix.trace_sum, map_sum]
    exact Finset.sum_congr rfl fun s _ => hM_tr ω s
  have hsum_all_q : ∑ ω : Ω, ∑ s, q ω s = 1 := by
    simp_rw [← hprob_sum_q]
    exact (ℰ.prob_nonneg_and_sum_eq_one hπ.isDensityMatrix).2
  have hstep1 :
      ∑ ω : Ω, ℰ.prob ω π * xiEntanglement α ξ (ℰ.postState ω π) ≤
        ∑ ω : Ω, ∑ s, q ω s * xiEntanglement α ξ (π_sub ω s) := by
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases hp0 : ℰ.prob ω π = 0
    · have hq_all0 : ∀ s, q ω s = 0 := fun s =>
        (Finset.sum_eq_zero_iff_of_nonneg fun t _ => hq_nn ω t).mp
          ((hprob_sum_q ω).symm.trans hp0) s (Finset.mem_univ s)
      simp [hp0, hq_all0]
    · have hp_pos : 0 < ℰ.prob ω π :=
        lt_of_le_of_ne ((ℰ.prob_nonneg_and_sum_eq_one hπ.isDensityMatrix).1 ω) (Ne.symm hp0)
      let w := fun s => (ℰ.prob ω π)⁻¹ * q ω s
      have hw_nn (s : _) : 0 ≤ w s :=
        mul_nonneg (inv_nonneg.mpr hp_pos.le) (hq_nn ω s)
      have hw_sum : ∑ s, w s = 1 := by
        dsimp only [w]
        rw [← Finset.mul_sum, ← hprob_sum_q ω, inv_mul_cancel₀ hp0]
      have hpost_eq : ℰ.postState ω π = ∑ s, w s • π_sub ω s := by
        rw [QuantumInstrument.postState_def, ite_eq_right_iff.mpr fun h => absurd h hp0,
          happly_kraus ω, Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [(hπ_sub_pure ω s).2, smul_smul]
      have hjensen := (convexOn_xiEntanglement α ξ).map_sum_le
        (t := Finset.univ) (w := w) (p := π_sub ω)
        (fun s _ => hw_nn s) hw_sum (fun s _ => (hπ_sub_pure ω s).1.isDensityMatrix)
      rw [← hpost_eq] at hjensen
      have hmul := mul_le_mul_of_nonneg_left hjensen hp_pos.le
      refine hmul.trans_eq ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [w]
      rw [smul_eq_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hp0, one_mul]
  have hpart_bound (X : ξ.parts) :
      (∑ ω : Ω, ∑ s,
          q ω s * (subsystemMarginal α X.1 (π_sub ω s)).vonNeumannEntropy) ≤
        (subsystemMarginal α X.1 π).vonNeumannEntropy := by
    have hcomp_L₀ : ∑ ω : Ω, ∑ s, (L₀ ω s)ᴴ * L₀ ω s = 1 := by
      ext u v
      have htr_eq (Y : H_X α X₀.1) :
          ((∑ ω : Ω, ∑ s, (L₀ ω s)ᴴ * L₀ ω s) * Y).trace = Y.trace := by
        have hY (ω : Ω) :
            ℰ₀.apply ω Y = ∑ s, L₀ ω s * Y * (L₀ ω s)ᴴ := by
          have hspec := Classical.choose_spec (ℰ₀.op ω).exists_kraus (CStarMatrix.ofMatrix Y)
          have happ := congrArg CStarMatrix.ofMatrix.symm hspec
          rw [QuantumInstrument.apply_def, happ]
          ext a b
          simp only [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.sum_apply, Matrix.sum_apply,
            L₀, K₀, conjTranspose_conjTranspose, Matrix.mul_apply, conjTranspose_apply,
            CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply]
          rfl
        rw [Finset.sum_mul, Matrix.trace_sum]
        have h1 :
            (∑ ω : Ω, ((∑ s, (L₀ ω s)ᴴ * L₀ ω s) * Y).trace) =
              ∑ ω : Ω, (ℰ₀.apply ω Y).trace := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [Finset.sum_mul, Matrix.trace_sum, hY ω, Matrix.trace_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Matrix.trace_mul_cycle (L₀ ω s) Y (L₀ ω s)ᴴ, Matrix.mul_assoc]
        rw [h1, ← Matrix.trace_sum]
        exact ℰ₀.tracePreserving_sum Y
      have hs := htr_eq (Matrix.single v u 1)
      have htr_single (M : H_X α X₀.1) : (M * Matrix.single v u 1).trace = M u v := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single u]
        · rw [Finset.sum_eq_single v]
          · simp
          · intro k _ hk; simp [Ne.symm hk]
          · simp
        · intro r _ hr; exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hr]
        · simp
      have h1_single : (Matrix.single v u (1 : ℂ)).trace = (1 : H_X α X₀.1) u v := by
        rw [← Matrix.one_mul (Matrix.single v u (1 : ℂ))]
        exact htr_single 1
      rwa [htr_single, h1_single] at hs
    let compMarg (A : H_L α) : Matrix mRest mRest ℂ :=
      Matrix.partialTraceLeft (A.submatrix eSplit.symm eSplit.symm)
    have hcompMarg_sum :
        (∑ p : Ω × ((∀ i : X₀.1, α i.1) × (∀ i : X₀.1, α i.1)),
            q p.1 p.2 • compMarg (π_sub p.1 p.2)) = compMarg π := by
      have hterm_eq (p : Ω × ((∀ i : X₀.1, α i.1) × (∀ i : X₀.1, α i.1))) :
          q p.1 p.2 • compMarg (π_sub p.1 p.2) =
            compMarg (L_glob p.1 p.2 * π * (L_glob p.1 p.2)ᴴ) := by
        ext τ₁ τ₂
        simp only [compMarg, Matrix.smul_apply, partialTraceLeft_apply, submatrix_apply,
          Complex.real_smul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        have h := congr_fun₂ (hπ_sub_pure p.1 p.2).2 (eSplit.symm (u, τ₁)) (eSplit.symm (u, τ₂))
        simpa [Matrix.smul_apply, Complex.real_smul] using h.symm
      simp_rw [hterm_eq]
      let π_sp : Matrix ((∀ i : X₀.1, α i.1) × mRest) ((∀ i : X₀.1, α i.1) × mRest) ℂ :=
        π.submatrix eSplit.symm eSplit.symm
      have hmul_sp (ω : Ω) (s : (∀ i : X₀.1, α i.1) × (∀ i : X₀.1, α i.1)) :
          (L_glob ω s * π * (L_glob ω s)ᴴ).submatrix eSplit.symm eSplit.symm =
            Matrix.kroneckerMap (· * ·) (L₀ ω s) (1 : Matrix mRest mRest ℂ) * π_sp *
              (Matrix.kroneckerMap (· * ·) (L₀ ω s) (1 : Matrix mRest mRest ℂ))ᴴ := by
        have h1 :
            (L_glob ω s * π * (L_glob ω s)ᴴ).submatrix eSplit.symm eSplit.symm =
              (L_glob ω s).submatrix eSplit.symm eSplit.symm * π_sp *
                ((L_glob ω s).submatrix eSplit.symm eSplit.symm)ᴴ := by
          have hct :
              ((L_glob ω s)ᴴ).submatrix eSplit.symm eSplit.symm =
                ((L_glob ω s).submatrix eSplit.symm eSplit.symm)ᴴ := by
            ext p q; rfl
          rw [← submatrix_mul_equiv (L_glob ω s * π) (L_glob ω s)ᴴ eSplit.symm eSplit.symm
            eSplit.symm, ← submatrix_mul_equiv (L_glob ω s) π eSplit.symm eSplit.symm eSplit.symm,
            hct]
        rw [h1, hL_split ω s]
      ext τ₁ τ₂
      simp only [Matrix.sum_apply, compMarg]
      simp_rw [hmul_sp]
      simp only [partialTraceLeft_apply]
      have kron_entry (Lmat : H_X α X₀.1) (u : ∀ i : X₀.1, α i.1) :
          ((Matrix.kroneckerMap (· * ·) Lmat (1 : Matrix mRest mRest ℂ) * π_sp *
              (Matrix.kroneckerMap (· * ·) Lmat (1 : Matrix mRest mRest ℂ))ᴴ) (u, τ₁) (u, τ₂)) =
            ∑ v₁ : (∀ i : X₀.1, α i.1), ∑ v₂ : (∀ i : X₀.1, α i.1),
              (star (Lmat u v₂) * Lmat u v₁) * π_sp (v₁, τ₁) (v₂, τ₂) := by
        simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply]
        -- Outer sum is over `(v₂, σ₂)` (`Fintype.sum_prod_type`), inner sum is over `(v₁, σ₁)`!
        rw [Fintype.sum_prod_type]
        have houter :
            (∑ v₂ : (∀ i : X₀.1, α i.1), ∑ σ₂ : mRest,
                (∑ r : (∀ i : X₀.1, α i.1) × mRest,
                  (Lmat u r.1 * if τ₁ = r.2 then 1 else 0) * π_sp r (v₂, σ₂)) *
                star (Lmat u v₂ * if τ₂ = σ₂ then 1 else 0)) =
              ∑ v₂ : (∀ i : X₀.1, α i.1), ∑ v₁ : (∀ i : X₀.1, α i.1),
                (star (Lmat u v₂) * Lmat u v₁) * π_sp (v₁, τ₁) (v₂, τ₂) := by
          refine Finset.sum_congr rfl fun v₂ _ => ?_
          rw [Finset.sum_eq_single τ₂]
          · simp only [↓reduceIte, mul_one]
            rw [Fintype.sum_prod_type, Finset.sum_mul]
            refine Finset.sum_congr rfl fun v₁ _ => ?_
            rw [Finset.sum_mul, Finset.sum_eq_single τ₁]
            · simp only [↓reduceIte, mul_one]
              ring
            · intro σ₁ _ hne; simp [Ne.symm hne]
            · simp
          · intro σ₂ _ hne; simp [Ne.symm hne]
          · simp
        rw [houter, Finset.sum_comm]
      simp_rw [kron_entry]
      rw [Fintype.sum_prod_type]
      have hswap' :
          (∑ ω : Ω, ∑ s, ∑ u, ∑ v₁, ∑ v₂,
              star (L₀ ω s u v₂) * L₀ ω s u v₁ * π_sp (v₁, τ₁) (v₂, τ₂)) =
            ∑ v₁, ∑ v₂,
              ((∑ ω : Ω, ∑ s, (L₀ ω s)ᴴ * L₀ ω s) v₂ v₁) *
                π_sp (v₁, τ₁) (v₂, τ₂) := by
        calc (∑ ω : Ω, ∑ s, ∑ u, ∑ v₁, ∑ v₂,
              star (L₀ ω s u v₂) * L₀ ω s u v₁ * π_sp (v₁, τ₁) (v₂, τ₂))
            = ∑ ω : Ω, ∑ s, ∑ v₁, ∑ v₂, ∑ u,
                star (L₀ ω s u v₂) * L₀ ω s u v₁ * π_sp (v₁, τ₁) (v₂, τ₂) := by
              refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_comm
          _ = ∑ ω : Ω, ∑ v₁, ∑ v₂, ∑ s, ∑ u,
                star (L₀ ω s u v₂) * L₀ ω s u v₁ * π_sp (v₁, τ₁) (v₂, τ₂) := by
              refine Finset.sum_congr rfl fun ω _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_comm
          _ = ∑ v₁, ∑ v₂, ∑ ω : Ω, ∑ s, ∑ u,
                star (L₀ ω s u v₂) * L₀ ω s u v₁ * π_sp (v₁, τ₁) (v₂, τ₂) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_comm
          _ = ∑ v₁, ∑ v₂,
                ((∑ ω : Ω, ∑ s, (L₀ ω s)ᴴ * L₀ ω s) v₂ v₁) *
                  π_sp (v₁, τ₁) (v₂, τ₂) := by
              refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun v₂ _ => ?_
              simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
      rw [hswap', hcomp_L₀]
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul]
      refine Finset.sum_congr rfl fun v₁ _ => ?_
      rw [Finset.sum_eq_single v₁]
      · simp [π_sp]
      · intro v₂ _ hne; simp [hne]
      · simp
    by_cases hX : X = X₀
    · subst hX
      have hschmidt {σ : H_L α} (hσ : IsPureState σ) :
          (subsystemMarginal α X.1 σ).vonNeumannEntropy = (compMarg σ).vonNeumannEntropy := by
        have hσ_sp : IsPureState (σ.submatrix eSplit.symm eSplit.symm) := by
          refine ⟨(isDensityMatrix_submatrix_equiv eSplit.symm).mpr hσ.isDensityMatrix, ?_⟩
          have hmul := submatrix_mul_equiv σ σ eSplit.symm eSplit.symm eSplit.symm
          rw [hmul, hσ.mul_self]
        exact vonNeumannEntropy_partialTraceRight_eq_partialTraceLeft_of_isPureState hσ_sp
      simp_rw [hschmidt (hπ_sub_pure _ _).1, hschmidt hπ, ← Fintype.sum_prod_type']
      have hsum_q_prod :
          ∑ p : Ω × ((∀ i : X.1, α i.1) × (∀ i : X.1, α i.1)), q p.1 p.2 = 1 := by
        rwa [Fintype.sum_prod_type]
      have hconc := Matrix.sum_mul_vonNeumannEntropy_le Finset.univ
        (fun p _ => hq_nn p.1 p.2) hsum_q_prod
        fun p _ => Matrix.PosSemidef.partialTraceLeft
          (((isDensityMatrix_submatrix_equiv eSplit.symm).mpr
            (hπ_sub_pure p.1 p.2).1.isDensityMatrix).posSemidef)
      rwa [hcompMarg_sum] at hconc
    · have hX_val_ne : X.1 ≠ X₀.1 := fun heq => hX (Subtype.ext heq)
      have hdisj : Disjoint X.1 X₀.1 := ξ.disjoint X.2 X₀.2 hX_val_ne
      let eRest : mRest ≃ (∀ i : X.1, α i.1) × (∀ j : {j : L // j ∉ X₀.1 ∧ j ∉ X.1}, α j.1) :=
        { toFun := fun τ => (fun i => τ ⟨i.1, Finset.disjoint_left.mp hdisj i.2⟩,
            fun j => τ ⟨j.1, j.2.1⟩)
          invFun := fun p j =>
            if hjX : j.1 ∈ X.1 then p.1 ⟨j.1, hjX⟩ else p.2 ⟨j.1, ⟨j.2, hjX⟩⟩
          left_inv := fun τ => funext fun ⟨j, hj⟩ => by
            by_cases hjX : j ∈ X.1 <;> simp [hjX]
          right_inv := fun ⟨a, b⟩ => Prod.ext
            (funext fun ⟨i, hi⟩ => by simp [hi])
            (funext fun ⟨j, hj⟩ => by simp [hj.2]) }
      have hmarg_from_comp (A : H_L α) :
          subsystemMarginal α X.1 A =
            Matrix.partialTraceRight ((compMarg A).submatrix eRest.symm eRest.symm) := by
        ext a b
        simp only [subsystemMarginal_apply, partialTraceRight_apply, submatrix_apply, compMarg,
          partialTraceLeft_apply]
        let eOut : (∀ j : {j : L // j ∉ X.1}, α j.1) ≃
            (∀ j : {j : L // j ∉ X₀.1 ∧ j ∉ X.1}, α j.1) × (∀ i : X₀.1, α i.1) :=
          { toFun := fun η =>
              (fun j => η ⟨j.1, j.2.2⟩,
               fun i => η ⟨i.1, Finset.disjoint_right.mp hdisj i.2⟩)
            invFun := fun p j =>
              if hj₀ : j.1 ∈ X₀.1 then p.2 ⟨j.1, hj₀⟩ else p.1 ⟨j.1, ⟨hj₀, j.2⟩⟩
            left_inv := fun η => funext fun ⟨j, hj⟩ => by
              by_cases hj₀ : j ∈ X₀.1 <;> simp [hj₀]
            right_inv := fun ⟨w, u⟩ => Prod.ext
              (funext fun ⟨j, hj⟩ => by simp [hj.1])
              (funext fun ⟨i, hi⟩ => by simp [hi]) }
        rw [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv eOut _ _ fun η => ?_
        have halign (c : ∀ i : X.1, α i.1) :
            (subsystemSplit α X.1).symm (c, η) =
              eSplit.symm ((eOut η).2, eRest.symm (c, (eOut η).1)) := by
          funext k
          by_cases hkX : k ∈ X.1
          · have hk₀ : k ∉ X₀.1 := Finset.disjoint_left.mp hdisj hkX
            rw [subsystemSplit_symm_apply_mem α X.1 c η hkX,
              subsystemSplit_symm_apply_notMem α X₀.1 _ _ hk₀]
            simp [eRest, hkX]
          · rw [subsystemSplit_symm_apply_notMem α X.1 c η hkX]
            by_cases hk₀ : k ∈ X₀.1
            · rw [subsystemSplit_symm_apply_mem α X₀.1 _ _ hk₀]
              rfl
            · rw [subsystemSplit_symm_apply_notMem α X₀.1 _ _ hk₀]
              simp [eRest, eOut, hkX]
        rw [halign a, halign b]
      have hmarg_sum :
          (∑ p : Ω × ((∀ i : X₀.1, α i.1) × (∀ i : X₀.1, α i.1)),
              q p.1 p.2 • subsystemMarginal α X.1 (π_sub p.1 p.2)) =
            subsystemMarginal α X.1 π := by
        simp_rw [hmarg_from_comp]
        rw [← hcompMarg_sum]
        ext a b
        simp only [Matrix.sum_apply, partialTraceRight_apply, submatrix_apply, Matrix.smul_apply,
          Complex.real_smul, Finset.mul_sum]
        rw [Finset.sum_comm]
      rw [← Fintype.sum_prod_type']
      have hsum_q_prod :
          ∑ p : Ω × ((∀ i : X₀.1, α i.1) × (∀ i : X₀.1, α i.1)), q p.1 p.2 = 1 := by
        rwa [Fintype.sum_prod_type]
      have hconc := Matrix.sum_mul_vonNeumannEntropy_le Finset.univ
        (fun p _ => hq_nn p.1 p.2) hsum_q_prod
        fun p _ => (isDensityMatrix_subsystemMarginal α X.1
          (hπ_sub_pure p.1 p.2).1.isDensityMatrix).posSemidef
      rwa [hmarg_sum] at hconc
  refine hstep1.trans ?_
  simp_rw [xiEntanglement_pure_eq_sum α ξ (hπ_sub_pure _ _).1,
    xiEntanglement_pure_eq_sum α ξ hπ, Finset.mul_sum]
  have hcomm :
      (∑ ω : Ω, ∑ s, ∑ X : ξ.parts,
          q ω s * (subsystemMarginal α X.1 (π_sub ω s)).vonNeumannEntropy) =
        ∑ X : ξ.parts, ∑ ω : Ω, ∑ s,
          q ω s * (subsystemMarginal α X.1 (π_sub ω s)).vonNeumannEntropy := by
    calc (∑ ω : Ω, ∑ s, ∑ X : ξ.parts,
            q ω s * (subsystemMarginal α X.1 (π_sub ω s)).vonNeumannEntropy)
        = ∑ ω : Ω, ∑ X : ξ.parts, ∑ s,
            q ω s * (subsystemMarginal α X.1 (π_sub ω s)).vonNeumannEntropy :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ X : ξ.parts, ∑ ω : Ω, ∑ s,
            q ω s * (subsystemMarginal α X.1 (π_sub ω s)).vonNeumannEntropy := Finset.sum_comm
  rw [hcomm]
  exact Finset.sum_le_sum fun X _ => hpart_bound X

/-- **Strong monotonicity of `ξ`-entanglement of formation under selective `ξ-LOCC` instruments**:
`\sum_\omega p_\omega(\rho) E_\xi(\rho_\omega) \le E_\xi(\rho)` for every `ξ-LOCC` instrument `ℰ`
and density matrix `ρ`. -/
theorem xiEntanglement_strong_monotonicity {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (ξ : SetPart L) {Ω : Type} [Fintype Ω]
    {ℰ : QuantumInstrument (∀ i : L, α i) Ω} (hℰ : IsXiLOCCInstrument α ξ ℰ) :
    ∀ {ρ : H_L α}, ρ.IsDensityMatrix →
      ∑ ω : Ω, ℰ.prob ω ρ * xiEntanglement α ξ (ℰ.postState ω ρ) ≤ xiEntanglement α ξ ρ := by
  classical
  induction hℰ with
  | trivial =>
    intro ρ hρ
    have hprob : (QuantumInstrument.trivial (∀ i : L, α i)).prob () ρ = 1 := by
      rw [QuantumInstrument.prob_def, QuantumInstrument.trivial_apply, hρ.re_trace]
    rw [Fintype.sum_unique, PUnit.default_eq_unit, hprob, one_mul,
      QuantumInstrument.postState_def, hprob]
    simp [QuantumInstrument.trivial_apply]
  | @single_part X₀ Ω₀ _ ℰ₀ =>
    intro ρ hρ
    set ℰ' := singlePartInstrument α ξ X₀ ℰ₀
    obtain ⟨_, N, p, π, hp_nn, hp_sum, hπ, hcomb, heq⟩ :=
      exists_isLeast_convexRoof
        ((continuousOn_xiCorrelation α ξ).mono fun _ h => h.isDensityMatrix)
        (fun _ h => xiCorrelation_nonneg α ξ h.isDensityMatrix) hρ
    have hlin_apply (ω : Ω₀) : ℰ'.apply ω ρ = ∑ j : Fin N, p j • ℰ'.apply ω (π j) := by
      rw [← hcomb]
      have hmap_sum :
          ∀ (t : Finset (Fin N)),
            ℰ'.apply ω (∑ j ∈ t, p j • π j) = ∑ j ∈ t, p j • ℰ'.apply ω (π j) := by
        intro t
        induction t using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty, QuantumInstrument.apply_def]
          have h0 : CStarMatrix.ofMatrix (0 : H_L α) = 0 := rfl
          rw [h0, map_zero]; rfl
        | @insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
          simp only [QuantumInstrument.apply_def]
          have hadd :
              CStarMatrix.ofMatrix (p a • π a + ∑ j ∈ t, p j • π j) =
                (p a : ℂ) • CStarMatrix.ofMatrix (π a) +
                  CStarMatrix.ofMatrix (∑ j ∈ t, p j • π j) := by
            ext i k; simp [Complex.real_smul]
          rw [hadd, map_add, map_smul _ (p a : ℂ)]
          ext i k
          simp only [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.add_apply,
            CStarMatrix.smul_apply, Matrix.add_apply, Matrix.smul_apply]
          change (p a : ℂ) * ((ℰ'.op ω) (CStarMatrix.ofMatrix (π a))) i k + _ =
            (p a • ((ℰ'.op ω) (CStarMatrix.ofMatrix (π a))) i k) + _
          rw [Complex.real_smul]
      exact hmap_sum Finset.univ
    have hprob_lin (ω : Ω₀) : ℰ'.prob ω ρ = ∑ j : Fin N, p j * ℰ'.prob ω (π j) := by
      simp only [QuantumInstrument.prob_def, hlin_apply ω, Matrix.trace_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.trace_smul]
      exact Complex.re_ofReal_mul (p j) _
    have hω_bound (ω : Ω₀) :
        ℰ'.prob ω ρ * xiEntanglement α ξ (ℰ'.postState ω ρ) ≤
          ∑ j : Fin N, p j * (ℰ'.prob ω (π j) * xiEntanglement α ξ (ℰ'.postState ω (π j))) := by
      by_cases hp0 : ℰ'.prob ω ρ = 0
      · rw [hp0, zero_mul]
        exact Finset.sum_nonneg fun j _ => mul_nonneg (hp_nn j)
          (mul_nonneg ((ℰ'.prob_nonneg_and_sum_eq_one (hπ j).isDensityMatrix).1 ω)
            (xiEntanglement_nonneg α ξ (ℰ'.isDensityMatrix_postState ω (hπ j).isDensityMatrix).1))
      · have hp_pos : 0 < ℰ'.prob ω ρ :=
          lt_of_le_of_ne ((ℰ'.prob_nonneg_and_sum_eq_one hρ).1 ω) (Ne.symm hp0)
        let w : Fin N → ℝ := fun j => (ℰ'.prob ω ρ)⁻¹ * (p j * ℰ'.prob ω (π j))
        have hw_nn (j : Fin N) : 0 ≤ w j :=
          mul_nonneg (inv_nonneg.mpr hp_pos.le)
            (mul_nonneg (hp_nn j) ((ℰ'.prob_nonneg_and_sum_eq_one (hπ j).isDensityMatrix).1 ω))
        have hw_sum : ∑ j : Fin N, w j = 1 := by
          dsimp only [w]
          rw [← Finset.mul_sum, ← hprob_lin ω, inv_mul_cancel₀ hp0]
        have hpost_eq : ℰ'.postState ω ρ = ∑ j : Fin N, w j • ℰ'.postState ω (π j) := by
          rw [QuantumInstrument.postState_def, ite_eq_right_iff.mpr fun h => absurd h hp0,
            hlin_apply ω, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [(ℰ'.isDensityMatrix_postState ω (hπ j).isDensityMatrix).2, smul_smul, smul_smul]
          congr 1; dsimp only [w]; ring
        have hjensen := (convexOn_xiEntanglement α ξ).map_sum_le
          (t := Finset.univ) (w := w) (p := fun j => ℰ'.postState ω (π j))
          (fun j _ => hw_nn j) hw_sum
          fun j _ => (ℰ'.isDensityMatrix_postState ω (hπ j).isDensityMatrix).1
        rw [← hpost_eq] at hjensen
        have hmul := mul_le_mul_of_nonneg_left hjensen hp_pos.le
        refine hmul.trans_eq ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [w]
        rw [smul_eq_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hp0, one_mul, mul_assoc]
    calc ∑ ω : Ω₀, ℰ'.prob ω ρ * xiEntanglement α ξ (ℰ'.postState ω ρ)
        ≤ ∑ ω : Ω₀, ∑ j : Fin N,
            p j * (ℰ'.prob ω (π j) * xiEntanglement α ξ (ℰ'.postState ω (π j))) :=
          Finset.sum_le_sum fun ω _ => hω_bound ω
      _ = ∑ j : Fin N, p j * ∑ ω : Ω₀,
            ℰ'.prob ω (π j) * xiEntanglement α ξ (ℰ'.postState ω (π j)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ j : Fin N, p j * xiEntanglement α ξ (π j) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (singlePartInstrument_pure_xiEntanglement_le α ξ X₀ ℰ₀ (hπ j)) (hp_nn j)
      _ = ∑ j : Fin N, p j * xiCorrelation α ξ (π j) :=
          Finset.sum_congr rfl fun j _ => by
            rw [xiEntanglement_eq_xiCorrelation_of_isPureState α ξ (hπ j)]
      _ = xiEntanglement α ξ ρ := heq.symm
  | step ℰ₁ h₁ ℰ₂ h₂ ih₁ ih₂ =>
    intro ρ hρ
    rw [Fintype.sum_prod_type]
    have hsmul_apply (ω₁ : _) (ω₂ : _) :
        (ℰ₁.comp ℰ₂).apply (ω₁, ω₂) ρ =
          ℰ₁.prob ω₁ ρ • (ℰ₂ ω₁).apply ω₂ (ℰ₁.postState ω₁ ρ) := by
      rw [QuantumInstrument.comp_apply, (ℰ₁.isDensityMatrix_postState ω₁ hρ).2,
        QuantumInstrument.apply_def, QuantumInstrument.apply_def]
      have hof :
          CStarMatrix.ofMatrix (ℰ₁.prob ω₁ ρ • ℰ₁.postState ω₁ ρ) =
            (ℰ₁.prob ω₁ ρ : ℂ) • CStarMatrix.ofMatrix (ℰ₁.postState ω₁ ρ) := by
        ext i k; simp [Complex.real_smul]
      rw [hof, map_smul]
      ext i k
      change (((ℰ₁.prob ω₁ ρ : ℂ) • (ℰ₂ ω₁).op ω₂ (CStarMatrix.ofMatrix (ℰ₁.postState ω₁ ρ))) i k) =
        (ℰ₁.prob ω₁ ρ • CStarMatrix.ofMatrix.symm
          ((ℰ₂ ω₁).op ω₂ (CStarMatrix.ofMatrix (ℰ₁.postState ω₁ ρ)))) i k
      simp [CStarMatrix.smul_apply, Complex.real_smul]
    have hprob_comp (ω₁ : _) (ω₂ : _) :
        (ℰ₁.comp ℰ₂).prob (ω₁, ω₂) ρ =
          ℰ₁.prob ω₁ ρ * (ℰ₂ ω₁).prob ω₂ (ℰ₁.postState ω₁ ρ) := by
      rw [QuantumInstrument.prob_def, QuantumInstrument.prob_def, hsmul_apply, Matrix.trace_smul]
      exact Complex.re_ofReal_mul _ _
    have hrow (ω₁ : _) :
        (∑ ω₂, (ℰ₁.comp ℰ₂).prob (ω₁, ω₂) ρ *
            xiEntanglement α ξ ((ℰ₁.comp ℰ₂).postState (ω₁, ω₂) ρ)) ≤
          ℰ₁.prob ω₁ ρ * xiEntanglement α ξ (ℰ₁.postState ω₁ ρ) := by
      by_cases hp₁ : ℰ₁.prob ω₁ ρ = 0
      · simp [hprob_comp, hp₁]
      · have hp₁_pos : 0 < ℰ₁.prob ω₁ ρ :=
          lt_of_le_of_ne ((ℰ₁.prob_nonneg_and_sum_eq_one hρ).1 ω₁) (Ne.symm hp₁)
        have hterm (ω₂ : _) :
            (ℰ₁.comp ℰ₂).prob (ω₁, ω₂) ρ *
                xiEntanglement α ξ ((ℰ₁.comp ℰ₂).postState (ω₁, ω₂) ρ) =
              ℰ₁.prob ω₁ ρ *
                ((ℰ₂ ω₁).prob ω₂ (ℰ₁.postState ω₁ ρ) *
                  xiEntanglement α ξ ((ℰ₂ ω₁).postState ω₂ (ℰ₁.postState ω₁ ρ))) := by
          by_cases hp₂ : (ℰ₂ ω₁).prob ω₂ (ℰ₁.postState ω₁ ρ) = 0
          · simp [hprob_comp, hp₂]
          · have hp : (ℰ₁.comp ℰ₂).prob (ω₁, ω₂) ρ ≠ 0 := by
              rw [hprob_comp]; exact mul_ne_zero hp₁ hp₂
            have hpost_eq :
                (ℰ₁.comp ℰ₂).postState (ω₁, ω₂) ρ =
                  (ℰ₂ ω₁).postState ω₂ (ℰ₁.postState ω₁ ρ) := by
              rw [QuantumInstrument.postState_def, ite_eq_right_iff.mpr fun h => absurd h hp,
                (ℰ₂ ω₁).postState_def, ite_eq_right_iff.mpr fun h => absurd h hp₂,
                hsmul_apply, hprob_comp, mul_inv, smul_smul]
              congr 1; field_simp [hp₁, hp₂]
            rw [hprob_comp, hpost_eq, mul_assoc]
        simp_rw [hterm, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (ih₂ ω₁ (ℰ₁.isDensityMatrix_postState ω₁ hρ).1) hp₁_pos.le
    exact (Finset.sum_le_sum fun ω₁ _ => hrow ω₁).trans (ih₁ hρ)

/-- Non-selective `ξ-LOCC` monotonicity of `E_\xi`: `E_\xi(\Phi(\rho)) \le E_\xi(\rho)` for every
`ξ-LOCC` channel `Φ`. -/
theorem xiEntanglement_xiLOCC_le {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (ξ : SetPart L) {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)}
    (hΦ : IsXiLOCCChannel α ξ Φ) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    xiEntanglement α ξ (Φ ρ) ≤ xiEntanglement α ξ ρ := by
  rcases hΦ with ⟨Ω, _, ℰ, hℰ, rfl⟩
  rw [ℰ.totalChannel_apply hρ]
  obtain ⟨hp_nn, hp_sum⟩ := ℰ.prob_nonneg_and_sum_eq_one hρ
  calc xiEntanglement α ξ (∑ ω : Ω, ℰ.prob ω ρ • ℰ.postState ω ρ)
      ≤ ∑ ω : Ω, ℰ.prob ω ρ * xiEntanglement α ξ (ℰ.postState ω ρ) :=
        (convexOn_xiEntanglement α ξ).map_sum_le (fun ω _ => hp_nn ω) hp_sum
          fun ω _ => (ℰ.isDensityMatrix_postState ω hρ).1
    _ ≤ xiEntanglement α ξ ρ := xiEntanglement_strong_monotonicity α ξ hℰ hρ

/-- Forward multipartite monotonicity of `E_\xi` (Eq. (6b)): if `υ ≤ ξ`, then
`E_\xi(\rho) \le E_\upsilon(\rho)` for every density matrix `ρ`. -/
theorem xiEntanglement_anti {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    {υ ξ : SetPart L} (hle : υ ≤ ξ) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    xiEntanglement α ξ ρ ≤ xiEntanglement α υ ρ :=
  convexRoof_mono
    (fun _ hπ => xiCorrelation_nonneg α ξ hπ.isDensityMatrix)
    ((continuousOn_xiCorrelation α υ).mono fun _ hπ => hπ.isDensityMatrix)
    (fun _ hπ => (xiCorrelation_and_xiRelEntEntanglement_anti α hle hπ.isDensityMatrix).1)
    hρ

/-- Exact biconditional Level I multipartite monotonicity for `C_\xi` (Eq. (6a)):
when every elementary subsystem has dimension `≥ 2` (`∀ i, Nontrivial (α i)`),
`υ ≤ ξ ↔ ∀ ρ, ρ.IsDensityMatrix → xiCorrelation α ξ ρ ≤ xiCorrelation α υ ρ`. -/
theorem xiCorrelation_anti_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nontrivial (α i)]
    (υ ξ : SetPart L) :
    υ ≤ ξ ↔ ∀ ρ : H_L α, ρ.IsDensityMatrix → xiCorrelation α ξ ρ ≤ xiCorrelation α υ ρ := by
  refine ⟨fun hle ρ hρ => (xiCorrelation_and_xiRelEntEntanglement_anti α hle hρ).1, fun hall => ?_⟩
  rw [← xiUncorrStateSet_subset_iff α υ ξ]
  intro ρ hρ
  have hρdm := xiUncorrStateSet_subset_fullStateSpace α υ hρ
  have h0 : xiCorrelation α υ ρ = 0 := (xiCorrelation_eq_zero_iff α υ hρdm).mpr hρ
  have hle0 : xiCorrelation α ξ ρ ≤ 0 := (hall ρ hρdm).trans_eq h0
  exact (xiCorrelation_eq_zero_iff α ξ hρdm).mp
    (le_antisymm hle0 (xiCorrelation_nonneg α ξ hρdm))

/-- Exact biconditional Level I multipartite monotonicity for `E_\xi` (Eq. (6b)):
when every elementary subsystem has dimension `≥ 2` (`∀ i, Nontrivial (α i)`),
`υ ≤ ξ ↔ ∀ ρ, ρ.IsDensityMatrix → xiEntanglement α ξ ρ ≤ xiEntanglement α υ ρ`. -/
theorem xiEntanglement_anti_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nontrivial (α i)]
    (υ ξ : SetPart L) :
    υ ≤ ξ ↔ ∀ ρ : H_L α, ρ.IsDensityMatrix → xiEntanglement α ξ ρ ≤ xiEntanglement α υ ρ := by
  refine ⟨fun hle ρ hρ => xiEntanglement_anti α hle hρ, fun hall => ?_⟩
  rw [← xiSepStateSet_subset_iff α υ ξ]
  intro ρ hρ
  have hρdm := xiSepStateSet_subset_fullStateSpace α υ hρ
  have h0 : xiEntanglement α υ ρ = 0 := (xiEntanglement_eq_zero_iff α υ hρdm).mpr hρ
  have hle0 : xiEntanglement α ξ ρ ≤ 0 := (hall ρ hρdm).trans_eq h0
  exact (xiEntanglement_eq_zero_iff α ξ hρdm).mp
    (le_antisymm hle0 (xiEntanglement_nonneg α ξ hρdm))

/-- For `ξ = ⊤`, `xiEntanglement α ⊤ ρ = 0` for every density matrix `ρ`. -/
theorem xiEntanglement_top {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    xiEntanglement α ⊤ ρ = 0 :=
  (xiEntanglement_eq_zero_iff α ⊤ hρ).mpr (by rw [xiSepStateSet_top]; exact hρ)

end ConvexRoof

end Papers.arxiv_1906_10798
