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

public import PaperLib.Analysis.OperatorSpace.Choi
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Papers.arxiv_1906_10798.PartitionHierarchy
public import Papers.arxiv_1906_10798.QuantumChannels
public import Papers.arxiv_1906_10798.QuantumDataProcessing
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix

import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Fintype.BigOperators

/-!
# Local Operations, Product Channels, and Quantum Instruments (`ξ-LO`, `LO`, `ξ-LOCC`, `LOCC`)

This module formalizes multipartite product quantum channels, `ξ`-local operations (`ξ-LO`),
fully local operations (`LO`), quantum instruments, and `ξ-LOCC` / `LOCC` channels together with
their state-preparation and closure characterizations from Szilárd Szalay, *"k-stretchability of
entanglement, and the duality of k-separability and k-producibility"* (*Quantum* 3, 204 (2019);
`arXiv:1906.10798`, Sections 2.2–2.3 and Appendix B).

## Main declarations

- `QuantumChannel.ofKraus`, `QuantumChannel.reindex`, `QuantumChannel.constState`,
  `piKroneckerChannel`, `partitionTensorChannel`: Kraus-constructed, reindexed, state-replacement,
  and tensor-product quantum channels `⨂_{i} Φ_i` and `⨂_{X ∈ ξ} Φ_X`.
- `IsXiLOChannel`, `IsLOChannel`: `ξ`-local operations `Φ = ⨂_{X ∈ ξ} Φ_X` and fully local
  operations (`⊥`-LO).
- `QuantumInstrument`, `IsXiLOCCInstrument`, `IsXiLOCCChannel`, `IsLOCCInstrument`,
  `IsLOCCChannel`: selective quantum instruments, `ξ-LOCC` instruments/channels, and `LOCC`
  instruments/channels.
- `exists_isXiLOChannel_prepare`: state-preparation characterization of `ξ`-uncorrelated states
  from `⊥`-uncorrelated states via `ξ-LO` channels.

## Source correspondence

- `dualPP.tex` (*Quantum* 3, 204 (2019), accepted 2019-11-05; `arXiv:1906.10798`):
  - Section 2.2: `ξ-LO`, `ξ-LOCC`, mixtures of `ξ-LO`s.
  - Section 2.3: `LO`, `LOCC`.
  - Appendix B: Eq. (75).

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1906_10798

open Filter Matrix Topology
open scoped BigOperators ComplexOrder CStarAlgebra Kronecker MatrixOrder

section LocalOperations

/-! ### Product Quantum Channels and `ξ-LO` / `LO` Operations -/

/-- Construct a `QuantumChannel m n` from a family of Kraus operators `L : κ → Matrix n m ℂ`
satisfying `∑ k, (L k)ᴴ * L k = 1`. -/
def QuantumChannel.ofKraus {m n κ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype κ]
    (L : κ → Matrix n m ℂ) (hcomp : (∑ k : κ, (L k)ᴴ * L k) = 1) :
    QuantumChannel m n where
  toCPMap := CStarMatrix.krausMap (fun k : κ => CStarMatrix.ofMatrix (L k)ᴴ)
  tracePreserving' := fun X => by
    have happly :
        CStarMatrix.ofMatrix.symm
            (CStarMatrix.krausMap (fun k : κ => CStarMatrix.ofMatrix (L k)ᴴ)
              (CStarMatrix.ofMatrix X)) =
          ∑ k : κ, L k * X * (L k)ᴴ := by
      ext i j
      simp only [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.krausMap_apply,
        CStarMatrix.sum_apply, CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply,
        CStarMatrix.ofMatrix_apply, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply]
      refine Finset.sum_congr (M := ℂ) rfl fun k _ => ?_
      refine Finset.sum_congr (M := ℂ) rfl fun r _ => ?_
      congr 1
      refine Finset.sum_congr (M := ℂ) rfl fun s _ => ?_
      rw [star_star]
    rw [happly, Matrix.trace_sum]
    have hcyc :
        (∑ k : κ, (L k * X * (L k)ᴴ).trace) =
          (∑ k : κ, ((L k)ᴴ * L k * X).trace) :=
      Finset.sum_congr rfl fun k _ => by
        rw [Matrix.trace_mul_cycle (L k) X (L k)ᴴ, Matrix.mul_assoc]
    rw [hcyc, ← Matrix.trace_sum, ← Finset.sum_mul, hcomp, Matrix.one_mul]

@[simp]
theorem QuantumChannel.ofKraus_apply {m n κ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype κ]
    (L : κ → Matrix n m ℂ) (hcomp : (∑ k : κ, (L k)ᴴ * L k) = 1) (X : Matrix m m ℂ) :
    QuantumChannel.ofKraus L hcomp X = ∑ k : κ, L k * X * (L k)ᴴ := by
  ext i j
  change CStarMatrix.ofMatrix.symm
      (CStarMatrix.krausMap (fun k : κ => CStarMatrix.ofMatrix (L k)ᴴ)
        (CStarMatrix.ofMatrix X)) i j =
    (∑ k : κ, L k * X * (L k)ᴴ) i j
  simp only [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.krausMap_apply,
    CStarMatrix.sum_apply, CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply,
    CStarMatrix.ofMatrix_apply, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply]
  refine Finset.sum_congr (M := ℂ) rfl fun k _ => ?_
  refine Finset.sum_congr (M := ℂ) rfl fun r _ => ?_
  congr 1
  refine Finset.sum_congr (M := ℂ) rfl fun s _ => ?_
  rw [star_star]

/-- Conjugation of a `QuantumChannel` by an equivalence of index types `e : n ≃ m`. -/
def QuantumChannel.reindex {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : n ≃ m) (Φ : QuantumChannel m m) : QuantumChannel n n :=
  let L : m × m → Matrix m m ℂ := Classical.choose (exists_kraus_channel Φ)
  have hL :
      (∀ X : Matrix m m ℂ, Φ X = ∑ s, L s * X * (L s)ᴴ) ∧
        (∑ s, (L s)ᴴ * L s) = 1 :=
    Classical.choose_spec (exists_kraus_channel Φ)
  QuantumChannel.ofKraus (fun s : m × m => (L s).submatrix e e) (by
    ext i j
    have hcomp := congr_fun₂ hL.2 (e i) (e j)
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, submatrix_apply,
      Matrix.one_apply, e.injective.eq_iff] at hcomp ⊢
    rw [← hcomp]
    refine Finset.sum_congr rfl fun s _ => ?_
    exact Equiv.sum_comp e fun r => star (L s r (e i)) * L s r (e j))

@[simp]
theorem QuantumChannel.reindex_apply {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : n ≃ m) (Φ : QuantumChannel m m) (X : Matrix n n ℂ) :
    Φ.reindex e X = (Φ (X.submatrix e.symm e.symm)).submatrix e e := by
  dsimp only [QuantumChannel.reindex]
  rw [QuantumChannel.ofKraus_apply]
  set L : m × m → Matrix m m ℂ := Classical.choose (exists_kraus_channel Φ)
  have hL :
      (∀ Y : Matrix m m ℂ, Φ Y = ∑ s, L s * Y * (L s)ᴴ) ∧
        (∑ s, (L s)ᴴ * L s) = 1 :=
    Classical.choose_spec (exists_kraus_channel Φ)
  rw [hL.1]
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, submatrix_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Equiv.sum_comp e.symm]
  simp [Equiv.apply_symm_apply]

/-- State-replacement quantum channel `A ↦ Tr(A) • σ` for a fixed density matrix `σ`. -/
def QuantumChannel.constState {m : Type*} [Fintype m] [DecidableEq m]
    (σ : Matrix m m ℂ) (hσ : σ.IsDensityMatrix) : QuantumChannel m m :=
  let U : Matrix m m ℂ := (hσ.isHermitian.eigenvectorUnitary : Matrix m m ℂ)
  let ev : m → ℝ := hσ.isHermitian.eigenvalues
  let L_kraus (p : m × m) : Matrix m m ℂ :=
    (Real.sqrt (ev p.1) : ℂ) • Matrix.of fun a b => U a p.1 * if b = p.2 then 1 else 0
  QuantumChannel.ofKraus L_kraus (by
    ext i j
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, L_kraus, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, Complex.star_def, Matrix.one_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hinner (c : m) :
        (∑ r : m, ∑ a : m,
            (starRingEnd ℂ) ((Real.sqrt (ev r) : ℂ) * (U a r * if i = c then 1 else 0)) *
              ((Real.sqrt (ev r) : ℂ) * (U a r * if j = c then 1 else 0))) =
          if i = c ∧ j = c then ∑ r : m, (ev r : ℂ) else 0 := by
      by_cases h : i = c ∧ j = c
      · rcases h with ⟨rfl, rfl⟩
        simp only [↓reduceIte, mul_one, true_and]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hsq : ((Real.sqrt (ev r) : ℂ) * (Real.sqrt (ev r) : ℂ)) = (ev r : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hσ.posSemidef.eigenvalues_nonneg r)]
        calc ∑ a : m, (starRingEnd ℂ) ((Real.sqrt (ev r) : ℂ) * U a r) *
                ((Real.sqrt (ev r) : ℂ) * U a r)
            = ((Real.sqrt (ev r) : ℂ) * (Real.sqrt (ev r) : ℂ)) *
                ∑ a : m, (starRingEnd ℂ) (U a r) * U a r := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [map_mul, Complex.conj_ofReal]
              ring
          _ = (ev r : ℂ) * (Uᴴ * U) r r := by
              rw [hsq]; simp [Matrix.mul_apply, conjTranspose_apply]
          _ = (ev r : ℂ) := by
              have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hσ.isHermitian.eigenvectorUnitary
              rw [hU, Matrix.one_apply_eq, mul_one]
      · rw [ite_eq_right_iff.mpr (fun h1 => absurd h1 h)]
        rw [not_and_or] at h
        refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun a _ => ?_
        rcases h with hi | hj
        · simp [hi]
        · simp [hj]
    simp_rw [hinner]
    have hsum_ev : (∑ r : m, (ev r : ℂ)) = 1 := by
      have htr_ev : (∑ r : m, (hσ.isHermitian.eigenvalues r : ℂ)) = σ.trace :=
        hσ.isHermitian.trace_eq_sum_eigenvalues.symm
      simpa [ev] using htr_ev.trans hσ.trace
    by_cases hij : i = j
    · subst hij
      have hite :
          (∑ c : m, if i = c ∧ i = c then ∑ r : m, (ev r : ℂ) else 0) =
            ∑ c : m, if c = i then ∑ r : m, (ev r : ℂ) else 0 :=
        Finset.sum_congr rfl fun c _ => by
          by_cases hci : c = i
          · subst hci; simp
          · have hnot : ¬ (i = c ∧ i = c) := fun h => hci h.1.symm
            rw [ite_eq_right_iff.mpr (fun h => absurd h hnot),
              ite_eq_right_iff.mpr (fun h => absurd h hci)]
      rw [hite, Finset.sum_ite_eq']
      simp [hsum_ev]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hij)]
      refine Finset.sum_eq_zero fun c _ => ?_
      refine ite_eq_right_iff.mpr fun hc => ?_
      exact absurd (hc.1.trans hc.2.symm) hij)

@[simp]
theorem QuantumChannel.constState_apply {m : Type*} [Fintype m] [DecidableEq m]
    (σ : Matrix m m ℂ) (hσ : σ.IsDensityMatrix) (A : Matrix m m ℂ) :
    QuantumChannel.constState σ hσ A = A.trace • σ := by
  dsimp only [QuantumChannel.constState]
  rw [QuantumChannel.ofKraus_apply]
  set U : Matrix m m ℂ := (hσ.isHermitian.eigenvectorUnitary : Matrix m m ℂ)
  set ev : m → ℝ := hσ.isHermitian.eigenvalues
  ext a b
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.mul_apply,
    conjTranspose_apply, Matrix.of_apply, Complex.star_def]
  rw [Fintype.sum_prod_type]
  have hinner (r : m) :
      (∑ c : m, ∑ u : m,
          (∑ v : m, (Real.sqrt (ev r) : ℂ) * (U a r * if v = c then 1 else 0) * A v u) *
            (starRingEnd ℂ) ((Real.sqrt (ev r) : ℂ) * (U b r * if u = c then 1 else 0))) =
        A.trace * ((ev r : ℂ) * U a r * (starRingEnd ℂ) (U b r)) := by
    have hsq : ((Real.sqrt (ev r) : ℂ) * (Real.sqrt (ev r) : ℂ)) = (ev r : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hσ.posSemidef.eigenvalues_nonneg r)]
    have hterm (c u : m) :
        (∑ v : m, (Real.sqrt (ev r) : ℂ) * (U a r * if v = c then 1 else 0) * A v u) *
            (starRingEnd ℂ) ((Real.sqrt (ev r) : ℂ) * (U b r * if u = c then 1 else 0)) =
          if u = c then A c c * ((ev r : ℂ) * U a r * (starRingEnd ℂ) (U b r)) else 0 := by
      rw [Finset.sum_eq_single c]
      · by_cases huc : u = c
        · subst huc
          simp only [↓reduceIte, mul_one, map_mul, Complex.conj_ofReal]
          calc (Real.sqrt (ev r) : ℂ) * U a r * A u u *
                  ((Real.sqrt (ev r) : ℂ) * (starRingEnd ℂ) (U b r))
              = A u u * (((Real.sqrt (ev r) : ℂ) * (Real.sqrt (ev r) : ℂ)) *
                  U a r * (starRingEnd ℂ) (U b r)) := by ring
            _ = A u u * ((ev r : ℂ) * U a r * (starRingEnd ℂ) (U b r)) := by rw [hsq]
        · simp [huc]
      · intro v _ hv; simp [hv]
      · intro hc; exact absurd (Finset.mem_univ c) hc
    have hsum_u (c : m) :
        (∑ u : m,
            (∑ v : m, (Real.sqrt (ev r) : ℂ) * (U a r * if v = c then 1 else 0) * A v u) *
              (starRingEnd ℂ) ((Real.sqrt (ev r) : ℂ) * (U b r * if u = c then 1 else 0))) =
          A c c * ((ev r : ℂ) * U a r * (starRingEnd ℂ) (U b r)) := by
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      simp
    simp_rw [hsum_u, ← Finset.sum_mul, Matrix.trace, Matrix.diag_apply]
  have hsum_r :
      (∑ r : m, ∑ c : m, ∑ u : m,
          (∑ v : m, (Real.sqrt (ev r) : ℂ) * (U a r * if v = c then 1 else 0) * A v u) *
            (starRingEnd ℂ) ((Real.sqrt (ev r) : ℂ) * (U b r * if u = c then 1 else 0))) =
        ∑ r : m, A.trace * ((ev r : ℂ) * U a r * (starRingEnd ℂ) (U b r)) :=
    Finset.sum_congr rfl fun r _ => hinner r
  rw [hsum_r, ← Finset.mul_sum]
  congr 1
  have hspec := congr_fun₂ hσ.isHermitian.spectral_theorem a b
  have hspec' :
      (∑ r : m, U a r * (ev r : ℂ) * (starRingEnd ℂ) (U b r)) = σ a b := by
    simpa [U, ev, Matrix.mul_apply, conjTranspose_apply, diagonal_apply] using hspec.symm
  rw [← hspec']
  refine Finset.sum_congr rfl fun r _ => by ring

/-- Multi-factor tensor product of local quantum channels `⨂_{i : ι} Φ_i` on
`Matrix (∀ i, β i) (∀ i, β i) ℂ`. -/
def piKroneckerChannel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (Φs : ∀ i : ι, QuantumChannel (β i) (β i)) :
    QuantumChannel (∀ i, β i) (∀ i, β i) :=
  let L_all : ∀ i : ι, (β i × β i) → Matrix (β i) (β i) ℂ :=
    fun i => Classical.choose (exists_kraus_channel (Φs i))
  have hL_all : ∀ i : ι,
      (∀ X : Matrix (β i) (β i) ℂ, Φs i X = ∑ s, L_all i s * X * (L_all i s)ᴴ) ∧
        (∑ s, (L_all i s)ᴴ * L_all i s) = 1 :=
    fun i => Classical.choose_spec (exists_kraus_channel (Φs i))
  QuantumChannel.ofKraus
    (κ := ∀ i : ι, β i × β i)
    (fun s => Matrix.piKronecker fun i => L_all i (s i))
    (by
      have hmul :
          (∑ s : ∀ i : ι, β i × β i,
              (Matrix.piKronecker fun i => L_all i (s i))ᴴ *
                Matrix.piKronecker fun i => L_all i (s i)) =
            ∑ s : ∀ i : ι, β i × β i,
              Matrix.piKronecker fun i => (L_all i (s i))ᴴ * L_all i (s i) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        ext a b
        simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.piKronecker_apply, star_prod]
        calc (∑ c : ∀ i : ι, β i,
                (∏ i : ι, star (L_all i (s i) (c i) (a i))) *
                  ∏ i : ι, L_all i (s i) (c i) (b i))
            = ∑ c : ∀ i : ι, β i,
                ∏ i : ι, star (L_all i (s i) (c i) (a i)) * L_all i (s i) (c i) (b i) := by
              refine Finset.sum_congr rfl fun c _ => (Finset.prod_mul_distrib).symm
          _ = ∏ i : ι, ∑ c : β i, star (L_all i (s i) c (a i)) * L_all i (s i) c (b i) :=
              (Fintype.prod_sum fun (i : ι) (c : β i) =>
                star (L_all i (s i) c (a i)) * L_all i (s i) c (b i)).symm
      rw [hmul]
      have hprod_sum :
          (∑ s : ∀ i : ι, β i × β i,
              Matrix.piKronecker fun i => (L_all i (s i))ᴴ * L_all i (s i)) =
            Matrix.piKronecker fun i => ∑ si : β i × β i, (L_all i si)ᴴ * L_all i si := by
        ext a b
        simp only [Matrix.sum_apply, Matrix.piKronecker_apply]
        symm
        exact Fintype.prod_sum fun i si => ((L_all i si)ᴴ * L_all i si) (a i) (b i)
      rw [hprod_sum]
      have hones :
          (fun i : ι => ∑ si : β i × β i, (L_all i si)ᴴ * L_all i si) = fun _ => 1 := by
        funext i; exact (hL_all i).2
      rw [hones, Matrix.piKronecker_one])

private lemma piKronecker_kraus_term {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ i, Fintype (β i)]
    (K : ∀ i : ι, Matrix (β i) (β i) ℂ) (ρ : ∀ i : ι, Matrix (β i) (β i) ℂ) :
    Matrix.piKronecker K * Matrix.piKronecker ρ * (Matrix.piKronecker K)ᴴ =
      Matrix.piKronecker fun i => K i * ρ i * (K i)ᴴ := by
  ext a b
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.piKronecker_apply, star_prod]
  have hinner1 (c : ∀ i : ι, β i) :
      (∑ d : ∀ i : ι, β i,
          (∏ i : ι, K i (a i) (d i)) * ∏ i : ι, ρ i (d i) (c i)) =
        ∏ i : ι, ∑ d : β i, K i (a i) d * ρ i d (c i) := by
    have hmul :
        (∑ d : ∀ i : ι, β i,
            (∏ i : ι, K i (a i) (d i)) * ∏ i : ι, ρ i (d i) (c i)) =
          ∑ d : ∀ i : ι, β i, ∏ i : ι, K i (a i) (d i) * ρ i (d i) (c i) :=
      Finset.sum_congr rfl fun d _ => (Finset.prod_mul_distrib).symm
    rw [hmul]
    exact (Fintype.prod_sum fun (i : ι) (d : β i) => K i (a i) d * ρ i d (c i)).symm
  simp_rw [hinner1]
  have houter :
      (∑ c : ∀ i : ι, β i,
          (∏ i : ι, ∑ d : β i, K i (a i) d * ρ i d (c i)) *
            ∏ i : ι, star (K i (b i) (c i))) =
        ∑ c : ∀ i : ι, β i,
          ∏ i : ι, (∑ d : β i, K i (a i) d * ρ i d (c i)) * star (K i (b i) (c i)) :=
    Finset.sum_congr rfl fun c _ => (Finset.prod_mul_distrib).symm
  rw [houter]
  exact (Fintype.prod_sum fun (i : ι) (c : β i) =>
    (∑ d : β i, K i (a i) d * ρ i d c) * star (K i (b i) c)).symm

@[simp]
theorem piKroneckerChannel_piKronecker {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (Φs : ∀ i : ι, QuantumChannel (β i) (β i))
    (ρs : ∀ i : ι, Matrix (β i) (β i) ℂ) :
    piKroneckerChannel Φs (Matrix.piKronecker ρs) =
      Matrix.piKronecker fun i => Φs i (ρs i) := by
  dsimp only [piKroneckerChannel]
  rw [QuantumChannel.ofKraus_apply]
  set L_all := fun i => Classical.choose (exists_kraus_channel (Φs i))
  have hL_all : ∀ i : ι,
      (∀ X : Matrix (β i) (β i) ℂ, Φs i X = ∑ s, L_all i s * X * (L_all i s)ᴴ) ∧
        (∑ s, (L_all i s)ᴴ * L_all i s) = 1 :=
    fun i => Classical.choose_spec (exists_kraus_channel (Φs i))
  simp_rw [piKronecker_kraus_term]
  ext a b
  simp only [Matrix.sum_apply, Matrix.piKronecker_apply, fun i => (hL_all i).1 (ρs i)]
  symm
  exact Fintype.prod_sum fun i si => (L_all i si * ρs i * (L_all i si)ᴴ) (a i) (b i)

/-- Tensor product of subsystem quantum channels `⨂_{X ∈ ξ} Φ_X` along a set partition
`ξ : SetPart L`. -/
def partitionTensorChannel {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξ : SetPart L)
    (Φs : ∀ X : ξ.parts, QuantumChannel (∀ i : X.1, α i.1) (∀ i : X.1, α i.1)) :
    QuantumChannel (∀ i : L, α i) (∀ i : L, α i) :=
  (piKroneckerChannel Φs).reindex (partitionPiEquiv α ξ)

@[simp]
theorem partitionTensorChannel_partitionTensor {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξ : SetPart L)
    (Φs : ∀ X : ξ.parts, QuantumChannel (∀ i : X.1, α i.1) (∀ i : X.1, α i.1))
    (ρs : ∀ X : ξ.parts, H_X α X.1) :
    partitionTensorChannel α ξ Φs (partitionTensor α ξ ρs) =
      partitionTensor α ξ fun X => Φs X (ρs X) := by
  dsimp only [partitionTensorChannel]
  rw [QuantumChannel.reindex_apply, partitionTensor_def, submatrix_submatrix,
    Equiv.self_comp_symm, submatrix_id_id, piKroneckerChannel_piKronecker, partitionTensor_def]

/-- A quantum channel `Φ` on `H_L α` is a *`ξ`-local operation* (`ξ-LO`) if it factors as
`Φ = ⨂_{X ∈ ξ} Φ_X` for local channels `Φ_X` on the parts `X ∈ ξ`. -/
def IsXiLOChannel {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξ : SetPart L) (Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)) : Prop :=
  ∃ Φs : ∀ X : ξ.parts, QuantumChannel (∀ i : X.1, α i.1) (∀ i : X.1, α i.1),
    Φ = partitionTensorChannel α ξ Φs

/-- A quantum channel `Φ` on `H_L α` is a *local operation* (`LO`, i.e. `⊥`-LO) if it factors
across the discrete partition `⊥` into single-site channels `⨂_{i ∈ L} Φ_i`. -/
def IsLOChannel {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)) : Prop :=
  IsXiLOChannel α ⊥ Φ

/-- Every `LO` channel is a `ξ`-LO channel for every set partition `ξ : SetPart L`. -/
theorem IsLOChannel.isXiLOChannel {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξ : SetPart L) {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)}
    (hΦ : IsLOChannel α Φ) : IsXiLOChannel α ξ Φ := by
  rcases hΦ with ⟨Φbot, rfl⟩
  let e_part (X : ξ.parts) (i : X.1) : (⊥ : SetPart L).parts :=
    ⟨{i.1}, Finpartition.mem_bot_iff.mpr ⟨i.1, Finset.mem_univ i.1, rfl⟩⟩
  let e_sub (X : ξ.parts) (i : X.1) : α i.1 ≃ (∀ j : (e_part X i).1, α j.1) :=
    { toFun := fun a j => (Finset.mem_singleton.mp j.2).symm ▸ a
      invFun := fun f => f ⟨i.1, Finset.mem_singleton_self i.1⟩
      left_inv := fun a => by simp
      right_inv := fun f => funext fun ⟨j, hj⟩ => by
        rcases Finset.mem_singleton.mp hj with rfl; rfl }
  let Φ_X (X : ξ.parts) : QuantumChannel (∀ i : X.1, α i.1) (∀ i : X.1, α i.1) :=
    piKroneckerChannel fun i : X.1 => (Φbot (e_part X i)).reindex (e_sub X i)
  refine ⟨Φ_X, ?_⟩
  refine QuantumChannel.ext fun A => ?_
  let eX := partitionPiEquiv α ξ
  let eB := partitionPiEquiv α ⊥
  simp only [partitionTensorChannel, QuantumChannel.reindex_apply]
  have hsingle (σ τ : ∀ i : L, α i) :
      ((piKroneckerChannel Φbot) ((Matrix.single σ τ (1 : ℂ)).submatrix eB.symm eB.symm)).submatrix
          eB eB =
        ((piKroneckerChannel Φ_X) ((Matrix.single σ τ (1 : ℂ)).submatrix eX.symm eX.symm)).submatrix
          eX eX := by
    have hB_sub :
        (Matrix.single σ τ (1 : ℂ)).submatrix eB.symm eB.symm =
          Matrix.piKronecker fun Y : (⊥ : SetPart L).parts =>
            Matrix.single (eB σ Y) (eB τ Y) (1 : ℂ) := by
      ext p q
      simp only [submatrix_apply, Matrix.single_apply, Matrix.piKronecker_apply]
      by_cases h : σ = eB.symm p ∧ τ = eB.symm q
      · rcases h with ⟨h1, h2⟩
        have hp : eB σ = p := by rw [h1, Equiv.apply_symm_apply]
        have hq : eB τ = q := by rw [h2, Equiv.apply_symm_apply]
        subst hp; subst hq; simp
      · rw [ite_eq_right_iff.mpr (fun h1 => absurd h1 h)]
        have hnot : ¬ (∀ Y, eB σ Y = p Y) ∨ ¬ (∀ Y, eB τ Y = q Y) := by
          rw [← not_and_or]
          rintro ⟨hp, hq⟩
          apply h
          have hp' : eB σ = eB (eB.symm p) := by rw [Equiv.apply_symm_apply]; exact funext hp
          have hq' : eB τ = eB (eB.symm q) := by rw [Equiv.apply_symm_apply]; exact funext hq
          exact ⟨eB.injective hp', eB.injective hq'⟩
        rcases hnot with hp | hq
        · push Not at hp
          obtain ⟨Y, hY⟩ := hp
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ Y)
            (by rw [ite_eq_right_iff]; intro h1; exact absurd h1.1 hY)
        · push Not at hq
          obtain ⟨Y, hY⟩ := hq
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ Y)
            (by rw [ite_eq_right_iff]; intro h1; exact absurd h1.2 hY)
    have hX_sub :
        (Matrix.single σ τ (1 : ℂ)).submatrix eX.symm eX.symm =
          Matrix.piKronecker fun X : ξ.parts =>
            Matrix.piKronecker fun i : X.1 =>
              Matrix.single (σ i.1) (τ i.1) (1 : ℂ) := by
      ext p q
      simp only [submatrix_apply, Matrix.single_apply, Matrix.piKronecker_apply]
      by_cases h : σ = eX.symm p ∧ τ = eX.symm q
      · rcases h with ⟨h1, h2⟩
        have hp : eX σ = p := by rw [h1, Equiv.apply_symm_apply]
        have hq : eX τ = q := by rw [h2, Equiv.apply_symm_apply]
        subst hp; subst hq; simp [eX, partitionPiEquiv_apply]
      · rw [ite_eq_right_iff.mpr (fun h1 => absurd h1 h)]
        have hnot :
            ¬ (∀ (X : ξ.parts) (i : X.1), σ i.1 = p X i) ∨
              ¬ (∀ (X : ξ.parts) (i : X.1), τ i.1 = q X i) := by
          rw [← not_and_or]
          rintro ⟨hp, hq⟩
          apply h
          have hp' : eX σ = eX (eX.symm p) := by
            rw [Equiv.apply_symm_apply]; exact funext fun X => funext fun i => hp X i
          have hq' : eX τ = eX (eX.symm q) := by
            rw [Equiv.apply_symm_apply]; exact funext fun X => funext fun i => hq X i
          exact ⟨eX.injective hp', eX.injective hq'⟩
        rcases hnot with hp | hq
        · push Not at hp
          obtain ⟨X, i, hi⟩ := hp
          symm
          refine Finset.prod_eq_zero (Finset.mem_univ X) ?_
          exact Finset.prod_eq_zero (Finset.mem_univ i)
            (by rw [ite_eq_right_iff]; intro h1; exact absurd h1.1 hi)
        · push Not at hq
          obtain ⟨X, i, hi⟩ := hq
          symm
          refine Finset.prod_eq_zero (Finset.mem_univ X) ?_
          exact Finset.prod_eq_zero (Finset.mem_univ i)
            (by rw [ite_eq_right_iff]; intro h1; exact absurd h1.2 hi)
    rw [hB_sub, piKroneckerChannel_piKronecker, hX_sub, piKroneckerChannel_piKronecker]
    simp_rw [Φ_X, piKroneckerChannel_piKronecker, QuantumChannel.reindex_apply]
    ext a b
    simp only [submatrix_apply, Matrix.piKronecker_apply]
    have hprod_bot :
        (∏ Y : (⊥ : SetPart L).parts,
            Φbot Y (Matrix.single (eB σ Y) (eB τ Y) 1) (eB a Y) (eB b Y)) =
          ∏ i : L,
            Φbot (e_part ⟨ξ.part i, ξ.part_mem.2 (Finset.mem_univ i)⟩
                ⟨i, ξ.mem_part_self.2 (Finset.mem_univ i)⟩)
              (Matrix.single
                (eB σ (e_part ⟨ξ.part i, ξ.part_mem.2 (Finset.mem_univ i)⟩
                  ⟨i, ξ.mem_part_self.2 (Finset.mem_univ i)⟩))
                (eB τ (e_part ⟨ξ.part i, ξ.part_mem.2 (Finset.mem_univ i)⟩
                  ⟨i, ξ.mem_part_self.2 (Finset.mem_univ i)⟩)) 1)
              (eB a (e_part ⟨ξ.part i, ξ.part_mem.2 (Finset.mem_univ i)⟩
                ⟨i, ξ.mem_part_self.2 (Finset.mem_univ i)⟩))
              (eB b (e_part ⟨ξ.part i, ξ.part_mem.2 (Finset.mem_univ i)⟩
                ⟨i, ξ.mem_part_self.2 (Finset.mem_univ i)⟩)) := by
      let ebEquiv : L ≃ (⊥ : SetPart L).parts :=
        { toFun := fun i => ⟨{i}, Finpartition.mem_bot_iff.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
          invFun := fun Y => Classical.choose (Finpartition.mem_bot_iff.mp Y.2)
          left_inv := fun i => by
            have hspec := Classical.choose_spec
              (Finpartition.mem_bot_iff.mp (⟨{i}, Finpartition.mem_bot_iff.mpr
                ⟨i, Finset.mem_univ i, rfl⟩⟩ : (⊥ : SetPart L).parts).2)
            exact Finset.singleton_injective hspec.2
          right_inv := fun Y => by
            have hspec := Classical.choose_spec (Finpartition.mem_bot_iff.mp Y.2)
            exact Subtype.ext hspec.2 }
      symm
      exact Fintype.prod_equiv ebEquiv _ _ fun i => rfl
    rw [hprod_bot]
    have hprod_X :
        (∏ X : ξ.parts, ∏ i : X.1,
            ((Φbot (e_part X i)
                ((Matrix.single (σ i.1) (τ i.1) 1).submatrix
                  (e_sub X i).symm (e_sub X i).symm)).submatrix
              (e_sub X i) (e_sub X i)) (eX a X i) (eX b X i)) =
          ∏ i : L,
            ((Φbot (e_part ⟨ξ.part i, ξ.part_mem.2 (Finset.mem_univ i)⟩
                ⟨i, ξ.mem_part_self.2 (Finset.mem_univ i)⟩)
              ((Matrix.single (σ i) (τ i) 1).submatrix
                (e_sub ⟨ξ.part i, ξ.part_mem.2 (Finset.mem_univ i)⟩
                  ⟨i, ξ.mem_part_self.2 (Finset.mem_univ i)⟩).symm
                (e_sub ⟨ξ.part i, ξ.part_mem.2 (Finset.mem_univ i)⟩
                  ⟨i, ξ.mem_part_self.2 (Finset.mem_univ i)⟩).symm)).submatrix
              (e_sub ⟨ξ.part i, ξ.part_mem.2 (Finset.mem_univ i)⟩
                ⟨i, ξ.mem_part_self.2 (Finset.mem_univ i)⟩)
              (e_sub ⟨ξ.part i, ξ.part_mem.2 (Finset.mem_univ i)⟩
                ⟨i, ξ.mem_part_self.2 (Finset.mem_univ i)⟩)) (a i) (b i) := by
      let exEquiv : L ≃ Σ X : ξ.parts, X.1 :=
        { toFun := fun i =>
            ⟨⟨ξ.part i, ξ.part_mem.2 (Finset.mem_univ i)⟩,
              ⟨i, ξ.mem_part_self.2 (Finset.mem_univ i)⟩⟩
          invFun := fun p => p.2.1
          left_inv := fun _ => rfl
          right_inv := fun ⟨⟨B, hB⟩, ⟨i, hi⟩⟩ => by
            have hp : ξ.part i = B := ξ.part_eq_of_mem hB hi
            subst hp; rfl }
      have hprod_sig :
          (∏ p : Σ X : ξ.parts, X.1,
              ((Φbot (e_part p.1 p.2)
                  ((Matrix.single (σ p.2.1) (τ p.2.1) 1).submatrix
                    (e_sub p.1 p.2).symm (e_sub p.1 p.2).symm)).submatrix
                (e_sub p.1 p.2) (e_sub p.1 p.2)) (eX a p.1 p.2) (eX b p.1 p.2)) =
            ∏ X : ξ.parts, ∏ i : X.1,
              ((Φbot (e_part X i)
                  ((Matrix.single (σ i.1) (τ i.1) 1).submatrix
                    (e_sub X i).symm (e_sub X i).symm)).submatrix
                (e_sub X i) (e_sub X i)) (eX a X i) (eX b X i) :=
        Fintype.prod_sigma fun p : Σ X : ξ.parts, X.1 =>
          ((Φbot (e_part p.1 p.2)
              ((Matrix.single (σ p.2.1) (τ p.2.1) 1).submatrix
                (e_sub p.1 p.2).symm (e_sub p.1 p.2).symm)).submatrix
            (e_sub p.1 p.2) (e_sub p.1 p.2)) (eX a p.1 p.2) (eX b p.1 p.2)
      rw [← hprod_sig]
      symm
      exact Fintype.prod_equiv exEquiv _ _ fun i => rfl
    simp only [submatrix_apply] at hprod_X
    rw [hprod_X]
    refine Finset.prod_congr rfl fun i _ => ?_
    let X₀ : ξ.parts := ⟨ξ.part i, ξ.part_mem.2 (Finset.mem_univ i)⟩
    let i₀ : X₀.1 := ⟨i, ξ.mem_part_self.2 (Finset.mem_univ i)⟩
    let Y₀ : (⊥ : SetPart L).parts := e_part X₀ i₀
    have hmat_eq :
        Matrix.single (eB σ Y₀) (eB τ Y₀) (1 : ℂ) =
          (Matrix.single (σ i) (τ i) (1 : ℂ)).submatrix
            (e_sub X₀ i₀).symm (e_sub X₀ i₀).symm := by
      ext p q
      simp only [Matrix.single_apply, submatrix_apply]
      have harg_eq (x : ∀ k : L, α k) (u : ∀ j : Y₀.1, α j.1) :
          eB x Y₀ = u ↔ x i = (e_sub X₀ i₀).symm u := by
        constructor
        · intro h
          have hu := congrFun h ⟨i, Finset.mem_singleton_self i⟩
          exact hu
        · intro h
          funext ⟨j, hj⟩
          rcases Finset.mem_singleton.mp hj with rfl
          exact h
      by_cases h1 : eB σ Y₀ = p ∧ eB τ Y₀ = q
      · have h2 : σ i = (e_sub X₀ i₀).symm p ∧ τ i = (e_sub X₀ i₀).symm q :=
          ⟨(harg_eq σ p).mp h1.1, (harg_eq τ q).mp h1.2⟩
        simp [h1, h2]
      · have h2 : ¬ (σ i = (e_sub X₀ i₀).symm p ∧ τ i = (e_sub X₀ i₀).symm q) := by
          rintro ⟨hp, hq⟩
          exact h1 ⟨(harg_eq σ p).mpr hp, (harg_eq τ q).mpr hq⟩
        simp [h1, h2]
    have ha_eq : eB a Y₀ = (e_sub X₀ i₀) (a i) := by
      funext ⟨j, hj⟩
      rcases Finset.mem_singleton.mp hj with rfl
      rfl
    have hb_eq : eB b Y₀ = (e_sub X₀ i₀) (b i) := by
      funext ⟨j, hj⟩
      rcases Finset.mem_singleton.mp hj with rfl
      rfl
    change
      Φbot Y₀ (Matrix.single (eB σ Y₀) (eB τ Y₀) (1 : ℂ)) (eB a Y₀) (eB b Y₀) =
        Φbot Y₀ ((Matrix.single (σ i) (τ i) (1 : ℂ)).submatrix
          (e_sub X₀ i₀).symm (e_sub X₀ i₀).symm) ((e_sub X₀ i₀) (a i)) ((e_sub X₀ i₀) (b i))
    rw [hmat_eq, ha_eq, hb_eq]
  let lhsLin : Matrix (∀ i : L, α i) (∀ i : L, α i) ℂ →ₗ[ℂ]
      Matrix (∀ i : L, α i) (∀ i : L, α i) ℂ :=
    { toFun := fun B => ((piKroneckerChannel Φbot) (B.submatrix eB.symm eB.symm)).submatrix eB eB
      map_add' := fun B C => by
        have hsub :
            (B + C).submatrix eB.symm eB.symm =
              B.submatrix eB.symm eB.symm + C.submatrix eB.symm eB.symm := rfl
        rw [hsub, (piKroneckerChannel Φbot).map_add]
        rfl
      map_smul' := fun c B => by
        have hsub : (c • B).submatrix eB.symm eB.symm = c • B.submatrix eB.symm eB.symm := rfl
        rw [hsub, (piKroneckerChannel Φbot).map_smul]
        rfl }
  let rhsLin : Matrix (∀ i : L, α i) (∀ i : L, α i) ℂ →ₗ[ℂ]
      Matrix (∀ i : L, α i) (∀ i : L, α i) ℂ :=
    { toFun := fun B => ((piKroneckerChannel Φ_X) (B.submatrix eX.symm eX.symm)).submatrix eX eX
      map_add' := fun B C => by
        have hsub :
            (B + C).submatrix eX.symm eX.symm =
              B.submatrix eX.symm eX.symm + C.submatrix eX.symm eX.symm := rfl
        rw [hsub, (piKroneckerChannel Φ_X).map_add]
        rfl
      map_smul' := fun c B => by
        have hsub : (c • B).submatrix eX.symm eX.symm = c • B.submatrix eX.symm eX.symm := rfl
        rw [hsub, (piKroneckerChannel Φ_X).map_smul]
        rfl }
  have hsing_smul (σ τ : ∀ i : L, α i) :
      Matrix.single σ τ (A σ τ) = A σ τ • Matrix.single σ τ (1 : ℂ) := by
    ext a b
    simp [Matrix.single_apply]
  change lhsLin A = rhsLin A
  rw [Matrix.matrix_eq_sum_single A, map_sum, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [hsing_smul, map_smul, map_smul]
  dsimp only [lhsLin, rhsLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hsingle]

/-- Every `ξ`-LO channel maps `ξ`-product density matrices to `ξ`-product density matrices
(Eq. (75)). -/
theorem IsXiLOChannel.mapsTo_xiUncorr {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξ : SetPart L) {Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)}
    (hΦ : IsXiLOChannel α ξ Φ)
    {ρ : H_L α}
    (hρ : ∃ σs : ∀ X : ξ.parts, H_X α X.1, (∀ X, (σs X).IsDensityMatrix) ∧
      ρ = partitionTensor α ξ σs) :
    ∃ τs : ∀ X : ξ.parts, H_X α X.1, (∀ X, (τs X).IsDensityMatrix) ∧
      Φ ρ = partitionTensor α ξ τs := by
  rcases hΦ with ⟨Φs, rfl⟩
  rcases hρ with ⟨σs, hσs, rfl⟩
  exact ⟨fun X => Φs X (σs X), fun X => (Φs X).isDensityMatrix_map (hσs X),
    partitionTensorChannel_partitionTensor α ξ Φs σs⟩

/-- Every `ξ`-uncorrelated state `⨂_{X ∈ ξ} σ_X` can be prepared from any fixed `⊥`-uncorrelated
state `⨂_{Y ∈ ⊥} ω_Y` by a `ξ`-LO channel
(`\mathcal{D}_{\xi\text{-unc}} = \xi\text{-LO}(\mathcal{D}_{\bot\text{-unc}})`). -/
theorem exists_isXiLOChannel_prepare {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξ : SetPart L)
    {ωs : ∀ Y : (⊥ : SetPart L).parts, H_X α Y.1} (hωs : ∀ Y, (ωs Y).IsDensityMatrix)
    {σs : ∀ X : ξ.parts, H_X α X.1} (hσs : ∀ X, (σs X).IsDensityMatrix) :
    ∃ Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i),
      IsXiLOChannel α ξ Φ ∧
        Φ (partitionTensor α ⊥ ωs) = partitionTensor α ξ σs := by
  classical
  let Φs : ∀ X : ξ.parts, QuantumChannel (∀ i : X.1, α i.1) (∀ i : X.1, α i.1) :=
    fun X => QuantumChannel.constState (σs X) (hσs X)
  refine ⟨partitionTensorChannel α ξ Φs, ⟨Φs, rfl⟩, ?_⟩
  let e_part (i : L) : (⊥ : SetPart L).parts :=
    ⟨{i}, Finpartition.mem_bot_iff.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  let e_sub (i : L) : α i ≃ (∀ j : (e_part i).1, α j.1) :=
    { toFun := fun a j => (Finset.mem_singleton.mp j.2).symm ▸ a
      invFun := fun f => f ⟨i, Finset.mem_singleton_self i⟩
      left_inv := fun a => by simp
      right_inv := fun f => funext fun ⟨j, hj⟩ => by
        rcases Finset.mem_singleton.mp hj with rfl; rfl }
  let ω_sub (X : ξ.parts) (i : X.1) : Matrix (α i.1) (α i.1) ℂ :=
    (ωs (e_part i.1)).submatrix (e_sub i.1) (e_sub i.1)
  have hfactor_bot :
      partitionTensor α ⊥ ωs =
        partitionTensor α ξ fun X : ξ.parts => Matrix.piKronecker (ω_sub X) := by
    ext p q
    simp only [partitionTensor_apply, Matrix.piKronecker_apply, ω_sub, submatrix_apply]
    let exEquiv : (⊥ : SetPart L).parts ≃ Σ X : ξ.parts, X.1 :=
      { toFun := fun Y =>
          let i := Classical.choose (Finpartition.mem_bot_iff.mp Y.2)
          ⟨⟨ξ.part i, ξ.part_mem.2 (Finset.mem_univ i)⟩,
            ⟨i, ξ.mem_part_self.2 (Finset.mem_univ i)⟩⟩
        invFun := fun s => e_part s.2.1
        left_inv := fun Y => by
          have hspec := Classical.choose_spec (Finpartition.mem_bot_iff.mp Y.2)
          exact Subtype.ext hspec.2
        right_inv := fun ⟨⟨B, hB⟩, ⟨i, hi⟩⟩ => by
          have hspec := Classical.choose_spec (Finpartition.mem_bot_iff.mp (e_part i).2)
          have hieq : Classical.choose (Finpartition.mem_bot_iff.mp (e_part i).2) = i :=
            Finset.singleton_injective hspec.2
          have hp : ξ.part i = B := ξ.part_eq_of_mem hB hi
          have hfst :
              (⟨ξ.part (Classical.choose (Finpartition.mem_bot_iff.mp (e_part i).2)),
                ξ.part_mem.2 (Finset.mem_univ _)⟩ : ξ.parts) = ⟨B, hB⟩ :=
            Subtype.ext (by simp only [hieq, hp])
          have hsnd :
              ∀ {Y : ξ.parts} (hYX : Y = ⟨B, hB⟩)
                (hy : Classical.choose (Finpartition.mem_bot_iff.mp (e_part i).2) ∈ Y.1),
                (⟨Y, ⟨Classical.choose (Finpartition.mem_bot_iff.mp (e_part i).2), hy⟩⟩ :
                  Σ Z : ξ.parts, Z.1) = ⟨⟨B, hB⟩, ⟨i, hi⟩⟩ := by
            intro Y hYX hy
            subst hYX
            congr 1
            exact Subtype.ext hieq
          exact hsnd hfst _ }
    have hprod_sig :=
      Fintype.prod_sigma (fun s : Σ X : ξ.parts, X.1 =>
        (ωs (e_part s.2.1)) ((e_sub s.2.1) (p s.2.1)) ((e_sub s.2.1) (q s.2.1)))
    rw [← hprod_sig]
    refine Finset.prod_equiv (M := ℂ) exEquiv (fun _ => by simp) fun Y _ => ?_
    have hspec := Classical.choose_spec (Finpartition.mem_bot_iff.mp Y.2)
    have hY_eq : Y = e_part (Classical.choose (Finpartition.mem_bot_iff.mp Y.2)) :=
      Subtype.ext hspec.2.symm
    conv_lhs => rw [hY_eq]
    congr 1
    · ext ⟨j, hj⟩
      rcases Finset.mem_singleton.mp hj with rfl
      rfl
    · ext ⟨j, hj⟩
      rcases Finset.mem_singleton.mp hj with rfl
      rfl
  rw [hfactor_bot, partitionTensorChannel_partitionTensor]
  congr 1
  funext X
  simp only [Φs, QuantumChannel.constState_apply]
  have htr_X : (Matrix.piKronecker (ω_sub X)).trace = 1 := by
    have htr_prod := Matrix.trace_piKronecker (ω_sub X)
    rw [htr_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    have htr_i := (hωs (e_part i.1)).trace
    simp only [Matrix.trace, Matrix.diag_apply, ω_sub, submatrix_apply] at htr_i ⊢
    rw [Equiv.sum_comp (e_sub i.1) fun j => ωs (e_part i.1) j j]
    exact htr_i
  rw [htr_X, one_smul]

/-! ### Quantum Instruments and `ξ-LOCC` / `LOCC` Operations -/

/-- A discrete quantum instrument on `Matrix m m ℂ` with finite outcome set `Ω`: a family of
completely positive trace-nonincreasing maps `ℰ_ω` summing to a trace-preserving quantum channel.
-/
structure QuantumInstrument (m : Type*) [Fintype m] [DecidableEq m]
    (Ω : Type*) [Fintype Ω] where
  /-- Completely positive sub-channel associated with classical outcome `ω : Ω`. -/
  op : Ω → (CStarMatrix m m ℂ →CP CStarMatrix m m ℂ)
  /-- Completeness: `∑ ω, ℰ_ω` is trace-preserving. -/
  tracePreserving_sum : ∀ X : Matrix m m ℂ,
    (∑ ω : Ω, CStarMatrix.ofMatrix.symm (op ω (CStarMatrix.ofMatrix X))).trace = X.trace

/-- Matrix action of outcome `ω` of a `QuantumInstrument`. -/
def QuantumInstrument.apply {m : Type*} [Fintype m] [DecidableEq m]
    {Ω : Type*} [Fintype Ω] (ℰ : QuantumInstrument m Ω) (ω : Ω) (X : Matrix m m ℂ) :
    Matrix m m ℂ :=
  CStarMatrix.ofMatrix.symm (ℰ.op ω (CStarMatrix.ofMatrix X))

theorem QuantumInstrument.apply_def {m : Type*} [Fintype m] [DecidableEq m]
    {Ω : Type*} [Fintype Ω] (ℰ : QuantumInstrument m Ω) (ω : Ω) (X : Matrix m m ℂ) :
    ℰ.apply ω X = CStarMatrix.ofMatrix.symm (ℰ.op ω (CStarMatrix.ofMatrix X)) :=
  rfl

/-- Sum of completely positive operators of a `QuantumInstrument`. -/
def sumCPMap {m : Type*} [Fintype m] [DecidableEq m]
    {Ω : Type*} [Fintype Ω] (ℰ : QuantumInstrument m Ω) :
    CStarMatrix m m ℂ →CP CStarMatrix m m ℂ :=
  let f : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix m m ℂ :=
    { toFun := fun A => ∑ ω : Ω, ℰ.op ω A
      map_add' := fun A B => by simp only [map_add, Finset.sum_add_distrib]
      map_smul' := fun c A => by simp only [map_smul, RingHom.id_apply, Finset.smul_sum] }
  { f with
    map_cstarMatrix_nonneg' := fun d M hM => by
      have hmap : M.map f = ∑ ω : Ω, M.map (ℰ.op ω) := by
        ext i j a b
        simp only [f, LinearMap.coe_mk, AddHom.coe_mk, CStarMatrix.map_apply,
          CStarMatrix.sum_apply]
      rw [hmap]
      exact Finset.sum_nonneg fun ω _ => (ℰ.op ω).map_cstarMatrix_nonneg' d M hM }

/-- Total (non-selective) quantum channel `∑ ω, ℰ_ω` of a `QuantumInstrument`. -/
def QuantumInstrument.totalChannel {m : Type*} [Fintype m] [DecidableEq m]
    {Ω : Type*} [Fintype Ω] (ℰ : QuantumInstrument m Ω) : QuantumChannel m m where
  toCPMap := sumCPMap ℰ
  tracePreserving' := fun X => by
    have happly :
        CStarMatrix.ofMatrix.symm (sumCPMap ℰ (CStarMatrix.ofMatrix X)) =
          ∑ ω : Ω, ℰ.apply ω X := by
      ext i j
      change CStarMatrix.ofMatrix.symm (∑ ω : Ω, ℰ.op ω (CStarMatrix.ofMatrix X)) i j =
        (∑ ω : Ω, ℰ.apply ω X) i j
      simp only [QuantumInstrument.apply, CStarMatrix.ofMatrix_symm_apply,
        CStarMatrix.sum_apply, Matrix.sum_apply]
    rw [happly]
    exact ℰ.tracePreserving_sum X

/-- Outcome probability `p_ω(ρ) = Tr(ℰ_ω(ρ))` of a quantum instrument on `ρ`. -/
def QuantumInstrument.prob {m : Type*} [Fintype m] [DecidableEq m]
    {Ω : Type*} [Fintype Ω] (ℰ : QuantumInstrument m Ω) (ω : Ω) (ρ : Matrix m m ℂ) : ℝ :=
  RCLike.re (ℰ.apply ω ρ).trace

theorem QuantumInstrument.prob_def {m : Type*} [Fintype m] [DecidableEq m]
    {Ω : Type*} [Fintype Ω] (ℰ : QuantumInstrument m Ω) (ω : Ω) (ρ : Matrix m m ℂ) :
    ℰ.prob ω ρ = RCLike.re (ℰ.apply ω ρ).trace :=
  rfl

/-- Post-measurement normalized state `ρ_ω = ℰ_ω(ρ) / Tr(ℰ_ω(ρ))` (totalized to `ρ` when
`p_ω(ρ) = 0`). -/
def QuantumInstrument.postState {m : Type*} [Fintype m] [DecidableEq m]
    {Ω : Type*} [Fintype Ω] (ℰ : QuantumInstrument m Ω) (ω : Ω) (ρ : Matrix m m ℂ) :
    Matrix m m ℂ :=
  if ℰ.prob ω ρ = 0 then ρ else (ℰ.prob ω ρ)⁻¹ • ℰ.apply ω ρ

theorem QuantumInstrument.postState_def {m : Type*} [Fintype m] [DecidableEq m]
    {Ω : Type*} [Fintype Ω] (ℰ : QuantumInstrument m Ω) (ω : Ω) (ρ : Matrix m m ℂ) :
    ℰ.postState ω ρ = if ℰ.prob ω ρ = 0 then ρ else (ℰ.prob ω ρ)⁻¹ • ℰ.apply ω ρ :=
  rfl

/-- Helper applying a map `Φ₀` on part `X₀` of a `ξ`-indexed family `ρs` and leaving all
other parts unchanged. -/
def applyOnPart {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*)
    (ξ : SetPart L) (X₀ : ξ.parts)
    (Φ₀ : H_X α X₀.1 → H_X α X₀.1)
    (ρs : ∀ X : ξ.parts, H_X α X.1) (X : ξ.parts) : H_X α X.1 :=
  if h : X = X₀ then h ▸ Φ₀ (h.symm ▸ ρs X) else ρs X

@[simp]
theorem applyOnPart_self {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*)
    (ξ : SetPart L) (X₀ : ξ.parts)
    (Φ₀ : H_X α X₀.1 → H_X α X₀.1)
    (ρs : ∀ X : ξ.parts, H_X α X.1) :
    applyOnPart α ξ X₀ Φ₀ ρs X₀ = Φ₀ (ρs X₀) := by
  simp [applyOnPart]

@[simp]
theorem applyOnPart_of_ne {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*)
    (ξ : SetPart L) {X₀ X : ξ.parts} (hne : X ≠ X₀)
    (Φ₀ : H_X α X₀.1 → H_X α X₀.1)
    (ρs : ∀ Y : ξ.parts, H_X α Y.1) :
    applyOnPart α ξ X₀ Φ₀ ρs X = ρs X := by
  simp [applyOnPart, hne]

/-- Embedding of a completely positive map `Ψ₀` on part `X₀ ∈ ξ.parts` tensored with the
identity map on all remaining parts `X ≠ X₀`. -/
def singlePartCPMap {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξ : SetPart L) (X₀ : ξ.parts)
    (Ψ₀ : CStarMatrix (∀ i : X₀.1, α i.1) (∀ i : X₀.1, α i.1) ℂ →CP
      CStarMatrix (∀ i : X₀.1, α i.1) (∀ i : X₀.1, α i.1) ℂ) :
    CStarMatrix (∀ i : L, α i) (∀ i : L, α i) ℂ →CP
      CStarMatrix (∀ i : L, α i) (∀ i : L, α i) ℂ :=
  let m₀ := ∀ i : X₀.1, α i.1
  let K₀ : (m₀ × m₀) → CStarMatrix m₀ m₀ ℂ := Classical.choose Ψ₀.exists_kraus
  let L₀ (s : m₀ × m₀) : Matrix m₀ m₀ ℂ := (CStarMatrix.ofMatrix.symm (K₀ s))ᴴ
  let L_pi (s : m₀ × m₀) :
      Matrix (∀ X : ξ.parts, ∀ i : X.1, α i.1) (∀ X : ξ.parts, ∀ i : X.1, α i.1) ℂ :=
    Matrix.piKronecker fun X : ξ.parts => if h : X = X₀ then h ▸ L₀ s else 1
  let e := partitionPiEquiv α ξ
  CStarMatrix.krausMap fun s : m₀ × m₀ => CStarMatrix.ofMatrix (((L_pi s).submatrix e e)ᴴ)

theorem singlePartCPMap_def {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξ : SetPart L) (X₀ : ξ.parts)
    (Ψ₀ : CStarMatrix (∀ i : X₀.1, α i.1) (∀ i : X₀.1, α i.1) ℂ →CP
      CStarMatrix (∀ i : X₀.1, α i.1) (∀ i : X₀.1, α i.1) ℂ) :
    singlePartCPMap α ξ X₀ Ψ₀ =
      let m₀ := ∀ i : X₀.1, α i.1
      let K₀ : (m₀ × m₀) → CStarMatrix m₀ m₀ ℂ := Classical.choose Ψ₀.exists_kraus
      let L₀ (s : m₀ × m₀) : Matrix m₀ m₀ ℂ := (CStarMatrix.ofMatrix.symm (K₀ s))ᴴ
      let L_pi (s : m₀ × m₀) :
          Matrix (∀ X : ξ.parts, ∀ i : X.1, α i.1) (∀ X : ξ.parts, ∀ i : X.1, α i.1) ℂ :=
        Matrix.piKronecker fun X : ξ.parts => if h : X = X₀ then h ▸ L₀ s else 1
      let e := partitionPiEquiv α ξ
      CStarMatrix.krausMap fun s : m₀ × m₀ => CStarMatrix.ofMatrix (((L_pi s).submatrix e e)ᴴ) :=
  rfl

theorem singlePartCPMap_apply {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξ : SetPart L) (X₀ : ξ.parts)
    (Ψ₀ : CStarMatrix (∀ i : X₀.1, α i.1) (∀ i : X₀.1, α i.1) ℂ →CP
      CStarMatrix (∀ i : X₀.1, α i.1) (∀ i : X₀.1, α i.1) ℂ)
    (A : Matrix (∀ i : L, α i) (∀ i : L, α i) ℂ) :
    let m₀ := ∀ i : X₀.1, α i.1
    let K₀ : (m₀ × m₀) → CStarMatrix m₀ m₀ ℂ := Classical.choose Ψ₀.exists_kraus
    let L₀ (s : m₀ × m₀) : Matrix m₀ m₀ ℂ := (CStarMatrix.ofMatrix.symm (K₀ s))ᴴ
    let e := partitionPiEquiv α ξ
    let L_glob (s : m₀ × m₀) : H_L α :=
      (Matrix.piKronecker fun X : ξ.parts => if h : X = X₀ then h ▸ L₀ s else 1).submatrix e e
    CStarMatrix.ofMatrix.symm (singlePartCPMap α ξ X₀ Ψ₀ (CStarMatrix.ofMatrix A)) =
      ∑ s : m₀ × m₀, L_glob s * A * (L_glob s)ᴴ := by
  dsimp only
  rw [singlePartCPMap_def]
  ext a b
  simp only [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.krausMap_apply,
    CStarMatrix.sum_apply, CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply,
    CStarMatrix.ofMatrix_apply, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply]
  refine Finset.sum_congr (M := ℂ) rfl fun s _ => ?_
  refine Finset.sum_congr (M := ℂ) rfl fun r _ => ?_
  congr 1
  refine Finset.sum_congr (M := ℂ) rfl fun u _ => ?_
  rw [star_star]

/-- Action of `singlePartCPMap` on a `ξ`-product matrix `partitionTensor α ξ ρs`. -/
theorem singlePartCPMap_partitionTensor {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξ : SetPart L) (X₀ : ξ.parts)
    (Ψ₀ : CStarMatrix (∀ i : X₀.1, α i.1) (∀ i : X₀.1, α i.1) ℂ →CP
      CStarMatrix (∀ i : X₀.1, α i.1) (∀ i : X₀.1, α i.1) ℂ)
    (ρs : ∀ X : ξ.parts, H_X α X.1) :
    CStarMatrix.ofMatrix.symm
        (singlePartCPMap α ξ X₀ Ψ₀ (CStarMatrix.ofMatrix (partitionTensor α ξ ρs))) =
      partitionTensor α ξ
        (applyOnPart α ξ X₀
          (fun M => CStarMatrix.ofMatrix.symm (Ψ₀ (CStarMatrix.ofMatrix M))) ρs) := by
  dsimp only [singlePartCPMap]
  set m₀ := ∀ i : X₀.1, α i.1
  set K₀ := Classical.choose Ψ₀.exists_kraus
  have hK₀ : ∀ A : CStarMatrix m₀ m₀ ℂ, Ψ₀ A = ∑ s : m₀ × m₀, star (K₀ s) * A * K₀ s :=
    Classical.choose_spec Ψ₀.exists_kraus
  let L₀ (s : m₀ × m₀) : Matrix m₀ m₀ ℂ := (CStarMatrix.ofMatrix.symm (K₀ s))ᴴ
  let L_pi (s : m₀ × m₀) :
      Matrix (∀ X : ξ.parts, ∀ i : X.1, α i.1) (∀ X : ξ.parts, ∀ i : X.1, α i.1) ℂ :=
    Matrix.piKronecker fun X : ξ.parts => if h : X = X₀ then h ▸ L₀ s else 1
  let e := partitionPiEquiv α ξ
  have happly :
      CStarMatrix.ofMatrix.symm
          ((CStarMatrix.krausMap fun s : m₀ × m₀ =>
              CStarMatrix.ofMatrix (((L_pi s).submatrix e e)ᴴ))
            (CStarMatrix.ofMatrix (partitionTensor α ξ ρs))) =
        ∑ s : m₀ × m₀,
          ((L_pi s).submatrix e e) * partitionTensor α ξ ρs * ((L_pi s).submatrix e e)ᴴ := by
    ext i j
    simp only [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.krausMap_apply,
      CStarMatrix.sum_apply, CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply,
      CStarMatrix.ofMatrix_apply, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply]
    refine Finset.sum_congr (M := ℂ) rfl fun s _ => ?_
    refine Finset.sum_congr (M := ℂ) rfl fun r _ => ?_
    congr 1
    refine Finset.sum_congr (M := ℂ) rfl fun u _ => ?_
    rw [star_star]
  rw [happly]
  have hterm (s : m₀ × m₀) :
      ((L_pi s).submatrix e e) * partitionTensor α ξ ρs * ((L_pi s).submatrix e e)ᴴ =
        (Matrix.piKronecker
          (applyOnPart α ξ X₀ (fun M => L₀ s * M * (L₀ s)ᴴ) ρs)).submatrix e e := by
    have hmul_sub :
        ((L_pi s).submatrix e e) * partitionTensor α ξ ρs * ((L_pi s).submatrix e e)ᴴ =
          (L_pi s * Matrix.piKronecker ρs * (L_pi s)ᴴ).submatrix e e := by
      ext a b
      simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, partitionTensor_def]
      refine Finset.sum_equiv (M := ℂ) e (fun _ => by simp) fun r _ => ?_
      congr 1
      refine Finset.sum_equiv (M := ℂ) e (fun _ => by simp) fun u _ => ?_
      rfl
    rw [hmul_sub]
    congr 1
    dsimp only [L_pi]
    rw [piKronecker_kraus_term]
    congr 1
    funext X
    by_cases hX : X = X₀
    · subst hX; simp
    · simp [hX]
  simp_rw [hterm]
  have hΨ₀ :
      CStarMatrix.ofMatrix.symm (Ψ₀ (CStarMatrix.ofMatrix (ρs X₀))) =
        ∑ s : m₀ × m₀, L₀ s * ρs X₀ * (L₀ s)ᴴ := by
    have h := congrArg CStarMatrix.ofMatrix.symm (hK₀ (CStarMatrix.ofMatrix (ρs X₀)))
    rw [h]
    ext a b
    simp only [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [L₀, conjTranspose_conjTranspose, Matrix.mul_apply, conjTranspose_apply,
      CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply, CStarMatrix.ofMatrix_symm_apply,
      CStarMatrix.star_apply]
    rfl
  ext a b
  simp only [Matrix.sum_apply, submatrix_apply, Matrix.piKronecker_apply, partitionTensor_def]
  have hprod_split (s : m₀ × m₀) :
      (∏ X : ξ.parts,
          applyOnPart α ξ X₀ (fun M => L₀ s * M * (L₀ s)ᴴ) ρs X (e a X) (e b X)) =
        (L₀ s * ρs X₀ * (L₀ s)ᴴ) (e a X₀) (e b X₀) *
          ∏ X ∈ Finset.univ.erase X₀, ρs X (e a X) (e b X) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ X₀)]
    simp only [applyOnPart_self]
    congr 1
    refine Finset.prod_congr rfl fun X hX => ?_
    have hne : X ≠ X₀ := (Finset.mem_erase.mp hX).1
    simp [hne]
  simp_rw [hprod_split, ← Finset.sum_mul, ← Matrix.sum_apply, ← hΨ₀]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ X₀)]
  simp only [applyOnPart_self]
  congr 1
  refine Finset.prod_congr rfl fun X hX => ?_
  have hne : X ≠ X₀ := (Finset.mem_erase.mp hX).1
  simp [hne]
  rfl

/-- Local quantum instrument on part `X₀ ∈ ξ.parts` acting as the identity on all other parts. -/
def singlePartInstrument {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξ : SetPart L) (X₀ : ξ.parts)
    {Ω : Type*} [Fintype Ω]
    (ℰ₀ : QuantumInstrument (∀ i : X₀.1, α i.1) Ω) :
    QuantumInstrument (∀ i : L, α i) Ω where
  op ω := singlePartCPMap α ξ X₀ (ℰ₀.op ω)
  tracePreserving_sum A := by
    let e := partitionPiEquiv α ξ
    let stepLin (ω : Ω) :
        Matrix (∀ i : L, α i) (∀ i : L, α i) ℂ →ₗ[ℂ]
          Matrix (∀ i : L, α i) (∀ i : L, α i) ℂ :=
      { toFun := fun B =>
          CStarMatrix.ofMatrix.symm (singlePartCPMap α ξ X₀ (ℰ₀.op ω) (CStarMatrix.ofMatrix B))
        map_add' := fun B C => by
          have hof :
              CStarMatrix.ofMatrix (B + C) = CStarMatrix.ofMatrix B + CStarMatrix.ofMatrix C := rfl
          rw [hof, map_add]
          rfl
        map_smul' := fun c B => by
          have hof : CStarMatrix.ofMatrix (c • B) = c • CStarMatrix.ofMatrix B := rfl
          rw [hof, map_smul]
          rfl }
    have hsingle (σ τ : ∀ i : L, α i) :
        (∑ ω : Ω, stepLin ω (Matrix.single σ τ (1 : ℂ))).trace =
          (Matrix.single σ τ (1 : ℂ)).trace := by
      have hsing_pt :
          Matrix.single σ τ (1 : ℂ) =
            partitionTensor α ξ fun X : ξ.parts => Matrix.single (e σ X) (e τ X) (1 : ℂ) := by
        ext p q
        simp only [Matrix.single_apply, partitionTensor_apply]
        have he_eq (x : ∀ i : L, α i) (X : ξ.parts) : e x X = fun i : X.1 => x i.1 := rfl
        by_cases h : σ = p ∧ τ = q
        · rcases h with ⟨rfl, rfl⟩
          simp [he_eq]
        · rw [ite_eq_right_iff.mpr (fun h1 => absurd h1 h)]
          have hnot : ¬ (∀ X, e σ X = e p X) ∨ ¬ (∀ X, e τ X = e q X) := by
            rw [← not_and_or]
            rintro ⟨hp, hq⟩
            apply h
            exact ⟨e.injective (funext hp), e.injective (funext hq)⟩
          rcases hnot with hp | hq
          · push Not at hp
            obtain ⟨X, hX⟩ := hp
            symm
            exact Finset.prod_eq_zero (Finset.mem_univ X)
              (by rw [ite_eq_right_iff]; intro h1; exact absurd h1.1 hX)
          · push Not at hq
            obtain ⟨X, hX⟩ := hq
            symm
            exact Finset.prod_eq_zero (Finset.mem_univ X)
              (by rw [ite_eq_right_iff]; intro h1; exact absurd h1.2 hX)
      have hω_step (ω : Ω) :
          stepLin ω (Matrix.single σ τ (1 : ℂ)) =
            partitionTensor α ξ
              (applyOnPart α ξ X₀
                (fun M => CStarMatrix.ofMatrix.symm (ℰ₀.op ω (CStarMatrix.ofMatrix M)))
                (fun X : ξ.parts => Matrix.single (e σ X) (e τ X) (1 : ℂ))) := by
        dsimp only [stepLin, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hsing_pt]
        exact singlePartCPMap_partitionTensor α ξ X₀ (ℰ₀.op ω) _
      rw [Matrix.trace_sum]
      simp_rw [hω_step, trace_partitionTensor]
      have hsplit (ω : Ω) :
          (∏ X : ξ.parts,
              (applyOnPart α ξ X₀
                (fun M => CStarMatrix.ofMatrix.symm (ℰ₀.op ω (CStarMatrix.ofMatrix M)))
                (fun Y : ξ.parts => Matrix.single (e σ Y) (e τ Y) (1 : ℂ)) X).trace) =
            (CStarMatrix.ofMatrix.symm
                (ℰ₀.op ω (CStarMatrix.ofMatrix (Matrix.single (e σ X₀) (e τ X₀) 1)))).trace *
              ∏ X ∈ Finset.univ.erase X₀, (Matrix.single (e σ X) (e τ X) (1 : ℂ)).trace := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ X₀)]
        simp only [applyOnPart_self]
        congr 1
        refine Finset.prod_congr rfl fun X hX => ?_
        have hne : X ≠ X₀ := (Finset.mem_erase.mp hX).1
        congr 1
        exact applyOnPart_of_ne α ξ hne
          (fun M => CStarMatrix.ofMatrix.symm (ℰ₀.op ω (CStarMatrix.ofMatrix M)))
          (fun Y : ξ.parts => Matrix.single (e σ Y) (e τ Y) (1 : ℂ))
      simp_rw [hsplit, ← Finset.sum_mul]
      rw [← Matrix.trace_sum, ℰ₀.tracePreserving_sum,
        Finset.mul_prod_erase Finset.univ
          (fun X : ξ.parts => (Matrix.single (e σ X) (e τ X) (1 : ℂ)).trace)
          (Finset.mem_univ X₀),
        ← trace_partitionTensor, ← hsing_pt]
    have hsing_smul (σ τ : ∀ i : L, α i) :
        Matrix.single σ τ (A σ τ) = A σ τ • Matrix.single σ τ (1 : ℂ) := by
      ext a b
      simp [Matrix.single_apply]
    change (∑ ω : Ω, stepLin ω A).trace = A.trace
    rw [Matrix.matrix_eq_sum_single A]
    simp_rw [map_sum, hsing_smul, map_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← Finset.mul_sum, ← Matrix.trace_sum, hsingle σ τ]

/-- Trivial single-outcome identity quantum instrument. -/
def QuantumInstrument.trivial (m : Type*) [Fintype m] [DecidableEq m] :
    QuantumInstrument m Unit where
  op _ := (QuantumChannel.id m).toCPMap
  tracePreserving_sum X := by
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    exact (QuantumChannel.id m).trace_map X

@[simp]
theorem QuantumInstrument.trivial_apply {m : Type*} [Fintype m] [DecidableEq m]
    (ω : Unit) (X : Matrix m m ℂ) :
    (QuantumInstrument.trivial m).apply ω X = X :=
  QuantumChannel.id_apply X

/-- Sequential composition of a quantum instrument `ℰ₁` with outcome-conditioned quantum
instruments `ℰ₂ : Ω₁ → QuantumInstrument m Ω₂`. -/
def QuantumInstrument.comp {m : Type*} [Fintype m] [DecidableEq m]
    {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (ℰ₁ : QuantumInstrument m Ω₁) (ℰ₂ : Ω₁ → QuantumInstrument m Ω₂) :
    QuantumInstrument m (Ω₁ × Ω₂) where
  op p :=
    { (ℰ₂ p.1).op p.2 |>.toLinearMap.comp (ℰ₁.op p.1).toLinearMap with
      map_cstarMatrix_nonneg' := fun d M hM => by
        have hcomp :
            M.map ((ℰ₂ p.1).op p.2 |>.toLinearMap.comp (ℰ₁.op p.1).toLinearMap) =
              (M.map (ℰ₁.op p.1)).map ((ℰ₂ p.1).op p.2) := by
          ext i j a b; rfl
        rw [hcomp]
        exact ((ℰ₂ p.1).op p.2).map_cstarMatrix_nonneg' d _
          ((ℰ₁.op p.1).map_cstarMatrix_nonneg' d M hM) }
  tracePreserving_sum X := by
    rw [Fintype.sum_prod_type]
    have hrow (ω₁ : Ω₁) :
        (∑ ω₂ : Ω₂, CStarMatrix.ofMatrix.symm
            (((ℰ₂ ω₁).op ω₂) ((ℰ₁.op ω₁) (CStarMatrix.ofMatrix X)))).trace =
          (CStarMatrix.ofMatrix.symm (ℰ₁.op ω₁ (CStarMatrix.ofMatrix X))).trace := by
      have hinner := (ℰ₂ ω₁).tracePreserving_sum
        (CStarMatrix.ofMatrix.symm (ℰ₁.op ω₁ (CStarMatrix.ofMatrix X)))
      have heq :
          (∑ ω₂ : Ω₂, CStarMatrix.ofMatrix.symm
              (((ℰ₂ ω₁).op ω₂) ((ℰ₁.op ω₁) (CStarMatrix.ofMatrix X)))) =
            ∑ ω₂ : Ω₂, CStarMatrix.ofMatrix.symm
              (((ℰ₂ ω₁).op ω₂) (CStarMatrix.ofMatrix
                (CStarMatrix.ofMatrix.symm (ℰ₁.op ω₁ (CStarMatrix.ofMatrix X))))) := by
        refine Finset.sum_congr rfl fun ω₂ _ => ?_
        rw [CStarMatrix.ofMatrix.apply_symm_apply]
      rw [heq]
      exact hinner
    have hsum_row :
        (∑ ω₁ : Ω₁, ∑ ω₂ : Ω₂, CStarMatrix.ofMatrix.symm
            (((ℰ₂ ω₁).op ω₂) ((ℰ₁.op ω₁) (CStarMatrix.ofMatrix X)))).trace =
          (∑ ω₁ : Ω₁, CStarMatrix.ofMatrix.symm
            (ℰ₁.op ω₁ (CStarMatrix.ofMatrix X))).trace := by
      rw [Matrix.trace_sum, Matrix.trace_sum]
      exact Finset.sum_congr rfl fun ω₁ _ => hrow ω₁
    exact hsum_row.trans (ℰ₁.tracePreserving_sum X)

@[simp]
theorem QuantumInstrument.comp_apply {m : Type*} [Fintype m] [DecidableEq m]
    {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (ℰ₁ : QuantumInstrument m Ω₁) (ℰ₂ : Ω₁ → QuantumInstrument m Ω₂)
    (ω₁ : Ω₁) (ω₂ : Ω₂) (X : Matrix m m ℂ) :
    (ℰ₁.comp ℰ₂).apply (ω₁, ω₂) X = (ℰ₂ ω₁).apply ω₂ (ℰ₁.apply ω₁ X) := by
  simp only [QuantumInstrument.apply, QuantumInstrument.comp]
  rw [← CStarMatrix.ofMatrix.apply_symm_apply (ℰ₁.op ω₁ (CStarMatrix.ofMatrix X))]
  rfl

/-- A `ξ`-LOCC instrument (finite-round one-way/two-way LOCC protocol relative to `ξ`):
inductively generated by local instruments on single parts `X₀ ∈ ξ.parts` followed by
classical-communication-conditioned `ξ`-LOCC instruments. -/
inductive IsXiLOCCInstrument {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξ : SetPart L) :
    {Ω : Type} → [Fintype Ω] → QuantumInstrument (∀ i : L, α i) Ω → Prop where
  | trivial :
      IsXiLOCCInstrument α ξ (QuantumInstrument.trivial (∀ i : L, α i))
  | single_part (X₀ : ξ.parts) {Ω : Type} [Fintype Ω]
      (ℰ₀ : QuantumInstrument (∀ i : X₀.1, α i.1) Ω) :
      IsXiLOCCInstrument α ξ (singlePartInstrument α ξ X₀ ℰ₀)
  | step {Ω₁ Ω₂ : Type} [Fintype Ω₁] [Fintype Ω₂]
      (ℰ₁ : QuantumInstrument (∀ i : L, α i) Ω₁)
      (h₁ : IsXiLOCCInstrument α ξ ℰ₁)
      (ℰ₂ : Ω₁ → QuantumInstrument (∀ i : L, α i) Ω₂)
      (h₂ : ∀ ω₁ : Ω₁, IsXiLOCCInstrument α ξ (ℰ₂ ω₁)) :
      IsXiLOCCInstrument α ξ (ℰ₁.comp ℰ₂)

/-- A quantum channel `Φ` on `H_L α` is a `ξ-LOCC` channel if it is the total channel of a
`ξ-LOCC` instrument. -/
def IsXiLOCCChannel {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξ : SetPart L) (Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (ℰ : QuantumInstrument (∀ i : L, α i) Ω),
    IsXiLOCCInstrument α ξ ℰ ∧ Φ = ℰ.totalChannel

theorem isXiLOCCChannel_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξ : SetPart L) (Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)) :
    IsXiLOCCChannel α ξ Φ ↔
      ∃ (Ω : Type) (_ : Fintype Ω) (ℰ : QuantumInstrument (∀ i : L, α i) Ω),
        IsXiLOCCInstrument α ξ ℰ ∧ Φ = ℰ.totalChannel :=
  Iff.rfl

/-- An `LOCC` instrument (`⊥`-LOCC). -/
def IsLOCCInstrument {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {Ω : Type} [Fintype Ω] (ℰ : QuantumInstrument (∀ i : L, α i) Ω) : Prop :=
  IsXiLOCCInstrument α ⊥ ℰ

theorem isLOCCInstrument_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {Ω : Type} [Fintype Ω] (ℰ : QuantumInstrument (∀ i : L, α i) Ω) :
    IsLOCCInstrument α ℰ ↔ IsXiLOCCInstrument α ⊥ ℰ :=
  Iff.rfl

/-- An `LOCC` channel (`⊥`-LOCC). -/
def IsLOCCChannel {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)) : Prop :=
  IsXiLOCCChannel α ⊥ Φ

theorem isLOCCChannel_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)) :
    IsLOCCChannel α Φ ↔ IsXiLOCCChannel α ⊥ Φ :=
  Iff.rfl

theorem isLOChannel_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (Φ : QuantumChannel (∀ i : L, α i) (∀ i : L, α i)) :
    IsLOChannel α Φ ↔ IsXiLOChannel α ⊥ Φ :=
  Iff.rfl

end LocalOperations

end Papers.arxiv_1906_10798
