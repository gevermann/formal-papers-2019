module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeffrey W. Miller, "Asymptotic normality, concentration, and coverage of generalized posteriors",
arXiv:1907.09611 (v2), https://arxiv.org/abs/1907.09611v2. Original paper copyright (c) 2019-2021
Jeffrey W. Miller, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.ParameterSeparableGradient.Basic
public import PaperLib.Dynamics.Ergodic.TempelmanErgodic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.ProductMeasure

import PaperLib.Dynamics.Ergodic.SkewShiftMixing
import PaperLib.Dynamics.Ergodic.TempelmanErgodic.AveragingExamples
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Stationary ergodic lattice theorems for Gaussian Markov random fields and Ising models

This module formalizes the stationary ergodic lattice strong laws of large numbers and shift-factor
invariance results from Jeffrey W. Miller, *Asymptotic normality, concentration, and coverage of
generalized posteriors* (`arXiv:1907.09611`, v2). Given an $R$-monotone bijection
$v : \mathbb{N} \simeq \mathbb{Z}^m$ with $R(j) = \max_k |j_k|$ and a real-valued lattice random
field stationary under all coordinate shifts and ergodic under at least one coordinate shift, cube
averages converge almost surely by the multivariate pointwise ergodic theorem on $\mathbb{Z}^m$,
while partial cube shells are controlled in $L^2$ via the binomial shell ratio bound
$((2r + 1)^m - (2r - 1)^m) / (2r + 1)^m \le 3^m / r$, Markov's inequality, and the Borel–Cantelli
lemma. Specializing to nearest-neighbor observables yields the almost-sure convergence hypotheses
for Gaussian Markov random field and Ising pseudolikelihoods, instantiated on an explicit i.i.d.
Rademacher lattice witness on $\mathbb{Z}^1$.

## Main declarations
* `measurePreserving_map_iff_identDistrib`, `measurePreserving_and_ergodic_comp_commute`,
  `identDistrib_and_ergodic_comp_commute`: invariance and ergodicity preservation under commuting
  measurable self-maps.
* `latticeShift`, `latticeCoordShift`, `latticeFactorMap`, `latticeFactorMap_comp_latticeShift`,
  `latticeFactorMap_comp_latticeCoordShift`,
  `isMeasurePreservingAddAction_latticeShift_of_coordShift`,
  `isErgodicAddAction_latticeShift_of_coordShift`: canonical $\mathbb{Z}^m$ shift action,
  shift-equivariant factor maps, and generation from coordinate shifts.
* `latticeSupNorm`, `latticeCube`, `latticeCube_shell_ratio_le`, `one_le_of_equiv_int_pi`,
  `tendsto_ae_avg_of_monotone_latticeSupNorm`: $\ell^\infty$ lattice cube geometry, binomial shell
  bound, and the $R$-monotone lattice $L^2$ strong law of large numbers.
* `latticeUnitSteps`, `latticeNeighbors`, `latticeNeighborIndices`, `latticeNeighborVec`,
  `latticeNeighborSum`, `grf_ergodic_slln`, `grf_ergodic_slln_of_memLp`, `isingCondProb`,
  `ising_ergodic_slln`, `ising_ergodic_slln_of_spins`: nearest-neighbor lattice observables and
  strong laws for Gaussian Markov random field and Ising pseudolikelihoods.
* `intLatticeOneEquiv`, `rademacherLatticeMeasure`, `rademacherLatticeProcess`,
  `grf_and_ising_ergodic_rademacher_witness`: concrete non-degenerate stationary ergodic Rademacher
  lattice witness on $\mathbb{Z}^1$.

## Source correspondence
* `section:generalized-proof` (`arXiv:1907.09611v2`).
* `lemma:stationary-ergodic` — `measurePreserving_and_ergodic_comp_commute`,
  `identDistrib_and_ergodic_comp_commute`, `latticeFactorMap_comp_latticeCoordShift`,
  `measurePreserving_and_ergodic_latticeFactorMap`.
* `equation:ergodic`, `equation:ergodic-markov`, `equation:ergodic-bound` —
  `latticeCube_shell_ratio_le`, `tendsto_ae_avg_of_monotone_latticeSupNorm`.
* `theorem:grf-ergodic` — `grf_ergodic_slln`, `grf_ergodic_slln_of_memLp`.
* `theorem:ising-ergodic` — `ising_ergodic_slln`, `ising_ergodic_slln_of_spins`.

## Formalization Notes
None.
-/

public section

noncomputable section

open Filter Function MeasureTheory PaperLib.MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix.Norms.Frobenius NNReal symmDiff Topology

namespace Papers.arxiv_1907_09611

/-! ### 1. Commuting Factors and $\mathbb{Z}^m$ Coordinate Shift Generation -/

section StationaryErgodicFactors

/-- Equivalence between pushforward invariance `MeasurePreserving T (P.map ξ) (P.map ξ)` and
distributional equality `IdentDistrib (T ∘ ξ) ξ P P` for measurable `ξ` and `T`. -/
theorem measurePreserving_map_iff_identDistrib {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {ξ : Ω → S} {T : S → S} (hξ : Measurable ξ) (hT : Measurable T) :
    MeasurePreserving T (P.map ξ) (P.map ξ) ↔ IdentDistrib (T ∘ ξ) ξ P P := by
  refine ⟨fun hmp ↦ ⟨(hT.comp hξ).aemeasurable, hξ.aemeasurable, ?_⟩,
    fun hid ↦ ⟨hT, ?_⟩⟩
  · rw [← Measure.map_map hT hξ]
    exact hmp.map_eq
  · rw [Measure.map_map hT hξ]
    exact hid.map_eq

/-- Preservation of stationarity (`IdentDistrib` and `MeasurePreserving`) and ergodicity under a
measurable self-map `f : S → S` commuting with `T : S → S`. -/
theorem measurePreserving_and_ergodic_comp_commute {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {P : Measure Ω} {ξ : Ω → S} {T f : S → S} (hξ : Measurable ξ)
    (hT : Measurable T) (hT_mp : MeasurePreserving T (P.map ξ) (P.map ξ)) (hf : Measurable f)
    (hcomm : f ∘ T = T ∘ f) :
    IdentDistrib (T ∘ f ∘ ξ) (f ∘ ξ) P P ∧
      MeasurePreserving T (P.map (f ∘ ξ)) (P.map (f ∘ ξ)) ∧
      (Ergodic T (P.map ξ) → Ergodic T (P.map (f ∘ ξ))) := by
  have hf_mp : MeasurePreserving f (P.map ξ) (P.map (f ∘ ξ)) :=
    ⟨hf, by rw [Measure.map_map hf hξ]⟩
  have hsemi : Semiconj f T T := congr_fun hcomm
  have hmp_f : MeasurePreserving T (P.map (f ∘ ξ)) (P.map (f ∘ ξ)) :=
    hf_mp.of_semiconj hT_mp hsemi hT
  exact ⟨(measurePreserving_map_iff_identDistrib (hf.comp hξ) hT).mp hmp_f, hmp_f,
    fun herg ↦ hf_mp.ergodic_of_ergodic_semiconj herg hT hsemi⟩

/-- Random-element `IdentDistrib` form of stationarity and ergodicity preservation under a
commuting measurable self-map `f : S → S`. -/
theorem identDistrib_and_ergodic_comp_commute {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {P : Measure Ω} {ξ : Ω → S} {T f : S → S} (hξ : Measurable ξ)
    (hT : Measurable T) (hT_id : IdentDistrib (T ∘ ξ) ξ P P) (hf : Measurable f)
    (hcomm : f ∘ T = T ∘ f) :
    IdentDistrib (T ∘ f ∘ ξ) (f ∘ ξ) P P ∧
      MeasurePreserving T (P.map (f ∘ ξ)) (P.map (f ∘ ξ)) ∧
      (Ergodic T (P.map ξ) → Ergodic T (P.map (f ∘ ξ))) :=
  measurePreserving_and_ergodic_comp_commute hξ hT
    ((measurePreserving_map_iff_identDistrib hξ hT).mpr hT_id) hf hcomm

/-- Canonical lattice translation `(latticeShift j x) i = x (i + j)` on configuration space
`(Fin m → ℤ) → α`. -/
def latticeShift {m : ℕ} {α : Type*} (j : Fin m → ℤ) (x : (Fin m → ℤ) → α) : (Fin m → ℤ) → α :=
  fun i ↦ x (i + j)

lemma latticeShift_def {m : ℕ} {α : Type*} (j : Fin m → ℤ) (x : (Fin m → ℤ) → α) :
    latticeShift j x = fun i ↦ x (i + j) := by rfl

@[simp, grind =] lemma latticeShift_apply {m : ℕ} {α : Type*} (j : Fin m → ℤ)
    (x : (Fin m → ℤ) → α) (i : Fin m → ℤ) : latticeShift j x i = x (i + j) := by rfl

@[simp, grind =] lemma latticeShift_zero {m : ℕ} {α : Type*} (x : (Fin m → ℤ) → α) :
    latticeShift 0 x = x := by ext i; simp

lemma latticeShift_add {m : ℕ} {α : Type*} (g h : Fin m → ℤ) (x : (Fin m → ℤ) → α) :
    latticeShift (g + h) x = latticeShift g (latticeShift h x) := by ext i; simp [add_assoc]

/-- Measurability of `latticeShift j` on product configuration space. -/
theorem measurable_latticeShift {m : ℕ} {α : Type*} [MeasurableSpace α] (j : Fin m → ℤ) :
    Measurable (latticeShift (m := m) (α := α) j) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (i + j)

/-- Joint measurability of `(j, x) ↦ latticeShift j x`. -/
theorem measurable_uncurry_latticeShift {m : ℕ} {α : Type*} [MeasurableSpace α] :
    Measurable (Function.uncurry (latticeShift (m := m) (α := α))) := by
  refine Measurable.of_eval fun i s hs ↦ ?_
  have heq : (fun c : (Fin m → ℤ) × ((Fin m → ℤ) → α) ↦ uncurry latticeShift c i) ⁻¹' s =
      ⋃ j : Fin m → ℤ, {j} ×ˢ ((fun x : (Fin m → ℤ) → α ↦ x (i + j)) ⁻¹' s) := by
    ext ⟨j, x⟩; simp
  rw [heq]
  exact MeasurableSet.iUnion fun j ↦
    (measurableSet_singleton j).prod (measurable_pi_apply (i + j) hs)

/-- Unit coordinate lattice shift `T_k = latticeShift (Pi.single k 1)` in direction `k : Fin m`. -/
def latticeCoordShift {m : ℕ} {α : Type*} (k : Fin m) :
    ((Fin m → ℤ) → α) → ((Fin m → ℤ) → α) :=
  latticeShift (Pi.single k 1)

lemma latticeCoordShift_def {m : ℕ} {α : Type*} (k : Fin m) :
    latticeCoordShift (α := α) k = latticeShift (Pi.single k 1) := by rfl

@[simp, grind =] lemma latticeCoordShift_apply {m : ℕ} {α : Type*} (k : Fin m)
    (x : (Fin m → ℤ) → α) (i : Fin m → ℤ) : latticeCoordShift k x i = x (i + Pi.single k 1) := by
  rfl

/-- Shift-equivariant factor field `(latticeFactorMap φ x) j = φ (latticeShift j x)`. -/
def latticeFactorMap {m : ℕ} {α β : Type*} (φ : ((Fin m → ℤ) → α) → β)
    (x : (Fin m → ℤ) → α) : (Fin m → ℤ) → β :=
  fun j ↦ φ (latticeShift j x)

lemma latticeFactorMap_def {m : ℕ} {α β : Type*} (φ : ((Fin m → ℤ) → α) → β)
    (x : (Fin m → ℤ) → α) :
    latticeFactorMap φ x = fun j ↦ φ (latticeShift j x) := by rfl

@[simp, grind =] lemma latticeFactorMap_apply {m : ℕ} {α β : Type*} (φ : ((Fin m → ℤ) → α) → β)
    (x : (Fin m → ℤ) → α) (j : Fin m → ℤ) : latticeFactorMap φ x j = φ (latticeShift j x) := by rfl

/-- Measurability of `latticeFactorMap φ` when `φ` is measurable. -/
theorem measurable_latticeFactorMap {m : ℕ} {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {φ : ((Fin m → ℤ) → α) → β} (hφ : Measurable φ) :
    Measurable (latticeFactorMap φ) :=
  Measurable.of_eval fun j ↦ hφ.comp (measurable_latticeShift j)

/-- `latticeFactorMap φ` commutes with every lattice translation `latticeShift j`. -/
theorem latticeFactorMap_comp_latticeShift {m : ℕ} {α β : Type*} (φ : ((Fin m → ℤ) → α) → β)
    (j : Fin m → ℤ) :
    latticeFactorMap φ ∘ latticeShift j = latticeShift j ∘ latticeFactorMap φ := by
  ext x i; simp [latticeShift_add]

/-- `latticeFactorMap φ` commutes with every coordinate shift `latticeCoordShift k`. -/
theorem latticeFactorMap_comp_latticeCoordShift {m : ℕ} {α β : Type*}
    (φ : ((Fin m → ℤ) → α) → β) (k : Fin m) :
    latticeFactorMap φ ∘ latticeCoordShift k = latticeCoordShift k ∘ latticeFactorMap φ :=
  latticeFactorMap_comp_latticeShift φ (Pi.single k 1)

/-- Stationarity and ergodicity of `latticeFactorMap φ ∘ ξ` with respect to `latticeCoordShift k`
from `measurePreserving_and_ergodic_comp_commute`. -/
theorem measurePreserving_and_ergodic_latticeFactorMap {m : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} {ξ : Ω → (Fin m → ℤ) → α} {φ : ((Fin m → ℤ) → α) → α}
    (hξ : Measurable ξ) (hφ : Measurable φ) (k : Fin m)
    (hstat : MeasurePreserving (latticeCoordShift k) (P.map ξ) (P.map ξ)) :
    IdentDistrib (latticeCoordShift k ∘ latticeFactorMap φ ∘ ξ) (latticeFactorMap φ ∘ ξ) P P ∧
      MeasurePreserving (latticeCoordShift k)
        (P.map (latticeFactorMap φ ∘ ξ)) (P.map (latticeFactorMap φ ∘ ξ)) ∧
      (Ergodic (latticeCoordShift k) (P.map ξ) →
        Ergodic (latticeCoordShift k) (P.map (latticeFactorMap φ ∘ ξ))) :=
  measurePreserving_and_ergodic_comp_commute hξ (measurable_latticeShift _) hstat
    (measurable_latticeFactorMap hφ) (latticeFactorMap_comp_latticeCoordShift φ k)

private def latticeShiftMeasurableEquiv {m : ℕ} {α : Type*} [MeasurableSpace α]
    (j : Fin m → ℤ) : ((Fin m → ℤ) → α) ≃ᵐ ((Fin m → ℤ) → α) where
  toFun := latticeShift j
  invFun := latticeShift (-j)
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  measurable_toFun := measurable_latticeShift j
  measurable_invFun := measurable_latticeShift (-j)

private lemma measurePreserving_latticeShift_single_nat {m : ℕ} {α : Type*} [MeasurableSpace α]
    {μ : Measure ((Fin m → ℤ) → α)} (k : Fin m)
    (hk : MeasurePreserving (latticeCoordShift k) μ μ) :
    ∀ n : ℕ, MeasurePreserving (latticeShift (Pi.single k (n : ℤ))) μ μ
  | 0 => by
      have h0 : latticeShift (α := α) (Pi.single k ((0 : ℕ) : ℤ)) = id := by ext x i; simp
      rw [h0]; exact MeasurePreserving.id μ
  | n + 1 => by
      have hstep : latticeShift (α := α) (Pi.single k ((n + 1 : ℕ) : ℤ)) =
          latticeCoordShift k ∘ latticeShift (Pi.single k (n : ℤ)) := by
        ext x i; simp only [latticeShift_apply, comp_apply, latticeCoordShift_apply]
        congr 1; rw [Nat.cast_add, Nat.cast_one, add_comm (n : ℤ) 1, Pi.single_add, add_assoc]
      rw [hstep]; exact hk.comp (measurePreserving_latticeShift_single_nat k hk n)

private lemma measurePreserving_latticeShift_single {m : ℕ} {α : Type*} [MeasurableSpace α]
    {μ : Measure ((Fin m → ℤ) → α)} (k : Fin m)
    (hk : MeasurePreserving (latticeCoordShift k) μ μ) (c : ℤ) :
    MeasurePreserving (latticeShift (Pi.single k c)) μ μ := by
  rcases Int.eq_nat_or_neg c with ⟨n, rfl | rfl⟩
  · exact measurePreserving_latticeShift_single_nat k hk n
  · have hsymm := (measurePreserving_latticeShift_single_nat k hk n).symm
      (latticeShiftMeasurableEquiv (Pi.single k (n : ℤ)))
    have heq : ⇑(latticeShiftMeasurableEquiv (α := α) (Pi.single k (n : ℤ))).symm =
        latticeShift (Pi.single k (-(n : ℤ))) := by
      ext x i; simp [latticeShiftMeasurableEquiv, Pi.single_neg]
    rwa [heq] at hsymm

/-- Invariance of a measure on `(Fin m → ℤ) → α` under all unit coordinate shifts
`latticeCoordShift k` implies `IsMeasurePreservingAddAction latticeShift μ` for the full
$\mathbb{Z}^m$ lattice action. -/
theorem isMeasurePreservingAddAction_latticeShift_of_coordShift {m : ℕ} {α : Type*}
    [MeasurableSpace α] {μ : Measure ((Fin m → ℤ) → α)}
    (hstat : ∀ k : Fin m, MeasurePreserving (latticeCoordShift k) μ μ) :
    IsMeasurePreservingAddAction latticeShift μ := by
  refine ⟨latticeShift_zero, latticeShift_add, measurable_uncurry_latticeShift, fun j ↦ ?_⟩
  have hsum_mp : ∀ s : Finset (Fin m),
      MeasurePreserving (latticeShift (∑ k ∈ s, Pi.single k (j k))) μ μ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        have h0 : latticeShift (α := α) (0 : Fin m → ℤ) = id := by ext x i; simp
        simpa [h0] using MeasurePreserving.id μ
    | @insert k s hks ih =>
        have hins : latticeShift (α := α) (∑ l ∈ insert k s, Pi.single l (j l)) =
            latticeShift (Pi.single k (j k)) ∘ latticeShift (∑ l ∈ s, Pi.single l (j l)) := by
          ext x i; simp [Finset.sum_insert hks, add_assoc]
        rw [hins]
        exact (measurePreserving_latticeShift_single k (hstat k) (j k)).comp ih
  have hj : (∑ k : Fin m, Pi.single k (j k)) = j := by
    ext i; simp
  simpa [hj] using hsum_mp Finset.univ

/-- Ergodicity of a measure on `(Fin m → ℤ) → α` under at least one coordinate shift
`latticeCoordShift k₀` implies `IsErgodicAddAction latticeShift μ`. -/
theorem isErgodicAddAction_latticeShift_of_coordShift {m : ℕ} {α : Type*} [MeasurableSpace α]
    {μ : Measure ((Fin m → ℤ) → α)}
    (herg : ∃ k₀ : Fin m, Ergodic (latticeCoordShift k₀) μ) :
    IsErgodicAddAction latticeShift μ := by
  rcases herg with ⟨k₀, hk₀⟩
  intro s hs
  exact hk₀.measure_self_or_compl_eq_zero hs.1.nullMeasurableSet
    (preimage_ae_eq_of_measurableSet_addActionInvariantSigma hs (Pi.single k₀ 1))

end StationaryErgodicFactors

/-! ### 2. Lattice Cube Shell Geometry and the $R$-Monotone $L^2$ Ergodic Theorem -/

section LatticeCubeErgodic

/-- Lattice $\ell^\infty$ radius $R(j) = \max_k |j_k|$ on `Fin m → ℤ`. -/
def latticeSupNorm {m : ℕ} (j : Fin m → ℤ) : ℕ :=
  Finset.univ.sup fun k ↦ (j k).natAbs

lemma latticeSupNorm_def {m : ℕ} (j : Fin m → ℤ) :
    latticeSupNorm j = Finset.univ.sup fun k ↦ (j k).natAbs := by rfl

@[simp, grind =]
lemma latticeSupNorm_zero {m : ℕ} : latticeSupNorm (0 : Fin m → ℤ) = 0 := by
  simp [latticeSupNorm]

@[simp, grind =]
lemma latticeSupNorm_neg {m : ℕ} (j : Fin m → ℤ) : latticeSupNorm (-j) = latticeSupNorm j := by
  simp [latticeSupNorm]

@[simp, grind =]
lemma latticeSupNorm_le_iff {m : ℕ} (j : Fin m → ℤ) (r : ℕ) :
    latticeSupNorm j ≤ r ↔ ∀ k : Fin m, (j k).natAbs ≤ r := by
  simp [latticeSupNorm]

@[simp, grind =]
lemma latticeSupNorm_eq_zero_iff {m : ℕ} (j : Fin m → ℤ) :
    latticeSupNorm j = 0 ↔ j = 0 := by
  rw [← Nat.le_zero, latticeSupNorm_le_iff]
  refine ⟨fun h ↦ funext fun k ↦ Int.natAbs_eq_zero.mp (Nat.le_zero.mp (h k)), ?_⟩
  rintro rfl k; simp

/-- Symmetric $\ell^\infty$ lattice cube $B_r = \{-r, \dots, r\}^m \subseteq \mathbb{Z}^m$. -/
def latticeCube (m r : ℕ) : Finset (Fin m → ℤ) :=
  Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-(r : ℤ)) (r : ℤ)

lemma latticeCube_def (m r : ℕ) :
    latticeCube m r = Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-(r : ℤ)) (r : ℤ) := by rfl

@[simp, grind =]
lemma mem_latticeCube_iff {m r : ℕ} (j : Fin m → ℤ) :
    j ∈ latticeCube m r ↔ latticeSupNorm j ≤ r := by
  simp only [latticeCube, Fintype.mem_piFinset, Finset.mem_Icc, latticeSupNorm_le_iff]
  refine forall_congr' fun k ↦ ?_
  omega

@[simp, grind =]
lemma card_latticeCube (m r : ℕ) : (latticeCube m r).card = (2 * r + 1) ^ m := by
  rw [latticeCube, Fintype.card_piFinset]
  have hcard : (Finset.Icc (-(r : ℤ)) (r : ℤ)).card = 2 * r + 1 := by
    rw [Int.card_Icc]; omega
  simp [hcard]

/-- Any bijection `ℕ ≃ (Fin m → ℤ)` forces positive lattice dimension `1 ≤ m`. -/
theorem one_le_of_equiv_int_pi {m : ℕ} (v : ℕ ≃ (Fin m → ℤ)) : 1 ≤ m := by
  by_contra hm
  have hm0 : m = 0 := by omega
  subst hm0
  exact Nat.zero_ne_one (v.injective (Subsingleton.elim (v 0) (v 1)))

private lemma add_pow_sub_pow_le {x y : ℝ} (m : ℕ) (hx : 1 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ m - x ^ m ≤ x ^ (m - 1) * (1 + y) ^ m := by
  rcases m with _ | d
  · simp
  · have hsub : (y + x) ^ (d + 1) - x ^ (d + 1) =
        ∑ k ∈ Finset.range (d + 1),
          y ^ (k + 1) * x ^ (d - k) * ((d + 1).choose (k + 1) : ℝ) := by
      rw [add_pow y x (d + 1), Finset.sum_range_succ']
      simp [Nat.succ_sub_succ_eq_sub]
    have hle1 : ∑ k ∈ Finset.range (d + 1),
          y ^ (k + 1) * x ^ (d - k) * ((d + 1).choose (k + 1) : ℝ) ≤
        ∑ k ∈ Finset.range (d + 1),
          y ^ (k + 1) * x ^ d * ((d + 1).choose (k + 1) : ℝ) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hpow : x ^ (d - k) ≤ x ^ d := pow_le_pow_right₀ hx (Nat.sub_le d k)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (pow_nonneg hy (k + 1))) (Nat.cast_nonneg _)
    have hle2 : ∑ k ∈ Finset.range (d + 1),
          y ^ (k + 1) * x ^ d * ((d + 1).choose (k + 1) : ℝ) ≤
        x ^ d * (y + 1) ^ (d + 1) := by
      conv_rhs => rw [add_pow y 1 (d + 1), Finset.sum_range_succ', mul_add, Finset.mul_sum]
      have h0 : 0 ≤ x ^ d * (y ^ 0 * 1 ^ (d + 1 - 0) * ((d + 1).choose 0 : ℝ)) := by positivity
      have heq : ∑ k ∈ Finset.range (d + 1),
            y ^ (k + 1) * x ^ d * ((d + 1).choose (k + 1) : ℝ) =
          ∑ k ∈ Finset.range (d + 1),
            x ^ d * (y ^ (k + 1) * 1 ^ (d + 1 - (k + 1)) * ((d + 1).choose (k + 1) : ℝ)) :=
        Finset.sum_congr rfl fun k _ ↦ by ring
      linarith
    have htot := hsub.le.trans (hle1.trans hle2)
    simpa [add_comm x y, add_comm 1 y] using htot

/-- Binomial cube-shell ratio inequality
`((2 * r + 1) ^ m - (2 * r - 1) ^ m) / (2 * r + 1) ^ m ≤ 3 ^ m / r` for `1 ≤ r`. -/
theorem latticeCube_shell_ratio_le (m : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ((2 * r + 1 : ℝ) ^ m - (2 * r - 1 : ℝ) ^ m) / (2 * r + 1 : ℝ) ^ m ≤ (3 : ℝ) ^ m / r := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have hden_pos : (0 : ℝ) < 2 * r + 1 := by positivity
  rcases m with _ | d
  · simp
  · have hx1 : (1 : ℝ) ≤ 2 * r - 1 := by
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      linarith
    have hbin := add_pow_sub_pow_le (d + 1) hx1 (show (0 : ℝ) ≤ 2 by norm_num)
    have hnum : (2 * r + 1 : ℝ) ^ (d + 1) - (2 * r - 1 : ℝ) ^ (d + 1) ≤
        (2 * r + 1 : ℝ) ^ d * (3 : ℝ) ^ (d + 1) := by
      have h1 : (2 * r - 1 : ℝ) + 2 = 2 * r + 1 := by ring
      have h2 : (1 : ℝ) + 2 = 3 := by norm_num
      rw [h1, h2, Nat.add_sub_cancel] at hbin
      exact hbin.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by linarith) (by linarith) d) (by positivity))
    calc ((2 * r + 1 : ℝ) ^ (d + 1) - (2 * r - 1 : ℝ) ^ (d + 1)) / (2 * r + 1 : ℝ) ^ (d + 1)
        ≤ ((2 * r + 1 : ℝ) ^ d * (3 : ℝ) ^ (d + 1)) / (2 * r + 1 : ℝ) ^ (d + 1) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = (3 : ℝ) ^ (d + 1) / (2 * r + 1 : ℝ) := by
          rw [pow_succ (2 * r + 1 : ℝ) d, mul_div_mul_left _ _ (pow_pos hden_pos d).ne']
      _ ≤ (3 : ℝ) ^ (d + 1) / r :=
          div_le_div_of_nonneg_left (by positivity) hr_pos (by linarith)

private lemma eq_range_of_downward_closed {I : Finset ℕ}
    (hdown : ∀ ⦃a b : ℕ⦄, a ≤ b → b ∈ I → a ∈ I) :
    I = Finset.range I.card := by
  ext i
  rw [Finset.mem_range]
  refine ⟨fun hi ↦ lt_of_not_ge fun hge ↦ ?_, fun hlt ↦ by_contra fun hni ↦ ?_⟩
  · have hsub : Finset.range (i + 1) ⊆ I := fun a ha ↦
      hdown (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)) hi
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard; omega
  · have hsub : I ⊆ Finset.range i := fun b hb ↦
      Finset.mem_range.mpr (lt_of_not_ge fun hbi ↦ hni (hdown hbi hb))
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard; omega

private lemma map_symm_latticeCube_eq_range {m : ℕ} {v : ℕ ≃ (Fin m → ℤ)}
    (hmono : Monotone (fun n ↦ latticeSupNorm (v n))) (r : ℕ) :
    (latticeCube m r).map v.symm.toEmbedding = Finset.range ((2 * r + 1) ^ m) := by
  have hdown : ∀ ⦃a b : ℕ⦄, a ≤ b → b ∈ (latticeCube m r).map v.symm.toEmbedding →
      a ∈ (latticeCube m r).map v.symm.toEmbedding := by
    intro a b hab hb
    simp only [Finset.mem_map_equiv, Equiv.symm_symm, mem_latticeCube_iff] at hb ⊢
    exact (hmono hab).trans hb
  rw [eq_range_of_downward_closed hdown, Finset.card_map, card_latticeCube]

private lemma latticeSupNorm_v_le_iff_lt {m : ℕ} {v : ℕ ≃ (Fin m → ℤ)}
    (hmono : Monotone (fun n ↦ latticeSupNorm (v n))) (i r : ℕ) :
    latticeSupNorm (v i) ≤ r ↔ i < (2 * r + 1) ^ m := by
  have hmem := Finset.ext_iff.mp (map_symm_latticeCube_eq_range hmono r) i
  simpa [Finset.mem_map_equiv] using hmem

/-- Any $R$-monotone bijection `v : ℕ ≃ (Fin m → ℤ)` maps `0` to the origin `0`. -/
theorem apply_zero_of_monotone_latticeSupNorm {m : ℕ} {v : ℕ ≃ (Fin m → ℤ)}
    (hmono : Monotone (fun n ↦ latticeSupNorm (v n))) : v 0 = 0 := by
  simpa using hmono (Nat.zero_le (v.symm 0))

private alias v_zero_eq_zero := apply_zero_of_monotone_latticeSupNorm

private lemma isPointwiseAveragingSetSeq_latticeCube.{u} (m : ℕ) :
    IsPointwiseAveragingSetSeq.{u, 0} Measure.count
      (fun r : ℕ ↦ (latticeCube m r : Set (Fin m → ℤ))) := by
  let T : ℕ → Set (Fin m → ℝ) :=
    fun r ↦ Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (-(r : ℝ)) (r : ℝ)
  have heq : (fun r : ℕ ↦ latticePoints (T r)) =
      fun r : ℕ ↦ (latticeCube m r : Set (Fin m → ℤ)) := by
    ext r j
    simp only [mem_latticePoints_iff, T, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc,
      Finset.mem_coe, mem_latticeCube_iff, latticeSupNorm_le_iff]
    refine forall_congr' fun k ↦ ?_
    have h1 : (-(r : ℝ) ≤ (j k : ℝ) ∧ (j k : ℝ) ≤ (r : ℝ)) ↔ (-(r : ℤ) ≤ j k ∧ j k ≤ (r : ℤ)) := by
      norm_cast
    rw [h1]; omega
  rw [← heq]
  refine isPointwiseAveragingSetSeq_latticePoints_of_convex (c := fun _ ↦ 0)
    (r := fun r : ℕ ↦ (r : ℝ)) ?_
    (fun r ↦ convex_pi fun _ _ ↦ convex_Icc _ _)
    (fun r ↦ isBounded_iff_forall_norm_le.mpr ⟨r, fun x hx ↦
      (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg r)).mpr fun k ↦ abs_le.mpr (hx k trivial)⟩)
    (fun r x hx k _ ↦ ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
  · intro r₁ r₂ hr x hx k _
    have hrc : (r₁ : ℝ) ≤ r₂ := Nat.cast_le.mpr hr
    exact ⟨by linarith [(hx k trivial).1], by linarith [(hx k trivial).2]⟩
  · simp only [Metric.mem_ball, dist_zero_right] at hx
    have habs := abs_lt.mp ((norm_le_pi_norm x k).trans_lt hx)
    exact ⟨habs.1.le, habs.2.le⟩

private lemma addActionSetAvg_latticeCube {m : ℕ} {α : Type*} (r : ℕ)
    (φ : ((Fin m → ℤ) → α) → ℝ) (x : (Fin m → ℤ) → α) :
    addActionSetAvg Measure.count (latticeCube m r : Set (Fin m → ℤ)) latticeShift φ x =
      (((2 * r + 1) ^ m : ℕ) : ℝ)⁻¹ * ∑ j ∈ latticeCube m r, φ (latticeShift j x) := by
  rw [addActionSetAvg_def, setAverage_eq, smul_eq_mul]
  have hcnt : Measure.count.real (latticeCube m r : Set (Fin m → ℤ)) =
      (((2 * r + 1) ^ m : ℕ) : ℝ) := by
    rw [Measure.real_def, Measure.count_apply_finset, card_latticeCube, ENNReal.toReal_natCast]
  have hfin : IsFiniteMeasure
      (Measure.count.restrict (latticeCube m r : Set (Fin m → ℤ))) := ⟨by
    rw [Measure.restrict_apply_univ, Measure.count_apply_finset]; exact ENNReal.natCast_lt_top _⟩
  have hint : IntegrableOn (fun j ↦ φ (latticeShift j x))
      (latticeCube m r : Set (Fin m → ℤ)) Measure.count := by
    refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
      (∑ j ∈ latticeCube m r, |φ (latticeShift j x)|) ?_
    refine (ae_restrict_mem .of_discrete).mono fun j hj ↦ ?_
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun k ↦ |φ (latticeShift k x)|) (fun k _ ↦ abs_nonneg _) hj
  rw [hcnt, setIntegral_finset (latticeCube m r) hint]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Measure.real_def]

private lemma tendsto_shellRatio_mul_shellAvg_zero {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : 1 ≤ m) {Z' : ℕ → Ω → ℝ}
    (hZ'_meas : ∀ i, Measurable (Z' i)) (hZ'_sq : ∀ i, Integrable (fun ω ↦ (Z' i ω) ^ 2) P)
    {σ2 : ℝ} (hσ2 : ∀ i, ∫ ω, (Z' i ω) ^ 2 ∂P = σ2) :
    ∀ᵐ ω ∂P, Tendsto (fun r : ℕ ↦
      (((Finset.Ico ((2 * r - 1) ^ m) ((2 * r + 1) ^ m)).card : ℝ) / ((2 * r + 1 : ℝ) ^ m)) *
        (((Finset.Ico ((2 * r - 1) ^ m) ((2 * r + 1) ^ m)).card : ℝ)⁻¹ *
          ∑ i ∈ Finset.Ico ((2 * r - 1) ^ m) ((2 * r + 1) ^ m), |Z' i ω|))
      atTop (𝓝 0) := by
  let S : ℕ → Finset ℕ := fun r ↦ Finset.Ico ((2 * r - 1) ^ m) ((2 * r + 1) ^ m)
  let c : ℕ → ℝ := fun r ↦ ((S r).card : ℝ) / ((2 * r + 1 : ℝ) ^ m)
  let W : ℕ → Ω → ℝ := fun r ω ↦ ((S r).card : ℝ)⁻¹ * ∑ i ∈ S r, |Z' i ω|
  have hS_pos : ∀ r, 1 ≤ r → 0 < (S r).card := fun r hr ↦ by
    dsimp [S]
    rw [Nat.card_Ico, Nat.sub_pos_iff_lt]
    exact Nat.pow_lt_pow_left (by omega) (by omega)
  have hcr_le : ∀ r, 1 ≤ r → c r ≤ (3 : ℝ) ^ m / r := fun r hr ↦ by
    have hcard_r : ((S r).card : ℝ) = (2 * r + 1 : ℝ) ^ m - (2 * r - 1 : ℝ) ^ m := by
      have hle : (2 * r - 1) ^ m ≤ (2 * r + 1) ^ m :=
        Nat.pow_le_pow_left (by omega) m
      have hsub : ((2 * r - 1 : ℕ) : ℝ) = 2 * (r : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      dsimp [S]
      rw [Nat.card_Ico, Nat.cast_sub hle]
      push_cast [hsub]; ring
    simpa [c, hcard_r] using latticeCube_shell_ratio_le m hr
  have hW_sq_le : ∀ r, 1 ≤ r → ∀ ω, (W r ω) ^ 2 ≤ ((S r).card : ℝ)⁻¹ * ∑ i ∈ S r, (Z' i ω) ^ 2 := by
    intro r hr ω
    have hcard_pos : (0 : ℝ) < (S r).card := Nat.cast_pos.mpr (hS_pos r hr)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (S r) (fun i ↦ |Z' i ω|) (fun _ ↦ (1 : ℝ))
    simp only [mul_one, sq_abs, one_pow, Finset.sum_const, nsmul_eq_mul] at hcs
    dsimp [W]
    rw [mul_pow, inv_pow]
    calc (((S r).card : ℝ) ^ 2)⁻¹ * (∑ i ∈ S r, |Z' i ω|) ^ 2
        ≤ (((S r).card : ℝ) ^ 2)⁻¹ * ((∑ i ∈ S r, (Z' i ω) ^ 2) * (S r).card) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = ((S r).card : ℝ)⁻¹ * ∑ i ∈ S r, (Z' i ω) ^ 2 := by
          field_simp [hcard_pos.ne']
  have hbc : ∀ {ε : ℝ}, 0 < ε → ∀ᵐ ω ∂P, ∀ᶠ r in atTop, c r * W r ω < ε := by
    intro ε hε
    let E : ℕ → Set Ω := fun k ↦ {ω | ε ≤ c (k + 1) * W (k + 1) ω}
    have hsum_r : Summable (fun k : ℕ ↦ ((3 : ℝ) ^ m / ε) ^ 2 * σ2 * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)).mul_left _
    have hE_le : ∀ k : ℕ, P (E k) ≤
        ENNReal.ofReal (((3 : ℝ) ^ m / ε) ^ 2 * σ2 * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
      intro k
      let r := k + 1
      have hr : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le k)
      have hdom_int : Integrable (fun ω ↦ ((S r).card : ℝ)⁻¹ * ∑ i ∈ S r, (Z' i ω) ^ 2) P :=
        (integrable_finsetSum _ fun i _ ↦ hZ'_sq i).const_mul _
      have hW2_meas : Measurable (fun ω ↦ (W r ω) ^ 2) :=
        ((Finset.measurable_sum _ fun i _ ↦ continuous_abs.measurable.comp (hZ'_meas i)).const_mul
          _).pow_const 2
      have hW2_int : Integrable (fun ω ↦ (W r ω) ^ 2) P :=
        hdom_int.mono' hW2_meas.aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hW_sq_le r hr ω)
      have hint_W2 : ∫ ω, (W r ω) ^ 2 ∂P ≤ σ2 := by
        calc ∫ ω, (W r ω) ^ 2 ∂P
            ≤ ∫ ω, ((S r).card : ℝ)⁻¹ * ∑ i ∈ S r, (Z' i ω) ^ 2 ∂P :=
              integral_mono_ae hW2_int hdom_int (Eventually.of_forall (hW_sq_le r hr))
          _ = ((S r).card : ℝ)⁻¹ * ∑ i ∈ S r, ∫ ω, (Z' i ω) ^ 2 ∂P := by
              rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hZ'_sq i]
          _ = σ2 := by
              have hcard_pos : (0 : ℝ) < (S r).card := Nat.cast_pos.mpr (hS_pos r hr)
              simp_rw [hσ2, Finset.sum_const, nsmul_eq_mul]
              field_simp [hcard_pos.ne']
      have hg_int : Integrable (fun ω ↦ (c r * W r ω) ^ 2) P := by
        simpa [mul_pow] using hW2_int.const_mul (c r ^ 2)
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P)
        (Eventually.of_forall fun ω ↦ sq_nonneg (c r * W r ω)) hg_int (ε ^ 2)
      have hsub : E k ⊆ {ω | ε ^ 2 ≤ (c r * W r ω) ^ 2} := fun ω hω ↦
        pow_le_pow_left₀ hε.le hω 2
      have hcr_nn : 0 ≤ c r := div_nonneg (Nat.cast_nonneg _) (by positivity)
      have hcr_sq : (c r) ^ 2 ≤ ((3 : ℝ) ^ m / r) ^ 2 :=
        pow_le_pow_left₀ hcr_nn (hcr_le r hr) 2
      have hreal : P.real (E k) ≤ ((3 : ℝ) ^ m / ε) ^ 2 * σ2 * (((r : ℕ) : ℝ) ^ 2)⁻¹ := by
        have hmono_r : P.real (E k) ≤ P.real {ω | ε ^ 2 ≤ (c r * W r ω) ^ 2} :=
          measureReal_mono hsub
        have hint_g : ∫ ω, (c r * W r ω) ^ 2 ∂P ≤ ((3 : ℝ) ^ m / r) ^ 2 * σ2 := by
          have heq : ∫ ω, (c r * W r ω) ^ 2 ∂P = (c r) ^ 2 * ∫ ω, (W r ω) ^ 2 ∂P := by
            simp_rw [mul_pow]; exact integral_const_mul _ _
          rw [heq]
          exact mul_le_mul hcr_sq hint_W2 (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
        have hdiv : P.real {ω | ε ^ 2 ≤ (c r * W r ω) ^ 2} ≤
            (((3 : ℝ) ^ m / r) ^ 2 * σ2) / (ε ^ 2) :=
          (le_div_iff₀' (sq_pos_of_pos hε)).mpr (hmarkov.trans hint_g)
        refine hmono_r.trans (hdiv.trans_eq ?_)
        field_simp [hε.ne']
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal hreal
    have htsum_ne_top : (∑' k, P (E k)) ≠ ∞ :=
      ne_top_of_le_ne_top hsum_r.tsum_ofReal_ne_top (tsum_le_tsum hE_le)
    have hlim0 := measure_limsup_atTop_eq_zero htsum_ne_top
    have hae : ∀ᵐ ω ∂P, ω ∉ limsup E atTop := by rw [ae_iff]; simpa using hlim0
    filter_upwards [hae] with ω hω
    have hfreq : ¬ ∃ᶠ k in atTop, ω ∈ E k := by
      rwa [mem_limsup_iff_frequently_mem] at hω
    rw [Filter.not_frequently] at hfreq
    obtain ⟨K, hK⟩ := eventually_atTop.mp hfreq
    refine eventually_atTop.mpr ⟨K + 1, fun r hr ↦ ?_⟩
    have hk := hK (r - 1) (by omega)
    have hr1 : r - 1 + 1 = r := by omega
    exact lt_of_not_ge (by simpa [E, hr1] using hk)
  have hall : ∀ᵐ ω ∂P, ∀ q : ℕ, ∀ᶠ r in atTop, c r * W r ω < ((q + 1 : ℕ) : ℝ)⁻¹ :=
    ae_all_iff.mpr fun q ↦ hbc (inv_pos.mpr (by positivity))
  filter_upwards [hall] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hω q)
  refine ⟨R, fun r hr ↦ ?_⟩
  have hnn : 0 ≤ c r * W r ω :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity))
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact (hR r hr).trans (by simpa [one_div] using hq)

/-- **General $R$-monotone lattice $L^2$ ergodic theorem**: for any bijection
`v : ℕ ≃ (Fin m → ℤ)` with `Monotone (fun n ↦ latticeSupNorm (v n))`, any measurable lattice field
`ξ : Ω → (Fin m → ℤ) → α` stationary under all coordinate shifts and ergodic under at least one
coordinate shift, and any measurable observable `φ : ((Fin m → ℤ) → α) → ℝ` with
`MemLp (φ ∘ ξ) 2 P`, the ordered site observables `Z i ω = φ (latticeShift (v i) (ξ ω))` are
identically distributed, integrable, and satisfy `(n : ℝ)⁻¹ * ∑ i < n, Z i ω → ∫ Z 0 ∂P` almost
surely. -/
theorem tendsto_ae_avg_of_monotone_latticeSupNorm {m : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P] (v : ℕ ≃ (Fin m → ℤ))
    (hmono : Monotone (fun n ↦ latticeSupNorm (v n))) {ξ : Ω → (Fin m → ℤ) → α}
    (hξ : Measurable ξ)
    (hstat : ∀ k : Fin m, MeasurePreserving (latticeCoordShift k) (P.map ξ) (P.map ξ))
    (herg : ∃ k₀ : Fin m, Ergodic (latticeCoordShift k₀) (P.map ξ))
    {φ : ((Fin m → ℤ) → α) → ℝ} (hφ : Measurable φ) (hφ_lp : MemLp (φ ∘ ξ) 2 P) :
    let Z : ℕ → Ω → ℝ := fun i ω ↦ φ (latticeShift (v i) (ξ ω))
    (∀ i : ℕ, IdentDistrib (Z i) (Z 0) P P) ∧
      Integrable (Z 0) P ∧
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω)
        atTop (𝓝 (∫ ω', Z 0 ω' ∂P)) := by
  intro Z
  have hm : 1 ≤ m := one_le_of_equiv_int_pi v
  have hact_mp : IsMeasurePreservingAddAction latticeShift (P.map ξ) :=
    isMeasurePreservingAddAction_latticeShift_of_coordShift hstat
  have hact_erg : IsErgodicAddAction latticeShift (P.map ξ) :=
    isErgodicAddAction_latticeShift_of_coordShift herg
  have hv0 : v 0 = 0 := v_zero_eq_zero hmono
  have hZ0_eq : Z 0 = φ ∘ ξ := by ext ω; simp [Z, hv0]
  have hZ_id : ∀ i : ℕ, IdentDistrib (Z i) (Z 0) P P := fun i ↦ by
    rw [hZ0_eq]
    have hshift_id : IdentDistrib (latticeShift (v i) ∘ ξ) ξ P P :=
      (measurePreserving_map_iff_identDistrib hξ (measurable_latticeShift _)).mp
        (hact_mp.measurePreserving (v i))
    exact hshift_id.comp hφ
  have hZ0_int : Integrable (Z 0) P := by
    rw [hZ0_eq]; exact hφ_lp.integrable one_le_two
  refine ⟨hZ_id, hZ0_int, ?_⟩
  have hφ_int_map : Integrable φ (P.map ξ) :=
    (integrable_map_measure hφ.aestronglyMeasurable hξ.aemeasurable).mpr
      (hφ_lp.integrable one_le_two)
  have hint_map_eq : ∫ x, φ x ∂(P.map ξ) = ∫ ω', Z 0 ω' ∂P := by
    rw [integral_map hξ.aemeasurable hφ.aestronglyMeasurable, hZ0_eq]; rfl
  have : IsProbabilityMeasure (P.map ξ) :=
    (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).mpr inferInstance
  have hcube_map : ∀ᵐ x ∂(P.map ξ), Tendsto (fun r : ℕ ↦
      addActionSetAvg Measure.count (latticeCube m r : Set (Fin m → ℤ)) latticeShift φ x)
      atTop (𝓝 (∫ x', φ x' ∂(P.map ξ))) := by
    filter_upwards [(isPointwiseAveragingSetSeq_latticeCube m).2 (P.map ξ) latticeShift
        hact_mp φ hφ_int_map, hact_erg.condExp_ae_eq_integral hφ_int_map] with x hx hce
    simpa [hce] using hx
  have hcube_ae : ∀ᵐ ω ∂P, Tendsto (fun r : ℕ ↦
      (((2 * r + 1) ^ m : ℕ) : ℝ)⁻¹ * ∑ j ∈ latticeCube m r, φ (latticeShift j (ξ ω)))
      atTop (𝓝 (∫ ω', Z 0 ω' ∂P)) := by
    filter_upwards [ae_of_ae_map hξ.aemeasurable hcube_map] with ω hω
    simpa [addActionSetAvg_latticeCube, hint_map_eq] using hω
  let μ₀ : ℝ := ∫ ω', Z 0 ω' ∂P
  let Z' : ℕ → Ω → ℝ := fun i ω ↦ Z i ω - μ₀
  have hZ'_meas : ∀ i, Measurable (Z' i) := fun i ↦
    ((hφ.comp (measurable_latticeShift (v i))).comp hξ).sub measurable_const
  have hZ0_lp : MemLp (Z 0) 2 P := by rwa [hZ0_eq]
  have hZ'0_lp : MemLp (Z' 0) 2 P := hZ0_lp.sub (memLp_const μ₀)
  have hZ'0_sq : Integrable (fun ω ↦ (Z' 0 ω) ^ 2) P :=
    (memLp_two_iff_integrable_sq (hZ'_meas 0).aestronglyMeasurable).mp hZ'0_lp
  have hZ'_id : ∀ i, IdentDistrib (Z' i) (Z' 0) P P := fun i ↦
    (hZ_id i).comp (measurable_sub_const μ₀)
  have hZ'_sq : ∀ i, Integrable (fun ω ↦ (Z' i ω) ^ 2) P := fun i ↦
    ((hZ'_id i).comp (measurable_id.pow_const 2)).integrable_iff.mpr hZ'0_sq
  have hZ'_sq_eq : ∀ i, ∫ ω, (Z' i ω) ^ 2 ∂P = ∫ ω, (Z' 0 ω) ^ 2 ∂P := fun i ↦
    ((hZ'_id i).comp (measurable_id.pow_const 2)).integral_eq
  have hshell_ae := tendsto_shellRatio_mul_shellAvg_zero hm hZ'_meas hZ'_sq hZ'_sq_eq
  let rSeq : ℕ → ℕ := fun n ↦ latticeSupNorm (v (n - 1))
  let MSeq : ℕ → ℕ := fun n ↦ (2 * rSeq n + 1) ^ m
  have hr_atTop : Tendsto rSeq atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro R
    refine ⟨(2 * R + 1) ^ m + 1, fun n hn ↦ ?_⟩
    by_contra hlt
    have hle : latticeSupNorm (v (n - 1)) ≤ R := by dsimp [rSeq] at hlt; omega
    have := (latticeSupNorm_v_le_iff_lt hmono (n - 1) R).mp hle
    omega
  have hr_pos : ∀ {n : ℕ}, 2 ≤ n → 1 ≤ rSeq n := by
    intro n hn
    by_contra h0
    have hz : latticeSupNorm (v (n - 1)) = 0 := by dsimp [rSeq] at h0; omega
    have heq0 : v (n - 1) = 0 := (latticeSupNorm_eq_zero_iff _).mp hz
    have := v.injective (heq0.trans hv0.symm)
    omega
  have hLM : ∀ {n : ℕ}, 2 ≤ n → (2 * rSeq n - 1) ^ m < n ∧ n ≤ MSeq n := by
    intro n hn
    have hr1 : 1 ≤ rSeq n := hr_pos hn
    have hupper : n - 1 < MSeq n :=
      (latticeSupNorm_v_le_iff_lt hmono (n - 1) (rSeq n)).mp le_rfl
    have hlower : ¬ (n - 1 < (2 * (rSeq n - 1) + 1) ^ m) := fun hlt ↦ by
      have := (latticeSupNorm_v_le_iff_lt hmono (n - 1) (rSeq n - 1)).mpr hlt
      change rSeq n ≤ rSeq n - 1 at this; omega
    have h2r : 2 * (rSeq n - 1) + 1 = 2 * rSeq n - 1 := by omega
    rw [h2r] at hlower
    have hlow_le : (2 * rSeq n - 1) ^ m ≤ n - 1 := Nat.not_lt.mp hlower
    exact ⟨by omega, by omega⟩
  have hM_div_n : Tendsto (fun n : ℕ ↦ (MSeq n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have hratio_r : Tendsto (fun r : ℕ ↦ ((2 * (r : ℝ) + 1) / (2 * (r : ℝ) - 1)) ^ m)
        atTop (𝓝 1) := by
      have h1 : Tendsto (fun r : ℕ ↦ 1 + (2 : ℝ) / (2 * (r : ℝ) - 1)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add <| tendsto_const_nhds.div_atTop <|
          ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop zero_lt_two).atTop_add
            tendsto_const_nhds
      rw [add_zero] at h1
      have hpow1 := h1.pow m; rw [one_pow] at hpow1
      refine hpow1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with r hr
      congr 1
      have hpos : (2 : ℝ) * r - 1 ≠ 0 := by
        have : (1 : ℝ) ≤ r := by exact_mod_cast hr
        linarith
      field_simp [hpos]; ring
    have hcomp := hratio_r.comp hr_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomp
      ((eventually_ge_atTop 2).mono fun n hn ↦ ?_)
      ((eventually_ge_atTop 2).mono fun n hn ↦ ?_)
    · have hn_pos : (0 : ℝ) < n := by positivity
      exact (one_le_div hn_pos).mpr (by exact_mod_cast (hLM hn).2)
    · have hr1 : 1 ≤ rSeq n := hr_pos hn
      have hL_pos : (0 : ℝ) < ((2 * rSeq n - 1) ^ m : ℕ) :=
        Nat.cast_pos.mpr (Nat.pow_pos (by omega))
      have hsub : ((2 * rSeq n - 1 : ℕ) : ℝ) = 2 * (rSeq n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      calc (MSeq n : ℝ) / (n : ℝ)
          ≤ (MSeq n : ℝ) / (((2 * rSeq n - 1) ^ m : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hL_pos (by exact_mod_cast (hLM hn).1.le)
        _ = ((2 * (rSeq n : ℝ) + 1) / (2 * (rSeq n : ℝ) - 1)) ^ m := by
            dsimp [MSeq]; push_cast [hsub]; rw [div_pow]
  filter_upwards [hcube_ae, hshell_ae] with ω hcube hshell
  have hcube_Z' : Tendsto (fun n : ℕ ↦ (MSeq n : ℝ)⁻¹ * ∑ i ∈ Finset.range (MSeq n), Z' i ω)
      atTop (𝓝 0) := by
    have hcomp := (hcube.comp hr_atTop).sub_const μ₀; rw [sub_self] at hcomp
    refine hcomp.congr' ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
    have hsum_eq : ∑ i ∈ Finset.range (MSeq n), Z i ω =
        ∑ j ∈ latticeCube m (rSeq n), φ (latticeShift j (ξ ω)) := by
      rw [← map_symm_latticeCube_eq_range hmono (rSeq n), Finset.sum_map]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Z]
    have hM_ne : (MSeq n : ℝ) ≠ 0 := by dsimp [MSeq]; positivity
    dsimp [Z']
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
      inv_mul_cancel_left₀ hM_ne, hsum_eq]
  have hshell_comp := hshell.comp hr_atTop
  have hMn_avg_Z' : Tendsto (fun n : ℕ ↦ (MSeq n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z' i ω)
      atTop (𝓝 0) := by
    have hupper := hshell_comp.add hcube_Z'.abs
    rw [abs_zero, add_zero] at hupper
    refine squeeze_zero_norm' ((eventually_ge_atTop 2).mono fun n hn ↦ ?_) hupper
    rw [Real.norm_eq_abs]
    have ⟨hLn, hnM⟩ := hLM hn
    let Sr := Finset.Ico ((2 * rSeq n - 1) ^ m) (MSeq n)
    have hSr_pos : (0 : ℝ) < Sr.card :=
      Nat.cast_pos.mpr (Nat.card_Ico _ _ ▸ Nat.sub_pos_iff_lt.mpr (hLn.trans_le hnM))
    have hM_pos : (0 : ℝ) < MSeq n := by dsimp [MSeq]; positivity
    have hdiff : ∑ i ∈ Finset.range (MSeq n), Z' i ω - ∑ i ∈ Finset.range n, Z' i ω =
        ∑ i ∈ Finset.Ico n (MSeq n), Z' i ω := by
      linarith [Finset.sum_range_add_sum_Ico (fun i ↦ Z' i ω) hnM]
    have htail_le : |(MSeq n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z' i ω -
          (MSeq n : ℝ)⁻¹ * ∑ i ∈ Finset.range (MSeq n), Z' i ω| ≤
        ((Sr.card : ℝ) / ((2 * rSeq n + 1 : ℝ) ^ m)) *
          ((Sr.card : ℝ)⁻¹ * ∑ i ∈ Sr, |Z' i ω|) := by
      calc |(MSeq n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z' i ω -
              (MSeq n : ℝ)⁻¹ * ∑ i ∈ Finset.range (MSeq n), Z' i ω|
          = (MSeq n : ℝ)⁻¹ * |∑ i ∈ Finset.Ico n (MSeq n), Z' i ω| := by
            rw [← mul_sub, abs_mul, abs_sub_comm, hdiff, abs_of_pos (inv_pos.mpr hM_pos)]
        _ ≤ (MSeq n : ℝ)⁻¹ * ∑ i ∈ Finset.Ico n (MSeq n), |Z' i ω| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hM_pos.le)
        _ ≤ (MSeq n : ℝ)⁻¹ * ∑ i ∈ Sr, |Z' i ω| :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.Ico_subset_Ico hLn.le le_rfl) fun _ _ _ ↦ abs_nonneg _)
              (inv_nonneg.mpr hM_pos.le)
        _ = ((Sr.card : ℝ) / ((2 * rSeq n + 1 : ℝ) ^ m)) *
              ((Sr.card : ℝ)⁻¹ * ∑ i ∈ Sr, |Z' i ω|) := by
            have hM_cast : (MSeq n : ℝ) = (2 * rSeq n + 1 : ℝ) ^ m := by
              dsimp [MSeq]; push_cast; rfl
            rw [hM_cast]; field_simp [hSr_pos.ne', hM_pos.ne']
    have htri := abs_add_le
      ((MSeq n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z' i ω -
        (MSeq n : ℝ)⁻¹ * ∑ i ∈ Finset.range (MSeq n), Z' i ω)
      ((MSeq n : ℝ)⁻¹ * ∑ i ∈ Finset.range (MSeq n), Z' i ω)
    rw [sub_add_cancel] at htri
    dsimp only [Function.comp_def, Sr, MSeq] at htail_le ⊢
    linarith
  have hn_avg_Z' : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z' i ω)
      atTop (𝓝 0) := by
    have hmul := hM_div_n.mul hMn_avg_Z'
    rw [mul_zero] at hmul
    refine hmul.congr' ((eventually_ge_atTop 2).mono fun n hn ↦ ?_)
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hM_ne : (MSeq n : ℝ) ≠ 0 := by dsimp [MSeq]; positivity
    field_simp [hn_ne, hM_ne]
  have hfinal := hn_avg_Z'.add_const μ₀
  rw [zero_add] at hfinal
  refine hfinal.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  dsimp [Z']
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
    inv_mul_cancel_left₀ hn_ne, sub_add_cancel]

end LatticeCubeErgodic

/-! ### 3. Nearest-Neighbor Lattice Observables, GMRF SLLN, and Ising SLLN -/

section GRFAndIsingErgodic

/-- Canonical enumeration of the `2 * m` signed unit-step vectors `± Pi.single k 1` in
`Fin m → ℤ`. -/
def latticeUnitSteps (m : ℕ) (r : Fin (2 * m)) : Fin m → ℤ :=
  if h : r.val < m then Pi.single ⟨r.val, h⟩ 1
  else -Pi.single ⟨r.val - m, by omega⟩ 1

lemma latticeUnitSteps_def (m : ℕ) (r : Fin (2 * m)) :
    latticeUnitSteps m r =
      if h : r.val < m then Pi.single ⟨r.val, h⟩ 1
      else -Pi.single ⟨r.val - m, by omega⟩ 1 := by rfl

/-- Injectivity of the `2 * m` unit-step enumeration `latticeUnitSteps m`. -/
theorem latticeUnitSteps_injective (m : ℕ) : Function.Injective (latticeUnitSteps m) := by
  intro r s hrs
  by_cases hr : r.val < m <;> by_cases hs : s.val < m
  · simp only [latticeUnitSteps, hr, hs, ↓reduceDIte] at hrs
    have hval := congr_fun hrs ⟨r.val, hr⟩
    rw [Pi.single_eq_same] at hval
    by_cases heq : (⟨s.val, hs⟩ : Fin m) = ⟨r.val, hr⟩
    · exact Fin.ext (congr_arg Fin.val heq).symm
    · rw [Pi.single_eq_of_ne' heq] at hval; omega
  · simp only [latticeUnitSteps, hr, hs, ↓reduceDIte] at hrs
    have hval := congr_fun hrs ⟨r.val, hr⟩
    rw [Pi.single_eq_same, Pi.neg_apply] at hval
    by_cases heq : (⟨s.val - m, by omega⟩ : Fin m) = ⟨r.val, hr⟩
    · rw [heq, Pi.single_eq_same] at hval; omega
    · rw [Pi.single_eq_of_ne' heq] at hval; omega
  · simp only [latticeUnitSteps, hr, hs, ↓reduceDIte] at hrs
    have hval := congr_fun hrs ⟨s.val, hs⟩
    rw [Pi.single_eq_same, Pi.neg_apply] at hval
    by_cases heq : (⟨r.val - m, by omega⟩ : Fin m) = ⟨s.val, hs⟩
    · rw [heq, Pi.single_eq_same] at hval; omega
    · rw [Pi.single_eq_of_ne' heq] at hval; omega
  · simp only [latticeUnitSteps, hr, hs, ↓reduceDIte, neg_inj] at hrs
    have hval := congr_fun hrs ⟨r.val - m, by omega⟩
    rw [Pi.single_eq_same] at hval
    by_cases heq : (⟨s.val - m, by omega⟩ : Fin m) = ⟨r.val - m, by omega⟩
    · have hsub : s.val - m = r.val - m := congr_arg Fin.val heq
      exact Fin.ext (by omega)
    · rw [Pi.single_eq_of_ne' heq] at hval; omega

private lemma sum_natAbs_latticeUnitSteps (m : ℕ) (r : Fin (2 * m)) :
    (∑ k : Fin m, (latticeUnitSteps m r k).natAbs) = 1 := by
  by_cases hr : r.val < m
  · simp only [latticeUnitSteps, hr, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨r.val, hr⟩]
    · simp
    · intro k _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [latticeUnitSteps, hr, ↓reduceDIte, Pi.neg_apply, Int.natAbs_neg]
    rw [Finset.sum_eq_single ⟨r.val - m, by omega⟩]
    · simp
    · intro k _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Finset of the `2 * m` nearest lattice neighbors `{j ∈ ℤ^m : ∑_k |j_k - j_{0,k}| = 1}` of
`j₀ : Fin m → ℤ`. -/
def latticeNeighbors {m : ℕ} (j₀ : Fin m → ℤ) : Finset (Fin m → ℤ) :=
  Finset.univ.map ⟨fun r : Fin (2 * m) ↦ j₀ + latticeUnitSteps m r,
    fun _ _ h ↦ latticeUnitSteps_injective m (add_left_cancel h)⟩

@[simp, grind =] theorem mem_latticeNeighbors_iff {m : ℕ} (j₀ j : Fin m → ℤ) :
    j ∈ latticeNeighbors j₀ ↔ (∑ k : Fin m, (j k - j₀ k).natAbs) = 1 := by
  simp only [latticeNeighbors, Finset.mem_map, Finset.mem_univ, true_and]
  refine ⟨?_, fun hsum ↦ ?_⟩
  · rintro ⟨r, rfl⟩
    change (∑ k : Fin m, ((j₀ + latticeUnitSteps m r) k - j₀ k).natAbs) = 1
    simpa [Pi.add_apply, add_sub_cancel_left] using sum_natAbs_latticeUnitSteps m r
  · let d : Fin m → ℤ := j - j₀
    have hd_sum : (∑ k : Fin m, (d k).natAbs) = 1 := hsum
    have hex : ∃ k₀ : Fin m, (d k₀).natAbs ≠ 0 := by
      by_contra hall; push Not at hall; simp [hall] at hd_sum
    rcases hex with ⟨k₀, hk₀⟩
    have hother : ∀ k : Fin m, k ≠ k₀ → d k = 0 := by
      intro k hk; by_contra hdk
      have h1 : 1 ≤ (d k₀).natAbs := Nat.pos_of_ne_zero hk₀
      have h2 : 1 ≤ (d k).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hdk)
      have hpair := Finset.sum_le_sum_of_subset (f := fun l : Fin m ↦ (d l).natAbs)
        (Finset.subset_univ ({k₀, k} : Finset (Fin m)))
      rw [Finset.sum_pair hk.symm] at hpair; omega
    have hk₀_abs : (d k₀).natAbs = 1 := by
      rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ Int.natAbs_eq_zero.mpr (hother k hk))
        (fun h ↦ absurd (Finset.mem_univ k₀) h)] at hd_sum
      exact hd_sum
    rcases Int.natAbs_eq_iff.mp hk₀_abs with hk1 | hk_neg1
    · refine ⟨⟨k₀.val, by omega⟩, ?_⟩
      ext k; simp only [Function.Embedding.coeFn_mk, Pi.add_apply, latticeUnitSteps, k₀.isLt,
        ↓reduceDIte]
      by_cases hk : k = k₀
      · subst hk; simp only [Pi.single_eq_same]; simp only [d, Pi.sub_apply] at hk1; omega
      · rw [Pi.single_eq_of_ne hk]; have h0 := hother k hk; simp only [d, Pi.sub_apply] at h0; omega
    · refine ⟨⟨k₀.val + m, by omega⟩, ?_⟩
      ext k
      have hnot : ¬ (k₀.val + m < m) := by omega
      have hsub : (⟨k₀.val + m - m, by omega⟩ : Fin m) = k₀ := Fin.ext (by dsimp; omega)
      simp only [Function.Embedding.coeFn_mk, Pi.add_apply, latticeUnitSteps, hnot, ↓reduceDIte,
        hsub, Pi.neg_apply]
      by_cases hk : k = k₀
      · subst hk; simp only [Pi.single_eq_same]; simp only [d, Pi.sub_apply] at hk_neg1; omega
      · rw [Pi.single_eq_of_ne hk]; have h0 := hother k hk; simp only [d, Pi.sub_apply] at h0; omega

/-- Finset of sequence indices `N_i = {j ∈ ℕ : ∑_k |v(j)_k - v(i)_k| = 1}` adjacent to `v i`. -/
def latticeNeighborIndices {m : ℕ} (v : ℕ ≃ (Fin m → ℤ)) (i : ℕ) : Finset ℕ :=
  (latticeNeighbors (v i)).map v.symm.toEmbedding

@[simp, grind =] theorem mem_latticeNeighborIndices_iff {m : ℕ} (v : ℕ ≃ (Fin m → ℤ)) (i j : ℕ) :
    j ∈ latticeNeighborIndices v i ↔ (∑ k : Fin m, (v j k - v i k).natAbs) = 1 := by
  simp [latticeNeighborIndices]

/-- Nearest-neighbor vector `X_i = (Y_{v⁻¹(v(i) + e_r)})_{r < 2m}` in
`EuclideanSpace ℝ (Fin (2 * m))`. -/
def latticeNeighborVec {m : ℕ} {Ω : Type*} (v : ℕ ≃ (Fin m → ℤ)) (Y : ℕ → Ω → ℝ)
    (i : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin (2 * m)) :=
  WithLp.toLp 2 fun r ↦ Y (v.symm (v i + latticeUnitSteps m r)) ω

lemma latticeNeighborVec_def {m : ℕ} {Ω : Type*} (v : ℕ ≃ (Fin m → ℤ)) (Y : ℕ → Ω → ℝ)
    (i : ℕ) (ω : Ω) :
    latticeNeighborVec v Y i ω =
      WithLp.toLp 2 fun r ↦ Y (v.symm (v i + latticeUnitSteps m r)) ω := by rfl

@[simp, grind =] lemma latticeNeighborVec_apply {m : ℕ} {Ω : Type*} (v : ℕ ≃ (Fin m → ℤ))
    (Y : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) (r : Fin (2 * m)) :
    latticeNeighborVec v Y i ω r = Y (v.symm (v i + latticeUnitSteps m r)) ω := by rfl

/-- Nearest-neighbor sum `∑_{r < 2m} Y_{v⁻¹(v(i) + e_r)}` at site `i`. -/
def latticeNeighborSum {m : ℕ} {Ω : Type*} (v : ℕ ≃ (Fin m → ℤ)) (Y : ℕ → Ω → ℝ)
    (i : ℕ) (ω : Ω) : ℝ :=
  ∑ r : Fin (2 * m), Y (v.symm (v i + latticeUnitSteps m r)) ω

lemma latticeNeighborSum_def {m : ℕ} {Ω : Type*} (v : ℕ ≃ (Fin m → ℤ)) (Y : ℕ → Ω → ℝ)
    (i : ℕ) (ω : Ω) :
    latticeNeighborSum v Y i ω =
      ∑ r : Fin (2 * m), Y (v.symm (v i + latticeUnitSteps m r)) ω := by rfl

/-- `latticeNeighborSum` equals the sum over
`latticeNeighbors (v i) = {j | ∑_k |j_k - v(i)_k| = 1}`. -/
theorem latticeNeighborSum_eq_sum_latticeNeighbors {m : ℕ} {Ω : Type*} (v : ℕ ≃ (Fin m → ℤ))
    (Y : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :
    latticeNeighborSum v Y i ω = ∑ j ∈ latticeNeighbors (v i), Y (v.symm j) ω := by
  rw [latticeNeighborSum, latticeNeighbors, Finset.sum_map]; rfl

/-- `latticeNeighborSum` equals the sum over `N_i = latticeNeighborIndices v i`. -/
theorem latticeNeighborSum_eq_sum_indices {m : ℕ} {Ω : Type*} (v : ℕ ≃ (Fin m → ℤ))
    (Y : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :
    latticeNeighborSum v Y i ω = ∑ j ∈ latticeNeighborIndices v i, Y j ω := by
  simp [latticeNeighborIndices, latticeNeighborSum_eq_sum_latticeNeighbors]

private lemma memLp_four_iff_integrable_abs_pow_four {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ} (hf : Measurable f) :
    MemLp f 4 P ↔ Integrable (fun ω ↦ |f ω| ^ 4) P := by
  rw [MemLp, Integrable, HasFiniteIntegral]
  have hmeas4 : AEStronglyMeasurable (fun ω ↦ |f ω| ^ 4) P :=
    ((continuous_abs.pow 4).measurable.comp hf).aestronglyMeasurable
  simp only [hmeas4, true_and]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (4 : ℝ≥0∞) ≠ 0)
      (by norm_num : (4 : ℝ≥0∞) ≠ ∞) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [ENNReal.rpow_lt_top_iff_of_pos (by positivity)]
  have hcongr : (fun ω ↦ ‖f ω‖ₑ ^ (4 : ℝ)) = fun ω ↦ ‖|f ω| ^ 4‖ₑ := by
    ext ω
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, Real.eNorm_eq_ofReal_abs,
      Real.eNorm_eq_ofReal_abs, abs_pow, abs_abs, ENNReal.ofReal_pow (abs_nonneg _)]
  rw [hcongr]

private lemma memLp_two_mul_of_integrable_pow_four {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf4 : Integrable (fun ω ↦ |f ω| ^ 4) P) (hg4 : Integrable (fun ω ↦ |g ω| ^ 4) P) :
    MemLp (fun ω ↦ f ω * g ω) 2 P := by
  have hfg : Measurable fun ω ↦ f ω * g ω := hf.mul hg
  rw [memLp_two_iff_integrable_sq hfg.aestronglyMeasurable]
  refine ((hf4.add hg4).div_const 2).mono' (hfg.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
  have h1 : |f ω| ^ 4 = (f ω) ^ 4 := by
    have : |f ω| ^ 4 = (|f ω| ^ 2) ^ 2 := by ring
    rw [this, sq_abs]; ring
  have h2 : |g ω| ^ 4 = (g ω) ^ 4 := by
    have : |g ω| ^ 4 = (|g ω| ^ 2) ^ 2 := by ring
    rw [this, sq_abs]; ring
  rw [h1, h2]; nlinarith [sq_nonneg ((f ω) ^ 2 - (g ω) ^ 2)]

/-- **Gaussian Markov random field lattice strong law of large numbers**: if `v : ℕ ≃ (Fin m → ℤ)`
is $R$-monotone, `(Y_{v⁻¹(j)})_{j ∈ ℤ^m}` is stationary under all coordinate shifts and ergodic
under at least one coordinate shift, and `∫ |Y 0| ^ 4 ∂P < ∞`, then `(X_i, Y_i)` are identically
distributed, `Y_0 • X_0` and `X_0 X_0ᵀ` are integrable, and their empirical averages converge
almost surely to their expectations. -/
theorem grf_ergodic_slln {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (v : ℕ ≃ (Fin m → ℤ))
    (hmono : Monotone (fun n ↦ latticeSupNorm (v n))) {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ i, Measurable (Y i))
    (hstat : ∀ k : Fin m, MeasurePreserving (latticeCoordShift k)
      (P.map (fun ω j ↦ Y (v.symm j) ω)) (P.map (fun ω j ↦ Y (v.symm j) ω)))
    (herg : ∃ k₀ : Fin m, Ergodic (latticeCoordShift k₀) (P.map (fun ω j ↦ Y (v.symm j) ω)))
    (hmom4 : Integrable (fun ω ↦ |Y 0 ω| ^ 4) P) :
    (∀ i : ℕ, IdentDistrib (fun ω ↦ (latticeNeighborVec v Y i ω, Y i ω))
      (fun ω ↦ (latticeNeighborVec v Y 0 ω, Y 0 ω)) P P) ∧
      Integrable (fun ω ↦ Y 0 ω • latticeNeighborVec v Y 0 ω) P ∧
      Integrable (fun ω ↦ Matrix.of fun r s ↦
        latticeNeighborVec v Y 0 ω r * latticeNeighborVec v Y 0 ω s) P ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          Y i ω • latticeNeighborVec v Y i ω)
        atTop (𝓝 (∫ ω', Y 0 ω' • latticeNeighborVec v Y 0 ω' ∂P))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          Matrix.of fun r s ↦ latticeNeighborVec v Y i ω r * latticeNeighborVec v Y i ω s)
        atTop (𝓝 (∫ ω', Matrix.of
          (fun r s ↦ latticeNeighborVec v Y 0 ω' r * latticeNeighborVec v Y 0 ω' s) ∂P))) := by
  let ξ : Ω → (Fin m → ℤ) → ℝ := fun ω j ↦ Y (v.symm j) ω
  have hξ : Measurable ξ := Measurable.of_eval fun j ↦ hY_meas (v.symm j)
  have hact_mp : IsMeasurePreservingAddAction latticeShift (P.map ξ) :=
    isMeasurePreservingAddAction_latticeShift_of_coordShift hstat
  have hv0 : v 0 = 0 := v_zero_eq_zero hmono
  have hv0_symm : v.symm 0 = 0 := by rw [← hv0, v.symm_apply_apply]
  have hshift_id : ∀ j : Fin m → ℤ, IdentDistrib (latticeShift j ∘ ξ) ξ P P := fun j ↦
    (measurePreserving_map_iff_identDistrib hξ (measurable_latticeShift j)).mp
      (hact_mp.measurePreserving j)
  have hpair_id : ∀ i : ℕ, IdentDistrib (fun ω ↦ (latticeNeighborVec v Y i ω, Y i ω))
      (fun ω ↦ (latticeNeighborVec v Y 0 ω, Y 0 ω)) P P := by
    intro i
    let ψ : ((Fin m → ℤ) → ℝ) → EuclideanSpace ℝ (Fin (2 * m)) × ℝ :=
      fun x ↦ (WithLp.toLp 2 (fun r ↦ x (latticeUnitSteps m r)), x 0)
    have hψ : Measurable ψ :=
      ((WithLp.linearEquiv 2 ℝ (Fin (2 * m) → ℝ)).symm.toContinuousLinearEquiv.continuous.measurable
        |>.comp (Measurable.of_eval fun r ↦ measurable_pi_apply (latticeUnitSteps m r))).prodMk
        (measurable_pi_apply 0)
    have hi : (fun ω ↦ (latticeNeighborVec v Y i ω, Y i ω)) = ψ ∘ latticeShift (v i) ∘ ξ := by
      ext ω : 1; refine Prod.ext (by ext r; simp [ψ, ξ, add_comm]) (by simp [ψ, ξ])
    have h0 : (fun ω ↦ (latticeNeighborVec v Y 0 ω, Y 0 ω)) = ψ ∘ ξ := by
      ext ω : 1; refine Prod.ext (by ext r; simp [ψ, ξ, hv0]) (by simp [ψ, ξ, hv0_symm])
    rw [hi, h0]; exact (hshift_id (v i)).comp hψ
  have hY_pow4 : ∀ j : Fin m → ℤ, Integrable (fun ω ↦ |Y (v.symm j) ω| ^ 4) P := fun j ↦ by
    have h1 := (hshift_id j).comp (measurable_pi_apply 0)
    have heq1 : ((fun x : (Fin m → ℤ) → ℝ ↦ x 0) ∘ latticeShift j ∘ ξ) = Y (v.symm j) := by
      ext ω; simp [ξ]
    have heq0 : ((fun x : (Fin m → ℤ) → ℝ ↦ x 0) ∘ ξ) = Y 0 := by ext ω; simp [ξ, hv0_symm]
    rw [heq1, heq0] at h1
    exact (h1.comp (continuous_abs.pow 4).measurable).integrable_iff.mpr hmom4
  let φ₁ : Fin (2 * m) → ((Fin m → ℤ) → ℝ) → ℝ := fun r x ↦ x 0 * x (latticeUnitSteps m r)
  have hφ₁_erg : ∀ r : Fin (2 * m),
      Integrable (fun ω ↦ Y 0 ω * latticeNeighborVec v Y 0 ω r) P ∧
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          Y i ω * latticeNeighborVec v Y i ω r)
        atTop (𝓝 (∫ ω', Y 0 ω' * latticeNeighborVec v Y 0 ω' r ∂P)) := fun r ↦ by
    have hφ_m : Measurable (φ₁ r) := (measurable_pi_apply 0).mul (measurable_pi_apply _)
    have hcomp0 : φ₁ r ∘ ξ = fun ω ↦ Y 0 ω * Y (v.symm (latticeUnitSteps m r)) ω := by
      ext ω; simp [φ₁, ξ, hv0_symm]
    have hlp : MemLp (φ₁ r ∘ ξ) 2 P := by
      rw [hcomp0]
      exact memLp_two_mul_of_integrable_pow_four (hY_meas 0) (hY_meas _) hmom4 (hY_pow4 _)
    have ⟨_, hint, hae⟩ := tendsto_ae_avg_of_monotone_latticeSupNorm v hmono hξ hstat herg hφ_m hlp
    have hZi : ∀ i ω, φ₁ r (latticeShift (v i) (ξ ω)) = Y i ω * latticeNeighborVec v Y i ω r :=
      fun i ω ↦ by simp [φ₁, ξ, add_comm]
    simpa [hZi] using And.intro hint hae
  let φ₂ : Fin (2 * m) → Fin (2 * m) → ((Fin m → ℤ) → ℝ) → ℝ :=
    fun r s x ↦ x (latticeUnitSteps m r) * x (latticeUnitSteps m s)
  have hφ₂_erg : ∀ r s : Fin (2 * m),
      Integrable (fun ω ↦ latticeNeighborVec v Y 0 ω r * latticeNeighborVec v Y 0 ω s) P ∧
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          latticeNeighborVec v Y i ω r * latticeNeighborVec v Y i ω s)
        atTop (𝓝 (∫ ω', latticeNeighborVec v Y 0 ω' r * latticeNeighborVec v Y 0 ω' s ∂P)) :=
    fun r s ↦ by
      have hφ_m : Measurable (φ₂ r s) := (measurable_pi_apply _).mul (measurable_pi_apply _)
      have hcomp0 : φ₂ r s ∘ ξ =
          fun ω ↦ Y (v.symm (latticeUnitSteps m r)) ω * Y (v.symm (latticeUnitSteps m s)) ω := by
        ext ω; simp [φ₂, ξ]
      have hlp : MemLp (φ₂ r s ∘ ξ) 2 P := by
        rw [hcomp0]
        exact memLp_two_mul_of_integrable_pow_four (hY_meas _) (hY_meas _) (hY_pow4 _) (hY_pow4 _)
      have ⟨_, hint, hae⟩ :=
        tendsto_ae_avg_of_monotone_latticeSupNorm v hmono hξ hstat herg hφ_m hlp
      have hZi : ∀ i ω, φ₂ r s (latticeShift (v i) (ξ ω)) =
          latticeNeighborVec v Y i ω r * latticeNeighborVec v Y i ω s := fun i ω ↦ by
        simp [φ₂, ξ, add_comm]
      simpa [hZi] using And.intro hint hae
  have hvec_decomp : ∀ u : EuclideanSpace ℝ (Fin (2 * m)),
      u = ∑ r : Fin (2 * m), u r • EuclideanSpace.single r 1 := fun u ↦ by
    ext s; simp [EuclideanSpace.single, Pi.single_apply]
  have hvec_int : Integrable (fun ω ↦ Y 0 ω • latticeNeighborVec v Y 0 ω) P := by
    have heq : (fun ω ↦ Y 0 ω • latticeNeighborVec v Y 0 ω) = fun ω ↦ ∑ r : Fin (2 * m),
        (Y 0 ω * latticeNeighborVec v Y 0 ω r) • EuclideanSpace.single r 1 := by
      ext ω s; simp [EuclideanSpace.single, Pi.single_apply]
    rw [heq]; exact integrable_finsetSum _ fun r _ ↦ (hφ₁_erg r).1.smul_const _
  have hmat_eq : (fun ω ↦ Matrix.of fun r s ↦
      latticeNeighborVec v Y 0 ω r * latticeNeighborVec v Y 0 ω s) =
      fun ω ↦ ∑ r : Fin (2 * m), ∑ s : Fin (2 * m),
        (latticeNeighborVec v Y 0 ω r * latticeNeighborVec v Y 0 ω s) • Matrix.single r s (1 : ℝ) :=
    by ext ω p q; simp [Matrix.single, Matrix.sum_apply, ite_and]
  have hmat_int : Integrable (fun ω ↦ Matrix.of fun r s ↦
      latticeNeighborVec v Y 0 ω r * latticeNeighborVec v Y 0 ω s) P := by
    rw [hmat_eq]
    exact integrable_finsetSum _ fun r _ ↦
      integrable_finsetSum _ fun s _ ↦ (hφ₂_erg r s).1.smul_const _
  have hvec_ae : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      Y i ω • latticeNeighborVec v Y i ω)
      atTop (𝓝 (∫ ω', Y 0 ω' • latticeNeighborVec v Y 0 ω' ∂P)) := by
    filter_upwards [ae_all_iff.mpr fun r ↦ (hφ₁_erg r).2] with ω hω
    have hint_eq : (∫ ω', Y 0 ω' • latticeNeighborVec v Y 0 ω' ∂P) = ∑ r : Fin (2 * m),
        (∫ ω', Y 0 ω' * latticeNeighborVec v Y 0 ω' r ∂P) • EuclideanSpace.single r 1 := by
      conv_lhs => enter [2, ω']; rw [hvec_decomp (Y 0 ω' • latticeNeighborVec v Y 0 ω')]
      rw [integral_finsetSum _ fun r _ ↦ by simpa using (hφ₁_erg r).1.smul_const _]
      exact Finset.sum_congr rfl fun r _ ↦ by
        simpa using integral_smul_const (fun ω' ↦ Y 0 ω' * latticeNeighborVec v Y 0 ω' r)
          (EuclideanSpace.single r (1 : ℝ))
    rw [hint_eq]
    refine (tendsto_finsetSum _ fun r _ ↦ (hω r).smul_const (EuclideanSpace.single r 1)).congr
      fun n ↦ ?_
    ext s; simp [EuclideanSpace.single, Pi.single_apply, Finset.mul_sum]
  have hmat_ae : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      Matrix.of fun r s ↦ latticeNeighborVec v Y i ω r * latticeNeighborVec v Y i ω s)
      atTop (𝓝 (∫ ω', Matrix.of
        (fun r s ↦ latticeNeighborVec v Y 0 ω' r * latticeNeighborVec v Y 0 ω' s) ∂P)) := by
    filter_upwards [ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun s ↦ (hφ₂_erg r s).2] with ω hω
    have hint_eq : (∫ ω', Matrix.of
        (fun r s ↦ latticeNeighborVec v Y 0 ω' r * latticeNeighborVec v Y 0 ω' s) ∂P) =
        ∑ r : Fin (2 * m), ∑ s : Fin (2 * m),
          (∫ ω', latticeNeighborVec v Y 0 ω' r * latticeNeighborVec v Y 0 ω' s ∂P) •
            Matrix.single r s (1 : ℝ) := by
      rw [hmat_eq, integral_finsetSum _ fun r _ ↦
        integrable_finsetSum _ fun s _ ↦ (hφ₂_erg r s).1.smul_const _]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [integral_finsetSum _ fun s _ ↦ (hφ₂_erg r s).1.smul_const _]
      exact Finset.sum_congr rfl fun s _ ↦ by
        simpa using integral_smul_const
          (fun ω' ↦ latticeNeighborVec v Y 0 ω' r * latticeNeighborVec v Y 0 ω' s)
          (Matrix.single r s (1 : ℝ))
    rw [hint_eq]
    refine (tendsto_finsetSum _ fun r _ ↦
      tendsto_finsetSum _ fun s _ ↦ (hω r s).smul_const (Matrix.single r s 1)).congr fun n ↦ ?_
    ext p q; simp [Matrix.single, Matrix.sum_apply, Finset.mul_sum, ite_and]
  exact ⟨hpair_id, hvec_int, hmat_int, hvec_ae, hmat_ae⟩

/-- `MemLp (Y 0) 4 P` entry point for `grf_ergodic_slln`. -/
theorem grf_ergodic_slln_of_memLp {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (v : ℕ ≃ (Fin m → ℤ))
    (hmono : Monotone (fun n ↦ latticeSupNorm (v n))) {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ i, Measurable (Y i))
    (hstat : ∀ k : Fin m, MeasurePreserving (latticeCoordShift k)
      (P.map (fun ω j ↦ Y (v.symm j) ω)) (P.map (fun ω j ↦ Y (v.symm j) ω)))
    (herg : ∃ k₀ : Fin m, Ergodic (latticeCoordShift k₀) (P.map (fun ω j ↦ Y (v.symm j) ω)))
    (hmom4 : MemLp (Y 0) 4 P) :
    (∀ i : ℕ, IdentDistrib (fun ω ↦ (latticeNeighborVec v Y i ω, Y i ω))
      (fun ω ↦ (latticeNeighborVec v Y 0 ω, Y 0 ω)) P P) ∧
      Integrable (fun ω ↦ Y 0 ω • latticeNeighborVec v Y 0 ω) P ∧
      Integrable (fun ω ↦ Matrix.of fun r s ↦
        latticeNeighborVec v Y 0 ω r * latticeNeighborVec v Y 0 ω s) P ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          Y i ω • latticeNeighborVec v Y i ω)
        atTop (𝓝 (∫ ω', Y 0 ω' • latticeNeighborVec v Y 0 ω' ∂P))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          Matrix.of fun r s ↦ latticeNeighborVec v Y i ω r * latticeNeighborVec v Y i ω s)
        atTop (𝓝 (∫ ω', Matrix.of
          (fun r s ↦ latticeNeighborVec v Y 0 ω' r * latticeNeighborVec v Y 0 ω' s) ∂P))) := by
  exact grf_ergodic_slln v hmono hY_meas hstat herg
    ((memLp_four_iff_integrable_abs_pow_four (hY_meas 0)).mp hmom4)

/-- Two-point Ising conditional probability kernel
`q(y | η) = exp(η y - log(exp η + exp(-η)))`. -/
def isingCondProb (y η : ℝ) : ℝ :=
  Real.exp (η * y - Real.log (Real.exp η + Real.exp (-η)))

lemma isingCondProb_def (y η : ℝ) :
    isingCondProb y η = Real.exp (η * y - Real.log (Real.exp η + Real.exp (-η))) := by rfl

/-- Strict positivity of `isingCondProb y η`. -/
theorem isingCondProb_pos (y η : ℝ) : 0 < isingCondProb y η := Real.exp_pos _

@[simp, grind =] theorem log_isingCondProb (y η : ℝ) :
    Real.log (isingCondProb y η) = η * y - Real.log (Real.exp η + Real.exp (-η)) := Real.log_exp _

@[simp, grind =] theorem add_isingCondProb_neg_one_one (η : ℝ) :
    isingCondProb (-1) η + isingCondProb 1 η = 1 := by
  have hpos : 0 < Real.exp η + Real.exp (-η) := by positivity
  simp only [isingCondProb, mul_neg, mul_one, Real.exp_sub, Real.exp_log hpos]
  field_simp [hpos.ne']; ring

/-- **Ising model lattice strong law of large numbers**: if `v : ℕ ≃ (Fin m → ℤ)` is $R$-monotone,
`(Y_{v⁻¹(j)})_{j ∈ ℤ^m}` is stationary under all coordinate shifts and ergodic under at least one
coordinate shift, and `log (isingCondProb (Y 0) (θ 0 + θ 1 * latticeNeighborSum v Y 0))` lies in
`L²(P)` for every `θ ∈ ℝ²`, then the normalized negative log-pseudolikelihood converges almost
surely to its expectation for every `θ ∈ ℝ²`. -/
theorem ising_ergodic_slln {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (v : ℕ ≃ (Fin m → ℤ))
    (hmono : Monotone (fun n ↦ latticeSupNorm (v n))) {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ i, Measurable (Y i))
    (hstat : ∀ k : Fin m, MeasurePreserving (latticeCoordShift k)
      (P.map (fun ω j ↦ Y (v.symm j) ω)) (P.map (fun ω j ↦ Y (v.symm j) ω)))
    (herg : ∃ k₀ : Fin m, Ergodic (latticeCoordShift k₀) (P.map (fun ω j ↦ Y (v.symm j) ω)))
    (hmemLp : ∀ θ : EuclideanSpace ℝ (Fin 2),
      MemLp (fun ω ↦ Real.log (isingCondProb (Y 0 ω)
        (θ 0 + θ 1 * latticeNeighborSum v Y 0 ω))) 2 P)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    (∀ i : ℕ, IdentDistrib (fun ω ↦ (latticeNeighborSum v Y i ω, Y i ω))
      (fun ω ↦ (latticeNeighborSum v Y 0 ω, Y 0 ω)) P P) ∧
      Integrable (fun ω ↦ Real.log (isingCondProb (Y 0 ω)
        (θ 0 + θ 1 * latticeNeighborSum v Y 0 ω))) P ∧
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ -(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          Real.log (isingCondProb (Y i ω) (θ 0 + θ 1 * latticeNeighborSum v Y i ω)))
        atTop (𝓝 (-∫ ω', Real.log (isingCondProb (Y 0 ω')
          (θ 0 + θ 1 * latticeNeighborSum v Y 0 ω')) ∂P)) := by
  let ξ : Ω → (Fin m → ℤ) → ℝ := fun ω j ↦ Y (v.symm j) ω
  have hξ : Measurable ξ := Measurable.of_eval fun j ↦ hY_meas (v.symm j)
  have hact_mp : IsMeasurePreservingAddAction latticeShift (P.map ξ) :=
    isMeasurePreservingAddAction_latticeShift_of_coordShift hstat
  have hv0 : v 0 = 0 := v_zero_eq_zero hmono
  have hv0_symm : v.symm 0 = 0 := by rw [← hv0, v.symm_apply_apply]
  have hpair_id : ∀ i : ℕ, IdentDistrib (fun ω ↦ (latticeNeighborSum v Y i ω, Y i ω))
      (fun ω ↦ (latticeNeighborSum v Y 0 ω, Y 0 ω)) P P := fun i ↦ by
    let ψ : ((Fin m → ℤ) → ℝ) → ℝ × ℝ :=
      fun x ↦ (∑ r : Fin (2 * m), x (latticeUnitSteps m r), x 0)
    have hψ : Measurable ψ :=
      (Finset.measurable_sum Finset.univ fun r _ ↦
        measurable_pi_apply (latticeUnitSteps m r)).prodMk (measurable_pi_apply 0)
    have hshift : IdentDistrib (latticeShift (v i) ∘ ξ) ξ P P :=
      (measurePreserving_map_iff_identDistrib hξ (measurable_latticeShift _)).mp
        (hact_mp.measurePreserving (v i))
    have hi : (fun ω ↦ (latticeNeighborSum v Y i ω, Y i ω)) = ψ ∘ latticeShift (v i) ∘ ξ := by
      ext ω : 1; simp [ψ, latticeNeighborSum, ξ, add_comm]
    have h0 : (fun ω ↦ (latticeNeighborSum v Y 0 ω, Y 0 ω)) = ψ ∘ ξ := by
      ext ω : 1; simp [ψ, latticeNeighborSum, ξ, hv0, hv0_symm]
    rw [hi, h0]; exact hshift.comp hψ
  let φ : ((Fin m → ℤ) → ℝ) → ℝ := fun x ↦
    Real.log (isingCondProb (x 0) (θ 0 + θ 1 * ∑ r : Fin (2 * m), x (latticeUnitSteps m r)))
  have hη_meas : Measurable (fun x : (Fin m → ℤ) → ℝ ↦
      θ 0 + θ 1 * ∑ r : Fin (2 * m), x (latticeUnitSteps m r)) :=
    measurable_const.add (measurable_const.mul
      (Finset.measurable_sum Finset.univ fun r _ ↦ measurable_pi_apply (latticeUnitSteps m r)))
  have hφ : Measurable φ := by
    simp only [φ, log_isingCondProb]
    exact (hη_meas.mul (measurable_pi_apply 0)).sub
      (Real.measurable_log.comp ((Real.measurable_exp.comp hη_meas).add
        (Real.measurable_exp.comp hη_meas.neg)))
  have hZi : ∀ i ω, φ (latticeShift (v i) (ξ ω)) =
      Real.log (isingCondProb (Y i ω) (θ 0 + θ 1 * latticeNeighborSum v Y i ω)) :=
    fun i ω ↦ by simp [φ, latticeNeighborSum, ξ, add_comm]
  have hcomp0 : φ ∘ ξ = fun ω ↦
      Real.log (isingCondProb (Y 0 ω) (θ 0 + θ 1 * latticeNeighborSum v Y 0 ω)) := by
    ext ω; simpa [hv0] using hZi 0 ω
  have hlp : MemLp (φ ∘ ξ) 2 P := by rw [hcomp0]; exact hmemLp θ
  have ⟨_, hint, hae⟩ := tendsto_ae_avg_of_monotone_latticeSupNorm v hmono hξ hstat herg hφ hlp
  refine ⟨hpair_id, by simpa [hZi 0] using hint, ?_⟩
  filter_upwards [hae] with ω hω
  simpa [hZi, neg_mul] using hω.neg

/-- Automatic `L²(P)` moment verification and Ising lattice SLLN for `{-1, 1}`-valued spin
processes (`∀ i ω, Y i ω = -1 ∨ Y i ω = 1`). -/
theorem ising_ergodic_slln_of_spins {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (v : ℕ ≃ (Fin m → ℤ))
    (hmono : Monotone (fun n ↦ latticeSupNorm (v n))) {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ i, Measurable (Y i)) (hspin : ∀ i ω, Y i ω = -1 ∨ Y i ω = 1)
    (hstat : ∀ k : Fin m, MeasurePreserving (latticeCoordShift k)
      (P.map (fun ω j ↦ Y (v.symm j) ω)) (P.map (fun ω j ↦ Y (v.symm j) ω)))
    (herg : ∃ k₀ : Fin m, Ergodic (latticeCoordShift k₀) (P.map (fun ω j ↦ Y (v.symm j) ω)))
    (θ : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun ω ↦ Real.log (isingCondProb (Y 0 ω)
        (θ 0 + θ 1 * latticeNeighborSum v Y 0 ω))) P ∧
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ -(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          Real.log (isingCondProb (Y i ω) (θ 0 + θ 1 * latticeNeighborSum v Y i ω)))
        atTop (𝓝 (-∫ ω', Real.log (isingCondProb (Y 0 ω')
          (θ 0 + θ 1 * latticeNeighborSum v Y 0 ω')) ∂P)) := by
  have hmemLp : ∀ θ' : EuclideanSpace ℝ (Fin 2),
      MemLp (fun ω ↦ Real.log (isingCondProb (Y 0 ω)
        (θ' 0 + θ' 1 * latticeNeighborSum v Y 0 ω))) 2 P := fun θ' ↦ by
    let η : Ω → ℝ := fun ω ↦ θ' 0 + θ' 1 * latticeNeighborSum v Y 0 ω
    have hη_meas : Measurable η := measurable_const.add (measurable_const.mul
      (Finset.measurable_sum Finset.univ fun r _ ↦ hY_meas _))
    have hf_meas : Measurable (fun ω ↦ Real.log (isingCondProb (Y 0 ω) (η ω))) := by
      simp_rw [log_isingCondProb]
      exact (hη_meas.mul (hY_meas 0)).sub
        (Real.measurable_log.comp ((Real.measurable_exp.comp hη_meas).add
          (Real.measurable_exp.comp hη_meas.neg)))
    let B : ℝ := |θ' 0| + |θ' 1| * (2 * m : ℝ)
    refine MemLp.of_bound hf_meas.aestronglyMeasurable (2 * B + Real.log 2)
      (Eventually.of_forall fun ω ↦ ?_)
    have habs_Y : ∀ i, |Y i ω| = 1 := fun i ↦ by rcases hspin i ω with h | h <;> simp [h]
    have hsum_le : |latticeNeighborSum v Y 0 ω| ≤ (2 * m : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [habs_Y])
    have hη_le : |η ω| ≤ B := (abs_add_le _ _).trans <| by
      rw [abs_mul]; exact add_le_add_right (mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)) _
    have hlog_nn : 0 ≤ Real.log (Real.exp (η ω) + Real.exp (-η ω)) := by
      apply Real.log_nonneg
      rcases le_total 0 (η ω) with h0 | h0
      · linarith [Real.one_le_exp h0, Real.exp_pos (-η ω)]
      · linarith [Real.one_le_exp (neg_nonneg.mpr h0), Real.exp_pos (η ω)]
    have hlog_le : Real.log (Real.exp (η ω) + Real.exp (-η ω)) ≤ |η ω| + Real.log 2 := by
      have hexp_le : Real.exp (η ω) + Real.exp (-η ω) ≤ 2 * Real.exp |η ω| := by
        linarith [Real.exp_le_exp.mpr (le_abs_self (η ω)), Real.exp_le_exp.mpr (neg_le_abs (η ω))]
      calc Real.log (Real.exp (η ω) + Real.exp (-η ω))
          ≤ Real.log (2 * Real.exp |η ω|) := Real.log_le_log (by positivity) hexp_le
        _ = |η ω| + Real.log 2 := by
            rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp, add_comm]
    rw [Real.norm_eq_abs, log_isingCondProb]
    calc |η ω * Y 0 ω - Real.log (Real.exp (η ω) + Real.exp (-η ω))|
        ≤ |η ω * Y 0 ω| + |Real.log (Real.exp (η ω) + Real.exp (-η ω))| := abs_sub _ _
      _ = |η ω| + Real.log (Real.exp (η ω) + Real.exp (-η ω)) := by
          rw [abs_mul, habs_Y 0, mul_one, abs_of_nonneg hlog_nn]
      _ ≤ 2 * B + Real.log 2 := by linarith
  exact (ising_ergodic_slln v hmono hY_meas hstat herg hmemLp θ).2

end GRFAndIsingErgodic

/-! ### 4. Concrete Stationary Ergodic Rademacher Lattice Witness on $\mathbb{Z}^1$ -/

section LatticeWitness

/-- Explicit $R$-monotone zigzag bijection `ℕ ≃ (Fin 1 → ℤ)` mapping `0, 1, 2, 3, 4, …` to
`0, 1, -1, 2, -2, …`. -/
def intLatticeOneEquiv : ℕ ≃ (Fin 1 → ℤ) where
  toFun n _ := if n % 2 = 1 then (((n + 1) / 2 : ℕ) : ℤ) else -(((n / 2 : ℕ) : ℤ))
  invFun j := if 0 < j 0 then 2 * (j 0).natAbs - 1 else 2 * (j 0).natAbs
  left_inv n := by
    by_cases h : n % 2 = 1
    · have hpos : (0 : ℤ) < (((n + 1) / 2 : ℕ) : ℤ) :=
        by exact_mod_cast (show 0 < (n + 1) / 2 by omega)
      simp only [h, ↓reduceIte, hpos, Int.natAbs_natCast]; omega
    · have hn : ¬ ((0 : ℤ) < -(((n / 2 : ℕ) : ℤ))) := by omega
      simp only [h, ↓reduceIte, hn, Int.natAbs_neg, Int.natAbs_natCast]; omega
  right_inv j := by
    ext k; rw [Fin.fin_one_eq_zero k]
    rcases Int.natAbs_eq (j 0) with hj | hj
    · by_cases ha : (j 0).natAbs = 0
      · have hj0 : j 0 = 0 := by omega
        simp [hj0]
      · have hpos : 0 < j 0 := by omega
        have hmod : (2 * (j 0).natAbs - 1) % 2 = 1 := by omega
        simp only [hpos, ↓reduceIte, hmod]; omega
    · have hnp : ¬ (0 < j 0) := by omega
      have hmod : ¬ ((2 * (j 0).natAbs) % 2 = 1) := by omega
      simp only [hnp, ↓reduceIte, hmod]; omega

@[simp, grind =]
lemma latticeSupNorm_intLatticeOneEquiv (n : ℕ) :
    latticeSupNorm (intLatticeOneEquiv n) = (n + 1) / 2 := by
  have heq : latticeSupNorm (intLatticeOneEquiv n) = (intLatticeOneEquiv n 0).natAbs := by
    simp [latticeSupNorm]
  rw [heq, intLatticeOneEquiv]
  by_cases h : n % 2 = 1 <;> simp [h] <;> omega

/-- Monotonicity of `n ↦ latticeSupNorm (intLatticeOneEquiv n)`. -/
theorem monotone_latticeSupNorm_intLatticeOneEquiv :
    Monotone (fun n ↦ latticeSupNorm (intLatticeOneEquiv n)) := by
  intro a b hab
  simp only [latticeSupNorm_intLatticeOneEquiv]; omega

/-- Fair coin probability measure `(2 : ℝ≥0∞)⁻¹ • Measure.count` on `Bool`. -/
def fairBoolMeasure : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count

/-- `fairBoolMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureFairBoolMeasure : IsProbabilityMeasure fairBoolMeasure := ⟨by
  rw [fairBoolMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_bool]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

/-- Product i.i.d. Rademacher base measure on `(Fin 1 → ℤ) → Bool`. -/
def rademacherLatticeMeasure : Measure ((Fin 1 → ℤ) → Bool) :=
  Measure.infinitePi fun _ : Fin 1 → ℤ ↦ fairBoolMeasure

/-- `rademacherLatticeMeasure` is a probability measure on `(Fin 1 → ℤ) → Bool`. -/
instance instIsProbabilityMeasureRademacherLatticeMeasure :
    IsProbabilityMeasure rademacherLatticeMeasure := by
  rw [rademacherLatticeMeasure]; infer_instance

/-- `{-1, 1}`-valued i.i.d. Rademacher process on `ℤ^1` ordered along `intLatticeOneEquiv`. -/
def rademacherLatticeProcess (i : ℕ) (ω : (Fin 1 → ℤ) → Bool) : ℝ :=
  if ω (intLatticeOneEquiv i) then 1 else -1

lemma rademacherLatticeProcess_def (i : ℕ) (ω : (Fin 1 → ℤ) → Bool) :
    rademacherLatticeProcess i ω = if ω (intLatticeOneEquiv i) then 1 else -1 := by rfl

/-- Every site variable of `rademacherLatticeProcess` takes values in `{-1, 1}` and has equal
mass `1 / 2` on `+1` and `-1`, witnessing genuine non-degeneracy on `ℤ^1`. -/
theorem rademacherLatticeProcess_nondegenerate :
    (∀ i ω, rademacherLatticeProcess i ω = -1 ∨ rademacherLatticeProcess i ω = 1) ∧
      rademacherLatticeMeasure {ω | rademacherLatticeProcess 0 ω = 1} = (2 : ℝ≥0∞)⁻¹ ∧
      rademacherLatticeMeasure {ω | rademacherLatticeProcess 0 ω = -1} = (2 : ℝ≥0∞)⁻¹ := by
  refine ⟨fun i ω ↦ ?_, ?_, ?_⟩
  · rw [rademacherLatticeProcess_def]
    split_ifs <;> simp
  · have hmp := measurePreserving_eval_infinitePi
      (μ := fun _ : Fin 1 → ℤ ↦ fairBoolMeasure) (intLatticeOneEquiv 0)
    have hset : {ω : (Fin 1 → ℤ) → Bool | rademacherLatticeProcess 0 ω = 1} =
        Function.eval (intLatticeOneEquiv 0) ⁻¹' ({true} : Set Bool) := by
      ext ω
      simp only [Set.mem_ofPred_eq, rademacherLatticeProcess_def, Set.mem_preimage,
        Function.eval, Set.mem_singleton_iff]
      cases ω (intLatticeOneEquiv 0) <;> norm_num
    rw [rademacherLatticeMeasure, hset,
      hmp.measure_preimage (measurableSet_singleton true).nullMeasurableSet]
    simp [fairBoolMeasure]
  · have hmp := measurePreserving_eval_infinitePi
      (μ := fun _ : Fin 1 → ℤ ↦ fairBoolMeasure) (intLatticeOneEquiv 0)
    have hset : {ω : (Fin 1 → ℤ) → Bool | rademacherLatticeProcess 0 ω = -1} =
        Function.eval (intLatticeOneEquiv 0) ⁻¹' ({false} : Set Bool) := by
      ext ω
      simp only [Set.mem_ofPred_eq, rademacherLatticeProcess_def, Set.mem_preimage,
        Function.eval, Set.mem_singleton_iff]
      cases ω (intLatticeOneEquiv 0) <;> norm_num
    rw [rademacherLatticeMeasure, hset,
      hmp.measure_preimage (measurableSet_singleton false).nullMeasurableSet]
    simp [fairBoolMeasure]

/-- Simultaneous non-degenerate instantiation of `grf_ergodic_slln` and `ising_ergodic_slln` on
`ℤ^1` by `(rademacherLatticeProcess, rademacherLatticeMeasure)`. -/
theorem grf_and_ising_ergodic_rademacher_witness (θ : EuclideanSpace ℝ (Fin 2)) :
    (∀ᵐ ω ∂rademacherLatticeMeasure, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        rademacherLatticeProcess i ω •
          latticeNeighborVec intLatticeOneEquiv rademacherLatticeProcess i ω)
      atTop (𝓝 (∫ ω', rademacherLatticeProcess 0 ω' •
        latticeNeighborVec intLatticeOneEquiv rademacherLatticeProcess 0 ω'
          ∂rademacherLatticeMeasure))) ∧
    (∀ᵐ ω ∂rademacherLatticeMeasure, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.of fun r s ↦
          latticeNeighborVec intLatticeOneEquiv rademacherLatticeProcess i ω r *
            latticeNeighborVec intLatticeOneEquiv rademacherLatticeProcess i ω s)
      atTop (𝓝 (∫ ω', Matrix.of (fun r s ↦
        latticeNeighborVec intLatticeOneEquiv rademacherLatticeProcess 0 ω' r *
          latticeNeighborVec intLatticeOneEquiv rademacherLatticeProcess 0 ω' s)
            ∂rademacherLatticeMeasure))) ∧
    (∀ᵐ ω ∂rademacherLatticeMeasure, Tendsto (fun n : ℕ ↦ -(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        Real.log (isingCondProb (rademacherLatticeProcess i ω)
          (θ 0 + θ 1 * latticeNeighborSum intLatticeOneEquiv rademacherLatticeProcess i ω)))
      atTop (𝓝 (-∫ ω', Real.log (isingCondProb (rademacherLatticeProcess 0 ω')
        (θ 0 + θ 1 * latticeNeighborSum intLatticeOneEquiv rademacherLatticeProcess 0 ω'))
          ∂rademacherLatticeMeasure))) := by
  let spinMap : ((Fin 1 → ℤ) → Bool) → ((Fin 1 → ℤ) → ℝ) := fun ω j ↦ if ω j then 1 else -1
  have hspin_meas : Measurable spinMap := Measurable.of_eval fun j ↦
    (measurable_of_finite (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp (measurable_pi_apply j)
  have hfield_eq : (fun ω j ↦ rademacherLatticeProcess (intLatticeOneEquiv.symm j) ω) = spinMap :=
    by ext ω j; simp [rademacherLatticeProcess, spinMap]
  have herg_base : Ergodic (latticeCoordShift (0 : Fin 1)) rademacherLatticeMeasure := by
    have hne : ∀ n : ℕ, n ≠ 0 → n • (Pi.single 0 1 : Fin 1 → ℤ) ≠ 0 := fun n hn h0 ↦
      hn (by simpa using congr_fun h0 0)
    have hsh : latticeCoordShift (α := Bool) (0 : Fin 1) = coordShift (· + Pi.single 0 1) := by
      ext ω j; simp [latticeCoordShift_apply, coordShift_apply]
    rw [hsh, rademacherLatticeMeasure]
    exact ergodic_coordShift_add_infinitePi fairBoolMeasure hne
  have hpush_mp : MeasurePreserving spinMap rademacherLatticeMeasure
      (rademacherLatticeMeasure.map spinMap) := ⟨hspin_meas, rfl⟩
  have hsemi : ∀ k : Fin 1, Semiconj spinMap (latticeCoordShift k) (latticeCoordShift k) :=
    fun _ _ ↦ rfl
  have herg_push : ∀ k : Fin 1,
      Ergodic (latticeCoordShift k) (rademacherLatticeMeasure.map spinMap) := by
    intro k; rw [Fin.fin_one_eq_zero k]
    exact hpush_mp.ergodic_of_ergodic_semiconj herg_base (measurable_latticeShift _) (hsemi 0)
  have hstat : ∀ k : Fin 1, MeasurePreserving (latticeCoordShift k)
      (rademacherLatticeMeasure.map
        (fun ω j ↦ rademacherLatticeProcess (intLatticeOneEquiv.symm j) ω))
      (rademacherLatticeMeasure.map
        (fun ω j ↦ rademacherLatticeProcess (intLatticeOneEquiv.symm j) ω)) := by
    rw [hfield_eq]; exact fun k ↦ (herg_push k).toMeasurePreserving
  have herg : ∃ k₀ : Fin 1, Ergodic (latticeCoordShift k₀)
      (rademacherLatticeMeasure.map
        (fun ω j ↦ rademacherLatticeProcess (intLatticeOneEquiv.symm j) ω)) := by
    rw [hfield_eq]; exact ⟨0, herg_push 0⟩
  have hY_meas : ∀ i, Measurable (rademacherLatticeProcess i) := fun i ↦
    (measurable_of_finite (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
      (measurable_pi_apply (intLatticeOneEquiv i))
  have hmom4 : Integrable (fun ω ↦ |rademacherLatticeProcess 0 ω| ^ 4)
      rademacherLatticeMeasure := by
    have h1 : (fun ω ↦ |rademacherLatticeProcess 0 ω| ^ 4) = fun _ ↦ (1 : ℝ) := by
      ext ω; rw [rademacherLatticeProcess_def]; split_ifs <;> norm_num
    rw [h1]; exact integrable_const 1
  have hgrf := grf_ergodic_slln intLatticeOneEquiv monotone_latticeSupNorm_intLatticeOneEquiv
    hY_meas hstat herg hmom4
  have hising := ising_ergodic_slln_of_spins intLatticeOneEquiv
    monotone_latticeSupNorm_intLatticeOneEquiv hY_meas rademacherLatticeProcess_nondegenerate.1
    hstat herg θ
  exact ⟨hgrf.2.2.2.1, hgrf.2.2.2.2, hising.2⟩

end LatticeWitness

end Papers.arxiv_1907_09611
