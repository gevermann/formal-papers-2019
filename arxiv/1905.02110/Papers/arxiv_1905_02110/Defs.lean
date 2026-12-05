module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shima Bab Hadiashar, Ashwin Nayak, "On the
   Entanglement Cost of One-Shot Compression", arXiv:1905.02110,
   https://arxiv.org/abs/1905.02110, DOI: https://doi.org/10.22331/q-2020-06-25-286. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.ClassicalQuantumEntropy
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Isometry
public import CslibFrontier.Foundations.Quantum.DensityMatrix.PurificationOverlap
public import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropy
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import CslibFrontier.Probability.PMF.Uniform

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Definitions for One-Shot Quantum Compression and Entanglement Cost

Formalizes the quantum information and communication definitions from Section 2 and Section 3 of
Shima Bab Hadiashar and Ashwin Nayak, *On the Entanglement Cost of One-Shot Compression*
(`arXiv:1905.02110`, *Quantum* 4, 286, 2020), built directly on the canonical density-matrix,
fidelity, trace-distance, partial-trace, and Holevo-information carriers of `CslibFrontier` and
`Mathlib`.

## Main definitions

* `IsMeasurementOp`: measurement operator `0 ≤ M ≤ 1` (`M.PosSemidef ∧ M ≤ 1`).
* `IsSubnormalizedState`: sub-normalized quantum state (`ρ.PosSemidef ∧ ρ.trace.re ≤ 1`).
* `subnormalizedFidelity`, `purifiedDistance`, `purifiedBall`: fidelity, purified distance, and
  `ε`-ball of sub-normalized states.
* `QuantumChannel`: completely positive trace-preserving (CPTP) linear map on finite-dimensional
  complex matrix algebras.
* `subspaceSeminorm`: the subspace measurement semi-norm
  `‖M‖_A = sup_{w ∈ Sphere(A)} |⟨w | M | w⟩|`.
* `maxRelativeEntropy`, `maxInformation`, `smoothMaxInformation`, `mutualInformationBits`:
  one-shot entropic quantities (`S_max`, `I_max`, `I_max^ε`, and base-2 mutual information).
* `OneWayProtocol`: one-way quantum communication protocol with classical input, read-only Alice
  isometries, Bob decompression isometry, shared entangled state, communication cost, entanglement
  cost (base-2 log of Schmidt rank), and average trace-distance error.
* `JrsEnsemble`: the Jain–Radhakrishnan–Sen (Eq. (3.1)) ensemble of equally likely rank-`m/k`
  states partitioned from orthonormal bases of `ℂ^m`, together with its support projections and
  classical-quantum joint state.
-/

public section

namespace Papers.arxiv_1905_02110

open Matrix Cslib.Quantum
open scoped ComplexOrder Kronecker MatrixOrder

/-! ### Measurement Operators and Sub-normalized Quantum States -/

/-- A measurement operator `M` on `ℂ^ι` is positive semidefinite and bounded above by `1`. -/
def IsMeasurementOp {ι : Type*} [DecidableEq ι] (M : Matrix ι ι ℂ) : Prop :=
  M.PosSemidef ∧ M ≤ 1

/-- A sub-normalized quantum state is positive semidefinite with trace at most `1`. -/
def IsSubnormalizedState {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace.re ≤ 1

theorem IsMeasurementOp.mk {ι : Type*} [DecidableEq ι]
    {M : Matrix ι ι ℂ} (h1 : M.PosSemidef) (h2 : M ≤ 1) : IsMeasurementOp M :=
  ⟨h1, h2⟩

theorem IsMeasurementOp.posSemidef {ι : Type*} [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : IsMeasurementOp M) : M.PosSemidef :=
  hM.1

theorem IsMeasurementOp.le_one {ι : Type*} [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : IsMeasurementOp M) : M ≤ 1 :=
  hM.2

theorem IsMeasurementOp.one_sub_posSemidef {ι : Type*} [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : IsMeasurementOp M) : (1 - M).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hM.2)

theorem IsSubnormalizedState.mk {ι : Type*} [Fintype ι]
    {ρ : Matrix ι ι ℂ} (h1 : ρ.PosSemidef) (h2 : ρ.trace.re ≤ 1) : IsSubnormalizedState ρ :=
  ⟨h1, h2⟩

theorem IsSubnormalizedState.posSemidef {ι : Type*} [Fintype ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsSubnormalizedState ρ) : ρ.PosSemidef :=
  hρ.1

theorem IsSubnormalizedState.trace_re_le_one {ι : Type*} [Fintype ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsSubnormalizedState ρ) : ρ.trace.re ≤ 1 :=
  hρ.2

theorem IsMeasurementOp.kronecker_one {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {M : Matrix ι ι ℂ} (hM : IsMeasurementOp M) :
    IsMeasurementOp (M ⊗ₖ (1 : Matrix κ κ ℂ)) := by
  refine ⟨hM.1.kronecker Matrix.PosSemidef.one, ?_⟩
  have h1 : (1 : Matrix (ι × κ) (ι × κ) ℂ) - M ⊗ₖ (1 : Matrix κ κ ℂ) =
      (1 - M) ⊗ₖ (1 : Matrix κ κ ℂ) := by
    ext p q
    simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2
    · have hpq : p = q := Prod.ext h1 h2
      simp [hpq]
    · have hpq : p ≠ q := fun h ↦ h2 (congrArg Prod.snd h)
      simp [h2, hpq]
    · have hpq : p ≠ q := fun h ↦ h1 (congrArg Prod.fst h)
      simp [h1, h2, hpq]
    · have hpq : p ≠ q := fun h ↦ h1 (congrArg Prod.fst h)
      simp [h1, h2, hpq]
  rw [Matrix.le_iff, h1]
  exact hM.one_sub_posSemidef.kronecker Matrix.PosSemidef.one

theorem IsDensityMatrix.isSubnormalizedState {ι : Type*} [Fintype ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) : IsSubnormalizedState ρ :=
  ⟨hρ.posSemidef, by rw [hρ.trace_eq_one]; simp⟩

theorem IsSubnormalizedState.trace_re_nonneg {ι : Type*} [Fintype ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsSubnormalizedState ρ) : 0 ≤ ρ.trace.re :=
  (RCLike.nonneg_iff.mp hρ.1.trace_nonneg).1

/-! ### Fidelity, Purified Distance, and Purified Balls -/

/-- Generalized (sub-normalized) fidelity between positive semidefinite matrices `ρ` and `σ`:
`F(ρ, σ) = Tr √(√ρ σ √ρ) + √((1 - Tr ρ)(1 - Tr σ))`.
On normalized density matrices, this agrees with `Cslib.Quantum.rootFidelity`. -/
noncomputable def subnormalizedFidelity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) : ℝ :=
  rootFidelity ρ σ + Real.sqrt ((1 - ρ.trace.re) * (1 - σ.trace.re))

theorem subnormalizedFidelity_eq_rootFidelity_of_trace_eq_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ : Matrix ι ι ℂ}
    (hρ : ρ.trace = 1) :
    subnormalizedFidelity ρ σ = rootFidelity ρ σ := by
  simp [subnormalizedFidelity, hρ]

theorem subnormalizedFidelity_eq_rootFidelity_of_isDensityMatrix
    {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) :
    subnormalizedFidelity ρ σ = rootFidelity ρ σ :=
  subnormalizedFidelity_eq_rootFidelity_of_trace_eq_one hρ.trace_eq_one

theorem subnormalizedFidelity_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) :
    subnormalizedFidelity ρ σ = subnormalizedFidelity σ ρ := by
  unfold subnormalizedFidelity
  have hrf : rootFidelity ρ σ = rootFidelity σ ρ := by
    unfold rootFidelity
    rw [← Matrix.traceNorm_conjTranspose, Matrix.conjTranspose_mul]
    have h1 : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
    have h2 : (CFC.sqrt σ)ᴴ = CFC.sqrt σ :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian.eq
    rw [h1, h2]
  rw [hrf, mul_comm (1 - ρ.trace.re)]

/-- Purified distance between sub-normalized quantum states: `P(ρ, σ) = √(1 - F(ρ, σ)²)`. -/
noncomputable def purifiedDistance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (1 - subnormalizedFidelity ρ σ ^ 2)

theorem purifiedDistance_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) :
    purifiedDistance ρ σ = Real.sqrt (1 - subnormalizedFidelity ρ σ ^ 2) := by
  rfl

theorem purifiedDistance_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) : 0 ≤ purifiedDistance ρ σ :=
  Real.sqrt_nonneg _

theorem purifiedDistance_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) : purifiedDistance ρ σ = purifiedDistance σ ρ := by
  simp [purifiedDistance, subnormalizedFidelity_comm]

/-- The purified-distance `ε`-ball `B^ε(ρ)` of sub-normalized states around `ρ`. -/
def purifiedBall {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ℝ) (ρ : Matrix ι ι ℂ) : Set (Matrix ι ι ℂ) :=
  {σ | IsSubnormalizedState σ ∧ purifiedDistance ρ σ ≤ ε}

theorem mem_purifiedBall_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε : ℝ} {ρ σ : Matrix ι ι ℂ} :
    σ ∈ purifiedBall ε ρ ↔ IsSubnormalizedState σ ∧ purifiedDistance ρ σ ≤ ε := by
  rfl

/-! ### Finite-Dimensional Quantum Channels (CPTP Maps) -/

/-- A quantum channel from `L(ℂ^ι)` to `L(ℂ^κ)` is a completely positive, trace-preserving
`ℂ`-linear map between finite-dimensional complex matrix algebras. -/
@[ext]
structure QuantumChannel (ι κ : Type*) [Fintype ι] [Fintype κ] where
  /-- The underlying `ℂ`-linear map `Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ`. -/
  toLinearMap : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ
  /-- Complete positivity: `(id_n ⊗ Ψ)` preserves positive semidefiniteness for every `n : ℕ`. -/
  completely_positive : ∀ (n : ℕ) (X : Matrix (Fin n × ι) (Fin n × ι) ℂ),
    X.PosSemidef →
    (Matrix.of fun (p q : Fin n × κ) ↦
      toLinearMap (Matrix.of fun a b ↦ X (p.1, a) (q.1, b)) p.2 q.2).PosSemidef
  /-- Trace preservation: `Tr(Ψ(X)) = Tr(X)` for all `X`. -/
  trace_preserving : ∀ X : Matrix ι ι ℂ, (toLinearMap X).trace = X.trace

instance {ι κ : Type*} [Fintype ι] [Fintype κ] :
    FunLike (QuantumChannel ι κ) (Matrix ι ι ℂ) (Matrix κ κ ℂ) where
  coe Ψ := Ψ.toLinearMap
  coe_injective _ _ h := QuantumChannel.ext (DFunLike.coe_injective h)

@[simp]
theorem QuantumChannel.toLinearMap_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Ψ : QuantumChannel ι κ) (X : Matrix ι ι ℂ) :
    Ψ.toLinearMap X = Ψ X := rfl

theorem QuantumChannel.map_add {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Ψ : QuantumChannel ι κ) (X Y : Matrix ι ι ℂ) : Ψ (X + Y) = Ψ X + Ψ Y :=
  Ψ.toLinearMap.map_add X Y

theorem QuantumChannel.map_smul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Ψ : QuantumChannel ι κ) (c : ℂ) (X : Matrix ι ι ℂ) : Ψ (c • X) = c • Ψ X :=
  Ψ.toLinearMap.map_smul c X

theorem QuantumChannel.trace_map {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Ψ : QuantumChannel ι κ) (X : Matrix ι ι ℂ) : (Ψ X).trace = X.trace :=
  Ψ.trace_preserving X

theorem QuantumChannel.posSemidef_map {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Ψ : QuantumChannel ι κ) {X : Matrix ι ι ℂ} (hX : X.PosSemidef) :
    (Ψ X).PosSemidef := by
  let X' : Matrix (Fin 1 × ι) (Fin 1 × ι) ℂ := Matrix.of fun p q ↦ X p.2 q.2
  have hX' : X'.PosSemidef := by
    have hXherm := hX.1
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hX ⊢
    refine ⟨?_, fun v ↦ ?_⟩
    · ext p q
      have := hXherm.apply p.2 q.2
      simpa [X', Matrix.conjTranspose_apply] using this
    · have := hX.2 (fun a ↦ v (0, a))
      simpa [X', dotProduct, Matrix.mulVec, Fintype.sum_prod_type] using this
  have hcp := Ψ.completely_positive 1 X' hX'
  have hcpherm := hcp.1
  have hXeq : (Matrix.of fun a b ↦ X' (0, a) (0, b)) = X := by ext a b; rfl
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hcp ⊢
  refine ⟨?_, fun v ↦ ?_⟩
  · ext a b
    have := hcpherm.apply (0, a) (0, b)
    simpa [hXeq, Matrix.conjTranspose_apply] using this
  · have := hcp.2 (fun p ↦ v p.2)
    simpa [hXeq, dotProduct, Matrix.mulVec, Fintype.sum_prod_type] using this

theorem QuantumChannel.isDensityMatrix_map {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Ψ : QuantumChannel ι κ) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (Ψ ρ) :=
  ⟨Ψ.posSemidef_map hρ.posSemidef, by rw [Ψ.trace_map, hρ.trace_eq_one]⟩

/-! ### Subspace Measurement Semi-norm -/

/-- The subspace semi-norm `‖M‖_A = sup_{w ∈ Sphere(A)} |⟨w | M | w⟩|` (Section 3.1).
On the trivial subspace `A = ⊥`, `Sphere(A)` is empty and the value is `0`. -/
noncomputable def subspaceSeminorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (A : Submodule ℂ (EuclideanSpace ℂ ι)) : ℝ :=
  sSup ((fun w : EuclideanSpace ℂ ι ↦
    ‖@inner ℂ _ _ w (M.toEuclideanLin w)‖) '' {w : EuclideanSpace ℂ ι | w ∈ A ∧ ‖w‖ = 1})

theorem subspaceSeminorm_bot {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    subspaceSeminorm M ⊥ = 0 := by
  unfold subspaceSeminorm
  have h : {w : EuclideanSpace ℂ ι | w ∈ (⊥ : Submodule ℂ (EuclideanSpace ℂ ι)) ∧ ‖w‖ = 1} = ∅ := by
    ext w
    simp only [Submodule.mem_bot, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    rintro rfl
    norm_num
  rw [h, Set.image_empty, Real.sSup_empty]

theorem subspaceSeminorm_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (A : Submodule ℂ (EuclideanSpace ℂ ι)) :
    0 ≤ subspaceSeminorm M A :=
  Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _

theorem inner_le_subspaceSeminorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (A : Submodule ℂ (EuclideanSpace ℂ ι))
    {w : EuclideanSpace ℂ ι} (hwA : w ∈ A) (hw1 : ‖w‖ = 1) :
    ‖@inner ℂ _ _ w (M.toEuclideanLin w)‖ ≤ subspaceSeminorm M A := by
  refine le_csSup ?_ ⟨w, ⟨hwA, hw1⟩, rfl⟩
  let f : EuclideanSpace ℂ ι → ℝ := fun v ↦ ‖@inner ℂ _ _ v (M.toEuclideanLin v)‖
  have hcomp : IsCompact ({v : EuclideanSpace ℂ ι | ‖v‖ = 1}) := by
    simpa [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : EuclideanSpace ℂ ι) 1
  have hcont : Continuous f :=
    continuous_norm.comp (continuous_id.inner M.toEuclideanLin.continuous_of_finiteDimensional)
  have hbdd := (hcomp.image hcont).bddAbove
  exact hbdd.mono (Set.image_mono fun v hv ↦ hv.2)

theorem subspaceSeminorm_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) {A B : Submodule ℂ (EuclideanSpace ℂ ι)} (hAB : A ≤ B) :
    subspaceSeminorm M A ≤ subspaceSeminorm M B := by
  by_cases hne : ({w : EuclideanSpace ℂ ι | w ∈ A ∧ ‖w‖ = 1}).Nonempty
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨w, ⟨hwA, hw1⟩, rfl⟩
    exact inner_le_subspaceSeminorm M B (hAB hwA) hw1
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    unfold subspaceSeminorm
    rw [hne, Set.image_empty, Real.sSup_empty]
    exact subspaceSeminorm_nonneg M B

theorem exists_eq_subspaceSeminorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) {A : Submodule ℂ (EuclideanSpace ℂ ι)} (hA : A ≠ ⊥) :
    ∃ w : EuclideanSpace ℂ ι, w ∈ A ∧ ‖w‖ = 1 ∧
      ‖@inner ℂ _ _ w (M.toEuclideanLin w)‖ = subspaceSeminorm M A := by
  obtain ⟨v, hvA, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA
  have hne : ({w : EuclideanSpace ℂ ι | w ∈ A ∧ ‖w‖ = 1}).Nonempty := by
    refine ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, A.smul_mem ((‖v‖⁻¹ : ℝ) : ℂ) hvA, ?_⟩
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  have hclosedA : IsClosed (A : Set (EuclideanSpace ℂ ι)) :=
    Submodule.isClosed_of_finiteDimensional A
  have hcomp : IsCompact {w : EuclideanSpace ℂ ι | w ∈ A ∧ ‖w‖ = 1} := by
    have hsp : IsCompact ({w : EuclideanSpace ℂ ι | ‖w‖ = 1}) := by
      simpa [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : EuclideanSpace ℂ ι) 1
    exact hsp.of_isClosed_subset (hclosedA.inter (isClosed_eq continuous_norm continuous_const))
      fun w hw ↦ hw.2
  have hcont : Continuous (fun w : EuclideanSpace ℂ ι ↦ ‖@inner ℂ _ _ w (M.toEuclideanLin w)‖) :=
    continuous_norm.comp (continuous_id.inner M.toEuclideanLin.continuous_of_finiteDimensional)
  obtain ⟨w, hw, hmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  refine ⟨w, hw.1, hw.2, ?_⟩
  apply le_antisymm (inner_le_subspaceSeminorm M A hw.1 hw.2)
  exact csSup_le (hne.image _) fun _ ⟨u, hu, hy⟩ ↦ hy ▸ hmax hu

/-! ### One-Shot Quantum Entropic Quantities -/

/-- Max-relative entropy `S_max(ρ ‖ σ) = inf {λ : ℝ | ρ ≤ 2^λ • σ}` in `EReal`.
Equals `⊤` when `supp(ρ) ⊄ supp(σ)`. -/
noncomputable def maxRelativeEntropy {ι : Type*} (ρ σ : Matrix ι ι ℂ) : EReal :=
  sInf {x : EReal | ∃ lam : ℝ, x = (lam : EReal) ∧ ρ ≤ (((2 : ℝ) ^ lam : ℝ) : ℂ) • σ}

/-- Max-information `I_max(X : Y)_ρ = inf_{σ ∈ D(K)} S_max(ρ^{XY} ‖ ρ^X ⊗ σ^Y)` in `EReal`,
where `ρ` is a state on `ι × κ` with `X = ι` and `Y = κ`. -/
noncomputable def maxInformation {ι κ : Type*} [Fintype κ] (ρ : Matrix (ι × κ) (ι × κ) ℂ) : EReal :=
  ⨅ (σ : Matrix κ κ ℂ) (_ : IsDensityMatrix σ),
    maxRelativeEntropy ρ (partialTraceRight ρ ⊗ₖ σ)

/-- Smooth max-information `I_max^ε(X : Y)_ρ = inf_{ρ̃ ∈ B^ε(ρ)} I_max(X : Y)_{ρ̃}` in `EReal`. -/
noncomputable def smoothMaxInformation {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (ε : ℝ) (ρ : Matrix (ι × κ) (ι × κ) ℂ) : EReal :=
  ⨅ (ρ' : Matrix (ι × κ) (ι × κ) ℂ) (_ : ρ' ∈ purifiedBall ε ρ), maxInformation ρ'

/-- Base-2 quantum mutual information `I(X : Y)_ρ` (in bits), obtained by converting
`Cslib.Quantum.mutualInformation` (in nats) to base-2 logarithms.
Note: `Cslib.Quantum.classicalQuantumState p ρ` places the classical register on the right
(`ι × X`); `mutualInformationBits` is defined on `X × ι` via index swap so it matches the paper's
`τ^{AB} = ∑_x p_x |x⟩⟨x|^A ⊗ ρ_x^B` ordering. -/
noncomputable def mutualInformationBits {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (ρ : Matrix (ι × κ) (ι × κ) ℂ) : WithTop ℝ :=
  WithTop.map (fun r : ℝ ↦ r / Real.log 2)
    (Cslib.Quantum.mutualInformation (Matrix.reindex (Equiv.prodComm ι κ) (Equiv.prodComm ι κ) ρ))

theorem maxRelativeEntropy_eq {ι : Type*} (ρ σ : Matrix ι ι ℂ) :
    maxRelativeEntropy ρ σ =
      sInf {x : EReal | ∃ lam : ℝ, x = (lam : EReal) ∧ ρ ≤ (((2 : ℝ) ^ lam : ℝ) : ℂ) • σ} := by
  rfl

theorem maxInformation_eq {ι κ : Type*} [Fintype κ] (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    maxInformation ρ =
      ⨅ (σ : Matrix κ κ ℂ) (_ : IsDensityMatrix σ),
        maxRelativeEntropy ρ (partialTraceRight ρ ⊗ₖ σ) := by
  rfl

theorem smoothMaxInformation_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (ε : ℝ) (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    smoothMaxInformation ε ρ =
      ⨅ (ρ' : Matrix (ι × κ) (ι × κ) ℂ) (_ : ρ' ∈ purifiedBall ε ρ), maxInformation ρ' := by
  rfl

theorem mutualInformationBits_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    mutualInformationBits ρ =
      WithTop.map (fun r : ℝ ↦ r / Real.log 2)
        (Cslib.Quantum.mutualInformation
          (Matrix.reindex (Equiv.prodComm ι κ) (Equiv.prodComm ι κ) ρ)) := by
  rfl

/-- Min-entropy `S_min(ρ) = -log₂ ‖ρ‖` of a density matrix `ρ` (Section 2.1). -/
noncomputable def minEntropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) : ℝ :=
  -Real.logb 2 (subspaceSeminorm ρ ⊤)

/-! ### One-Way Quantum Communication Protocols (Section 2.2 & Figure 1) -/

/-- A one-way quantum communication protocol with classical input `S` for Alice, no input for Bob,
shared entangled pure state `φ ∈ Sphere(ℂ^{dEA} ⊗ ℂ^{dEB})`, read-only Alice isometries
`U x : ℂ^{dEA} → ℂ^{dA1} ⊗ ℂ^{dM}`, and Bob decompression isometry
`V : ℂ^{dM} ⊗ ℂ^{dEB} → ℂ^{dB1} ⊗ ℂ^m` (Section 2.2, Figure 1). -/
@[ext]
structure OneWayProtocol (S : Type*) (m : ℕ) where
  /-- Dimension of the message register `M`. -/
  dM : ℕ
  /-- Dimension of Alice's initial entanglement register `E_A`. -/
  dEA : ℕ
  /-- Dimension of Bob's initial entanglement register `E_B`. -/
  dEB : ℕ
  /-- Dimension of Alice's output workspace register `A_1`. -/
  dA1 : ℕ
  /-- Dimension of Bob's output workspace register `B_1`. -/
  dB1 : ℕ
  /-- Message register is nonempty. -/
  dM_pos : 0 < dM
  /-- Initial shared pure state `|φ⟩^{E_A E_B}`. -/
  sharedState : EuclideanSpace ℂ (Fin dEA × Fin dEB)
  /-- The shared state is normalized (`‖φ‖ = 1`). -/
  sharedState_norm : ‖sharedState‖ = 1
  /-- Alice's local isometry `U_x : E_A → A_1 ⊗ M` for each classical input `x : S`. -/
  aliceIso : S → Matrix (Fin dA1 × Fin dM) (Fin dEA) ℂ
  /-- Isometry condition `U_x^* U_x = 1` for every `x : S`. -/
  aliceIso_isometry : ∀ x : S, (aliceIso x)ᴴ * aliceIso x = 1
  /-- Bob's decompression isometry `V : M ⊗ E_B → B_1 ⊗ B_out`. -/
  bobIso : Matrix (Fin dB1 × Fin m) (Fin dM × Fin dEB) ℂ
  /-- Isometry condition `V^* V = 1`. -/
  bobIso_isometry : bobIsoᴴ * bobIso = 1

namespace OneWayProtocol

/-- The joint pure state on `(A_1 × M) × E_B` after Alice applies `U_x` to `|φ⟩^{E_A E_B}`. -/
noncomputable def stateAfterAlice {S : Type*} {m : ℕ} (P : OneWayProtocol S m) (x : S) :
    Matrix ((Fin P.dA1 × Fin P.dM) × Fin P.dEB) ((Fin P.dA1 × Fin P.dM) × Fin P.dEB) ℂ :=
  densityConj (P.aliceIso x ⊗ₖ (1 : Matrix (Fin P.dEB) (Fin P.dEB) ℂ)) (pureState P.sharedState)

/-- Bob's joint state on `M × E_B` after receiving message register `M` from Alice on input `x`. -/
noncomputable def bobReceivedState {S : Type*} {m : ℕ} (P : OneWayProtocol S m) (x : S) :
    Matrix (Fin P.dM × Fin P.dEB) (Fin P.dM × Fin P.dEB) ℂ :=
  partialTraceLeft
    (Matrix.reindex (Equiv.prodAssoc (Fin P.dA1) (Fin P.dM) (Fin P.dEB))
      (Equiv.prodAssoc (Fin P.dA1) (Fin P.dM) (Fin P.dEB)) (P.stateAfterAlice x))

/-- Bob's output state `ρ̃_x` on `B_out = ℂ^m` after applying `V` and tracing out `B_1`. -/
noncomputable def outputState {S : Type*} {m : ℕ} (P : OneWayProtocol S m) (x : S) :
    Matrix (Fin m) (Fin m) ℂ :=
  partialTraceLeft (densityConj P.bobIso (P.bobReceivedState x))

/-- Communication cost of a one-way protocol in qubits: `log₂ |M|`. -/
noncomputable def commCost {S : Type*} {m : ℕ} (P : OneWayProtocol S m) : ℝ :=
  Real.logb 2 (P.dM : ℝ)

/-- Schmidt rank of the initial shared state `|φ⟩^{E_A E_B}` across the `E_A : E_B` cut. -/
noncomputable def schmidtRank {S : Type*} {m : ℕ} (P : OneWayProtocol S m) : ℕ :=
  (coefficients P.sharedState).rank

/-- Entanglement cost of a one-way protocol in qubits: `log₂(Schmidt rank of |φ⟩)`. -/
noncomputable def entCost {S : Type*} {m : ℕ} (P : OneWayProtocol S m) : ℝ :=
  Real.logb 2 (P.schmidtRank : ℝ)

/-- A protocol is without shared entanglement (unassisted) iff its initial state has
Schmidt rank `1` (i.e. is a product state). -/
def IsUnassisted {S : Type*} {m : ℕ} (P : OneWayProtocol S m) : Prop :=
  P.schmidtRank = 1

theorem entCost_eq_zero_of_isUnassisted {S : Type*} {m : ℕ} {P : OneWayProtocol S m}
    (h : P.IsUnassisted) : P.entCost = 0 := by
  rw [IsUnassisted] at h
  simp [entCost, h]

/-- Average trace-distance error `∑_x p_x ‖ρ_x - ρ̃_x‖_tr` of a visible compression protocol
(Section 2.3, Eq. (2.1)). -/
noncomputable def avgError {S : Type*} [Fintype S] {m : ℕ}
    (P : OneWayProtocol S m) (p : PMF S) (ρ : S → Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  ∑ x : S, (p x).toReal * (ρ x - P.outputState x).traceNorm

theorem schmidtRank_pos {S : Type*} {m : ℕ} (P : OneWayProtocol S m) :
    0 < P.schmidtRank := by
  by_contra h
  have hr0 : (coefficients P.sharedState).rank = 0 := Nat.eq_zero_of_not_pos h
  have hcoeff0 : coefficients P.sharedState = 0 := by
    have hmul : (coefficients P.sharedState).mulVecLin = 0 :=
      LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hr0)
    ext a b
    have := congrFun (LinearMap.congr_fun hmul (Pi.single b 1)) a
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using this
  have hφ0 : P.sharedState = 0 := by
    ext ⟨a, b⟩
    have := congrFun (congrFun hcoeff0 a) b
    simpa [coefficients] using this
  have h1 := P.sharedState_norm
  rw [hφ0, norm_zero] at h1
  norm_num at h1

theorem isDensityMatrix_bobReceivedState {S : Type*} {m : ℕ}
    (P : OneWayProtocol S m) (x : S) :
    IsDensityMatrix (P.bobReceivedState x) := by
  unfold bobReceivedState stateAfterAlice
  have hpure : IsDensityMatrix (pureState P.sharedState) :=
    isDensityMatrix_pureState P.sharedState_norm
  have hconj : IsDensityMatrix
      (densityConj (P.aliceIso x ⊗ₖ (1 : Matrix (Fin P.dEB) (Fin P.dEB) ℂ))
        (pureState P.sharedState)) :=
    hpure.densityConj_kronecker (P.aliceIso_isometry x)
  have hre : IsDensityMatrix
      (Matrix.reindex (Equiv.prodAssoc (Fin P.dA1) (Fin P.dM) (Fin P.dEB))
        (Equiv.prodAssoc (Fin P.dA1) (Fin P.dM) (Fin P.dEB))
        (densityConj (P.aliceIso x ⊗ₖ (1 : Matrix (Fin P.dEB) (Fin P.dEB) ℂ))
          (pureState P.sharedState))) := by
    refine ⟨hconj.posSemidef.submatrix _, ?_⟩
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    let e := (Equiv.prodAssoc (Fin P.dA1) (Fin P.dM) (Fin P.dEB)).symm
    let f : ((Fin P.dA1 × Fin P.dM) × Fin P.dEB) → ℂ := fun idx ↦
      (densityConj (P.aliceIso x ⊗ₖ (1 : Matrix (Fin P.dEB) (Fin P.dEB) ℂ))
        (pureState P.sharedState)) idx idx
    change ∑ i, f (e i) = 1
    rw [Equiv.sum_comp e]
    exact hconj.trace_eq_one
  exact ⟨posSemidef_partialTraceLeft hre.posSemidef,
    by rw [trace_partialTraceLeft, hre.trace_eq_one]⟩

theorem isDensityMatrix_outputState {S : Type*} {m : ℕ}
    (P : OneWayProtocol S m) (x : S) :
    IsDensityMatrix (P.outputState x) := by
  unfold outputState
  have hconj : IsDensityMatrix (densityConj P.bobIso (P.bobReceivedState x)) :=
    (P.isDensityMatrix_bobReceivedState x).densityConj P.bobIso_isometry
  exact ⟨posSemidef_partialTraceLeft hconj.posSemidef,
    by rw [trace_partialTraceLeft, hconj.trace_eq_one]⟩

theorem outputState_eq {S : Type*} {m : ℕ} (P : OneWayProtocol S m) (x : S) :
    P.outputState x = partialTraceLeft (densityConj P.bobIso (P.bobReceivedState x)) := by
  rfl

theorem bobReceivedState_eq {S : Type*} {m : ℕ} (P : OneWayProtocol S m) (x : S) :
    P.bobReceivedState x =
      partialTraceLeft
        (Matrix.reindex (Equiv.prodAssoc (Fin P.dA1) (Fin P.dM) (Fin P.dEB))
          (Equiv.prodAssoc (Fin P.dA1) (Fin P.dM) (Fin P.dEB)) (P.stateAfterAlice x)) := by
  rfl

theorem stateAfterAlice_eq {S : Type*} {m : ℕ} (P : OneWayProtocol S m) (x : S) :
    P.stateAfterAlice x =
      densityConj (P.aliceIso x ⊗ₖ (1 : Matrix (Fin P.dEB) (Fin P.dEB) ℂ))
        (pureState P.sharedState) := by
  rfl

theorem commCost_eq {S : Type*} {m : ℕ} (P : OneWayProtocol S m) :
    P.commCost = Real.logb 2 (P.dM : ℝ) := by
  rfl

theorem entCost_eq {S : Type*} {m : ℕ} (P : OneWayProtocol S m) :
    P.entCost = Real.logb 2 (P.schmidtRank : ℝ) := by
  rfl

theorem schmidtRank_eq {S : Type*} {m : ℕ} (P : OneWayProtocol S m) :
    P.schmidtRank = (coefficients P.sharedState).rank := by
  rfl

theorem avgError_eq {S : Type*} [Fintype S] {m : ℕ}
    (P : OneWayProtocol S m) (p : PMF S) (ρ : S → Matrix (Fin m) (Fin m) ℂ) :
    P.avgError p ρ = ∑ x : S, (p x).toReal * (ρ x - P.outputState x).traceNorm := by
  rfl

end OneWayProtocol

/-! ### The Jain–Radhakrishnan–Sen Ensemble (Section 3.2, Eq. (3.1)) -/

/-- An ensemble of the form in Eq. (3.1): given positive integers `k, m, n` with `k ∣ m` and
`k ∣ n` (so `m = k * ℓ` and `n = k * r`), for each `i : Fin (n / k)` we choose an orthonormal basis
of `ℂ^m` encoded by a unitary `basisUnitary i ∈ U(m)`, partition its `m` columns into `k` blocks
of size `ℓ = m / k`, and define `ρ_{ij} = (k / m) ∑_{v ∈ B_{ij}} |v⟩⟨v|`. -/
@[ext]
structure JrsEnsemble (k m n : ℕ) where
  /-- Positive block count `k > 0`. -/
  k_pos : 0 < k
  /-- Positive Hilbert space dimension `m > 0`. -/
  m_pos : 0 < m
  /-- Positive ensemble size `n > 0`. -/
  n_pos : 0 < n
  /-- `k` divides `m`. -/
  k_dvd_m : k ∣ m
  /-- `k` divides `n`. -/
  k_dvd_n : k ∣ n
  /-- For each `i ∈ [n/k]`, a unitary whose columns form the orthonormal basis `B_i` of `ℂ^m`. -/
  basisUnitary : Fin (n / k) → Matrix.unitaryGroup (Fin m) ℂ

namespace JrsEnsemble

/-- The index set `Fin (n / k) × Fin k` of size `n` parameterizing the ensemble. -/
abbrev Index (k n : ℕ) := Fin (n / k) × Fin k

/-- Block size `ℓ = m / k`. -/
def blockSize {k m n : ℕ} (_E : JrsEnsemble k m n) : ℕ := m / k

/-- Number of basis groups `r = n / k`. -/
def numBases {k m n : ℕ} (_E : JrsEnsemble k m n) : ℕ := n / k

/-- The canonical index equivalence `Fin (n / k) × Fin k ≃ Fin n` when `k ∣ n`. -/
def indexEquiv {k m n : ℕ} (E : JrsEnsemble k m n) : Fin (n / k) × Fin k ≃ Fin n :=
  finProdFinEquiv.trans (finCongr (Nat.div_mul_cancel E.k_dvd_n))

/-- The canonical basis-element equivalence `Fin k × Fin (m / k) ≃ Fin m` when `k ∣ m`. -/
def blockEquiv {k m n : ℕ} (E : JrsEnsemble k m n) : Fin k × Fin (m / k) ≃ Fin m :=
  (Equiv.prodComm (Fin k) (Fin (m / k))).trans
    (finProdFinEquiv.trans (finCongr (Nat.div_mul_cancel E.k_dvd_m)))

/-- The `t`-th column vector of `basisUnitary i`, i.e., the `t`-th basis vector in `B_i`. -/
noncomputable def basisVec {k m n : ℕ} (E : JrsEnsemble k m n) (i : Fin (n / k)) (t : Fin m) :
    EuclideanSpace ℂ (Fin m) :=
  WithLp.toLp 2 (fun a : Fin m ↦ (E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ) a t)

/-- The canonical fixed rank-`(m / k)` projection onto block `j : Fin k` in the standard basis. -/
noncomputable def blockDiagProj {k m n : ℕ} (E : JrsEnsemble k m n) (j : Fin k) :
    Matrix (Fin m) (Fin m) ℂ :=
  Matrix.diagonal fun t : Fin m ↦ if (E.blockEquiv.symm t).1 = j then (1 : ℂ) else 0

/-- The orthogonal projection `M_{ij} = ∑_{v ∈ B_{ij}} |v⟩⟨v|` onto the support of `ρ_{ij}`. -/
noncomputable def supportProj {k m n : ℕ} (E : JrsEnsemble k m n)
    (i : Fin (n / k)) (j : Fin k) : Matrix (Fin m) (Fin m) ℂ :=
  (E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ) * E.blockDiagProj j *
    (E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ)ᴴ

/-- The ensemble state `ρ_{ij} = (k / m) M_{ij}`. -/
noncomputable def state {k m n : ℕ} (E : JrsEnsemble k m n)
    (i : Fin (n / k)) (j : Fin k) : Matrix (Fin m) (Fin m) ℂ :=
  (((k : ℝ) / (m : ℝ) : ℝ) : ℂ) • E.supportProj i j

/-- Uniform probability distribution on `Fin (n / k) × Fin k`. -/
noncomputable def uniformPMF {k m n : ℕ} (E : JrsEnsemble k m n) :
    PMF (Fin (n / k) × Fin k) :=
  have : Nonempty (Fin (n / k) × Fin k) :=
    ⟨(⟨0, Nat.div_pos (Nat.le_of_dvd E.n_pos E.k_dvd_n) E.k_pos⟩, ⟨0, E.k_pos⟩)⟩
  Cslib.Probability.PMF.uniformOfFintype (Fin (n / k) × Fin k)

/-- The classical-quantum joint state `τ^{AB} = (1/n) ∑_{i,j} |ij⟩⟨ij|^A ⊗ ρ_{ij}^B`
on `(Fin (n / k) × Fin k) × Fin m`. -/
noncomputable def cqState {k m n : ℕ} (E : JrsEnsemble k m n) :
    Matrix ((Fin (n / k) × Fin k) × Fin m) ((Fin (n / k) × Fin k) × Fin m) ℂ :=
  Matrix.reindex (Equiv.prodComm (Fin m) (Fin (n / k) × Fin k))
    (Equiv.prodComm (Fin m) (Fin (n / k) × Fin k))
    (classicalQuantumState E.uniformPMF (fun p ↦ E.state p.1 p.2))

theorem supportProj_eq_sum_pureState {k m n : ℕ} (E : JrsEnsemble k m n)
    (i : Fin (n / k)) (j : Fin k) :
    E.supportProj i j = ∑ s : Fin (m / k), pureState (E.basisVec i (E.blockEquiv (j, s))) := by
  ext a b
  unfold supportProj blockDiagProj
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    Matrix.sum_apply, pureState_apply, basisVec]
  have h1 : ∀ x : Fin m,
      (∑ c : Fin m, (E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ) a c *
        if c = x then (if (E.blockEquiv.symm c).1 = j then (1 : ℂ) else 0) else 0) *
        star ((E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ) b x) =
      if (E.blockEquiv.symm x).1 = j then
        (E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ) a x *
          star ((E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ) b x)
      else 0 := by
    intro x
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    split_ifs <;> simp
  simp_rw [h1]
  rw [← Equiv.sum_comp E.blockEquiv]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'; simp [hj']
  · intro hj; exact absurd (Finset.mem_univ j) hj

theorem supportProj_posSemidef {k m n : ℕ} (E : JrsEnsemble k m n)
    (i : Fin (n / k)) (j : Fin k) :
    (E.supportProj i j).PosSemidef := by
  rw [E.supportProj_eq_sum_pureState]
  exact Matrix.posSemidef_sum Finset.univ fun _ _ ↦ posSemidef_pureState _

theorem supportProj_le_one {k m n : ℕ} (E : JrsEnsemble k m n)
    (i : Fin (n / k)) (j : Fin k) :
    E.supportProj i j ≤ 1 := by
  have hUU : (E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ) *
      (E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp (E.basisUnitary i).2
  have h1 : (1 : Matrix (Fin m) (Fin m) ℂ) - E.supportProj i j =
      (E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ) * (1 - E.blockDiagProj j) *
        (E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU]
    rfl
  rw [Matrix.le_iff, h1]
  have hdiag : (1 - E.blockDiagProj j).PosSemidef := by
    have hsub : (1 : Matrix (Fin m) (Fin m) ℂ) - E.blockDiagProj j =
        Matrix.diagonal fun t : Fin m ↦ if (E.blockEquiv.symm t).1 = j then (0 : ℂ) else 1 := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simp only [Matrix.sub_apply, Matrix.one_apply_eq, blockDiagProj, Matrix.diagonal_apply_eq]
        split_ifs <;> simp
      · simp [Matrix.sub_apply, Matrix.one_apply_ne hab, blockDiagProj,
          Matrix.diagonal_apply_ne _ hab]
    rw [hsub]
    refine Matrix.posSemidef_diagonal_iff.mpr fun t ↦ ?_
    split_ifs <;> simp
  exact hdiag.mul_mul_conjTranspose_same _

theorem isMeasurementOp_supportProj {k m n : ℕ} (E : JrsEnsemble k m n)
    (i : Fin (n / k)) (j : Fin k) :
    IsMeasurementOp (E.supportProj i j) :=
  ⟨E.supportProj_posSemidef i j, E.supportProj_le_one i j⟩

theorem trace_supportProj {k m n : ℕ} (E : JrsEnsemble k m n)
    (i : Fin (n / k)) (j : Fin k) :
    (E.supportProj i j).trace = ((m / k : ℕ) : ℂ) := by
  have hUU : (E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ)ᴴ *
      (E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff').mp (E.basisUnitary i).2
  unfold supportProj
  rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul, blockDiagProj, Matrix.trace_diagonal]
  rw [← Equiv.sum_comp E.blockEquiv]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'; simp [hj']
  · intro hj; exact absurd (Finset.mem_univ j) hj

theorem sum_supportProj {k m n : ℕ} (E : JrsEnsemble k m n) (i : Fin (n / k)) :
    ∑ j : Fin k, E.supportProj i j = 1 := by
  have hUU : (E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ) *
      (E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp (E.basisUnitary i).2
  unfold supportProj
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hsum : ∑ j : Fin k, E.blockDiagProj j = 1 := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [blockDiagProj, Matrix.sum_apply, Matrix.diagonal_apply_eq]
    · simp [blockDiagProj, Matrix.sum_apply, hab]
  rw [hsum, Matrix.mul_one, hUU]

theorem isDensityMatrix_state {k m n : ℕ} (E : JrsEnsemble k m n)
    (i : Fin (n / k)) (j : Fin k) :
    IsDensityMatrix (E.state i j) := by
  refine ⟨?_, ?_⟩
  · have hpos : (0 : ℂ) ≤ (((k : ℝ) / (m : ℝ) : ℝ) : ℂ) := by
      exact_mod_cast div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg m)
    exact (E.supportProj_posSemidef i j).smul hpos
  · unfold state
    rw [Matrix.trace_smul, E.trace_supportProj, smul_eq_mul]
    have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt E.m_pos)
    have hkm : ((m / k : ℕ) : ℂ) * (k : ℂ) = (m : ℂ) := by
      exact_mod_cast Nat.div_mul_cancel E.k_dvd_m
    push_cast
    rw [div_mul_eq_mul_div, mul_comm (k : ℂ), hkm, div_self hm]

theorem trace_supportProj_mul_state {k m n : ℕ} (E : JrsEnsemble k m n)
    (i : Fin (n / k)) (j : Fin k) :
    (E.supportProj i j * E.state i j).trace = 1 := by
  have hUU : (E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ)ᴴ *
      (E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff').mp (E.basisUnitary i).2
  have hd : E.blockDiagProj j * E.blockDiagProj j = E.blockDiagProj j := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp [blockDiagProj]
    · simp [blockDiagProj, Matrix.mul_apply, Matrix.diagonal_apply, hab]
  have hproj : E.supportProj i j * E.supportProj i j = E.supportProj i j := by
    let U : Matrix (Fin m) (Fin m) ℂ := (E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ)
    let D : Matrix (Fin m) (Fin m) ℂ := E.blockDiagProj j
    change U * D * Uᴴ * (U * D * Uᴴ) = U * D * Uᴴ
    calc U * D * Uᴴ * (U * D * Uᴴ)
        = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * Uᴴ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * D * Uᴴ := by rw [hd]
  unfold state
  rw [Matrix.mul_smul, hproj]
  exact (E.isDensityMatrix_state i j).trace_eq_one

theorem supportProj_eq {k m n : ℕ} (E : JrsEnsemble k m n) (i : Fin (n / k)) (j : Fin k) :
    E.supportProj i j =
      (E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ) * E.blockDiagProj j *
        (E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
  rfl

theorem blockDiagProj_eq {k m n : ℕ} (E : JrsEnsemble k m n) (j : Fin k) :
    E.blockDiagProj j =
      Matrix.diagonal fun t : Fin m ↦ if (E.blockEquiv.symm t).1 = j then (1 : ℂ) else 0 := by
  rfl

theorem blockEquiv_eq {k m n : ℕ} (E : JrsEnsemble k m n) :
    E.blockEquiv =
      (Equiv.prodComm (Fin k) (Fin (m / k))).trans
        (finProdFinEquiv.trans (finCongr (Nat.div_mul_cancel E.k_dvd_m))) := by
  rfl

theorem state_eq {k m n : ℕ} (E : JrsEnsemble k m n) (i : Fin (n / k)) (j : Fin k) :
    E.state i j = (((k : ℝ) / (m : ℝ) : ℝ) : ℂ) • E.supportProj i j := by
  rfl

theorem supportProj_mul_self {k m n : ℕ} (E : JrsEnsemble k m n)
    (i : Fin (n / k)) (j : Fin k) :
    E.supportProj i j * E.supportProj i j = E.supportProj i j := by
  have hUU : (E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ)ᴴ *
      (E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff').mp (E.basisUnitary i).2
  have hd : E.blockDiagProj j * E.blockDiagProj j = E.blockDiagProj j := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp [blockDiagProj]
    · simp [blockDiagProj, Matrix.mul_apply, Matrix.diagonal_apply, hab]
  let U : Matrix (Fin m) (Fin m) ℂ := (E.basisUnitary i : Matrix (Fin m) (Fin m) ℂ)
  let D : Matrix (Fin m) (Fin m) ℂ := E.blockDiagProj j
  change U * D * Uᴴ * (U * D * Uᴴ) = U * D * Uᴴ
  calc U * D * Uᴴ * (U * D * Uᴴ)
      = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (D * D) * Uᴴ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * D * Uᴴ := by rw [hd]

theorem uniformPMF_toReal {k m n : ℕ} (E : JrsEnsemble k m n) (p : Fin (n / k) × Fin k) :
    (E.uniformPMF p).toReal = 1 / (n : ℝ) := by
  have hcard : Fintype.card (Fin (n / k) × Fin k) = n := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.div_mul_cancel E.k_dvd_n]
  simp [uniformPMF, Cslib.Probability.PMF.uniformOfFintype_apply, hcard]

theorem cqState_eq {k m n : ℕ} (E : JrsEnsemble k m n) :
    E.cqState =
      Matrix.reindex (Equiv.prodComm (Fin m) (Fin (n / k) × Fin k))
        (Equiv.prodComm (Fin m) (Fin (n / k) × Fin k))
        (classicalQuantumState E.uniformPMF (fun p ↦ E.state p.1 p.2)) := by
  rfl

theorem avg_state_eq_maximallyMixed {k m n : ℕ} (E : JrsEnsemble k m n) :
    ∑ p : Fin (n / k) × Fin k, (E.uniformPMF p).toReal • E.state p.1 p.2 =
      ((1 / (m : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
  have hcard : Fintype.card (Fin (n / k) × Fin k) = n := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.div_mul_cancel E.k_dvd_n]
  have hunif : ∀ p : Fin (n / k) × Fin k, (E.uniformPMF p).toReal = 1 / (n : ℝ) := by
    intro p
    simp [uniformPMF, Cslib.Probability.PMF.uniformOfFintype_apply, hcard]
  have hsmul : ∀ (r : ℝ) (A : Matrix (Fin m) (Fin m) ℂ), r • A = (r : ℂ) • A := fun _ _ ↦ rfl
  simp_rw [hunif, hsmul, Fintype.sum_prod_type]
  have hinner : ∀ i : Fin (n / k),
      ∑ j : Fin k, (((1 / (n : ℝ) : ℝ) : ℂ) • E.state i j) =
        (((1 / (n : ℝ) : ℝ) : ℂ) * (((k : ℝ) / (m : ℝ) : ℝ) : ℂ)) •
          (1 : Matrix (Fin m) (Fin m) ℂ) := by
    intro i
    rw [← Finset.smul_sum]
    simp_rw [state]
    rw [← Finset.smul_sum, E.sum_supportProj, smul_smul]
  simp_rw [hinner]
  have hscalar : ((n / k : ℕ) : ℂ) * (((1 / (n : ℝ) : ℝ) : ℂ) * (((k : ℝ) / (m : ℝ) : ℝ) : ℂ)) =
      ((1 / (m : ℝ) : ℝ) : ℂ) := by
    have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt E.n_pos)
    have hnk : ((n / k : ℕ) : ℂ) * (k : ℂ) = (n : ℂ) := by
      exact_mod_cast Nat.div_mul_cancel E.k_dvd_n
    push_cast
    have h1 : ((n / k : ℕ) : ℂ) * ((1 / (n : ℂ)) * ((k : ℂ) / (m : ℂ))) =
        (((n / k : ℕ) : ℂ) * (k : ℂ)) / ((n : ℂ) * (m : ℂ)) := by ring
    rw [h1, hnk]
    field_simp [hn]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, hscalar]

end JrsEnsemble

end Papers.arxiv_1905_02110
