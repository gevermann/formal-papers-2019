module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Dubrovin, "Topological linear
   spaces of formal linear sums and continuous linear operators", arXiv:1907.00404 (v1),
   https://arxiv.org/abs/1907.00404. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_1907_00404.LinearMapsAndMatrices

import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.TFAE

/-!
# Characterization of Continuous Linear Maps, Dual Forms, and Right Multiplication

Formalization of the second half of Section 8 ("Continuous linear maps") from Nikolay Dubrovin
(`arXiv:1907.00404v1`):

- Kronecker expansions on complements `Aᶜ` (`colDeltaFunct_filterHasSum_compl`,
  `rowDeltaFunct_filterHasSum_compl`) and scalar scaling of `FilterSummable` families.
- `Theorem \ref{thm:endo}` (`thm_endo_tfae`, pairwise equivalences,
  `matrixOfMap_mem_dekFilter_of_continuous`, and `continuousLinearMap_eq_leftMulCLM`).
- `Corollary \ref{cor}` repaired (`pairingForm`, `pairingDualEquiv`, `weakDualTopology`, and
  `continuous_pairingDualEquiv`; inverse continuity fails in general).
- `Remark \ref{rem}` (`SatisfiesM1Right`, `SatisfiesM2Right`, `rightMulCLM`,
  `vecMulMat_of_isFilterLinearLeft`, `vecMulMat_of_continuous`,
  `isRightMulContinuous_iff_mem_dekFilter`, `rightMatrixOfMap_mem_dekFilter_of_continuous`, and
  `continuousLinearMap_eq_rightMulCLM`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1907_00404

open Filter TopologicalSpace
open scoped Topology

/-! ### Kronecker families on `Aᶜ`, delta evaluations, and `FilterSummable` scaling -/

section KroneckerAndScaling

/-- `FilterHasSum` expansion of `extendByZeroPiOfMem hA k` along Kronecker columns on `Aᶜ`. -/
theorem colDeltaFunct_filterHasSum_compl {G K : Type*} [Ring K] {𝔊 : Filter G}
    (h𝔊 : 𝔊 ≤ Filter.cofinite) {A : Set G} (hA : A ∈ 𝔊) (k : ↥(Aᶜ) → K) :
    FilterHasSum 𝔊
      (fun t : ↥(Aᶜ) ↦
        ((MulOpposite.op (k t) • colDeltaFunct h𝔊 t.1 : FunctSpace G K 𝔊) : G → K))
      (extendByZeroPiOfMem hA k : G → K) := by
  classical
  rw [filterHasSum_iff]
  refine ⟨fun g ↦ ?_, Filter.mem_of_superset hA fun g hg ↦ ?_⟩
  · by_cases hgA : g ∈ A
    · have hzero : (fun t : ↥(Aᶜ) ↦
          (MulOpposite.op (k t) • colDeltaFunct h𝔊 t.1 : FunctSpace G K 𝔊) g) =
          fun _ ↦ 0 := funext fun t ↦ by
        rw [FunctSpace.op_smul_apply, MulOpposite.unop_op,
          colDeltaFunct_apply_ne h𝔊 (fun (heq : g = t.1) ↦ t.2 (heq ▸ hgA)), zero_mul]
      rw [hzero, Function.support_fun_zero, finsum_zero, extendByZeroPiOfMem_apply_mem hA k hgA]
      exact ⟨Set.finite_empty, rfl⟩
    · have hsupp : Function.support (fun t : ↥(Aᶜ) ↦
          (MulOpposite.op (k t) • colDeltaFunct h𝔊 t.1 : FunctSpace G K 𝔊) g) ⊆
          ({⟨g, hgA⟩} : Set ↥(Aᶜ)) := fun t ht ↦ by
        by_contra hne
        have hne' : g ≠ t.1 := fun h ↦ hne (Subtype.ext h.symm)
        rw [Function.mem_support, FunctSpace.op_smul_apply,
          colDeltaFunct_apply_ne h𝔊 hne', zero_mul] at ht
        exact ht rfl
      refine ⟨(Set.finite_singleton _).subset hsupp, ?_⟩
      rw [extendByZeroPiOfMem_apply_compl hA k hgA, finsum_eq_single _ ⟨g, hgA⟩]
      · rw [FunctSpace.op_smul_apply, MulOpposite.unop_op, colDeltaFunct_apply_self, one_mul]
      · intro t ht
        have hne' : g ≠ t.1 := fun h ↦ ht (Subtype.ext h.symm)
        rw [FunctSpace.op_smul_apply, colDeltaFunct_apply_ne h𝔊 hne', zero_mul]
  · rw [Set.mem_iInter]; intro t
    rw [mem_zeroSet_iff, FunctSpace.op_smul_apply,
      colDeltaFunct_apply_ne h𝔊 (fun (heq : g = t.1) ↦ t.2 (heq ▸ hg)), zero_mul]

/-- Bundled `HasSum` expansion of `extendByZeroPiOfMem hA k` in `FunctSpace G K 𝔊`. -/
theorem colDeltaFunct_hasSum_functSpace_compl {G K : Type*} [Ring K] {𝔊 : Filter G}
    (h𝔊 : 𝔊 ≤ Filter.cofinite) {A : Set G} (hA : A ∈ 𝔊) (k : ↥(Aᶜ) → K) :
    HasSum (fun t : ↥(Aᶜ) ↦ (MulOpposite.op (k t) • colDeltaFunct h𝔊 t.1 : FunctSpace G K 𝔊))
      (extendByZeroPiOfMem hA k) :=
  hasSum_functSpace_of_filterHasSum (colDeltaFunct_filterHasSum_compl h𝔊 hA k)

/-- `HasSum` expansion of `extendByZeroPiOfMem hA k` in the product space `G → K` over discrete
`K`. -/
theorem colDeltaFunct_hasSum_pi_compl {G K : Type*} [Ring K] [TopologicalSpace K]
    [DiscreteTopology K] {𝔊 : Filter G} (h𝔊 : 𝔊 ≤ Filter.cofinite) {A : Set G} (hA : A ∈ 𝔊)
    (k : ↥(Aᶜ) → K) :
    HasSum
      (fun t : ↥(Aᶜ) ↦
        ((MulOpposite.op (k t) • colDeltaFunct h𝔊 t.1 : FunctSpace G K 𝔊) : G → K))
      (extendByZeroPiOfMem hA k : G → K) :=
  filterHasSum_condition1_iff_hasSum_pi.mp
    (filterHasSum_iff.mp (colDeltaFunct_filterHasSum_compl h𝔊 hA k)).1

/-- `FilterHasSum` expansion of `extendByZeroPiOfMem hA k` along Kronecker rows on `Aᶜ`. -/
theorem rowDeltaFunct_filterHasSum_compl {G K : Type*} [Ring K] {𝔊 : Filter G}
    (h𝔊 : 𝔊 ≤ Filter.cofinite) {A : Set G} (hA : A ∈ 𝔊) (k : ↥(Aᶜ) → K) :
    FilterHasSum 𝔊
      (fun t : ↥(Aᶜ) ↦ ((k t • rowDeltaFunct h𝔊 t.1 : FunctSpace G K 𝔊) : G → K))
      (extendByZeroPiOfMem hA k : G → K) := by
  classical
  rw [filterHasSum_iff]
  refine ⟨fun g ↦ ?_, Filter.mem_of_superset hA fun g hg ↦ ?_⟩
  · by_cases hgA : g ∈ A
    · have hzero : (fun t : ↥(Aᶜ) ↦
          (k t • rowDeltaFunct h𝔊 t.1 : FunctSpace G K 𝔊) g) = fun _ ↦ 0 := funext fun t ↦ by
        rw [FunctSpace.smul_apply,
          rowDeltaFunct_apply_ne h𝔊 (fun (heq : g = t.1) ↦ t.2 (heq ▸ hgA)), mul_zero]
      rw [hzero, Function.support_fun_zero, finsum_zero, extendByZeroPiOfMem_apply_mem hA k hgA]
      exact ⟨Set.finite_empty, rfl⟩
    · have hsupp : Function.support (fun t : ↥(Aᶜ) ↦
          (k t • rowDeltaFunct h𝔊 t.1 : FunctSpace G K 𝔊) g) ⊆
          ({⟨g, hgA⟩} : Set ↥(Aᶜ)) := fun t ht ↦ by
        by_contra hne
        have hne' : g ≠ t.1 := fun h ↦ hne (Subtype.ext h.symm)
        rw [Function.mem_support, FunctSpace.smul_apply,
          rowDeltaFunct_apply_ne h𝔊 hne', mul_zero] at ht
        exact ht rfl
      refine ⟨(Set.finite_singleton _).subset hsupp, ?_⟩
      rw [extendByZeroPiOfMem_apply_compl hA k hgA, finsum_eq_single _ ⟨g, hgA⟩]
      · rw [FunctSpace.smul_apply, rowDeltaFunct_apply_self, mul_one]
      · intro t ht
        have hne' : g ≠ t.1 := fun h ↦ ht (Subtype.ext h.symm)
        rw [FunctSpace.smul_apply, rowDeltaFunct_apply_ne h𝔊 hne', mul_zero]
  · rw [Set.mem_iInter]; intro t
    rw [mem_zeroSet_iff, FunctSpace.smul_apply,
      rowDeltaFunct_apply_ne h𝔊 (fun (heq : g = t.1) ↦ t.2 (heq ▸ hg)), mul_zero]

/-- Bundled `HasSum` expansion of `extendByZeroPiOfMem hA k` along Kronecker rows in
`FunctSpace G K 𝔊`. -/
theorem rowDeltaFunct_hasSum_functSpace_compl {G K : Type*} [Ring K] {𝔊 : Filter G}
    (h𝔊 : 𝔊 ≤ Filter.cofinite) {A : Set G} (hA : A ∈ 𝔊) (k : ↥(Aᶜ) → K) :
    HasSum (fun t : ↥(Aᶜ) ↦ (k t • rowDeltaFunct h𝔊 t.1 : FunctSpace G K 𝔊))
      (extendByZeroPiOfMem hA k) :=
  hasSum_functSpace_of_filterHasSum (rowDeltaFunct_filterHasSum_compl h𝔊 hA k)

/-- Right scalar multiplication of a `FilterHasSum` family preserves `FilterHasSum`. -/
theorem FilterHasSum.op_smul_family {J H K : Type*} [Ring K] {ℌ : Filter H}
    {c : J → H → K} {f : H → K} (hc : FilterHasSum ℌ c f) (k : J → K) :
    FilterHasSum ℌ (fun j ↦ MulOpposite.op (k j) • c j)
      (fun h ↦ ∑ᶠ j : J, (MulOpposite.op (k j) • c j) h) := by
  rw [filterHasSum_iff] at hc ⊢
  refine ⟨fun h ↦ ⟨(hc.1 h).1.subset fun j hj ↦ ?_, rfl⟩,
    Filter.mem_of_superset hc.2 fun h hh ↦ ?_⟩
  · simp only [Function.mem_support, ne_eq, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op] at hj ⊢
    exact left_ne_zero_of_mul hj
  · rw [Set.mem_iInter] at hh ⊢; intro j
    rw [mem_zeroSet_iff, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
      mem_zeroSet_iff.mp (hh j), zero_mul]

/-- Right scalar multiplication of a `FilterSummable` family preserves `FilterSummable`. -/
theorem FilterSummable.op_smul_family {J H K : Type*} [Ring K] {ℌ : Filter H}
    {c : J → H → K} (hc : FilterSummable ℌ c) (k : J → K) :
    FilterSummable ℌ (fun j ↦ MulOpposite.op (k j) • c j) := by
  rcases filterSummable_iff.mp hc with ⟨_, hf⟩
  exact filterSummable_iff.mpr ⟨_, hf.op_smul_family k⟩

/-- Left matrix-column multiplication on `colDeltaFunct h𝔊 g` extracts column `Star.star g`. -/
theorem matMulVec_colDeltaFunct {G H K : Type*} [InvolutiveStar G] [NonAssocSemiring K]
    {𝔊 : Filter G} (h𝔊 : 𝔊 ≤ Filter.cofinite) (Φ : Matrix H G K) (g : G) :
    matMulVec Φ (colDeltaFunct h𝔊 g : G → K) = matCol Φ (Star.star g) := by
  ext h; rw [matMulVec_apply, matCol_apply, finsum_eq_single _ g]
  · rw [colDeltaFunct_apply_self, mul_one]
  · intro x hx; rw [colDeltaFunct_apply_ne h𝔊 hx, mul_zero]

/-- Right row-matrix multiplication on `rowDeltaFunct h𝔊 g` extracts row `Star.star g`. -/
theorem vecMulMat_rowDeltaFunct {G H K : Type*} [InvolutiveStar G] [NonAssocSemiring K]
    {𝔊 : Filter G} (h𝔊 : 𝔊 ≤ Filter.cofinite) (Ψ : Matrix G H K) (g : G) :
    vecMulMat (rowDeltaFunct h𝔊 g : G → K) Ψ = matRow Ψ (Star.star g) := by
  ext h; rw [vecMulMat_apply, matRow_apply, finsum_eq_single _ (Star.star g)]
  · rw [star_star, rowDeltaFunct_apply_self, one_mul]
  · intro x hx
    have hne : Star.star x ≠ g := fun h' ↦ hx (by rw [← h', star_star])
    rw [rowDeltaFunct_apply_ne h𝔊 hne, zero_mul]

end KroneckerAndScaling

/-! ### Characterization of continuous left-multiplication maps (`Theorem \ref{thm:endo}`) -/

section TheoremEndo

universe uG

/-- Predicate asserting that left multiplication by `Φ` defines a continuous right `K`-linear map
`FunctSpace G K 𝔊 →L[Kᵐᵒᵖ] FunctSpace H K ℌ`. -/
def IsLeftMulContinuous {G H K : Type*} [Star G] [Ring K]
    (𝔊 : Filter G) (ℌ : Filter H) (Φ : Matrix H G K) : Prop :=
  ∃ φ : FunctSpace G K 𝔊 →L[Kᵐᵒᵖ] FunctSpace H K ℌ,
    ∀ a : FunctSpace G K 𝔊, MatMulVecDefined Φ a ∧ (φ a : H → K) = matMulVec Φ a

theorem isLeftMulContinuous_def {G H K : Type*} [Star G] [Ring K] :
    (IsLeftMulContinuous : Filter G → Filter H → Matrix H G K → Prop) = fun 𝔊 ℌ Φ ↦
      ∃ φ : FunctSpace G K 𝔊 →L[Kᵐᵒᵖ] FunctSpace H K ℌ,
        ∀ a : FunctSpace G K 𝔊, MatMulVecDefined Φ a ∧ (φ a : H → K) = matMulVec Φ a := by
  rfl

@[simp] theorem isLeftMulContinuous_iff {G H K : Type*} [Star G] [Ring K] {𝔊 : Filter G}
    {ℌ : Filter H} {Φ : Matrix H G K} :
    IsLeftMulContinuous 𝔊 ℌ Φ ↔
      ∃ φ : FunctSpace G K 𝔊 →L[Kᵐᵒᵖ] FunctSpace H K ℌ,
        ∀ a : FunctSpace G K 𝔊, MatMulVecDefined Φ a ∧ (φ a : H → K) = matMulVec Φ a :=
  Iff.rfl

/-- Condition c) of `Theorem \ref{thm:endo}`: rows of `Φ` lie in `K{𝔊⊥*}`, and on every
`A ∈ 𝔊` the columns `Φ^{t*}` (`t ∈ Aᶜ`) are `ℌ`-summable and satisfy the expansion formula. -/
def SatisfiesThmEndoC {G H K : Type*} [Star G] [Ring K]
    (𝔊 : Filter G) (ℌ : Filter H) (Φ : Matrix H G K) : Prop :=
  (∀ h : H, matRow Φ h ∈ functSubmodule G K (filterAdjoint 𝔊)) ∧
    ∀ (A : Set G) (hA : A ∈ 𝔊),
      FilterSummable ℌ (fun t : ↥(Aᶜ) ↦ matCol Φ (Star.star t.1)) ∧
        ∀ k : ↥(Aᶜ) → K,
          FilterHasSum ℌ (fun t : ↥(Aᶜ) ↦ MulOpposite.op (k t) • matCol Φ (Star.star t.1))
            (matMulVec Φ (extendByZeroPiOfMem hA k))

theorem satisfiesThmEndoC_def {G H K : Type*} [Star G] [Ring K] :
    (SatisfiesThmEndoC : Filter G → Filter H → Matrix H G K → Prop) = fun 𝔊 ℌ Φ ↦
      (∀ h : H, matRow Φ h ∈ functSubmodule G K (filterAdjoint 𝔊)) ∧
        ∀ (A : Set G) (hA : A ∈ 𝔊),
          FilterSummable ℌ (fun t : ↥(Aᶜ) ↦ matCol Φ (Star.star t.1)) ∧
            ∀ k : ↥(Aᶜ) → K,
              FilterHasSum ℌ (fun t : ↥(Aᶜ) ↦ MulOpposite.op (k t) • matCol Φ (Star.star t.1))
                (matMulVec Φ (extendByZeroPiOfMem hA k)) := by
  rfl

@[simp] theorem satisfiesThmEndoC_iff {G H K : Type*} [Star G] [Ring K] {𝔊 : Filter G}
    {ℌ : Filter H} {Φ : Matrix H G K} :
    SatisfiesThmEndoC 𝔊 ℌ Φ ↔
      (∀ h : H, matRow Φ h ∈ functSubmodule G K (filterAdjoint 𝔊)) ∧
        ∀ (A : Set G) (hA : A ∈ 𝔊),
          FilterSummable ℌ (fun t : ↥(Aᶜ) ↦ matCol Φ (Star.star t.1)) ∧
            ∀ k : ↥(Aᶜ) → K,
              FilterHasSum ℌ (fun t : ↥(Aᶜ) ↦ MulOpposite.op (k t) • matCol Φ (Star.star t.1))
                (matMulVec Φ (extendByZeroPiOfMem hA k)) :=
  Iff.rfl

/-- Condition d) of `Theorem \ref{thm:endo}`: left multiplication by `Φ` defines a `𝔊`-linear
right `K`-linear map `FunctSpace G K 𝔊 →ₗ[Kᵐᵒᵖ] FunctSpace H K ℌ`. -/
def IsLeftMulFilterLinear {G : Type uG} {H K : Type*} [Star G] [Ring K]
    (𝔊 : Filter G) (ℌ : Filter H) (Φ : Matrix H G K) : Prop :=
  ∃ φ : FunctSpace G K 𝔊 →ₗ[Kᵐᵒᵖ] FunctSpace H K ℌ,
    IsFilterLinear 𝔊 ℌ φ ∧
      ∀ a : FunctSpace G K 𝔊, MatMulVecDefined Φ a ∧ (φ a : H → K) = matMulVec Φ a

theorem isLeftMulFilterLinear_def {G : Type uG} {H K : Type*} [Star G] [Ring K] :
    (IsLeftMulFilterLinear : Filter G → Filter H → Matrix H G K → Prop) = fun 𝔊 ℌ Φ ↦
      ∃ φ : FunctSpace G K 𝔊 →ₗ[Kᵐᵒᵖ] FunctSpace H K ℌ,
        IsFilterLinear 𝔊 ℌ φ ∧
          ∀ a : FunctSpace G K 𝔊, MatMulVecDefined Φ a ∧ (φ a : H → K) = matMulVec Φ a := by
  rfl

@[simp] theorem isLeftMulFilterLinear_iff {G : Type uG} {H K : Type*} [Star G] [Ring K]
    {𝔊 : Filter G} {ℌ : Filter H} {Φ : Matrix H G K} :
    IsLeftMulFilterLinear 𝔊 ℌ Φ ↔
      ∃ φ : FunctSpace G K 𝔊 →ₗ[Kᵐᵒᵖ] FunctSpace H K ℌ,
        IsFilterLinear 𝔊 ℌ φ ∧
          ∀ a : FunctSpace G K 𝔊, MatMulVecDefined Φ a ∧ (φ a : H → K) = matMulVec Φ a :=
  Iff.rfl

private theorem extendByZeroPiOfMem_eq_self {G K : Type*} [Ring K] {𝔊 : Filter G}
    {A : Set G} (hA : A ∈ 𝔊) (f : FunctSpace G K 𝔊) (hfA : A ⊆ zeroSet (f : G → K)) :
    extendByZeroPiOfMem hA (fun t : ↥(Aᶜ) ↦ f t.1) = f := by
  ext g
  by_cases hg : g ∈ A
  · rw [extendByZeroPiOfMem_apply_mem hA _ hg]
    exact (mem_zeroSet_iff.mp (hfA hg)).symm
  · rw [extendByZeroPiOfMem_apply_compl hA _ hg]

/-- `Theorem \ref{thm:endo}`: for balanced filters `𝔊` and `ℌ`, continuity of left multiplication
by `Φ`, membership of `𝒵(Φ)` in `⟨ℌ, 𝔊⊥*⟩`, column `ℌ`-summability (condition c), and
`𝔊`-linearity are all equivalent. -/
theorem thm_endo_tfae {G : Type uG} {H K : Type*} [InvolutiveStar G] [DivisionRing K]
    {𝔊 : Filter G} {ℌ : Filter H} (h𝔊 : IsBalanced 𝔊) (hℌ : IsBalanced ℌ)
    (Φ : Matrix H G K) :
    List.TFAE
      [ IsLeftMulContinuous 𝔊 ℌ Φ,
        zeroSet (Function.uncurry Φ) ∈ dekFilter ℌ (filterAdjoint 𝔊),
        SatisfiesThmEndoC 𝔊 ℌ Φ,
        IsLeftMulFilterLinear 𝔊 ℌ Φ ] := by
  tfae_have 2 → 1 := by
    intro hΦ
    rcases satisfiesM1_and_m2_of_mem_dekFilter hΦ with ⟨hm1, hm2⟩
    exact ⟨leftMulCLM hm1 hm2,
      fun a ↦ ⟨matMulVecDefined_of_satisfiesM1 hm1 a, coe_leftMulCLM hm1 hm2 a⟩⟩
  tfae_have 1 → 3 := by
    rintro ⟨φ, hφ⟩
    refine ⟨fun h ↦ ?_, fun A hA ↦ ?_⟩
    · refine (isDualPair_iff.mp (isDualPair_filterAdjoint h𝔊)).2.1 (matRow Φ h) fun a ha ↦ ?_
      let aF : FunctSpace G K 𝔊 := ⟨a, mem_functSubmodule_iff.mp ha⟩
      exact (matMulVecDefined_iff_forall_hasFinitePairing.mp (hφ aF).1) h
    · have hexp : ∀ k : ↥(Aᶜ) → K,
          FilterHasSum ℌ (fun t : ↥(Aᶜ) ↦ MulOpposite.op (k t) • matCol Φ (Star.star t.1))
            (matMulVec Φ (extendByZeroPiOfMem hA k)) := fun k ↦ by
        have hcol := colDeltaFunct_hasSum_functSpace_compl h𝔊.le_cofinite hA k
        have hsum := hasSum_functSpace_implies_filterHasSum hℌ
          (hcol.map φ.toAddMonoidHom φ.continuous)
        change FilterHasSum ℌ
          (fun t : ↥(Aᶜ) ↦
            (φ (MulOpposite.op (k t) • colDeltaFunct h𝔊.le_cofinite t.1) : H → K))
          (φ (extendByZeroPiOfMem hA k) : H → K) at hsum
        have hterm : (fun t : ↥(Aᶜ) ↦
            (φ (MulOpposite.op (k t) • colDeltaFunct h𝔊.le_cofinite t.1) : H → K)) =
            fun t : ↥(Aᶜ) ↦ MulOpposite.op (k t) • matCol Φ (Star.star t.1) := by
          funext t
          rw [φ.map_smul, FunctSpace.coe_op_smul, (hφ (colDeltaFunct h𝔊.le_cofinite t.1)).2,
            matMulVec_colDeltaFunct]
        rwa [hterm, (hφ (extendByZeroPiOfMem hA k)).2] at hsum
      refine ⟨filterSummable_iff.mpr
        ⟨matMulVec Φ (extendByZeroPiOfMem hA fun _ ↦ 1), ?_⟩, hexp⟩
      simpa only [MulOpposite.op_one, one_smul] using hexp (fun _ ↦ 1)
  tfae_have 3 → 4 := by
    rintro ⟨hrows, hcols⟩
    have hdef : ∀ a : FunctSpace G K 𝔊, MatMulVecDefined Φ a := fun a ↦
      matMulVecDefined_of_forall_hasFinitePairing fun h ↦
        hasFinitePairing_of_mem_funct_adjoint (mem_functSubmodule_iff.mp (hrows h)) a.zeroSet_mem
    have hmem : ∀ a : FunctSpace G K 𝔊, zeroSet (matMulVec Φ a) ∈ ℌ := fun a ↦ by
      have hex := (hcols (zeroSet (a : G → K)) a.zeroSet_mem).2 (fun t ↦ a t.1)
      rw [extendByZeroPiOfMem_eq_self a.zeroSet_mem a Set.Subset.rfl] at hex
      exact hex.zeroSet_mem
    let φ : FunctSpace G K 𝔊 →ₗ[Kᵐᵒᵖ] FunctSpace H K ℌ :=
      { toFun := fun a ↦ ⟨matMulVec Φ a, hmem a⟩
        map_add' := fun a b ↦ FunctSpace.ext fun h ↦
          congrFun (matMulVec_add (hdef a) (hdef b)) h
        map_smul' := fun k a ↦ FunctSpace.ext fun h ↦
          congrFun (matMulVec_op_smul (hdef a) k) h }
    refine ⟨φ, (isFilterLinear_iff φ).mpr fun {J} b a hb ↦ ?_, fun a ↦ ⟨hdef a, rfl⟩⟩
    classical
    rw [filterHasSum_iff] at hb ⊢
    let A : Set G := ⋂ j : J, zeroSet (b j : G → K)
    have hA : A ∈ 𝔊 := hb.2
    have haA : A ⊆ zeroSet (a : G → K) := fun g hg ↦ by
      rw [mem_zeroSet_iff, (hb.1 g).2]
      have hbg0 : (fun j : J ↦ (b j : G → K) g) = fun _ ↦ 0 := funext fun j ↦
        mem_zeroSet_iff.mp (Set.mem_iInter.mp hg j)
      rw [hbg0, finsum_zero]
    have ha_eq : extendByZeroPiOfMem hA (fun t : ↥(Aᶜ) ↦ a t.1) = a :=
      extendByZeroPiOfMem_eq_self hA a haA
    have hb_eq : ∀ j : J, extendByZeroPiOfMem hA (fun t : ↥(Aᶜ) ↦ b j t.1) = b j := fun j ↦
      extendByZeroPiOfMem_eq_self hA (b j) (Set.iInter_subset (fun i ↦ zeroSet (b i : G → K)) j)
    rcases filterSummable_iff.mp (hcols A hA).1 with ⟨f₀, hf₀⟩
    have hexp := (hcols A hA).2
    have ha_sum := hexp (fun t : ↥(Aᶜ) ↦ a t.1)
    rw [ha_eq] at ha_sum
    have hb_sum : ∀ j : J, FilterHasSum ℌ
        (fun t : ↥(Aᶜ) ↦ MulOpposite.op (b j t.1) • matCol Φ (Star.star t.1))
        (matMulVec Φ (b j)) := fun j ↦ by
      have h' := hexp (fun t : ↥(Aᶜ) ↦ b j t.1)
      rwa [hb_eq j] at h'
    have hf₀' := filterHasSum_iff.mp hf₀
    have ha_sum' := filterHasSum_iff.mp ha_sum
    refine ⟨fun h ↦ ?_, Filter.mem_of_superset hf₀'.2 fun h hh ↦ ?_⟩
    · have hΔ : (Function.support (fun t : ↥(Aᶜ) ↦ Φ h (Star.star t.1))).Finite := by
        simpa only [matCol_apply] using (hf₀'.1 h).1
      let Δ : Finset ↥(Aᶜ) := hΔ.toFinset
      let J₀ : Finset J := Δ.biUnion fun t ↦ (hb.1 t.1).1.toFinset
      have hJ₀_supp : Function.support (fun j : J ↦ (φ (b j) : H → K) h) ⊆ (J₀ : Set J) := by
        intro j hj
        by_contra hj₀
        have hj_term : ∀ t : ↥(Aᶜ), Φ h (Star.star t.1) * b j t.1 = 0 := fun t ↦ by
          by_cases ht : t ∈ Δ
          · have hbj0 : b j t.1 = 0 := by
              by_contra hnz
              exact hj₀ (Finset.mem_coe.mpr
                (Finset.mem_biUnion.mpr ⟨t, ht, (hb.1 t.1).1.mem_toFinset.mpr hnz⟩))
            rw [hbj0, mul_zero]
          · have hΦ0 : Φ h (Star.star t.1) = 0 := by
              by_contra hnz; exact ht (hΔ.mem_toFinset.mpr hnz)
            rw [hΦ0, zero_mul]
        have hzero : (φ (b j) : H → K) h = 0 := by
          change matMulVec Φ (b j) h = 0
          rw [((filterHasSum_iff.mp (hb_sum j)).1 h).2]
          have hfun : (fun t : ↥(Aᶜ) ↦
              (MulOpposite.op (b j t.1) • matCol Φ (Star.star t.1)) h) = fun _ ↦ 0 :=
            funext fun t ↦ by simpa [matCol_apply] using hj_term t
          rw [hfun, finsum_zero]
        exact hj hzero
      refine ⟨J₀.finite_toSet.subset hJ₀_supp, ?_⟩
      change matMulVec Φ a h = ∑ᶠ j : J, matMulVec Φ (b j) h
      have h_lhs : matMulVec Φ a h = ∑ t ∈ Δ, Φ h (Star.star t.1) * a t.1 := by
        rw [(ha_sum'.1 h).2]
        have hfun : (fun t : ↥(Aᶜ) ↦
            (MulOpposite.op (a t.1) • matCol Φ (Star.star t.1)) h) =
            fun t ↦ Φ h (Star.star t.1) * a t.1 := funext fun t ↦ by simp [matCol_apply]
        rw [hfun]
        refine finsum_eq_sum_of_support_subset _ fun t ht ↦ ?_
        exact Finset.mem_coe.mpr (hΔ.mem_toFinset.mpr (left_ne_zero_of_mul ht))
      have h_rhs : ∑ᶠ j : J, matMulVec Φ (b j) h =
          ∑ j ∈ J₀, ∑ t ∈ Δ, Φ h (Star.star t.1) * b j t.1 := by
        have hJ₀_supp' : Function.support (fun j : J ↦ matMulVec Φ (b j) h) ⊆ (J₀ : Set J) :=
          hJ₀_supp
        rw [finsum_eq_sum_of_support_subset _ hJ₀_supp']
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [((filterHasSum_iff.mp (hb_sum j)).1 h).2]
        have hfun : (fun t : ↥(Aᶜ) ↦
            (MulOpposite.op (b j t.1) • matCol Φ (Star.star t.1)) h) =
            fun t ↦ Φ h (Star.star t.1) * b j t.1 := funext fun t ↦ by simp [matCol_apply]
        rw [hfun]
        refine finsum_eq_sum_of_support_subset _ fun t ht ↦ ?_
        exact Finset.mem_coe.mpr (hΔ.mem_toFinset.mpr (left_ne_zero_of_mul ht))
      rw [h_lhs, h_rhs, Finset.sum_comm]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hsupp_t : Function.support (fun j : J ↦ (b j : G → K) t.1) ⊆ (J₀ : Set J) :=
        fun j hj ↦ Finset.mem_coe.mpr <| Finset.mem_biUnion.mpr
          ⟨t, ht, (hb.1 t.1).1.mem_toFinset.mpr hj⟩
      rw [(hb.1 t.1).2, finsum_eq_sum_of_support_subset _ hsupp_t, Finset.mul_sum]
    · refine Set.mem_iInter.mpr fun j ↦ ?_
      rw [mem_zeroSet_iff]
      change matMulVec Φ (b j) h = 0
      rw [((filterHasSum_iff.mp (hb_sum j)).1 h).2]
      have hfun : (fun t : ↥(Aᶜ) ↦
          (MulOpposite.op (b j t.1) • matCol Φ (Star.star t.1)) h) = fun _ ↦ 0 := by
        ext t
        have ht0 : matCol Φ (Star.star t.1) h = 0 :=
          mem_zeroSet_iff.mp (Set.mem_iInter.mp hh t)
        rw [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, ht0, zero_mul]
      rw [hfun, finsum_zero]
  tfae_have 4 → 2 := by
    rintro ⟨φ, hφ_lin, hφ_mul⟩
    rw [mem_dekFilter_iff_satisfiesM1_and_m2_of_isBalanced_right h𝔊,
      satisfiesM1_iff, satisfiesM2_iff]
    have hcols_hasSum : ∀ (A : Set G) (hA : A ∈ 𝔊),
        FilterHasSum ℌ (fun t : ↥(Aᶜ) ↦ matCol Φ (Star.star t.1))
          (φ (extendByZeroPiOfMem hA (fun _ ↦ 1)) : H → K) := fun A hA ↦ by
      have hcol := colDeltaFunct_filterHasSum_compl h𝔊.le_cofinite hA (fun _ ↦ (1 : K))
      have hcol' : FilterHasSum 𝔊
          (fun t : ↥(Aᶜ) ↦ (colDeltaFunct h𝔊.le_cofinite t.1 : G → K))
          (extendByZeroPiOfMem hA (fun _ ↦ (1 : K)) : G → K) := by
        simpa only [MulOpposite.op_one, one_smul] using hcol
      have hsum := (isFilterLinear_iff φ).mp hφ_lin
        (fun t : ↥(Aᶜ) ↦ colDeltaFunct h𝔊.le_cofinite t.1)
        (extendByZeroPiOfMem hA (fun _ ↦ 1)) hcol'
      have hterm : (fun t : ↥(Aᶜ) ↦ (φ (colDeltaFunct h𝔊.le_cofinite t.1) : H → K)) =
          fun t : ↥(Aᶜ) ↦ matCol Φ (Star.star t.1) := funext fun t ↦ by
        rw [(hφ_mul (colDeltaFunct h𝔊.le_cofinite t.1)).2, matMulVec_colDeltaFunct]
      rwa [hterm] at hsum
    refine ⟨fun B hB ↦ ?_, fun A hA ↦ ?_⟩
    · rw [mem_filterAdjoint_iff]; intro A hA
      have hsum_top : HasSum (fun t : ↥(Aᶜ) ↦ φ (colDeltaFunct h𝔊.le_cofinite t.1))
          (φ (extendByZeroPiOfMem hA (fun _ ↦ 1))) := by
        have h' := hcols_hasSum A hA
        have hterm : (fun t : ↥(Aᶜ) ↦ (φ (colDeltaFunct h𝔊.le_cofinite t.1) : H → K)) =
            fun t : ↥(Aᶜ) ↦ matCol Φ (Star.star t.1) := funext fun t ↦ by
          rw [(hφ_mul (colDeltaFunct h𝔊.le_cofinite t.1)).2, matMulVec_colDeltaFunct]
        rw [← hterm] at h'
        exact hasSum_functSpace_of_filterHasSum h'
      have hlim := hasSum_tendsto_cofinite_zero hsum_top
      have hnhds : (uSubspace (K := K) (𝔊 := ℌ) B : Set (FunctSpace H K ℌ)) ∈
          𝓝 (0 : FunctSpace H K ℌ) :=
        mem_nhds_zero_functSpace_iff.mpr ⟨B, hB, Set.Subset.rfl⟩
      let F : Set ↥(Aᶜ) :=
        {t : ↥(Aᶜ) | φ (colDeltaFunct h𝔊.le_cofinite t.1) ∉ uSubspace (K := K) (𝔊 := ℌ) B}
      have hF_fin : F.Finite := Filter.mem_cofinite.mp (hlim hnhds)
      refine (hF_fin.image Subtype.val).subset fun g hg ↦ ?_
      simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hg
      refine ⟨⟨g, hg.2⟩, fun hmem ↦ hg.1 ⟨Star.star g, Set.mem_iInter₂.mpr fun s hs ↦ ?_,
        star_star g⟩, rfl⟩
      have hcol_g : matCol Φ (Star.star g) s = 0 := by
        have hs0 := mem_zeroSet_iff.mp (mem_uSubspace_iff.mp hmem hs)
        rwa [(hφ_mul (colDeltaFunct h𝔊.le_cofinite g)).2,
          matMulVec_colDeltaFunct] at hs0
      rw [matCol_apply] at hcol_g
      rw [mem_zeroSet_iff, matRow_apply]; exact hcol_g
    · refine Filter.mem_of_superset (filterHasSum_iff.mp (hcols_hasSum A hA)).2 fun h hh ↦ ?_
      exact Set.mem_iInter₂.mpr fun t ht ↦ Set.mem_iInter.mp hh ⟨t, ht⟩
  tfae_finish

/-- Equivalence a) ↔ b) of `Theorem \ref{thm:endo}`. -/
theorem isLeftMulContinuous_iff_mem_dekFilter {G H K : Type*} [InvolutiveStar G] [DivisionRing K]
    {𝔊 : Filter G} {ℌ : Filter H} (h𝔊 : IsBalanced 𝔊) (hℌ : IsBalanced ℌ)
    (Φ : Matrix H G K) :
    IsLeftMulContinuous 𝔊 ℌ Φ ↔
      zeroSet (Function.uncurry Φ) ∈ dekFilter ℌ (filterAdjoint 𝔊) :=
  (thm_endo_tfae h𝔊 hℌ Φ).out 1 2

/-- Equivalence a) ↔ c) of `Theorem \ref{thm:endo}`. -/
theorem isLeftMulContinuous_iff_satisfiesThmEndoC {G H K : Type*} [InvolutiveStar G]
    [DivisionRing K] {𝔊 : Filter G} {ℌ : Filter H} (h𝔊 : IsBalanced 𝔊) (hℌ : IsBalanced ℌ)
    (Φ : Matrix H G K) :
    IsLeftMulContinuous 𝔊 ℌ Φ ↔ SatisfiesThmEndoC 𝔊 ℌ Φ :=
  (thm_endo_tfae h𝔊 hℌ Φ).out 1 3

/-- Equivalence a) ↔ d) of `Theorem \ref{thm:endo}`. -/
theorem isLeftMulContinuous_iff_isLeftMulFilterLinear {G : Type uG} {H K : Type*}
    [InvolutiveStar G] [DivisionRing K] {𝔊 : Filter G} {ℌ : Filter H}
    (h𝔊 : IsBalanced 𝔊) (hℌ : IsBalanced ℌ) (Φ : Matrix H G K) :
    IsLeftMulContinuous 𝔊 ℌ Φ ↔ IsLeftMulFilterLinear 𝔊 ℌ Φ :=
  (thm_endo_tfae h𝔊 hℌ Φ).out 1 4

/-- Equivalence b) ↔ c) of `Theorem \ref{thm:endo}`. -/
theorem mem_dekFilter_iff_satisfiesThmEndoC {G H K : Type*} [InvolutiveStar G] [DivisionRing K]
    {𝔊 : Filter G} {ℌ : Filter H} (h𝔊 : IsBalanced 𝔊) (hℌ : IsBalanced ℌ)
    (Φ : Matrix H G K) :
    zeroSet (Function.uncurry Φ) ∈ dekFilter ℌ (filterAdjoint 𝔊) ↔ SatisfiesThmEndoC 𝔊 ℌ Φ :=
  (thm_endo_tfae h𝔊 hℌ Φ).out 2 3

/-- Equivalence b) ↔ d) of `Theorem \ref{thm:endo}`. -/
theorem mem_dekFilter_iff_isLeftMulFilterLinear {G : Type uG} {H K : Type*}
    [InvolutiveStar G] [DivisionRing K] {𝔊 : Filter G} {ℌ : Filter H}
    (h𝔊 : IsBalanced 𝔊) (hℌ : IsBalanced ℌ) (Φ : Matrix H G K) :
    zeroSet (Function.uncurry Φ) ∈ dekFilter ℌ (filterAdjoint 𝔊) ↔
      IsLeftMulFilterLinear 𝔊 ℌ Φ :=
  (thm_endo_tfae h𝔊 hℌ Φ).out 2 4

/-- Equivalence c) ↔ d) of `Theorem \ref{thm:endo}`. -/
theorem satisfiesThmEndoC_iff_isLeftMulFilterLinear {G : Type uG} {H K : Type*}
    [InvolutiveStar G] [DivisionRing K] {𝔊 : Filter G} {ℌ : Filter H}
    (h𝔊 : IsBalanced 𝔊) (hℌ : IsBalanced ℌ) (Φ : Matrix H G K) :
    SatisfiesThmEndoC 𝔊 ℌ Φ ↔ IsLeftMulFilterLinear 𝔊 ℌ Φ :=
  (thm_endo_tfae h𝔊 hℌ Φ).out 3 4

/-- Equivalence between `IsLeftMulContinuous` and `(m1) ∧ (m2)` for balanced filters. -/
theorem isLeftMulContinuous_iff_satisfiesM1_and_m2 {G H K : Type*} [InvolutiveStar G]
    [DivisionRing K] {𝔊 : Filter G} {ℌ : Filter H} (h𝔊 : IsBalanced 𝔊) (hℌ : IsBalanced ℌ)
    (Φ : Matrix H G K) :
    IsLeftMulContinuous 𝔊 ℌ Φ ↔ SatisfiesM1 𝔊 ℌ Φ ∧ SatisfiesM2 𝔊 ℌ Φ :=
  (isLeftMulContinuous_iff_mem_dekFilter h𝔊 hℌ Φ).trans
    (mem_dekFilter_iff_satisfiesM1_and_m2_of_isBalanced_right h𝔊 Φ)

/-- Final sentence of `Theorem \ref{thm:endo}`: the matrix of any continuous right `K`-linear map
`φ : {𝔊}K →L[Kᵐᵒᵖ] {ℌ}K` belongs to `⟨ℌ, 𝔊⊥*⟩`. -/
theorem matrixOfMap_mem_dekFilter_of_continuous {G H K : Type*} [InvolutiveStar G]
    [DivisionRing K] [TopologicalSpace K] [DiscreteTopology K] {𝔊 : Filter G} {ℌ : Filter H}
    (h𝔊 : IsBalanced 𝔊) (hℌ : IsBalanced ℌ)
    (φ : FunctSpace G K 𝔊 →L[Kᵐᵒᵖ] FunctSpace H K ℌ) :
    zeroSet (Function.uncurry (matrixOfMap h𝔊.le_cofinite φ)) ∈
      dekFilter ℌ (filterAdjoint 𝔊) :=
  (isLeftMulContinuous_iff_mem_dekFilter h𝔊 hℌ _).mp
    ⟨φ, fun a ↦ matMulVec_of_continuous h𝔊.le_cofinite φ.continuous a⟩

/-- Any continuous right `K`-linear map `φ : {𝔊}K →L[Kᵐᵒᵖ] {ℌ}K` equals `leftMulCLM hm1 hm2`
for its matrix `matrixOfMap h𝔊 φ`. -/
theorem continuousLinearMap_eq_leftMulCLM {G H K : Type*} [InvolutiveStar G] [Ring K]
    [TopologicalSpace K] [DiscreteTopology K] {𝔊 : Filter G} {ℌ : Filter H}
    (h𝔊 : 𝔊 ≤ Filter.cofinite) (φ : FunctSpace G K 𝔊 →L[Kᵐᵒᵖ] FunctSpace H K ℌ)
    (hm1 : SatisfiesM1 𝔊 ℌ (matrixOfMap h𝔊 φ))
    (hm2 : SatisfiesM2 𝔊 ℌ (matrixOfMap h𝔊 φ)) :
    φ = leftMulCLM hm1 hm2 := by
  ext a h
  rw [leftMulCLM_apply]
  exact congrFun (matMulVec_of_continuous h𝔊 φ.continuous a).2 h

end TheoremEndo

/-! ### Continuous linear forms and weak dual topology (`Corollary \ref{cor}` repaired) -/

section ContinuousLinearForms

/-- Continuous linear form `{𝔊}K →L[Kᵐᵒᵖ] K` induced by a row `γ : K{𝔊⊥*}` via the pairing. -/
noncomputable def pairingForm {G K : Type*} [InvolutiveStar G] [Ring K] [TopologicalSpace K]
    [DiscreteTopology K] {𝔊 : Filter G} (γ : FunctSpace G K (filterAdjoint 𝔊)) :
    FunctSpace G K 𝔊 →L[Kᵐᵒᵖ] K where
  toFun a := pairing (γ : G → K) (a : G → K)
  map_add' a b := pairing_add_right
    (hasFinitePairing_of_mem_funct_adjoint γ.zeroSet_mem a.zeroSet_mem)
    (hasFinitePairing_of_mem_funct_adjoint γ.zeroSet_mem b.zeroSet_mem)
  map_smul' k a := by
    rw [RingHom.id_apply, FunctSpace.coe_op_smul, MulOpposite.smul_eq_mul_unop]
    exact pairing_smul_right (hasFinitePairing_of_mem_funct_adjoint γ.zeroSet_mem a.zeroSet_mem) k
  cont := by
    let φ0 : FunctSpace G K 𝔊 →+ K :=
      { toFun := fun a ↦ pairing (γ : G → K) (a : G → K)
        map_zero' := by rw [FunctSpace.coe_zero, pairing_zero_right]
        map_add' := fun a b ↦ pairing_add_right
          (hasFinitePairing_of_mem_funct_adjoint γ.zeroSet_mem a.zeroSet_mem)
          (hasFinitePairing_of_mem_funct_adjoint γ.zeroSet_mem b.zeroSet_mem) }
    refine continuous_of_tendsto_nhds_zero φ0 ?_
    change Filter.Tendsto φ0 (𝓝 (0 : FunctSpace G K 𝔊)) (𝓝 (0 : K))
    rw [nhds_discrete K, Filter.Tendsto, Filter.le_pure_iff, Filter.mem_map]
    have hA : Star.star '' zeroSet (γ : G → K) ∈ filterPerp 𝔊 := by
      rw [← mem_filterStar_iff, ← filterAdjoint_apply]; exact γ.zeroSet_mem
    refine Filter.mem_of_superset (mem_nhds_zero_functSpace_iff.mpr
      ⟨Star.star '' zeroSet (γ : G → K), hA, Set.Subset.rfl⟩) fun a ha ↦ ?_
    change pairing (γ : G → K) (a : G → K) = 0
    rw [pairing_apply]
    have hzero : (fun x : G ↦ γ x * a (Star.star x)) = fun _ ↦ 0 := funext fun x ↦ by
      by_cases hx : x ∈ zeroSet (γ : G → K)
      · rw [mem_zeroSet_iff.mp hx, zero_mul]
      · have hsx : Star.star x ∉ Star.star '' zeroSet (γ : G → K) := fun ⟨y, hy, hyx⟩ ↦
          hx (star_injective hyx ▸ hy)
        rw [mem_zeroSet_iff.mp (mem_uSubspace_iff.mp ha hsx), mul_zero]
    rw [hzero, finsum_zero]

theorem pairingForm_def {G K : Type*} [InvolutiveStar G] [Ring K] [TopologicalSpace K]
    [DiscreteTopology K] {𝔊 : Filter G} (γ : FunctSpace G K (filterAdjoint 𝔊)) :
    (pairingForm γ : FunctSpace G K 𝔊 → K) =
      fun a : FunctSpace G K 𝔊 ↦ pairing (γ : G → K) (a : G → K) := by
  rfl

@[simp] theorem pairingForm_apply {G K : Type*} [InvolutiveStar G] [Ring K] [TopologicalSpace K]
    [DiscreteTopology K] {𝔊 : Filter G} (γ : FunctSpace G K (filterAdjoint 𝔊))
    (a : FunctSpace G K 𝔊) : pairingForm γ a = pairing (γ : G → K) (a : G → K) := by rfl

private theorem continuousLinearForm_row_zeroSet_mem {G K : Type*} [InvolutiveStar G] [Ring K]
    [TopologicalSpace K] [DiscreteTopology K] {𝔊 : Filter G} (h𝔊 : 𝔊 ≤ Filter.cofinite)
    (φ : FunctSpace G K 𝔊 →L[Kᵐᵒᵖ] K) :
    zeroSet (fun g : G ↦ φ (colDeltaFunct h𝔊 (Star.star g))) ∈ filterAdjoint 𝔊 := by
  have h0 : φ ⁻¹' ({0} : Set K) ∈ 𝓝 (0 : FunctSpace G K 𝔊) :=
    φ.continuous.continuousAt.preimage_mem_nhds
      (by rw [map_zero, nhds_discrete]; exact Filter.mem_pure.mpr rfl)
  rcases mem_nhds_zero_functSpace_iff.mp h0 with ⟨A, hA, hsub⟩
  have hA_adj : Star.star '' A ∈ filterAdjoint 𝔊 := by
    rw [filterAdjoint_apply, mem_filterStar_iff]
    simpa only [Set.image_image, star_star, Set.image_id'] using hA
  refine Filter.mem_of_superset hA_adj fun g hg ↦ ?_
  rw [mem_zeroSet_iff]
  refine Set.mem_singleton_iff.mp
    (hsub (SetLike.mem_coe.mpr (mem_uSubspace_iff.mpr fun x hx ↦ ?_)))
  rw [mem_zeroSet_iff, colDeltaFunct_apply_ne h𝔊 fun hxe ↦ hx ?_]
  rcases hg with ⟨a, ha, hga⟩
  rw [← hga, star_star] at hxe
  exact hxe ▸ ha

/-- Algebraic left `K`-linear isomorphism `K{𝔊⊥*} ≃ₗ[K] ({𝔊}K →L[Kᵐᵒᵖ] K)` when
`𝔊 ≤ Filter.cofinite`. -/
noncomputable def pairingDualEquivOfLeCofinite {G K : Type*} [InvolutiveStar G] [Ring K]
    [TopologicalSpace K] [DiscreteTopology K] {𝔊 : Filter G} (h𝔊 : 𝔊 ≤ Filter.cofinite) :
    FunctSpace G K (filterAdjoint 𝔊) ≃ₗ[K] (FunctSpace G K 𝔊 →L[Kᵐᵒᵖ] K) where
  toFun := pairingForm
  invFun φ := ⟨fun g ↦ φ (colDeltaFunct h𝔊 (Star.star g)),
    continuousLinearForm_row_zeroSet_mem h𝔊 φ⟩
  left_inv γ := FunctSpace.ext fun g ↦ by
    simp only [FunctSpace.coe_mk, pairingForm_apply, pairing_apply]
    rw [finsum_eq_single _ g]
    · rw [colDeltaFunct_apply_self, mul_one]
    · intro x hx
      rw [colDeltaFunct_apply_ne h𝔊 fun heq ↦ hx (star_injective heq), mul_zero]
  right_inv φ := ContinuousLinearMap.ext fun a ↦ by
    have hcol : HasSum (fun g : G ↦ MulOpposite.op (a g) • colDeltaFunct h𝔊 g) a := by
      have hfun : (fun g : G ↦ MulOpposite.op (a g) • colDeltaFunct h𝔊 g) =
          fun g : G ↦ ⟨MulOpposite.op (a g) • colDelta (K := K) g,
            (col_filterHasSum a).zeroSet_mem_term g⟩ :=
        funext fun g ↦ FunctSpace.ext fun x ↦ by
          simp [FunctSpace.op_smul_apply, colDeltaFunct_apply]
      simpa only [hfun] using col_hasSum_functSpace a
    have hsum := hcol.map φ.toAddMonoidHom φ.continuous
    change HasSum (fun g : G ↦ φ (MulOpposite.op (a g) • colDeltaFunct h𝔊 g)) (φ a) at hsum
    have hfin := hsum.summable.hasFiniteSupport_of_discreteTopology
    rw [← hsum.tsum_eq, tsum_eq_finsum hfin]
    simp only [pairingForm_apply, pairing_eq_star_left, FunctSpace.coe_mk, star_star]
    exact finsum_congr fun g ↦ by
      rw [φ.map_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  map_add' γ₁ γ₂ := ContinuousLinearMap.ext fun a ↦ pairing_add_left
    (hasFinitePairing_of_mem_funct_adjoint γ₁.zeroSet_mem a.zeroSet_mem)
    (hasFinitePairing_of_mem_funct_adjoint γ₂.zeroSet_mem a.zeroSet_mem)
  map_smul' k γ := ContinuousLinearMap.ext fun a ↦ pairing_smul_left
    (hasFinitePairing_of_mem_funct_adjoint γ.zeroSet_mem a.zeroSet_mem) k

@[simp] theorem pairingDualEquivOfLeCofinite_apply {G K : Type*} [InvolutiveStar G] [Ring K]
    [TopologicalSpace K] [DiscreteTopology K] {𝔊 : Filter G} (h𝔊 : 𝔊 ≤ Filter.cofinite)
    (γ : FunctSpace G K (filterAdjoint 𝔊)) :
    pairingDualEquivOfLeCofinite h𝔊 γ = pairingForm γ := by rfl

@[simp] theorem pairingDualEquivOfLeCofinite_symm_apply {G K : Type*} [InvolutiveStar G] [Ring K]
    [TopologicalSpace K] [DiscreteTopology K] {𝔊 : Filter G} (h𝔊 : 𝔊 ≤ Filter.cofinite)
    (φ : FunctSpace G K 𝔊 →L[Kᵐᵒᵖ] K) (g : G) :
    (pairingDualEquivOfLeCofinite h𝔊).symm φ g = φ (colDeltaFunct h𝔊 (Star.star g)) := by rfl

/-- `Corollary \ref{cor}` (algebraic part): left `K`-linear isomorphism
`K{𝔊⊥*} ≃ₗ[K] ({𝔊}K →L[Kᵐᵒᵖ] K)` for any balanced filter `𝔊`. -/
noncomputable def pairingDualEquiv {G K : Type*} [InvolutiveStar G] [Ring K] [TopologicalSpace K]
    [DiscreteTopology K] {𝔊 : Filter G} (h𝔊 : IsBalanced 𝔊) :
    FunctSpace G K (filterAdjoint 𝔊) ≃ₗ[K] (FunctSpace G K 𝔊 →L[Kᵐᵒᵖ] K) :=
  pairingDualEquivOfLeCofinite h𝔊.le_cofinite

theorem pairingDualEquiv_def {G K : Type*} [InvolutiveStar G] [Ring K] [TopologicalSpace K]
    [DiscreteTopology K] {𝔊 : Filter G} (h𝔊 : IsBalanced 𝔊) :
    pairingDualEquiv (G := G) (K := K) h𝔊 = pairingDualEquivOfLeCofinite h𝔊.le_cofinite := by
  rfl

@[simp] theorem pairingDualEquiv_apply {G K : Type*} [InvolutiveStar G] [Ring K]
    [TopologicalSpace K] [DiscreteTopology K] {𝔊 : Filter G} (h𝔊 : IsBalanced 𝔊)
    (γ : FunctSpace G K (filterAdjoint 𝔊)) : pairingDualEquiv h𝔊 γ = pairingForm γ := by rfl

@[simp] theorem pairingDualEquiv_symm_apply {G K : Type*} [InvolutiveStar G] [Ring K]
    [TopologicalSpace K] [DiscreteTopology K] {𝔊 : Filter G} (h𝔊 : IsBalanced 𝔊)
    (φ : FunctSpace G K 𝔊 →L[Kᵐᵒᵖ] K) (g : G) :
    (pairingDualEquiv h𝔊).symm φ g = φ (colDeltaFunct h𝔊.le_cofinite (Star.star g)) := by rfl

/-- The weak topology (pointwise convergence on `FunctSpace G K 𝔊`) on continuous linear forms
`FunctSpace G K 𝔊 →L[Kᵐᵒᵖ] K` (`main.tex:1694-1696`). -/
@[instance_reducible]
def weakDualTopology (G K : Type*) [Ring K] (𝔊 : Filter G) [TopologicalSpace K] :
    TopologicalSpace (FunctSpace G K 𝔊 →L[Kᵐᵒᵖ] K) :=
  TopologicalSpace.induced
    (DFunLike.coe : (FunctSpace G K 𝔊 →L[Kᵐᵒᵖ] K) → FunctSpace G K 𝔊 → K) Pi.topologicalSpace

theorem weakDualTopology_def (G K : Type*) [Ring K] (𝔊 : Filter G) [TopologicalSpace K] :
    weakDualTopology G K 𝔊 =
      TopologicalSpace.induced
        (DFunLike.coe : (FunctSpace G K 𝔊 →L[Kᵐᵒᵖ] K) → FunctSpace G K 𝔊 → K)
        Pi.topologicalSpace := by
  rfl

@[simp] theorem continuous_weakDualTopology_iff {X G K : Type*} [TopologicalSpace X]
    [Ring K] {𝔊 : Filter G} [TopologicalSpace K]
    {f : X → FunctSpace G K 𝔊 →L[Kᵐᵒᵖ] K} :
    @Continuous X (FunctSpace G K 𝔊 →L[Kᵐᵒᵖ] K) _ (weakDualTopology G K 𝔊) f ↔
      ∀ a : FunctSpace G K 𝔊, Continuous (fun x ↦ f x a) := by
  rw [weakDualTopology_def, continuous_induced_rng, continuous_pi_iff]; rfl

theorem tendsto_weakDualTopology_iff {ι G K : Type*} {l : Filter ι} [Ring K]
    {𝔊 : Filter G} [TopologicalSpace K] {φs : ι → FunctSpace G K 𝔊 →L[Kᵐᵒᵖ] K}
    {φ : FunctSpace G K 𝔊 →L[Kᵐᵒᵖ] K} :
    @Filter.Tendsto ι (FunctSpace G K 𝔊 →L[Kᵐᵒᵖ] K) φs l
        (@nhds _ (weakDualTopology G K 𝔊) φ) ↔
      ∀ a : FunctSpace G K 𝔊, Filter.Tendsto (fun i ↦ φs i a) l (𝓝 (φ a)) := by
  rw [weakDualTopology_def, @nhds_induced _ _ Pi.topologicalSpace
    (DFunLike.coe : (FunctSpace G K 𝔊 →L[Kᵐᵒᵖ] K) → FunctSpace G K 𝔊 → K) φ,
    Filter.tendsto_comap_iff, tendsto_pi_nhds]
  rfl

/-- `pairingForm` is continuous from `(K{𝔊⊥*}, T(𝔊⊥*))` to the weak dual topology. -/
theorem continuous_pairingForm {G K : Type*} [InvolutiveStar G] [Ring K] [TopologicalSpace K]
    [DiscreteTopology K] {𝔊 : Filter G} :
    @Continuous (FunctSpace G K (filterAdjoint 𝔊)) (FunctSpace G K 𝔊 →L[Kᵐᵒᵖ] K) _
      (weakDualTopology G K 𝔊) pairingForm := by
  rw [continuous_weakDualTopology_iff]; intro a
  let ev : FunctSpace G K (filterAdjoint 𝔊) →+ K :=
    { toFun := fun γ ↦ pairing (γ : G → K) (a : G → K)
      map_zero' := by rw [FunctSpace.coe_zero, pairing_zero_left]
      map_add' := fun γ₁ γ₂ ↦ pairing_add_left
        (hasFinitePairing_of_mem_funct_adjoint γ₁.zeroSet_mem a.zeroSet_mem)
        (hasFinitePairing_of_mem_funct_adjoint γ₂.zeroSet_mem a.zeroSet_mem) }
  refine continuous_of_tendsto_nhds_zero ev ?_
  change Filter.Tendsto ev (𝓝 (0 : FunctSpace G K (filterAdjoint 𝔊))) (𝓝 (0 : K))
  rw [nhds_discrete K, Filter.Tendsto, Filter.le_pure_iff, Filter.mem_map]
  have hB : Star.star '' zeroSet (a : G → K) ∈ filterPerp (filterAdjoint 𝔊) := by
    rw [filterAdjoint_eq_filterPerp_filterStar]
    exact filterPerp_filterPerp_le (filterStar 𝔊)
      (by simpa [mem_filterStar_iff, Set.image_image, star_star] using a.zeroSet_mem)
  refine Filter.mem_of_superset (mem_nhds_zero_functSpace_iff.mpr
    ⟨Star.star '' zeroSet (a : G → K), hB, Set.Subset.rfl⟩) fun γ hγ ↦ ?_
  change pairing (γ : G → K) (a : G → K) = 0
  rw [pairing_apply]
  have hzero : (fun x : G ↦ γ x * a (Star.star x)) = fun _ ↦ 0 := funext fun x ↦ by
    by_cases hax : Star.star x ∈ zeroSet (a : G → K)
    · rw [mem_zeroSet_iff.mp hax, mul_zero]
    · have hnx : x ∉ Star.star '' zeroSet (a : G → K) := fun ⟨y, hy, hyx⟩ ↦
        hax (by rw [← hyx, star_star]; exact hy)
      rw [mem_zeroSet_iff.mp (mem_uSubspace_iff.mp hγ hnx), zero_mul]
  rw [hzero, finsum_zero]

/-- `Corollary \ref{cor}` (repaired forward continuity): `pairingDualEquiv h𝔊` is continuous from
`(K{𝔊⊥*}, T(𝔊⊥*))` to the weak dual topology. -/
theorem continuous_pairingDualEquiv {G K : Type*} [InvolutiveStar G] [Ring K] [TopologicalSpace K]
    [DiscreteTopology K] {𝔊 : Filter G} (h𝔊 : IsBalanced 𝔊) :
    @Continuous (FunctSpace G K (filterAdjoint 𝔊)) (FunctSpace G K 𝔊 →L[Kᵐᵒᵖ] K) _
      (weakDualTopology G K 𝔊) (pairingDualEquiv h𝔊) := by
  have hfun : (pairingDualEquiv h𝔊 : FunctSpace G K (filterAdjoint 𝔊) →
      (FunctSpace G K 𝔊 →L[Kᵐᵒᵖ] K)) = pairingForm := funext (pairingDualEquiv_apply h𝔊)
  rw [hfun]
  exact continuous_pairingForm

end ContinuousLinearForms

/-! ### Dual right-multiplication characterization (`Remark \ref{rem}`) -/

section RightMultiplication

/-- Dual matrix condition `(m1)` for right multiplication by a `G × H` matrix `Ψ`:
for every `B ∈ ℌ⊥`, `⋂ t ∈ Bᶜ, zeroSet (Ψ^t) ∈ 𝔊⊥*`. -/
def SatisfiesM1Right {G H K : Type*} [Star G] [Zero K] (𝔊 : Filter G) (ℌ : Filter H)
    (Ψ : Matrix G H K) : Prop :=
  ∀ B ∈ filterPerp ℌ, (⋂ t ∈ Bᶜ, zeroSet (matCol Ψ t)) ∈ filterAdjoint 𝔊

theorem satisfiesM1Right_def {G H K : Type*} [Star G] [Zero K] :
    (SatisfiesM1Right : Filter G → Filter H → Matrix G H K → Prop) = fun 𝔊 ℌ Ψ ↦
      ∀ B ∈ filterPerp ℌ, (⋂ t ∈ Bᶜ, zeroSet (matCol Ψ t)) ∈ filterAdjoint 𝔊 := by rfl

@[simp] theorem satisfiesM1Right_iff {G H K : Type*} [Star G] [Zero K] {𝔊 : Filter G}
    {ℌ : Filter H} {Ψ : Matrix G H K} :
    SatisfiesM1Right 𝔊 ℌ Ψ ↔
      ∀ B ∈ filterPerp ℌ, (⋂ t ∈ Bᶜ, zeroSet (matCol Ψ t)) ∈ filterAdjoint 𝔊 :=
  Iff.rfl

/-- Dual matrix condition `(m2)` for right multiplication by a `G × H` matrix `Ψ`:
for every `A ∈ 𝔊`, `⋂ s ∈ Aᶜ, zeroSet (Ψ_{s*}) ∈ ℌ`. -/
def SatisfiesM2Right {G H K : Type*} [Star G] [Zero K] (𝔊 : Filter G) (ℌ : Filter H)
    (Ψ : Matrix G H K) : Prop :=
  ∀ A ∈ 𝔊, (⋂ s ∈ Aᶜ, zeroSet (matRow Ψ (Star.star s))) ∈ ℌ

theorem satisfiesM2Right_def {G H K : Type*} [Star G] [Zero K] :
    (SatisfiesM2Right : Filter G → Filter H → Matrix G H K → Prop) = fun 𝔊 ℌ Ψ ↦
      ∀ A ∈ 𝔊, (⋂ s ∈ Aᶜ, zeroSet (matRow Ψ (Star.star s))) ∈ ℌ := by rfl

@[simp] theorem satisfiesM2Right_iff {G H K : Type*} [Star G] [Zero K] {𝔊 : Filter G}
    {ℌ : Filter H} {Ψ : Matrix G H K} :
    SatisfiesM2Right 𝔊 ℌ Ψ ↔
      ∀ A ∈ 𝔊, (⋂ s ∈ Aᶜ, zeroSet (matRow Ψ (Star.star s))) ∈ ℌ :=
  Iff.rfl

/-- `SatisfiesM1Right 𝔊 ℌ Ψ` implies every column of `Ψ` has zero set in `𝔊⊥*`. -/
theorem zeroSet_matCol_mem_filterAdjoint_of_satisfiesM1Right {G H K : Type*} [Star G] [Zero K]
    {𝔊 : Filter G} {ℌ : Filter H} {Ψ : Matrix G H K} (hm1 : SatisfiesM1Right 𝔊 ℌ Ψ) (h : H) :
    zeroSet (matCol Ψ h) ∈ filterAdjoint 𝔊 := by
  have hmem := hm1 ({h}ᶜ : Set H) (filterPerp_le_cofinite ℌ
    (by simp only [Filter.mem_cofinite, _root_.compl_compl, Set.finite_singleton]))
  rwa [_root_.compl_compl, Set.biInter_singleton] at hmem

/-- `SatisfiesM1Right 𝔊 ℌ Ψ` implies every column of `Ψ` belongs to `K{𝔊⊥*}`. -/
theorem matCol_mem_filterAdjoint_of_satisfiesM1Right {G H K : Type*} [Star G] [Ring K]
    {𝔊 : Filter G} {ℌ : Filter H} {Ψ : Matrix G H K} (hm1 : SatisfiesM1Right 𝔊 ℌ Ψ) (h : H) :
    matCol Ψ h ∈ functSubmodule G K (filterAdjoint 𝔊) :=
  mem_functSubmodule_iff.mpr (zeroSet_matCol_mem_filterAdjoint_of_satisfiesM1Right hm1 h)

/-- Finite pairing of `γ` with every column of `Ψ` implies `VecMulMatDefined γ Ψ`. -/
theorem vecMulMatDefined_of_forall_hasFinitePairing {G H K : Type*} [InvolutiveStar G]
    [MulZeroClass K] {γ : G → K} {Ψ : Matrix G H K}
    (h : ∀ s : H, HasFinitePairing γ (matCol Ψ s)) :
    VecMulMatDefined γ Ψ := by
  rw [vecMulMatDefined_iff]; intro s
  have hfin : (Function.support (fun x : G ↦ γ x * Ψ (Star.star x) s)).Finite :=
    (hasFinitePairing_iff.mp (h s)).subset fun x hx ↦
      ⟨left_ne_zero_of_mul hx, Star.star x,
        by simpa only [Function.mem_support, ne_eq, matCol_apply] using right_ne_zero_of_mul hx,
        star_star x⟩
  have hcomp : (fun g : G ↦ γ (Star.star g) * Ψ g s) =
      (fun x : G ↦ γ x * Ψ (Star.star x) s) ∘ Equiv.Perm.star := by ext g; simp [star_star]
  rw [hcomp, Function.support_comp_eq_preimage]
  exact hfin.preimage Equiv.Perm.star.injective.injOn

/-- `SatisfiesM1Right 𝔊 ℌ Ψ` implies `γ · Ψ` is defined for every `γ : FunctSpace G K 𝔊`. -/
theorem vecMulMatDefined_of_satisfiesM1Right {G H K : Type*} [InvolutiveStar G] [MulZeroClass K]
    {𝔊 : Filter G} {ℌ : Filter H} {Ψ : Matrix G H K} (hm1 : SatisfiesM1Right 𝔊 ℌ Ψ)
    (γ : FunctSpace G K 𝔊) : VecMulMatDefined (γ : G → K) Ψ :=
  vecMulMatDefined_of_forall_hasFinitePairing fun s ↦
    hasFinitePairing_of_mem_funct γ.zeroSet_mem
      (zeroSet_matCol_mem_filterAdjoint_of_satisfiesM1Right hm1 s)

/-- `VecMulMatDefined` is preserved by left scalar multiplication. -/
theorem vecMulMatDefined_smul {G H K : Type*} [Star G] [Ring K] {γ : G → K} {Ψ : Matrix G H K}
    (hγ : VecMulMatDefined γ Ψ) (k : K) : VecMulMatDefined (k • γ) Ψ := by
  rw [vecMulMatDefined_iff] at hγ ⊢
  intro h; refine (hγ h).subset fun g hg ↦ right_ne_zero_of_mul <| by
    simpa only [Function.mem_support, ne_eq, Pi.smul_apply, smul_eq_mul, mul_assoc] using hg

/-- Left `K`-linearity of `vecMulMat` when `γ · Ψ` is defined. -/
theorem vecMulMat_smul {G H K : Type*} [Star G] [Ring K] {γ : G → K} {Ψ : Matrix G H K}
    (hγ : VecMulMatDefined γ Ψ) (k : K) : vecMulMat (k • γ) Ψ = k • vecMulMat γ Ψ := by
  rw [vecMulMatDefined_iff] at hγ; ext h
  simp only [vecMulMat_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact (mul_finsum' _ k (hγ h)).symm

/-- `SatisfiesM2Right 𝔊 ℌ Ψ` ensures `γ · Ψ` has zero set in `ℌ` for every
`γ : FunctSpace G K 𝔊`. -/
theorem vecMulMat_mem_funct_of_satisfiesM2Right {G H K : Type*} [InvolutiveStar G]
    [NonUnitalNonAssocSemiring K] {𝔊 : Filter G} {ℌ : Filter H} {Ψ : Matrix G H K}
    (hm2 : SatisfiesM2Right 𝔊 ℌ Ψ) (γ : FunctSpace G K 𝔊) :
    zeroSet (vecMulMat (γ : G → K) Ψ) ∈ ℌ := by
  refine Filter.mem_of_superset (hm2 (zeroSet (γ : G → K)) γ.zeroSet_mem) fun h hh ↦ ?_
  rw [mem_zeroSet_iff, vecMulMat_apply]
  have hzero : (fun g : G ↦ γ (Star.star g) * Ψ g h) = fun _ ↦ 0 := funext fun g ↦ by
    by_cases hg : Star.star g ∈ zeroSet (γ : G → K)
    · rw [mem_zeroSet_iff.mp hg, zero_mul]
    · have hrow := Set.mem_iInter₂.mp hh (Star.star g) hg
      rw [mem_zeroSet_iff, matRow_apply, star_star] at hrow; rw [hrow, mul_zero]
  rw [hzero, finsum_zero]

/-- Under `SatisfiesM1Right` and `SatisfiesM2Right`, right multiplication by `Ψ` defines a left
`K`-linear map `FunctSpace G K 𝔊 →ₗ[K] FunctSpace H K ℌ`. -/
noncomputable def rightMulLinear {G H K : Type*} [InvolutiveStar G] [Ring K] {𝔊 : Filter G}
    {ℌ : Filter H} {Ψ : Matrix G H K} (hm1 : SatisfiesM1Right 𝔊 ℌ Ψ)
    (hm2 : SatisfiesM2Right 𝔊 ℌ Ψ) : FunctSpace G K 𝔊 →ₗ[K] FunctSpace H K ℌ where
  toFun γ := ⟨vecMulMat (γ : G → K) Ψ, vecMulMat_mem_funct_of_satisfiesM2Right hm2 γ⟩
  map_add' γ₁ γ₂ := FunctSpace.ext fun h ↦ congrFun (vecMulMat_add
    (vecMulMatDefined_of_satisfiesM1Right hm1 γ₁)
    (vecMulMatDefined_of_satisfiesM1Right hm1 γ₂)) h
  map_smul' k γ := FunctSpace.ext fun h ↦ congrFun
    (vecMulMat_smul (vecMulMatDefined_of_satisfiesM1Right hm1 γ) k) h

@[simp] theorem rightMulLinear_apply {G H K : Type*} [InvolutiveStar G] [Ring K] {𝔊 : Filter G}
    {ℌ : Filter H} {Ψ : Matrix G H K} (hm1 : SatisfiesM1Right 𝔊 ℌ Ψ)
    (hm2 : SatisfiesM2Right 𝔊 ℌ Ψ) (γ : FunctSpace G K 𝔊) (h : H) :
    rightMulLinear hm1 hm2 γ h = vecMulMat (γ : G → K) Ψ h := by rfl

theorem coe_rightMulLinear {G H K : Type*} [InvolutiveStar G] [Ring K] {𝔊 : Filter G}
    {ℌ : Filter H} {Ψ : Matrix G H K} (hm1 : SatisfiesM1Right 𝔊 ℌ Ψ)
    (hm2 : SatisfiesM2Right 𝔊 ℌ Ψ) (γ : FunctSpace G K 𝔊) :
    (rightMulLinear hm1 hm2 γ : H → K) = vecMulMat (γ : G → K) Ψ := by rfl

/-- Continuity of `rightMulLinear hm1 hm2` with respect to `T(𝔊)` and `T(ℌ)`. -/
theorem continuous_rightMulLinear {G H K : Type*} [InvolutiveStar G] [Ring K] {𝔊 : Filter G}
    {ℌ : Filter H} {Ψ : Matrix G H K} (hm1 : SatisfiesM1Right 𝔊 ℌ Ψ)
    (hm2 : SatisfiesM2Right 𝔊 ℌ Ψ) : Continuous (rightMulLinear hm1 hm2) := by
  refine continuous_of_tendsto_nhds_zero (rightMulLinear hm1 hm2).toAddMonoidHom ?_
  rw [nhds_zero_hasBasis_functSpace.tendsto_iff nhds_zero_hasBasis_functSpace]
  intro B hB
  let C : Set G := ⋂ t ∈ Bᶜ, zeroSet (matCol Ψ t)
  have hA : Star.star '' C ∈ filterPerp 𝔊 := by
    have hC := hm1 B hB; rw [filterAdjoint_apply] at hC; exact mem_filterStar_iff.mp hC
  refine ⟨Star.star '' C, hA, fun γ hγ ↦ ?_⟩
  rw [SetLike.mem_coe, mem_uSubspace_iff] at hγ ⊢; intro t ht; rw [mem_zeroSet_iff]
  change rightMulLinear hm1 hm2 γ t = 0; rw [rightMulLinear_apply, vecMulMat_apply]
  have hzero : (fun g : G ↦ γ (Star.star g) * Ψ g t) = fun _ ↦ 0 := funext fun g ↦ by
    by_cases hg : g ∈ C
    · have hgt := Set.mem_iInter₂.mp hg t ht
      rw [mem_zeroSet_iff, matCol_apply] at hgt; rw [hgt, mul_zero]
    · have hsg : Star.star g ∉ Star.star '' C := fun ⟨c, hcC, hcg⟩ ↦
        hg (star_injective hcg ▸ hcC)
      rw [mem_zeroSet_iff.mp (hγ hsg), zero_mul]
  rw [hzero, finsum_zero]

/-- Continuous left `K`-linear right-multiplication operator `FunctSpace G K 𝔊 →L[K]
FunctSpace H K ℌ` induced by `Ψ` under `SatisfiesM1Right` and `SatisfiesM2Right`. -/
noncomputable def rightMulCLM {G H K : Type*} [InvolutiveStar G] [Ring K] {𝔊 : Filter G}
    {ℌ : Filter H} {Ψ : Matrix G H K} (hm1 : SatisfiesM1Right 𝔊 ℌ Ψ)
    (hm2 : SatisfiesM2Right 𝔊 ℌ Ψ) : FunctSpace G K 𝔊 →L[K] FunctSpace H K ℌ :=
  ⟨rightMulLinear hm1 hm2, continuous_rightMulLinear hm1 hm2⟩

@[simp] theorem rightMulCLM_apply {G H K : Type*} [InvolutiveStar G] [Ring K] {𝔊 : Filter G}
    {ℌ : Filter H} {Ψ : Matrix G H K} (hm1 : SatisfiesM1Right 𝔊 ℌ Ψ)
    (hm2 : SatisfiesM2Right 𝔊 ℌ Ψ) (γ : FunctSpace G K 𝔊) (h : H) :
    rightMulCLM hm1 hm2 γ h = vecMulMat (γ : G → K) Ψ h := by rfl

theorem coe_rightMulCLM {G H K : Type*} [InvolutiveStar G] [Ring K] {𝔊 : Filter G}
    {ℌ : Filter H} {Ψ : Matrix G H K} (hm1 : SatisfiesM1Right 𝔊 ℌ Ψ)
    (hm2 : SatisfiesM2Right 𝔊 ℌ Ψ) (γ : FunctSpace G K 𝔊) :
    (rightMulCLM hm1 hm2 γ : H → K) = vecMulMat (γ : G → K) Ψ := by rfl

/-- The row matrix of `rightMulCLM hm1 hm2` recovers `Ψ` when `𝔊 ≤ Filter.cofinite`. -/
theorem rightMatrixOfMap_rightMulCLM {G H K : Type*} [InvolutiveStar G] [Ring K]
    {𝔊 : Filter G} {ℌ : Filter H} (h𝔊 : 𝔊 ≤ Filter.cofinite) {Ψ : Matrix G H K}
    (hm1 : SatisfiesM1Right 𝔊 ℌ Ψ) (hm2 : SatisfiesM2Right 𝔊 ℌ Ψ) :
    rightMatrixOfMap h𝔊 (rightMulCLM hm1 hm2) = Ψ := by
  ext g h
  rw [rightMatrixOfMap_apply, rightMulCLM_apply, vecMulMat_apply, finsum_eq_single _ g]
  · rw [rowDeltaFunct_apply_self, one_mul]
  · intro x hx
    rw [rowDeltaFunct_apply_ne h𝔊 (fun heq ↦ hx (star_injective heq)), zero_mul]

private theorem row_term_eq {G K : Type*} [Ring K] {𝔊 : Filter G} (h𝔊 : 𝔊 ≤ Filter.cofinite)
    (γ : FunctSpace G K 𝔊) (g : G) :
    ((γ g • rowDeltaFunct h𝔊 g : FunctSpace G K 𝔊) : G → K) = γ g • rowDelta (K := K) g := by
  ext x; simp [FunctSpace.smul_apply, rowDeltaFunct_apply]

private theorem row_funct_term_eq {G K : Type*} [Ring K] {𝔊 : Filter G}
    (h𝔊 : 𝔊 ≤ Filter.cofinite) (γ : FunctSpace G K 𝔊) (g : G) :
    (⟨γ g • rowDelta (K := K) g, (row_filterHasSum γ).zeroSet_mem_term g⟩ :
        FunctSpace G K 𝔊) =
      γ g • rowDeltaFunct h𝔊 g := by
  ext x; simp [FunctSpace.smul_apply, rowDeltaFunct_apply]

private theorem map_row_term_apply {G H K : Type*} [InvolutiveStar G] [Ring K] {𝔊 : Filter G}
    {ℌ : Filter H} (h𝔊 : 𝔊 ≤ Filter.cofinite)
    (ψ : FunctSpace G K 𝔊 →ₗ[K] FunctSpace H K ℌ) (γ : FunctSpace G K 𝔊) (g : G) (h : H) :
    ψ (γ g • rowDeltaFunct h𝔊 g) h = γ g * rightMatrixOfMap h𝔊 ψ (Star.star g) h := by
  rw [ψ.map_smul, FunctSpace.smul_apply, rightMatrixOfMap_apply_star]

/-- Dual `Lemma \ref{lin}` (`𝔊`-linear left case): any `𝔊`-linear left `K`-linear map
`ψ : K{𝔊} →ₗ[K] K{ℌ}` acts as right multiplication by `rightMatrixOfMap h𝔊 ψ`. -/
theorem vecMulMat_of_isFilterLinearLeft {G H K : Type*} [InvolutiveStar G] [Ring K]
    {𝔊 : Filter G} {ℌ : Filter H} (h𝔊 : 𝔊 ≤ Filter.cofinite)
    {ψ : FunctSpace G K 𝔊 →ₗ[K] FunctSpace H K ℌ} (hψ : IsFilterLinearLeft 𝔊 ℌ ψ)
    (γ : FunctSpace G K 𝔊) :
    VecMulMatDefined (γ : G → K) (rightMatrixOfMap h𝔊 ψ) ∧
      (ψ γ : H → K) = vecMulMat (γ : G → K) (rightMatrixOfMap h𝔊 ψ) := by
  have hrow : FilterHasSum 𝔊
      (fun g ↦ ((γ g • rowDeltaFunct h𝔊 g : FunctSpace G K 𝔊) : G → K)) (γ : G → K) := by
    simpa only [row_term_eq h𝔊 γ] using row_filterHasSum γ
  have hsum := filterHasSum_iff.mp
    ((isFilterLinearLeft_iff ψ).mp hψ (fun g ↦ γ g • rowDeltaFunct h𝔊 g) γ hrow)
  rw [vecMulMatDefined_iff]; refine ⟨fun h ↦ ?_, funext fun h ↦ ?_⟩
  · have hcomp : (fun g : G ↦ γ (Star.star g) * rightMatrixOfMap h𝔊 ψ g h) =
        (fun g : G ↦ ψ (γ g • rowDeltaFunct h𝔊 g) h) ∘ Equiv.Perm.star := by
      ext g; dsimp; rw [Equiv.Perm.star_apply, map_row_term_apply, star_star]
    rw [hcomp, Function.support_comp_eq_preimage]
    exact (hsum.1 h).1.preimage Equiv.Perm.star.injective.injOn
  · rw [vecMulMat_apply, (hsum.1 h).2]
    refine (finsum_congr fun g ↦ ?_).trans (finsum_comp_equiv (Equiv.Perm.star : G ≃ G)
      (f := fun g ↦ γ (Star.star g) * rightMatrixOfMap h𝔊 ψ g h))
    rw [Equiv.Perm.star_apply, star_star, map_row_term_apply]

/-- Dual `Lemma \ref{lin}` (continuous left case): any continuous left `K`-linear map
`ψ : K{𝔊} →ₗ[K] K{ℌ}` over discrete `K` acts as right multiplication by
`rightMatrixOfMap h𝔊 ψ`. -/
theorem vecMulMat_of_continuous {G H K : Type*} [InvolutiveStar G] [Ring K] [TopologicalSpace K]
    [DiscreteTopology K] {𝔊 : Filter G} {ℌ : Filter H} (h𝔊 : 𝔊 ≤ Filter.cofinite)
    {ψ : FunctSpace G K 𝔊 →ₗ[K] FunctSpace H K ℌ} (hψ : Continuous ψ)
    (γ : FunctSpace G K 𝔊) :
    VecMulMatDefined (γ : G → K) (rightMatrixOfMap h𝔊 ψ) ∧
      (ψ γ : H → K) = vecMulMat (γ : G → K) (rightMatrixOfMap h𝔊 ψ) := by
  have hrow : HasSum (fun g : G ↦ γ g • rowDeltaFunct h𝔊 g) γ := by
    simpa only [row_funct_term_eq h𝔊 γ] using row_hasSum_functSpace γ
  have hmap := hrow.map ψ.toAddMonoidHom hψ
  let ev (h : H) : FunctSpace H K ℌ →+ K :=
    { toFun := fun f ↦ f h, map_zero' := by rfl, map_add' := fun _ _ ↦ by rfl }
  have hev (h : H) := hmap.map (ev h) (continuous_eval_functSpace h)
  rw [vecMulMatDefined_iff]; refine ⟨fun h ↦ ?_, funext fun h ↦ ?_⟩
  · have hcomp : (fun g : G ↦ γ (Star.star g) * rightMatrixOfMap h𝔊 ψ g h) =
        (ev h ∘ fun g : G ↦ ψ (γ g • rowDeltaFunct h𝔊 g)) ∘ Equiv.Perm.star := by
      ext g; dsimp [ev]; rw [Equiv.Perm.star_apply, map_row_term_apply, star_star]
    rw [hcomp, Function.support_comp_eq_preimage]
    exact (hev h).summable.hasFiniteSupport_of_discreteTopology.preimage
      Equiv.Perm.star.injective.injOn
  · have hev_eq : (ψ γ) h = (ev h) (ψ.toAddMonoidHom γ) := rfl
    rw [vecMulMat_apply, hev_eq, (hev h).tsum_eq.symm.trans
      (tsum_eq_finsum (hev h).summable.hasFiniteSupport_of_discreteTopology)]
    refine (finsum_congr fun g ↦ ?_).trans (finsum_comp_equiv (Equiv.Perm.star : G ≃ G)
      (f := fun g ↦ γ (Star.star g) * rightMatrixOfMap h𝔊 ψ g h))
    dsimp [ev]; rw [Equiv.Perm.star_apply, star_star, map_row_term_apply]

private theorem iInter_star_compl_matRow {G H K : Type*} [InvolutiveStar G] [Zero K]
    (Ψ : Matrix G H K) (A : Set G) :
    (⋂ s ∈ (Star.star '' A)ᶜ, zeroSet (matRow Ψ s)) =
      (⋂ s ∈ Aᶜ, zeroSet (matRow Ψ (Star.star s))) := by
  ext h; simp only [Set.mem_iInter, Set.mem_compl_iff, mem_zeroSet_iff, matRow_apply]
  refine ⟨fun h1 s hs ↦ h1 (Star.star s) fun ⟨a, haA, has⟩ ↦ hs (star_injective has ▸ haA),
    fun h2 s hs ↦ ?_⟩
  have hss : Star.star s ∉ A := fun ha ↦ hs ⟨Star.star s, ha, star_star s⟩
  simpa only [star_star] using h2 (Star.star s) hss

private theorem mem_dekFilter_zeroSet_right_iff {G H K : Type*} [InvolutiveStar G] [Zero K]
    (𝔊 : Filter G) (ℌ : Filter H) (Ψ : Matrix G H K) :
    zeroSet (Function.uncurry Ψ) ∈ dekFilter (filterAdjoint 𝔊) ℌ ↔
      SatisfiesM1Right 𝔊 ℌ Ψ ∧
        ∀ A ∈ filterPerp (filterPerp 𝔊),
          (⋂ s ∈ Aᶜ, zeroSet (matRow Ψ (Star.star s))) ∈ ℌ := by
  rw [mem_dekFilter_iff_iInter]; simp only [sliceLeft_zeroSet_matrix, sliceRight_zeroSet_matrix]
  refine and_congr Iff.rfl ⟨fun h A hA ↦ ?_, fun h A' hA' ↦ ?_⟩
  · have hA' : Star.star '' A ∈ filterPerp (filterAdjoint 𝔊) := by
      rw [filterAdjoint_apply, ← filterStar_filterPerp, mem_filterStar_iff]
      simpa only [Set.image_image, star_star, Set.image_id'] using hA
    simpa only [iInter_star_compl_matRow] using h (Star.star '' A) hA'
  · rw [filterAdjoint_apply, ← filterStar_filterPerp, mem_filterStar_iff] at hA'
    have himg : Star.star '' (Star.star '' A') = A' := by ext g; simp
    rw [← himg, iInter_star_compl_matRow]; exact h (Star.star '' A') hA'

/-- Dual `Lemma \ref{prop:MM}` (forward implication): `𝒵(Ψ) ∈ ⟨𝔊⊥*, ℌ⟩` implies
`SatisfiesM1Right 𝔊 ℌ Ψ ∧ SatisfiesM2Right 𝔊 ℌ Ψ`. -/
theorem satisfiesM1Right_and_m2Right_of_mem_dekFilter {G H K : Type*} [InvolutiveStar G] [Zero K]
    {𝔊 : Filter G} {ℌ : Filter H} {Ψ : Matrix G H K}
    (hΨ : zeroSet (Function.uncurry Ψ) ∈ dekFilter (filterAdjoint 𝔊) ℌ) :
    SatisfiesM1Right 𝔊 ℌ Ψ ∧ SatisfiesM2Right 𝔊 ℌ Ψ := by
  rcases (mem_dekFilter_zeroSet_right_iff 𝔊 ℌ Ψ).mp hΨ with ⟨hm1, hm2'⟩
  exact ⟨hm1, fun A hA ↦ hm2' A (filterPerp_filterPerp_le 𝔊 hA)⟩

/-- Dual `Lemma \ref{prop:MM}` (equivalence under `IsBalanced 𝔊`): when `𝔊` is balanced,
`𝒵(Ψ) ∈ ⟨𝔊⊥*, ℌ⟩` iff `Ψ` satisfies `SatisfiesM1Right` and `SatisfiesM2Right`. -/
theorem mem_dekFilter_iff_satisfiesM1Right_and_m2Right_of_isBalanced_left {G H K : Type*}
    [InvolutiveStar G] [Zero K] {𝔊 : Filter G} {ℌ : Filter H} (h𝔊 : IsBalanced 𝔊)
    (Ψ : Matrix G H K) :
    zeroSet (Function.uncurry Ψ) ∈ dekFilter (filterAdjoint 𝔊) ℌ ↔
      SatisfiesM1Right 𝔊 ℌ Ψ ∧ SatisfiesM2Right 𝔊 ℌ Ψ := by
  rw [mem_dekFilter_zeroSet_right_iff, isBalanced_iff.mp h𝔊]; rfl

/-- Predicate asserting that right multiplication by `Ψ : Matrix G H K` defines a continuous
left `K`-linear map `FunctSpace G K 𝔊 →L[K] FunctSpace H K ℌ`. -/
def IsRightMulContinuous {G H K : Type*} [Star G] [Ring K]
    (𝔊 : Filter G) (ℌ : Filter H) (Ψ : Matrix G H K) : Prop :=
  ∃ ψ : FunctSpace G K 𝔊 →L[K] FunctSpace H K ℌ,
    ∀ γ : FunctSpace G K 𝔊,
      VecMulMatDefined (γ : G → K) Ψ ∧ (ψ γ : H → K) = vecMulMat (γ : G → K) Ψ

theorem isRightMulContinuous_def {G H K : Type*} [Star G] [Ring K] :
    (IsRightMulContinuous : Filter G → Filter H → Matrix G H K → Prop) = fun 𝔊 ℌ Ψ ↦
      ∃ ψ : FunctSpace G K 𝔊 →L[K] FunctSpace H K ℌ,
        ∀ γ : FunctSpace G K 𝔊,
          VecMulMatDefined (γ : G → K) Ψ ∧ (ψ γ : H → K) = vecMulMat (γ : G → K) Ψ := by rfl

@[simp] theorem isRightMulContinuous_iff {G H K : Type*} [Star G] [Ring K] {𝔊 : Filter G}
    {ℌ : Filter H} {Ψ : Matrix G H K} :
    IsRightMulContinuous 𝔊 ℌ Ψ ↔
      ∃ ψ : FunctSpace G K 𝔊 →L[K] FunctSpace H K ℌ,
        ∀ γ : FunctSpace G K 𝔊,
          VecMulMatDefined (γ : G → K) Ψ ∧ (ψ γ : H → K) = vecMulMat (γ : G → K) Ψ :=
  Iff.rfl

/-- `Remark \ref{rem}`: for balanced filters `𝔊` and `ℌ`, right multiplication by `Ψ` defines a
continuous left `K`-linear map `K{𝔊} →L[K] K{ℌ}` iff `𝒵(Ψ) ∈ ⟨𝔊⊥*, ℌ⟩`. -/
theorem isRightMulContinuous_iff_mem_dekFilter {G H K : Type*} [InvolutiveStar G] [Ring K]
    {𝔊 : Filter G} {ℌ : Filter H} (h𝔊 : IsBalanced 𝔊) (hℌ : IsBalanced ℌ)
    (Ψ : Matrix G H K) :
    IsRightMulContinuous 𝔊 ℌ Ψ ↔
      zeroSet (Function.uncurry Ψ) ∈ dekFilter (filterAdjoint 𝔊) ℌ := by
  constructor
  · rintro ⟨ψ, hψ⟩
    rw [mem_dekFilter_iff_satisfiesM1Right_and_m2Right_of_isBalanced_left h𝔊]
    refine ⟨fun B hB ↦ ?_, fun A hA ↦ ?_⟩
    · have h0 : ψ ⁻¹' (uSubspace (K := K) (𝔊 := ℌ) B : Set (FunctSpace H K ℌ)) ∈
          𝓝 (0 : FunctSpace G K 𝔊) :=
        ψ.continuous.continuousAt.preimage_mem_nhds
          (by rw [map_zero]; exact mem_nhds_zero_functSpace_iff.mpr ⟨B, hB, Set.Subset.rfl⟩)
      rcases mem_nhds_zero_functSpace_iff.mp h0 with ⟨A, hA, hsub⟩
      have hA_adj : Star.star '' A ∈ filterAdjoint 𝔊 := by
        rw [filterAdjoint_apply, mem_filterStar_iff]
        simpa only [Set.image_image, star_star, Set.image_id'] using hA
      refine Filter.mem_of_superset hA_adj ?_
      rintro _ ⟨g, hgA, rfl⟩
      refine Set.mem_iInter₂.mpr fun t ht ↦ mem_zeroSet_iff.mpr ?_
      have hr : rowDeltaFunct (K := K) h𝔊.le_cofinite g ∈ uSubspace A :=
        mem_uSubspace_iff.mpr fun x hx ↦ mem_zeroSet_iff.mpr
          (rowDeltaFunct_apply_ne h𝔊.le_cofinite fun (heq : x = g) ↦ hx (heq ▸ hgA))
      have hψr := mem_zeroSet_iff.mp (mem_uSubspace_iff.mp (hsub hr) ht)
      rw [show (ψ (rowDeltaFunct h𝔊.le_cofinite g) : H → K) t =
          matRow Ψ (Star.star g) t from by
        rw [congrFun (hψ (rowDeltaFunct h𝔊.le_cofinite g)).2 t, vecMulMat_rowDeltaFunct]] at hψr
      simpa only [matRow_apply, matCol_apply] using hψr
    · have hrow : HasSum (fun s : ↥(Aᶜ) ↦ (rowDeltaFunct (K := K) h𝔊.le_cofinite s.1))
          (extendByZeroPiOfMem hA (fun _ ↦ 1)) := by
        simpa only [one_smul] using
          rowDeltaFunct_hasSum_functSpace_compl h𝔊.le_cofinite hA (fun _ ↦ (1 : K))
      have hsum := hasSum_functSpace_implies_filterHasSum hℌ
        (hrow.map ψ.toAddMonoidHom ψ.continuous)
      change FilterHasSum ℌ
        (fun s : ↥(Aᶜ) ↦ (ψ (rowDeltaFunct h𝔊.le_cofinite s.1) : H → K))
        (ψ (extendByZeroPiOfMem hA (fun _ ↦ 1)) : H → K) at hsum
      refine Filter.mem_of_superset (filterHasSum_iff.mp hsum).2 fun h hh ↦
        Set.mem_iInter₂.mpr fun s hs ↦ ?_
      have hψs := Set.mem_iInter.mp hh ⟨s, hs⟩
      have heq : (ψ (rowDeltaFunct h𝔊.le_cofinite s) : H → K) = matRow Ψ (Star.star s) := by
        rw [(hψ (rowDeltaFunct h𝔊.le_cofinite s)).2, vecMulMat_rowDeltaFunct]
      rwa [← heq]
  · intro hΨ
    rcases satisfiesM1Right_and_m2Right_of_mem_dekFilter hΨ with ⟨hm1, hm2⟩
    exact ⟨rightMulCLM hm1 hm2,
      fun γ ↦ ⟨vecMulMatDefined_of_satisfiesM1Right hm1 γ, coe_rightMulCLM hm1 hm2 γ⟩⟩

/-- Final sentence of `Remark \ref{rem}`: the matrix of any continuous left `K`-linear map
`ψ : K{𝔊} →L[K] K{ℌ}` belongs to `⟨𝔊⊥*, ℌ⟩`. -/
theorem rightMatrixOfMap_mem_dekFilter_of_continuous {G H K : Type*} [InvolutiveStar G] [Ring K]
    [TopologicalSpace K] [DiscreteTopology K] {𝔊 : Filter G} {ℌ : Filter H}
    (h𝔊 : IsBalanced 𝔊) (hℌ : IsBalanced ℌ) (ψ : FunctSpace G K 𝔊 →L[K] FunctSpace H K ℌ) :
    zeroSet (Function.uncurry (rightMatrixOfMap h𝔊.le_cofinite ψ)) ∈
      dekFilter (filterAdjoint 𝔊) ℌ :=
  (isRightMulContinuous_iff_mem_dekFilter h𝔊 hℌ _).mp
    ⟨ψ, fun γ ↦ vecMulMat_of_continuous h𝔊.le_cofinite ψ.continuous γ⟩

/-- Any continuous left `K`-linear map `ψ : K{𝔊} →L[K] K{ℌ}` equals `rightMulCLM hm1 hm2`
for its matrix `rightMatrixOfMap h𝔊 ψ`. -/
theorem continuousLinearMap_eq_rightMulCLM {G H K : Type*} [InvolutiveStar G] [Ring K]
    [TopologicalSpace K] [DiscreteTopology K] {𝔊 : Filter G} {ℌ : Filter H}
    (h𝔊 : 𝔊 ≤ Filter.cofinite) (ψ : FunctSpace G K 𝔊 →L[K] FunctSpace H K ℌ)
    (hm1 : SatisfiesM1Right 𝔊 ℌ (rightMatrixOfMap h𝔊 ψ))
    (hm2 : SatisfiesM2Right 𝔊 ℌ (rightMatrixOfMap h𝔊 ψ)) :
    ψ = rightMulCLM hm1 hm2 := by
  ext γ h
  rw [rightMulCLM_apply]
  exact congrFun (vecMulMat_of_continuous h𝔊 ψ.continuous γ).2 h

end RightMultiplication

end Papers.arxiv_1907_00404

end
