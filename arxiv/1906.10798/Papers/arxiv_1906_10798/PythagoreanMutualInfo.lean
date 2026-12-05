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
public import Papers.arxiv_1906_10798.QuantumChannels
public import Papers.arxiv_1906_10798.RelativeEntropyTools
public import TauCeti.Analysis.Matrix.Entropy

import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Multipartite Pythagorean Identity, Variational Mutual Information, and Local Observables

This module formalizes the multipartite relative-entropy Pythagorean identity, variational mutual
information optimality, and local observable factorization from Szilárd Szalay, *"k-stretchability
of entanglement, and the duality of k-separability and k-producibility"* (*Quantum* 3, 204 (2019);
`arXiv:1906.10798`,
Section 2.2).

## Main declarations

- `relativeEntropy_partitionTensor_eq`: Pythagorean identity
  `D(ρ ‖ ⨂_{X∈ξ} σ_X) = D(ρ ‖ ⨂_{X∈ξ} ρ_X) + ∑_{X∈ξ} D(ρ_X ‖ σ_X)`.
- `relativeEntropy_partitionTensor_marginals`, `isLeast_relativeEntropy_uncorr`: exact
  marginal formula `∑_{X∈ξ} S(ρ_X) - S(ρ)` and variational optimality over `ξ`-uncorrelated
  states (Eq. (5a)).
- `eq_partitionTensor_marginals_iff_exists`, `sum_vonNeumannEntropy_marginal_sub_eq_zero_iff`:
  nonnegativity and vanishing characterization of `ξ`-mutual information.
- `xiLocalObservableExpectation_eq_prod_iff`: expectation values of all `ξ`-local observables
  factorize if and only if `ρ` is `ξ`-uncorrelated (`partitionTensor` of its marginals).

## Source correspondence

- `dualPP.tex` (*Quantum* 3, 204 (2019), accepted 2019-11-05; `arXiv:1906.10798`):
  - Section 2.2: local observable factorization, Eq. (5a).

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1906_10798

open Filter Matrix Topology
open scoped BigOperators ComplexOrder Kronecker MatrixOrder

section Pythagorean

private lemma trace_submatrix_equiv {m n : Type*} [Fintype m] [Fintype n]
    (f : n ≃ m) (X : Matrix m m ℂ) : (X.submatrix f f).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, submatrix_apply]
  exact Equiv.sum_comp f fun i => X i i

private lemma posSemidef_mul_eq_zero_of_trace_mul_eq_zero {m : Type*} [Fintype m]
    {A B : Matrix m m ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) (htr : (A * B).trace = 0) :
    A * B = 0 := by
  classical
  let S := CFC.sqrt A
  let T := CFC.sqrt B
  have hS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hT : T * T = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  have hSh : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hTh : T.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  have hM0 : S * T = 0 := trace_mul_conjTranspose_self_eq_zero_iff.mp <| by
    rw [conjTranspose_mul, hTh.eq, hSh.eq, ← Matrix.mul_assoc, Matrix.mul_assoc S T T,
      trace_mul_cycle, hS, hT, htr]
  rw [← hS, ← hT, Matrix.mul_assoc, ← Matrix.mul_assoc S T T, hM0,
    Matrix.zero_mul, Matrix.mul_zero]

private lemma subsystemLift_eq_piKronecker_update {ι R : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ j, DecidableEq (β j)] [CommMonoidWithZero R] (i : ι)
    (A : Matrix (β i) (β i) R) :
    Matrix.subsystemLift i A =
      Matrix.piKronecker (Function.update (fun j => (1 : Matrix (β j) (β j) R)) i A) := by
  ext σ τ
  rw [Matrix.subsystemLift_apply, Matrix.piKronecker_apply,
    Fintype.prod_eq_mul_prod_subtype_ne _ i, Function.update_self]
  split_ifs with h
  · rw [Finset.prod_eq_one fun j _ => by simp [Function.update_of_ne j.2, h j.1 j.2], mul_one]
  · push Not at h
    obtain ⟨j, hj, hne⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ (⟨j, hj⟩ : {k : ι // k ≠ i}))
      (by simp [Function.update_of_ne hj, hne]), mul_zero]

private lemma coe_finset_sum_ereal {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma subsystemMarginal_eq_marginal_reindex {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (ξ : Finpartition (Finset.univ : Finset L))
    (ρ : H_L α) (X : ξ.parts) :
    subsystemMarginal α X.1 ρ =
      Matrix.marginal X (ρ.submatrix (partitionPiEquiv α ξ).symm (partitionPiEquiv α ξ).symm) := by
  ext a b
  rw [subsystemMarginal_apply, Matrix.marginal_apply]
  let e : (∀ j : {j : L // j ∉ X.1}, α j.1) ≃
      (∀ Y : {Y : ξ.parts // Y ≠ X}, ∀ i : Y.1.1, α i.1) :=
    { toFun := fun τ Y i =>
        τ ⟨i.1, fun hiX => Y.2 (Subtype.ext (ξ.eq_of_mem_parts Y.1.2 X.2 i.2 hiX))⟩
      invFun := fun η j =>
        have hjX : (⟨ξ.part j.1, ξ.part_mem.2 (Finset.mem_univ j.1)⟩ : ξ.parts) ≠ X :=
          fun heq => j.2 (by
            have hmem := ξ.mem_part_self.2 (Finset.mem_univ j.1)
            have heq' : ξ.part j.1 = X.1 := congrArg Subtype.val heq
            rwa [heq'] at hmem)
        η ⟨⟨ξ.part j.1, ξ.part_mem.2 (Finset.mem_univ j.1)⟩, hjX⟩
          ⟨j.1, ξ.mem_part_self.2 (Finset.mem_univ j.1)⟩
      left_inv := fun _ => funext fun ⟨_, _⟩ => rfl
      right_inv := fun η => funext fun Y => funext fun i => by
        obtain ⟨⟨B, hB⟩, _⟩ := Y
        obtain ⟨x, hx⟩ := i
        have hpart : ξ.part x = B := ξ.part_eq_of_mem hB hx
        subst hpart
        rfl }
  refine Fintype.sum_equiv e _ _ fun τ => ?_
  have hfst :
      (partitionPiEquiv α ξ).symm
          ((Matrix.piSplitRight X fun Y : ξ.parts => ∀ i : Y.1, α i.1).symm (e τ, a)) =
        (subsystemSplit α X.1).symm (a, τ) := by
    ext i
    by_cases hi : i ∈ X.1
    · rw [subsystemSplit_symm_apply_mem α X.1 a τ hi, partitionPiEquiv_symm_apply]
      have hpart : (⟨ξ.part i, ξ.part_mem.2 (Finset.mem_univ i)⟩ : ξ.parts) = X :=
        Subtype.ext (ξ.part_eq_of_mem X.2 hi)
      have hsub_eq :
          ∀ {Y : ξ.parts} (hYX : Y = X) (hy : i ∈ Y.1),
            (Matrix.piSplitRight X fun Z : ξ.parts => ∀ k : Z.1, α k.1).symm (e τ, a) Y ⟨i, hy⟩ =
              a ⟨i, hi⟩ := by
        intro Y hYX hy
        subst hYX
        rw [Matrix.piSplitRight_symm_apply_self]
      exact hsub_eq hpart _
    · rw [subsystemSplit_symm_apply_notMem α X.1 a τ hi, partitionPiEquiv_symm_apply]
      have hne : (⟨ξ.part i, ξ.part_mem.2 (Finset.mem_univ i)⟩ : ξ.parts) ≠ X :=
        fun heq => hi (by
          have hmem := ξ.mem_part_self.2 (Finset.mem_univ i)
          have heq' : ξ.part i = X.1 := congrArg Subtype.val heq
          rwa [heq'] at hmem)
      rw [Matrix.piSplitRight_symm_apply_ne hne]
      rfl
  have hsnd :
      (partitionPiEquiv α ξ).symm
          ((Matrix.piSplitRight X fun Y : ξ.parts => ∀ i : Y.1, α i.1).symm (e τ, b)) =
        (subsystemSplit α X.1).symm (b, τ) := by
    ext i
    by_cases hi : i ∈ X.1
    · rw [subsystemSplit_symm_apply_mem α X.1 b τ hi, partitionPiEquiv_symm_apply]
      have hpart : (⟨ξ.part i, ξ.part_mem.2 (Finset.mem_univ i)⟩ : ξ.parts) = X :=
        Subtype.ext (ξ.part_eq_of_mem X.2 hi)
      have hsub_eq :
          ∀ {Y : ξ.parts} (hYX : Y = X) (hy : i ∈ Y.1),
            (Matrix.piSplitRight X fun Z : ξ.parts => ∀ k : Z.1, α k.1).symm (e τ, b) Y ⟨i, hy⟩ =
              b ⟨i, hi⟩ := by
        intro Y hYX hy
        subst hYX
        rw [Matrix.piSplitRight_symm_apply_self]
      exact hsub_eq hpart _
    · rw [subsystemSplit_symm_apply_notMem α X.1 b τ hi, partitionPiEquiv_symm_apply]
      have hne : (⟨ξ.part i, ξ.part_mem.2 (Finset.mem_univ i)⟩ : ξ.parts) ≠ X :=
        fun heq => hi (by
          have hmem := ξ.mem_part_self.2 (Finset.mem_univ i)
          have heq' : ξ.part i = X.1 := congrArg Subtype.val heq
          rwa [heq'] at hmem)
      rw [Matrix.piSplitRight_symm_apply_ne hne]
      rfl
  rw [submatrix_apply, hfst, hsnd]

private lemma ker_le_piKronecker_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ i, Fintype (β i)]
    {Γ : Matrix (∀ i, β i) (∀ i, β i) ℂ} (hΓ : Γ.PosSemidef)
    {σs : ∀ i, Matrix (β i) (β i) ℂ} (hσs : ∀ i, (σs i).IsDensityMatrix) :
    LinearMap.ker (Matrix.piKronecker σs).mulVecLin ≤ LinearMap.ker Γ.mulVecLin ↔
      ∀ i, LinearMap.ker (σs i).mulVecLin ≤ LinearMap.ker (Matrix.marginal i Γ).mulVecLin := by
  classical
  have hiso_σ (i : ι) := (hσs i).posSemidef
  let W : ∀ i, Matrix (β i) (Matrix.SupportIdx (hiso_σ i)) ℂ :=
    fun i => Matrix.supportIsometry (hiso_σ i)
  have hW_iso (i : ι) : (W i)ᴴ * W i = 1 :=
    Matrix.conjTranspose_mul_supportIsometry (hiso_σ i)
  have hQ_σ (i : ι) : (1 - W i * (W i)ᴴ) * σs i = 0 :=
    Matrix.one_sub_supportIsometry_mul_conjTranspose_mul (hiso_σ i)
  have hQ_σ' (i : ι) : σs i * (1 - W i * (W i)ᴴ) = 0 := by
    have hHerm : ((1 : Matrix (β i) (β i) ℂ) - W i * (W i)ᴴ).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
        conjTranspose_conjTranspose]
    have hadj := congrArg conjTranspose (hQ_σ i)
    rwa [conjTranspose_mul, conjTranspose_zero, hHerm.eq, (hσs i).isHermitian.eq] at hadj
  have hP_proj (i : ι) : ((1 : Matrix (β i) (β i) ℂ) - W i * (W i)ᴴ) * (W i * (W i)ᴴ) = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (W i)ᴴ,
      hW_iso i, Matrix.one_mul, sub_self]
  have hP_proj' (i : ι) :
      ((1 : Matrix (β i) (β i) ℂ) - W i * (W i)ᴴ) *
        ((1 : Matrix (β i) (β i) ℂ) - W i * (W i)ᴴ) =
        1 - W i * (W i)ᴴ := by
    rw [Matrix.mul_sub, Matrix.mul_one, hP_proj i, sub_zero]
  have hker_step (i : ι) :
      LinearMap.ker (σs i).mulVecLin ≤ LinearMap.ker (Matrix.marginal i Γ).mulVecLin ↔
        (1 - W i * (W i)ᴴ) * Matrix.marginal i Γ = 0 := by
    constructor
    · intro hki
      have hvec (v : β i → ℂ) :
          (Matrix.marginal i Γ) *ᵥ ((1 - W i * (W i)ᴴ) *ᵥ v) = 0 := by
        refine hki ?_
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hQ_σ' i,
          Matrix.zero_mulVec]
      have hcol : Matrix.marginal i Γ * (1 - W i * (W i)ᴴ) = 0 := by
        ext r c
        have hr := congrFun (hvec (Pi.single c 1)) r
        simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply] using hr
      have hHerm : ((1 : Matrix (β i) (β i) ℂ) - W i * (W i)ᴴ).IsHermitian := by
        rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
          conjTranspose_conjTranspose]
      have hadj := congrArg conjTranspose hcol
      rwa [conjTranspose_mul, conjTranspose_zero, hHerm.eq, hΓ.marginal.isHermitian.eq] at hadj
    · intro hmul v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
      have hv_proj : (W i)ᴴ *ᵥ v = 0 := by
        have h1 : (W i * Matrix.supportState (hiso_σ i) * (W i)ᴴ) *ᵥ v = 0 := by
          rwa [Matrix.supportIsometry_conj_supportState]
        have h2 : Matrix.supportState (hiso_σ i) *ᵥ ((W i)ᴴ *ᵥ v) = 0 := by
          calc Matrix.supportState (hiso_σ i) *ᵥ ((W i)ᴴ *ᵥ v)
              = (Matrix.supportState (hiso_σ i) * (W i)ᴴ) *ᵥ v := by
                  rw [Matrix.mulVec_mulVec]
            _ = (((W i)ᴴ * W i) * Matrix.supportState (hiso_σ i) * (W i)ᴴ) *ᵥ v := by
                  rw [hW_iso i, Matrix.one_mul]
            _ = ((W i)ᴴ * (W i * Matrix.supportState (hiso_σ i) * (W i)ᴴ)) *ᵥ v := by
                  simp only [Matrix.mul_assoc]
            _ = (W i)ᴴ *ᵥ ((W i * Matrix.supportState (hiso_σ i) * (W i)ᴴ) *ᵥ v) := by
                  rw [Matrix.mulVec_mulVec]
            _ = 0 := by rw [h1, Matrix.mulVec_zero]
        exact (Matrix.posDef_supportState (hiso_σ i)).mulVec_injective
          (by simpa [Matrix.mulVec_zero] using h2)
      have hv_split : v = (1 - W i * (W i)ᴴ) *ᵥ v := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hv_proj,
          Matrix.mulVec_zero, sub_zero]
      rw [hv_split, Matrix.mulVec_mulVec]
      have hmul' : Matrix.marginal i Γ * (1 - W i * (W i)ᴴ) = 0 := by
        have hHerm : ((1 : Matrix (β i) (β i) ℂ) - W i * (W i)ᴴ).IsHermitian := by
          rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
            conjTranspose_conjTranspose]
        have hadj := congrArg conjTranspose hmul
        rwa [conjTranspose_mul, conjTranspose_zero, hHerm.eq,
          hΓ.marginal.isHermitian.eq] at hadj
      rw [hmul', Matrix.zero_mulVec]
  have hsupp_all :
      (∀ i, LinearMap.ker (σs i).mulVecLin ≤ LinearMap.ker (Matrix.marginal i Γ).mulVecLin) ↔
        Matrix.piIsometry W * (Matrix.piIsometry W)ᴴ * Γ = Γ := by
    have heq_sub (i : ι) :
        Matrix.subsystemLift i (1 - W i * (W i)ᴴ) * Γ = 0 ↔
          (1 - W i * (W i)ᴴ) * Matrix.marginal i Γ = 0 := by
      constructor
      · intro hlift
        have htr : ((1 - W i * (W i)ᴴ) * Matrix.marginal i Γ).trace = 0 := by
          rw [Matrix.trace_mul_marginal, hlift, Matrix.trace_zero]
        have h1 : (1 - W i * (W i)ᴴ).PosSemidef :=
          Matrix.posSemidef_one_sub_supportIsometry_mul_conjTranspose (hiso_σ i)
        exact posSemidef_mul_eq_zero_of_trace_mul_eq_zero h1 hΓ.marginal htr
      · intro hmarg_eq
        have h1 : (Matrix.subsystemLift i (1 - W i * (W i)ᴴ)).PosSemidef :=
          (Matrix.posSemidef_one_sub_supportIsometry_mul_conjTranspose (hiso_σ i)).subsystemLift i
        have htr : (Matrix.subsystemLift i (1 - W i * (W i)ᴴ) * Γ).trace = 0 := by
          rw [← Matrix.trace_mul_marginal, hmarg_eq, Matrix.trace_zero]
        exact posSemidef_mul_eq_zero_of_trace_mul_eq_zero h1 hΓ htr
    constructor
    · intro hki
      have hfix (i : ι) : Matrix.subsystemLift i (W i * (W i)ᴴ) * Γ = Γ := by
        have h0 := (heq_sub i).mpr ((hker_step i).mp (hki i))
        rw [Matrix.subsystemLift_sub, Matrix.subsystemLift_one, Matrix.sub_mul,
          Matrix.one_mul, sub_eq_zero] at h0
        exact h0.symm
      let piDiag (s : Finset ι) :=
        Matrix.piKronecker fun i => if i ∈ s then W i * (W i)ᴴ else 1
      have hdiag_fix (s : Finset ι) : piDiag s * Γ = Γ := by
        induction s using Finset.induction_on with
        | empty =>
          have h1 : piDiag ∅ = 1 := by simp [piDiag, Matrix.piKronecker_one]
          rw [h1, Matrix.one_mul]
        | @insert i s hi ih =>
          have hmul : piDiag (insert i s) = Matrix.subsystemLift i (W i * (W i)ᴴ) * piDiag s := by
            rw [subsystemLift_eq_piKronecker_update]
            dsimp only [piDiag]
            rw [Matrix.piKronecker_mul]
            congr 1
            funext j
            by_cases hji : j = i
            · subst hji; simp [hi]
            · simp [Finset.mem_insert, hji]
          rw [hmul, Matrix.mul_assoc, ih, hfix i]
      rw [Matrix.piIsometry_mul_conjTranspose_eq_piKronecker]
      simpa [piDiag] using hdiag_fix Finset.univ
    · intro hproj i
      rw [hker_step i]
      apply (heq_sub i).mp
      let Q := fun k => W k * (W k)ᴴ
      have hR_lift : Matrix.subsystemLift i (1 - Q i) *
          (Matrix.piIsometry W * (Matrix.piIsometry W)ᴴ) = 0 := by
        rw [Matrix.subsystemLift_sub, Matrix.subsystemLift_one, Matrix.sub_mul,
          Matrix.one_mul]
        have hmul_idem :
            Matrix.subsystemLift i (Q i) * (Matrix.piIsometry W * (Matrix.piIsometry W)ᴴ) =
              Matrix.piIsometry W * (Matrix.piIsometry W)ᴴ := by
          rw [subsystemLift_eq_piKronecker_update,
            Matrix.piIsometry_mul_conjTranspose_eq_piKronecker, Matrix.piKronecker_mul]
          congr 1
          funext j
          by_cases hji : j = i
          · subst hji
            simp only [Function.update_self, Q]
            calc (W j * (W j)ᴴ) * (W j * (W j)ᴴ)
                = W j * ((W j)ᴴ * W j) * (W j)ᴴ := by simp only [Matrix.mul_assoc]
              _ = W j * (W j)ᴴ := by rw [hW_iso j, Matrix.mul_one]
          · simp [Function.update_of_ne hji, Q]
        rw [hmul_idem, sub_self]
      calc Matrix.subsystemLift i (1 - Q i) * Γ
          = Matrix.subsystemLift i (1 - Q i) *
              (Matrix.piIsometry W * (Matrix.piIsometry W)ᴴ * Γ) := by rw [hproj]
        _ = (Matrix.subsystemLift i (1 - Q i) *
              (Matrix.piIsometry W * (Matrix.piIsometry W)ᴴ)) * Γ := by
            rw [← Matrix.mul_assoc]
        _ = 0 := by rw [hR_lift, Matrix.zero_mul]
  rw [hsupp_all]
  let P_σ := Matrix.piIsometry W
  have hP_iso : P_σᴴ * P_σ = 1 := Matrix.conjTranspose_mul_piIsometry_of_isometry W hW_iso
  let D_σ := Matrix.piKronecker (fun i => Matrix.supportState (hiso_σ i))
  have hD_pd : D_σ.PosDef :=
    Matrix.PosDef.piKronecker fun i => Matrix.posDef_supportState (hiso_σ i)
  have hσ_eq : P_σ * D_σ * P_σᴴ = Matrix.piKronecker σs := by
    have hD_iso : D_σ = Matrix.piIsometry (fun i => Matrix.supportState (hiso_σ i)) := by
      ext a b; simp [D_σ]
    change Matrix.piIsometry W * D_σ * (Matrix.piIsometry W)ᴴ = Matrix.piKronecker σs
    rw [hD_iso, Matrix.piIsometry_conjTranspose, Matrix.piIsometry_mul, Matrix.piIsometry_mul]
    ext a b
    simp only [Matrix.piIsometry_apply, Matrix.piKronecker_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [W]
  constructor
  · intro hker
    have h0 : (1 - P_σ * P_σᴴ) * Γ = 0 := by
      have hvec (v : (∀ i, β i) → ℂ) : Γ *ᵥ ((1 - P_σ * P_σᴴ) *ᵥ v) = 0 := by
        refine hker ?_
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← hσ_eq, Matrix.mulVec_mulVec]
        have hq : P_σ * D_σ * P_σᴴ * (1 - P_σ * P_σᴴ) = 0 := by
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc (P_σ * D_σ) P_σᴴ (P_σ * P_σᴴ),
            ← Matrix.mul_assoc P_σᴴ P_σ P_σᴴ, hP_iso, Matrix.one_mul, sub_self]
        rw [hq, Matrix.zero_mulVec]
      have hcol : Γ * (1 - P_σ * P_σᴴ) = 0 := by
        ext r c
        have hr := congrFun (hvec (Pi.single c 1)) r
        simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply] using hr
      have hHerm : ((1 : Matrix (∀ i, β i) (∀ i, β i) ℂ) - P_σ * P_σᴴ).IsHermitian := by
        rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
          conjTranspose_conjTranspose]
      have hadj := congrArg conjTranspose hcol
      rwa [conjTranspose_mul, conjTranspose_zero, hHerm.eq, hΓ.isHermitian.eq] at hadj
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h0
    exact h0.symm
  · intro hproj v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    rw [← hσ_eq] at hv
    have hv_proj : P_σᴴ *ᵥ v = 0 := by
      have h1 : D_σ *ᵥ (P_σᴴ *ᵥ v) = 0 := by
        calc D_σ *ᵥ (P_σᴴ *ᵥ v)
            = (D_σ * P_σᴴ) *ᵥ v := by rw [Matrix.mulVec_mulVec]
          _ = ((P_σᴴ * P_σ) * D_σ * P_σᴴ) *ᵥ v := by rw [hP_iso, Matrix.one_mul]
          _ = (P_σᴴ * (P_σ * D_σ * P_σᴴ)) *ᵥ v := by simp only [Matrix.mul_assoc]
          _ = P_σᴴ *ᵥ ((P_σ * D_σ * P_σᴴ) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hv, Matrix.mulVec_zero]
      exact hD_pd.mulVec_injective (by simpa [Matrix.mulVec_zero] using h1)
    have hΓ_adj : Γ * (P_σ * P_σᴴ) = Γ := by
      have hHerm : (P_σ * P_σᴴ).IsHermitian := by
        rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]
      have hadj := congrArg conjTranspose hproj
      rwa [conjTranspose_mul, hHerm.eq, hΓ.isHermitian.eq] at hadj
    rw [← hΓ_adj, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv_proj,
      Matrix.mulVec_zero, Matrix.mulVec_zero]

private lemma cfc_log_piKronecker_trace_eq_of_ker {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    {Γ : Matrix (∀ i, β i) (∀ i, β i) ℂ} (hΓ : Γ.PosSemidef)
    {σs : ∀ i, Matrix (β i) (β i) ℂ} (hσs : ∀ i, (σs i).IsDensityMatrix)
    (hker : ∀ i, LinearMap.ker (σs i).mulVecLin ≤ LinearMap.ker (Matrix.marginal i Γ).mulVecLin) :
    (Γ * cfc Real.log (Matrix.piKronecker σs)).trace =
      ∑ i : ι, (Matrix.marginal i Γ * cfc Real.log (σs i)).trace := by
  classical
  let hiso_σ (i : ι) := (hσs i).posSemidef
  let W : ∀ i, Matrix (β i) (Matrix.SupportIdx (hiso_σ i)) ℂ :=
    fun i => Matrix.supportIsometry (hiso_σ i)
  have hW_iso (i : ι) : (W i)ᴴ * W i = 1 :=
    Matrix.conjTranspose_mul_supportIsometry (hiso_σ i)
  have hQ_σ (i : ι) : (1 - W i * (W i)ᴴ) * σs i = 0 :=
    Matrix.one_sub_supportIsometry_mul_conjTranspose_mul (hiso_σ i)
  have hQ_σ' (i : ι) : σs i * (1 - W i * (W i)ᴴ) = 0 := by
    have hHerm : ((1 : Matrix (β i) (β i) ℂ) - W i * (W i)ᴴ).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
        conjTranspose_conjTranspose]
    have hadj := congrArg conjTranspose (hQ_σ i)
    rwa [conjTranspose_mul, conjTranspose_zero, hHerm.eq, (hσs i).isHermitian.eq] at hadj
  let P_σ := Matrix.piIsometry W
  have hP_iso : P_σᴴ * P_σ = 1 := Matrix.conjTranspose_mul_piIsometry_of_isometry W hW_iso
  let D_σ := Matrix.piKronecker (fun i => Matrix.supportState (hiso_σ i))
  have hσ_eq : P_σ * D_σ * P_σᴴ = Matrix.piKronecker σs := by
    have hD_iso : D_σ = Matrix.piIsometry (fun i => Matrix.supportState (hiso_σ i)) := by
      ext a b; simp [D_σ]
    change Matrix.piIsometry W * D_σ * (Matrix.piIsometry W)ᴴ = Matrix.piKronecker σs
    rw [hD_iso, Matrix.piIsometry_conjTranspose, Matrix.piIsometry_mul, Matrix.piIsometry_mul]
    ext a b
    simp only [Matrix.piIsometry_apply, Matrix.piKronecker_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [W]
  have hker_G : LinearMap.ker (Matrix.piKronecker σs).mulVecLin ≤ LinearMap.ker Γ.mulVecLin :=
    (ker_le_piKronecker_iff hΓ hσs).mpr hker
  have hproj : P_σ * P_σᴴ * Γ = Γ := by
    have hvec (v : (∀ i, β i) → ℂ) : Γ *ᵥ ((1 - P_σ * P_σᴴ) *ᵥ v) = 0 := by
      refine hker_G ?_
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← hσ_eq, Matrix.mulVec_mulVec]
      have hq : P_σ * D_σ * P_σᴴ * (1 - P_σ * P_σᴴ) = 0 := by
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc (P_σ * D_σ) P_σᴴ (P_σ * P_σᴴ),
          ← Matrix.mul_assoc P_σᴴ P_σ P_σᴴ, hP_iso, Matrix.one_mul, sub_self]
      rw [hq, Matrix.zero_mulVec]
    have hcol : Γ * (1 - P_σ * P_σᴴ) = 0 := by
      ext r c
      have hr := congrFun (hvec (Pi.single c 1)) r
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply] using hr
    have hHerm : ((1 : Matrix (∀ i, β i) (∀ i, β i) ℂ) - P_σ * P_σᴴ).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
        conjTranspose_conjTranspose]
    have hadj := congrArg conjTranspose hcol
    rw [conjTranspose_mul, conjTranspose_zero, hHerm.eq, hΓ.isHermitian.eq, Matrix.sub_mul,
      Matrix.one_mul, sub_eq_zero] at hadj
    exact hadj.symm
  have hΓ_rec : P_σ * (P_σᴴ * Γ * P_σ) * P_σᴴ = Γ := by
    have hΓ_adj : Γ * (P_σ * P_σᴴ) = Γ := by
      have hHerm : (P_σ * P_σᴴ).IsHermitian := by
        rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]
      have hadj := congrArg conjTranspose hproj
      rwa [conjTranspose_mul, hHerm.eq, hΓ.isHermitian.eq] at hadj
    calc P_σ * (P_σᴴ * Γ * P_σ) * P_σᴴ
        = (P_σ * P_σᴴ) * (Γ * (P_σ * P_σᴴ)) := by simp only [Matrix.mul_assoc]
      _ = Γ := by rw [hΓ_adj, hproj]
  have hlog_pi :
      cfc Real.log (Matrix.piKronecker σs) =
        P_σ * Matrix.multiKroneckerSum (fun i => cfc Real.log (Matrix.supportState (hiso_σ i))) *
          P_σᴴ := by
    rw [← hσ_eq, Matrix.cfc_conj_of_conjTranspose_mul_self hP_iso Real.log_zero D_σ,
      Matrix.PosDef.cfc_log_piKronecker fun i => Matrix.posDef_supportState (hiso_σ i)]
  have hL :
      (Γ * cfc Real.log (Matrix.piKronecker σs)).trace =
        ((P_σᴴ * Γ * P_σ) *
          Matrix.multiKroneckerSum
            (fun i => cfc Real.log (Matrix.supportState (hiso_σ i)))).trace := by
    conv_lhs => rw [← hΓ_rec]
    rw [hlog_pi]
    have hmul :
        (P_σ * (P_σᴴ * Γ * P_σ) * P_σᴴ) *
            (P_σ * Matrix.multiKroneckerSum
              (fun i => cfc Real.log (Matrix.supportState (hiso_σ i))) * P_σᴴ) =
          P_σ * ((P_σᴴ * Γ * P_σ) * Matrix.multiKroneckerSum
            (fun i => cfc Real.log (Matrix.supportState (hiso_σ i)))) * P_σᴴ := by
      calc (P_σ * (P_σᴴ * Γ * P_σ) * P_σᴴ) *
              (P_σ * Matrix.multiKroneckerSum
                (fun i => cfc Real.log (Matrix.supportState (hiso_σ i))) * P_σᴴ)
          = P_σ * (P_σᴴ * Γ * P_σ) * (P_σᴴ * P_σ) * Matrix.multiKroneckerSum
              (fun i => cfc Real.log (Matrix.supportState (hiso_σ i))) * P_σᴴ := by
            simp only [Matrix.mul_assoc]
        _ = P_σ * ((P_σᴴ * Γ * P_σ) * Matrix.multiKroneckerSum
              (fun i => cfc Real.log (Matrix.supportState (hiso_σ i)))) * P_σᴴ := by
            rw [hP_iso, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.trace_conj_of_conjTranspose_mul_self hP_iso]
  have hmarg_eq (i : ι) :
      Matrix.marginal i (P_σᴴ * Γ * P_σ) = (W i)ᴴ * Matrix.marginal i Γ * W i := by
    have h1 := Matrix.marginal_piIsometry_conj W hW_iso i (P_σᴴ * Γ * P_σ)
    rw [show P_σ * (P_σᴴ * Γ * P_σ) * P_σᴴ = Γ from hΓ_rec] at h1
    rw [h1]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ (W i)ᴴ (W i), hW_iso i, Matrix.one_mul]
    simp only [Matrix.mul_assoc, Matrix.mul_one]
  rw [hL, Matrix.trace_mul_multiKroneckerSum _ hmarg_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmi_rec : W i * ((W i)ᴴ * Matrix.marginal i Γ * W i) * (W i)ᴴ = Matrix.marginal i Γ := by
    have hcol : Matrix.marginal i Γ * (1 - W i * (W i)ᴴ) = 0 := by
      ext r c
      have hvec :
          Matrix.marginal i Γ *ᵥ ((1 - W i * (W i)ᴴ) *ᵥ Pi.single c 1) = 0 := by
        refine hker i ?_
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hQ_σ' i,
          Matrix.zero_mulVec]
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply] using
        congrFun hvec r
    have h2 : Matrix.marginal i Γ * (W i * (W i)ᴴ) = Matrix.marginal i Γ := by
      have := congrArg (Matrix.marginal i Γ - ·) hcol
      simpa [Matrix.mul_sub, Matrix.mul_one, sub_sub_cancel] using this
    have hHerm : ((1 : Matrix (β i) (β i) ℂ) - W i * (W i)ᴴ).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
        conjTranspose_conjTranspose]
    have hadj := congrArg conjTranspose hcol
    rw [conjTranspose_mul, conjTranspose_zero, hHerm.eq, hΓ.marginal.isHermitian.eq,
      Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hadj
    calc W i * ((W i)ᴴ * Matrix.marginal i Γ * W i) * (W i)ᴴ
        = (W i * (W i)ᴴ) * (Matrix.marginal i Γ * (W i * (W i)ᴴ)) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.marginal i Γ := by rw [h2, ← hadj]
  have hlog_σ :
      cfc Real.log (σs i) = W i * cfc Real.log (Matrix.supportState (hiso_σ i)) * (W i)ᴴ := by
    conv_lhs => rw [← Matrix.supportIsometry_conj_supportState (hiso_σ i)]
    exact Matrix.cfc_conj_of_conjTranspose_mul_self (hW_iso i) Real.log_zero _
  conv_rhs => rw [← hmi_rec]
  rw [hlog_σ]
  have hmul_i :
      (W i * ((W i)ᴴ * Matrix.marginal i Γ * W i) * (W i)ᴴ) *
          (W i * cfc Real.log (Matrix.supportState (hiso_σ i)) * (W i)ᴴ) =
        W i * (((W i)ᴴ * Matrix.marginal i Γ * W i) *
          cfc Real.log (Matrix.supportState (hiso_σ i))) * (W i)ᴴ := by
    calc (W i * ((W i)ᴴ * Matrix.marginal i Γ * W i) * (W i)ᴴ) *
            (W i * cfc Real.log (Matrix.supportState (hiso_σ i)) * (W i)ᴴ)
        = W i * ((W i)ᴴ * Matrix.marginal i Γ * W i) * ((W i)ᴴ * W i) *
            cfc Real.log (Matrix.supportState (hiso_σ i)) * (W i)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = W i * (((W i)ᴴ * Matrix.marginal i Γ * W i) *
            cfc Real.log (Matrix.supportState (hiso_σ i))) * (W i)ᴴ := by
          rw [hW_iso i, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hmul_i, Matrix.trace_conj_of_conjTranspose_mul_self (hW_iso i)]

private lemma relativeEntropy_piKronecker_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    {Γ : Matrix (∀ i, β i) (∀ i, β i) ℂ} (hΓ : Γ.IsDensityMatrix)
    {σs : ∀ i, Matrix (β i) (β i) ℂ} (hσs : ∀ i, (σs i).IsDensityMatrix) :
    Matrix.relativeEntropy Γ (Matrix.piKronecker σs) =
      Matrix.relativeEntropy Γ (Matrix.piKronecker fun i => Matrix.marginal i Γ) +
        ∑ i : ι, Matrix.relativeEntropy (Matrix.marginal i Γ) (σs i) := by
  have hmarg_dm (i : ι) : (Matrix.marginal i Γ).IsDensityMatrix :=
    isDensityMatrix_iff.mpr ⟨hΓ.posSemidef.marginal, (Matrix.trace_marginal i Γ).trans hΓ.trace⟩
  have hker_marg :
      ∀ i : ι, LinearMap.ker (Matrix.marginal i Γ).mulVecLin ≤
        LinearMap.ker (Matrix.marginal i Γ).mulVecLin :=
    fun _ => le_rfl
  have hker_pi_marg :
      LinearMap.ker (Matrix.piKronecker fun i => Matrix.marginal i Γ).mulVecLin ≤
        LinearMap.ker Γ.mulVecLin :=
    (ker_le_piKronecker_iff hΓ.posSemidef hmarg_dm).mpr hker_marg
  have htr_marg :=
    cfc_log_piKronecker_trace_eq_of_ker hΓ.posSemidef hmarg_dm hker_marg
  have hlhs_eq :
      Matrix.relativeEntropy Γ (Matrix.piKronecker fun i => Matrix.marginal i Γ) =
        (((∑ i : ι, (Matrix.marginal i Γ).vonNeumannEntropy) -
          Γ.vonNeumannEntropy : ℝ) : EReal) := by
    rw [hΓ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker_pi_marg, htr_marg,
      map_sum]
    congr 1
    have hsum_ent :
        (∑ i : ι, RCLike.re (Matrix.marginal i Γ * cfc Real.log (Matrix.marginal i Γ)).trace) =
          -∑ i : ι, (Matrix.marginal i Γ).vonNeumannEntropy := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hmarg_dm i).isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log, neg_neg]
    rw [hsum_ent]
    ring
  by_cases hker :
      ∀ i : ι, LinearMap.ker (σs i).mulVecLin ≤ LinearMap.ker (Matrix.marginal i Γ).mulVecLin
  · have hker_pi : LinearMap.ker (Matrix.piKronecker σs).mulVecLin ≤ LinearMap.ker Γ.mulVecLin :=
      (ker_le_piKronecker_iff hΓ.posSemidef hσs).mpr hker
    have htr_σ := cfc_log_piKronecker_trace_eq_of_ker hΓ.posSemidef hσs hker
    rw [hΓ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker_pi, htr_σ, map_sum,
      hlhs_eq]
    have hterm_eq (i : ι) :
        Matrix.relativeEntropy (Matrix.marginal i Γ) (σs i) =
          ((-(Matrix.marginal i Γ).vonNeumannEntropy -
            RCLike.re (Matrix.marginal i Γ * cfc Real.log (σs i)).trace : ℝ) : EReal) :=
      (hmarg_dm i).isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub (hker i)
    simp_rw [hterm_eq]
    rw [← coe_finset_sum_ereal Finset.univ _, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring
  · have hker_pi :
        ¬ LinearMap.ker (Matrix.piKronecker σs).mulVecLin ≤ LinearMap.ker Γ.mulVecLin :=
      mt (ker_le_piKronecker_iff hΓ.posSemidef hσs).mp hker
    rw [Matrix.relativeEntropy_of_not_ker_le hker_pi]
    push Not at hker
    obtain ⟨i₀, hi₀⟩ := hker
    have htop_sum : ∑ i : ι, Matrix.relativeEntropy (Matrix.marginal i Γ) (σs i) = ⊤ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
        Matrix.relativeEntropy_of_not_ker_le hi₀]
      have hrest_ne_bot :
          (∑ i ∈ Finset.univ.erase i₀,
            Matrix.relativeEntropy (Matrix.marginal i Γ) (σs i)) ≠ ⊥ := by
        have hnn :
            0 ≤ ∑ i ∈ Finset.univ.erase i₀, Matrix.relativeEntropy (Matrix.marginal i Γ) (σs i) :=
          Finset.sum_nonneg fun i _ => (hmarg_dm i).relativeEntropy_nonneg (hσs i)
        intro hbot
        rw [hbot] at hnn
        exact not_lt_of_ge hnn EReal.bot_lt_zero
      exact EReal.top_add_of_ne_bot hrest_ne_bot
    rw [htop_sum, hlhs_eq, EReal.coe_add_top]

/-- **Multipartite relative-entropy Pythagorean identity** (for any set partition `ξ`, density
matrix `ρ`, and `ξ`-product state `⨂_{X ∈ ξ} σ_X`):
`D(ρ ‖ ⨂_{X∈ξ} σ_X) = D(ρ ‖ ⨂_{X∈ξ} ρ_X) + ∑_{X∈ξ} D(ρ_X ‖ σ_X)`. -/
theorem relativeEntropy_partitionTensor_eq {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξ : Finpartition (Finset.univ : Finset L))
    {ρ : H_L α} (hρ : ρ.IsDensityMatrix)
    {σs : ∀ X : ξ.parts, H_X α X.1} (hσs : ∀ X, (σs X).IsDensityMatrix) :
    Matrix.relativeEntropy ρ (partitionTensor α ξ σs) =
      Matrix.relativeEntropy ρ (partitionTensor α ξ fun X => subsystemMarginal α X.1 ρ) +
        ∑ X : ξ.parts, Matrix.relativeEntropy (subsystemMarginal α X.1 ρ) (σs X) := by
  let e := partitionPiEquiv α ξ
  let Γ : Matrix (∀ X : ξ.parts, ∀ i : X.1, α i.1) (∀ X : ξ.parts, ∀ i : X.1, α i.1) ℂ :=
    ρ.submatrix e.symm e.symm
  have hΓ : Γ.IsDensityMatrix := (isDensityMatrix_submatrix_equiv e.symm).mpr hρ
  have hsub (τs : ∀ X : ξ.parts, H_X α X.1) :
      (partitionTensor α ξ τs).submatrix e.symm e.symm = Matrix.piKronecker τs := by
    rw [partitionTensor_def, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
  have hmarg (X : ξ.parts) : Matrix.marginal X Γ = subsystemMarginal α X.1 ρ :=
    (subsystemMarginal_eq_marginal_reindex α ξ ρ X).symm
  rw [← relativeEntropy_submatrix_equiv e.symm ρ (partitionTensor α ξ σs),
    ← relativeEntropy_submatrix_equiv e.symm ρ
      (partitionTensor α ξ fun X => subsystemMarginal α X.1 ρ),
    hsub σs, hsub (fun X => subsystemMarginal α X.1 ρ)]
  have hpyth := relativeEntropy_piKronecker_eq hΓ hσs
  simp_rw [hmarg] at hpyth
  exact hpyth

/-- Exact relative entropy from `ρ` to its own `ξ`-marginal product:
`D(ρ ‖ ⨂_{X∈ξ} ρ_X) = ∑_{X∈ξ} S(ρ_X) - S(ρ)`. -/
theorem relativeEntropy_partitionTensor_marginals {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξ : Finpartition (Finset.univ : Finset L))
    {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    Matrix.relativeEntropy ρ (partitionTensor α ξ fun X => subsystemMarginal α X.1 ρ) =
      (((∑ X : ξ.parts, (subsystemMarginal α X.1 ρ).vonNeumannEntropy) -
        ρ.vonNeumannEntropy : ℝ) : EReal) := by
  let e := partitionPiEquiv α ξ
  let Γ : Matrix (∀ X : ξ.parts, ∀ i : X.1, α i.1) (∀ X : ξ.parts, ∀ i : X.1, α i.1) ℂ :=
    ρ.submatrix e.symm e.symm
  have hΓ : Γ.IsDensityMatrix := (isDensityMatrix_submatrix_equiv e.symm).mpr hρ
  have hmarg_dm (X : ξ.parts) : (subsystemMarginal α X.1 ρ).IsDensityMatrix :=
    isDensityMatrix_subsystemMarginal α X.1 hρ
  have hsub :
      (partitionTensor α ξ fun X => subsystemMarginal α X.1 ρ).submatrix e.symm e.symm =
        Matrix.piKronecker (fun X => subsystemMarginal α X.1 ρ) := by
    rw [partitionTensor_def, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
  have hmarg (X : ξ.parts) : Matrix.marginal X Γ = subsystemMarginal α X.1 ρ :=
    (subsystemMarginal_eq_marginal_reindex α ξ ρ X).symm
  have hker :
      LinearMap.ker (Matrix.piKronecker fun X => subsystemMarginal α X.1 ρ).mulVecLin ≤
        LinearMap.ker Γ.mulVecLin := by
    refine (ker_le_piKronecker_iff hΓ.posSemidef hmarg_dm).mpr fun X => ?_
    rw [hmarg X]
  have htr :
      (Γ * cfc Real.log (Matrix.piKronecker fun X : ξ.parts => subsystemMarginal α X.1 ρ)).trace =
        ∑ X : ξ.parts,
          (subsystemMarginal α X.1 ρ * cfc Real.log (subsystemMarginal α X.1 ρ)).trace := by
    have htr0 := cfc_log_piKronecker_trace_eq_of_ker hΓ.posSemidef hmarg_dm fun X => by
      rw [hmarg X]
    simp_rw [hmarg] at htr0
    exact htr0
  rw [← relativeEntropy_submatrix_equiv e.symm ρ
      (partitionTensor α ξ fun X : ξ.parts => subsystemMarginal α X.1 ρ), hsub,
    hΓ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker, htr, map_sum,
    vonNeumannEntropy_submatrix_equiv]
  have hsum_ent :
      (∑ X : ξ.parts, RCLike.re (subsystemMarginal α X.1 ρ *
          cfc Real.log (subsystemMarginal α X.1 ρ)).trace) =
        -∑ X : ξ.parts, (subsystemMarginal α X.1 ρ).vonNeumannEntropy := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [(hmarg_dm X).isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log, neg_neg]
  rw [hsum_ent]
  congr 1
  ring

/-- Variational optimality (Eq. (5a)): `∑_{X∈ξ} S(ρ_X) - S(ρ)` is the least value of
`D(ρ ‖ σ)` over all `ξ`-uncorrelated states `σ = ⨂_{X∈ξ} σ_X`. -/
theorem isLeast_relativeEntropy_uncorr {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξ : Finpartition (Finset.univ : Finset L))
    {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    IsLeast
      {r : EReal | ∃ σs : ∀ X : ξ.parts, H_X α X.1, (∀ X, (σs X).IsDensityMatrix) ∧
        r = Matrix.relativeEntropy ρ (partitionTensor α ξ σs)}
      (((∑ X : ξ.parts, (subsystemMarginal α X.1 ρ).vonNeumannEntropy) -
        ρ.vonNeumannEntropy : ℝ) : EReal) := by
  refine ⟨⟨fun X => subsystemMarginal α X.1 ρ,
      fun X => isDensityMatrix_subsystemMarginal α X.1 hρ,
      (relativeEntropy_partitionTensor_marginals α ξ hρ).symm⟩, ?_⟩
  rintro r ⟨σs, hσs, rfl⟩
  rw [relativeEntropy_partitionTensor_eq α ξ hρ hσs,
    relativeEntropy_partitionTensor_marginals α ξ hρ]
  have hnn : 0 ≤ ∑ X : ξ.parts, Matrix.relativeEntropy (subsystemMarginal α X.1 ρ) (σs X) :=
    Finset.sum_nonneg fun X _ =>
      (isDensityMatrix_subsystemMarginal α X.1 hρ).relativeEntropy_nonneg (hσs X)
  simpa only [add_zero] using add_le_add_right hnn _

/-- A density matrix `ρ` is `ξ`-uncorrelated iff it equals the tensor product of its own
`ξ`-marginals. -/
theorem eq_partitionTensor_marginals_iff_exists {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)]
    (ξ : Finpartition (Finset.univ : Finset L))
    {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    (∃ σs : ∀ X : ξ.parts, H_X α X.1, (∀ X, (σs X).IsDensityMatrix) ∧
        ρ = partitionTensor α ξ σs) ↔
      ρ = partitionTensor α ξ fun X => subsystemMarginal α X.1 ρ := by
  constructor
  · rintro ⟨σs, hσs, rfl⟩
    congr 1
    funext X
    exact (subsystemMarginal_partitionTensor α ξ σs (fun Y => (hσs Y).trace) X.1 X.2).symm
  · intro h
    exact ⟨fun X => subsystemMarginal α X.1 ρ,
      fun X => isDensityMatrix_subsystemMarginal α X.1 hρ, h⟩

/-- The `ξ`-mutual information `∑_{X∈ξ} S(ρ_X) - S(ρ)` is nonnegative and vanishes if and only
if `ρ` is `ξ`-uncorrelated (`ρ = ⨂_{X∈ξ} ρ_X`). -/
theorem sum_vonNeumannEntropy_marginal_sub_eq_zero_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ξ : Finpartition (Finset.univ : Finset L))
    {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    0 ≤ (∑ X : ξ.parts, (subsystemMarginal α X.1 ρ).vonNeumannEntropy) - ρ.vonNeumannEntropy ∧
      ((∑ X : ξ.parts, (subsystemMarginal α X.1 ρ).vonNeumannEntropy) - ρ.vonNeumannEntropy = 0 ↔
        ∃ σs : ∀ X : ξ.parts, H_X α X.1, (∀ X, (σs X).IsDensityMatrix) ∧
          ρ = partitionTensor α ξ σs) := by
  have hpi : (partitionTensor α ξ fun X => subsystemMarginal α X.1 ρ).IsDensityMatrix :=
    isDensityMatrix_partitionTensor α ξ fun X => isDensityMatrix_subsystemMarginal α X.1 hρ
  have hrel := relativeEntropy_partitionTensor_marginals α ξ hρ
  have hnn :
      0 ≤ (∑ X : ξ.parts, (subsystemMarginal α X.1 ρ).vonNeumannEntropy) - ρ.vonNeumannEntropy := by
    have h0 := hρ.relativeEntropy_nonneg hpi
    rwa [hrel, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h0
  refine ⟨hnn, ?_⟩
  rw [eq_partitionTensor_marginals_iff_exists α ξ hρ, ← EReal.coe_eq_coe_iff,
    EReal.coe_zero, ← hrel]
  exact relativeEntropy_eq_zero_iff hρ hpi

/-- **Local observable factorization** (Section 2.2): expectation values of all `ξ`-local
observables `⨂_{X∈ξ} A_X` factorize as `∏_{X∈ξ} Tr(ρ_X A_X)` if and only if `ρ` is
`ξ`-uncorrelated (`ρ = ⨂_{X∈ξ} ρ_X`). -/
theorem xiLocalObservableExpectation_eq_prod_iff {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)]
    (ξ : Finpartition (Finset.univ : Finset L))
    {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    (∀ A : ∀ X : ξ.parts, H_X α X.1, (∀ X, (A X).IsHermitian) →
        (ρ * partitionTensor α ξ A).trace =
          ∏ X : ξ.parts, (subsystemMarginal α X.1 ρ * A X).trace) ↔
      ∃ σs : ∀ X : ξ.parts, H_X α X.1, (∀ X, (σs X).IsDensityMatrix) ∧
        ρ = partitionTensor α ξ σs := by
  classical
  rw [eq_partitionTensor_marginals_iff_exists α ξ hρ]
  constructor
  · intro hfact
    let e := partitionPiEquiv α ξ
    let ρ' := ρ.submatrix e.symm e.symm
    let σ' := (partitionTensor α ξ fun X => subsystemMarginal α X.1 ρ).submatrix e.symm e.symm
    have htr_re_im (B : ∀ X : ξ.parts, H_X α X.1) :
        (ρ' * Matrix.piKronecker B).trace = (σ' * Matrix.piKronecker B).trace := by
      have hherm_prod (A : ∀ X : ξ.parts, H_X α X.1) (hA : ∀ X, (A X).IsHermitian) :
          (ρ * partitionTensor α ξ A).trace =
            (partitionTensor α ξ (fun X => subsystemMarginal α X.1 ρ) *
              partitionTensor α ξ A).trace := by
        rw [hfact A hA]
        have hσ_mul :
            partitionTensor α ξ (fun X => subsystemMarginal α X.1 ρ) * partitionTensor α ξ A =
              partitionTensor α ξ (fun X => subsystemMarginal α X.1 ρ * A X) := by
          rw [partitionTensor_def, partitionTensor_def, partitionTensor_def,
            submatrix_mul_equiv, Matrix.piKronecker_mul]
        rw [hσ_mul, trace_partitionTensor]
      have hupdate_lin (A : ∀ X : ξ.parts, H_X α X.1) (X₀ : ξ.parts) (M N : H_X α X₀.1) :
          partitionTensor α ξ (Function.update A X₀ (M + Complex.I • N)) =
            partitionTensor α ξ (Function.update A X₀ M) +
              Complex.I • partitionTensor α ξ (Function.update A X₀ N) := by
        ext p q
        simp only [partitionTensor_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Fintype.prod_eq_mul_prod_subtype_ne _ X₀, Function.update_self]
        have hrest :
            (∏ i : {Y : ξ.parts // Y ≠ X₀},
                Function.update A X₀ (M + Complex.I • N) i.1 (fun k => p k.1)
                  (fun k => q k.1)) =
              ∏ i : {Y : ξ.parts // Y ≠ X₀},
                A i.1 (fun k => p k.1) (fun k => q k.1) :=
          Finset.prod_congr rfl fun i _ => by rw [Function.update_of_ne i.2]
        have hrest1 :
            (∏ i : {Y : ξ.parts // Y ≠ X₀},
                Function.update A X₀ M i.1 (fun k => p k.1) (fun k => q k.1)) =
              ∏ i : {Y : ξ.parts // Y ≠ X₀},
                A i.1 (fun k => p k.1) (fun k => q k.1) :=
          Finset.prod_congr rfl fun i _ => by rw [Function.update_of_ne i.2]
        have hrest2 :
            (∏ i : {Y : ξ.parts // Y ≠ X₀},
                Function.update A X₀ N i.1 (fun k => p k.1) (fun k => q k.1)) =
              ∏ i : {Y : ξ.parts // Y ≠ X₀},
                A i.1 (fun k => p k.1) (fun k => q k.1) :=
          Finset.prod_congr rfl fun i _ => by rw [Function.update_of_ne i.2]
        rw [hrest, hrest1, hrest2]
        change (M (fun i => p i.1) (fun i => q i.1) +
              Complex.I * N (fun i => p i.1) (fun i => q i.1)) *
            ∏ i : {Y : ξ.parts // Y ≠ X₀}, A i.1 (fun k => p k.1) (fun k => q k.1) =
          M (fun i => p i.1) (fun i => q i.1) *
              (∏ i : {Y : ξ.parts // Y ≠ X₀}, A i.1 (fun k => p k.1) (fun k => q k.1)) +
            Complex.I * (N (fun i => p i.1) (fun i => q i.1) *
              ∏ i : {Y : ξ.parts // Y ≠ X₀}, A i.1 (fun k => p k.1) (fun k => q k.1))
        ring
      have hind : ∀ (s : Finset ξ.parts) (A : ∀ X : ξ.parts, H_X α X.1),
          (∀ X, X ∉ s → (A X).IsHermitian) →
          (ρ * partitionTensor α ξ A).trace =
            (partitionTensor α ξ (fun X => subsystemMarginal α X.1 ρ) *
              partitionTensor α ξ A).trace := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro A hA
          exact hherm_prod A fun X => hA X (Finset.notMem_empty X)
        | @insert X₀ s hX₀ ih =>
          intro A hA
          let M : H_X α X₀.1 := (2⁻¹ : ℂ) • (A X₀ + (A X₀)ᴴ)
          let N : H_X α X₀.1 := (-(2⁻¹ : ℂ) * Complex.I) • (A X₀ - (A X₀)ᴴ)
          have hhalf : (starRingEnd ℂ) (2⁻¹ : ℂ) = 2⁻¹ := by
            rw [show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
          have hM : M.IsHermitian := by
            ext a b
            simp only [conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, M,
              star_add, star_mul']
            change (starRingEnd ℂ) (2⁻¹ : ℂ) *
                ((starRingEnd ℂ) (A X₀ b a) + (starRingEnd ℂ) ((starRingEnd ℂ) (A X₀ a b))) =
              2⁻¹ * (A X₀ a b + (starRingEnd ℂ) (A X₀ b a))
            rw [hhalf, Complex.conj_conj]
            ring
          have hN : N.IsHermitian := by
            ext a b
            simp only [conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, N]
            change (starRingEnd ℂ) (-(2⁻¹ : ℂ) * Complex.I *
                (A X₀ b a - (starRingEnd ℂ) (A X₀ a b))) =
              -(2⁻¹ : ℂ) * Complex.I * (A X₀ a b - (starRingEnd ℂ) (A X₀ b a))
            rw [map_mul, map_mul, map_neg, map_sub, hhalf, Complex.conj_I, Complex.conj_conj]
            ring
          have hMN : M + Complex.I • N = A X₀ := by
            ext a b
            simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, conjTranspose_apply,
              smul_eq_mul, M, N]
            have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
            linear_combination (-(2⁻¹ : ℂ) * (A X₀ a b - star (A X₀ b a))) * hI2
          have hA_eq : Function.update A X₀ (M + Complex.I • N) = A := by
            rw [hMN, Function.update_eq_self]
          have hA1 (X : ξ.parts) (hXs : X ∉ s) : (Function.update A X₀ M X).IsHermitian := by
            by_cases hXX : X = X₀
            · subst hXX; simpa only [Function.update_self] using hM
            · rw [Function.update_of_ne hXX]
              exact hA X fun hmem =>
                (Finset.mem_insert.mp hmem).elim hXX hXs
          have hA2 (X : ξ.parts) (hXs : X ∉ s) : (Function.update A X₀ N X).IsHermitian := by
            by_cases hXX : X = X₀
            · subst hXX; simpa only [Function.update_self] using hN
            · rw [Function.update_of_ne hXX]
              exact hA X fun hmem =>
                (Finset.mem_insert.mp hmem).elim hXX hXs
          have ih1 := ih (Function.update A X₀ M) hA1
          have ih2 := ih (Function.update A X₀ N) hA2
          conv_lhs => rw [← hA_eq, hupdate_lin]
          conv_rhs => rw [← hA_eq, hupdate_lin]
          rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
            Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ih1, ih2]
      have hdecomp :
          (ρ * partitionTensor α ξ B).trace =
            (partitionTensor α ξ (fun X => subsystemMarginal α X.1 ρ) *
              partitionTensor α ξ B).trace :=
        hind Finset.univ B fun X hX => absurd (Finset.mem_univ X) hX
      have hsub_tr (A : ∀ X : ξ.parts, H_X α X.1) :
          (ρ' * Matrix.piKronecker A).trace = (ρ * partitionTensor α ξ A).trace := by
        have h1 :
            (ρ * partitionTensor α ξ A).submatrix e.symm e.symm = ρ' * Matrix.piKronecker A := by
          have hpi : (partitionTensor α ξ A).submatrix e.symm e.symm = Matrix.piKronecker A := by
            rw [partitionTensor_def, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
          have hmul_sub :=
            submatrix_mul_equiv ρ (partitionTensor α ξ A) e.symm e.symm e.symm
          rw [← hmul_sub, hpi]
        rw [← h1, trace_submatrix_equiv e.symm]
      have hsub_tr' (A : ∀ X : ξ.parts, H_X α X.1) :
          (σ' * Matrix.piKronecker A).trace =
            (partitionTensor α ξ (fun X => subsystemMarginal α X.1 ρ) *
              partitionTensor α ξ A).trace := by
        have h1 :
            ((partitionTensor α ξ fun X => subsystemMarginal α X.1 ρ) *
                partitionTensor α ξ A).submatrix e.symm e.symm =
              σ' * Matrix.piKronecker A := by
          have hpi : (partitionTensor α ξ A).submatrix e.symm e.symm = Matrix.piKronecker A := by
            rw [partitionTensor_def, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
          have hmul_sub :=
            submatrix_mul_equiv (partitionTensor α ξ fun X => subsystemMarginal α X.1 ρ)
              (partitionTensor α ξ A) e.symm e.symm e.symm
          rw [← hmul_sub, hpi]
        rw [← h1, trace_submatrix_equiv e.symm]
      rw [hsub_tr B, hsub_tr' B, hdecomp]
    have heq_sub : ρ' = σ' := by
      ext σ τ
      let B : ∀ X : ξ.parts, H_X α X.1 := fun X => Matrix.single (τ X) (σ X) 1
      have htr := htr_re_im B
      have hsingle (M : Matrix (∀ X : ξ.parts, ∀ i : X.1, α i.1)
          (∀ X : ξ.parts, ∀ i : X.1, α i.1) ℂ) :
          (M * Matrix.piKronecker B).trace = M σ τ := by
        have hpi : Matrix.piKronecker B = Matrix.single τ σ 1 := by
          ext a b
          simp only [Matrix.piKronecker_apply, B, Matrix.single_apply]
          by_cases h : a = τ ∧ b = σ
          · rcases h with ⟨rfl, rfl⟩; simp
          · have hnot : ¬ (τ = a ∧ σ = b) := fun h' => h ⟨h'.1.symm, h'.2.symm⟩
            split_ifs with h'
            · exact absurd h' hnot
            · rw [not_and_or] at h
              rcases h with ha | hb
              · obtain ⟨X, hX⟩ := Function.ne_iff.mp ha
                exact Finset.prod_eq_zero (Finset.mem_univ X) (by simp [Ne.symm hX])
              · obtain ⟨X, hX⟩ := Function.ne_iff.mp hb
                exact Finset.prod_eq_zero (Finset.mem_univ X) (by simp [Ne.symm hX])
        rw [hpi]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single σ]
        · rw [Finset.sum_eq_single τ]
          · simp
          · intro k _ hk; simp [Ne.symm hk]
          · simp
        · intro r _ hr
          exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hr]
        · simp
      rw [hsingle ρ', hsingle σ'] at htr
      exact htr
    have hinv := congrArg (fun M => M.submatrix e e) heq_sub
    simpa [ρ', σ', submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id] using hinv
  · intro hρ_eq A _
    conv_lhs => rw [hρ_eq]
    have hmul :
        partitionTensor α ξ (fun X => subsystemMarginal α X.1 ρ) * partitionTensor α ξ A =
          partitionTensor α ξ (fun X => subsystemMarginal α X.1 ρ * A X) := by
      rw [partitionTensor_def, partitionTensor_def, partitionTensor_def, submatrix_mul_equiv,
        Matrix.piKronecker_mul]
    rw [hmul, trace_partitionTensor]

end Pythagorean

end Papers.arxiv_1906_10798
