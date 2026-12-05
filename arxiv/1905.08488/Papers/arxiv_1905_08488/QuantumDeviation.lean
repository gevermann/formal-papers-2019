module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Craig Gidney, "Approximate encoded
   permutations and piecewise quantum adders", arXiv:1905.08488,
   https://arxiv.org/abs/1905.08488. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import Papers.arxiv_1905_08488.Defs
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subvector Inner-Product Bound and Quantum Deviation Trace-Distance Bound

This module formalizes Definition 2.5 (`subvec`), Lemma 2.6 (`lemma:subvector-dot-product`),
and Theorem 2.7 (`theorem:quantum-deviation`) from Craig Gidney,
*Approximate encoded permutations and piecewise quantum adders* (`arXiv:1905.08488`),
reusing the canonical density-matrix, pure-state, partial-trace, Kraus-channel, fidelity,
and trace-distance APIs of `CslibFrontier.Foundations.Quantum`.

## Main definitions

* `Papers.arxiv_1905_08488.subvec`: orthogonal projection `subvec(v, S)` onto an
  orthonormal family `b : κ → E` (Section 2, Definition 2.5).
* `Papers.arxiv_1905_08488.subvecCoords`: coordinate form of `subvec(v, S)` on
  `EuclideanSpace ℂ ι` for a computational-basis subset `S : Set ι`.
* `Papers.arxiv_1905_08488.uniformSuperposition`: uniform superposition `|+_C⟩` over `C`.
* `Papers.arxiv_1905_08488.applyPermState`: unitary action `|x⟩ ↦ |π(x)⟩` of a permutation `π`.
* `Papers.arxiv_1905_08488.preparedInputState`,
  `Papers.arxiv_1905_08488.ApproxEncodedPerm.desiredOutputState`,
  `Papers.arxiv_1905_08488.ApproxEncodedPerm.actualOutputState`: the input, ideal output,
  and actual circuit output states on `H = (G × C) ⊕ L`.
* `Papers.arxiv_1905_08488.discardCosetChannel` and
  `Papers.arxiv_1905_08488.discardCosetKeepLeakageChannel`: CPTP Kraus channels discarding
  the coset register `C`.

## Main results

* `Papers.arxiv_1905_08488.subvector_dot_product`: Lemma 2.6
  (`lemma:subvector-dot-product`), `2 * ‖subvec u b‖^2 - 1 ≤ ‖⟪u, v⟫‖`.
* `Papers.arxiv_1905_08488.rootFidelity_pureState`: `rootFidelity |ψ⟩⟨ψ| |φ⟩⟨φ| = ‖⟪ψ, φ⟫‖`.
* `Papers.arxiv_1905_08488.ApproxEncodedPerm.quantum_deviation_fidelity`:
  `1 - 2 * ε ≤ ‖⟪ψ_desired, ψ_actual⟫‖`.
* `Papers.arxiv_1905_08488.ApproxEncodedPerm.quantum_deviation_pure`:
  `traceDistance (pureState ψ_desired) (pureState ψ_actual) ≤ 2 * √ε`.
* `Papers.arxiv_1905_08488.ApproxEncodedPerm.quantum_deviation`: Theorem 2.7
  (`theorem:quantum-deviation`), after discarding the coset register `C`, the trace distance
  from the ideal output `pureState (applyPermState u ψ)` is at most `2 * √ε`.
* `Papers.arxiv_1905_08488.ApproxEncodedPerm.quantum_deviation_partialTrace`: leakage-free
  specialization using `Cslib.Quantum.partialTraceRight` directly.
-/

public section

namespace Papers.arxiv_1905_08488

open Cslib.Quantum Matrix
open scoped MatrixOrder

section Subvector

variable {E κ ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The *subvector* `subvec(v, b) = ∑ i, ⟨b i | v⟩ • b i` of a vector `v` over a finite
orthonormal family `b : κ → E` (Section 2, Definition 2.5). -/
noncomputable def subvec [Fintype κ] (v : E) (b : κ → E) : E :=
  ∑ i : κ, inner ℂ (b i) v • b i

/-- Explicit sum formula for `subvec v b` over an orthonormal family `b`. -/
theorem subvec_eq_sum [Fintype κ] (v : E) (b : κ → E) :
    subvec v b = ∑ i : κ, inner ℂ (b i) v • b i := by rfl

/-- For an orthonormal family `b`, `subvec v b` preserves inner products with every `b j`. -/
theorem inner_subvec_eq [Fintype κ] {b : κ → E} (hb : Orthonormal ℂ b) (v : E) (j : κ) :
    inner ℂ (b j) (subvec v b) = inner ℂ (b j) v := by
  classical
  unfold subvec
  rw [inner_sum]
  simp only [inner_smul_right]
  rw [Finset.sum_eq_single j]
  · rw [inner_self_eq_norm_sq_to_K, hb.1 j]
    simp
  · intro i _ hij
    rw [hb.2 hij.symm, mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- For an orthonormal family `b`, `subvec u b` is orthogonal to `v - subvec v b`. -/
theorem inner_subvec_sub [Fintype κ] {b : κ → E} (hb : Orthonormal ℂ b) (u v : E) :
    inner ℂ (subvec u b) (v - subvec v b) = 0 := by
  change inner ℂ (∑ i : κ, inner ℂ (b i) u • b i) (v - subvec v b) = 0
  rw [sum_inner]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [inner_smul_left, inner_sub_right, inner_subvec_eq hb v i, sub_self, mul_zero]

/-- Pythagorean decomposition `‖v‖² = ‖subvec v b‖² + ‖v - subvec v b‖²` for an orthonormal
family `b`. -/
theorem norm_sq_eq_norm_subvec_sq_add [Fintype κ] {b : κ → E} (hb : Orthonormal ℂ b) (v : E) :
    ‖v‖ ^ 2 = ‖subvec v b‖ ^ 2 + ‖v - subvec v b‖ ^ 2 := by
  have hperp : inner ℂ (subvec v b) (v - subvec v b) = 0 := inner_subvec_sub hb v v
  have hperp' : inner ℂ (v - subvec v b) (subvec v b) = 0 := by
    rw [← inner_conj_symm, hperp, map_zero]
  have hdecomp : v = subvec v b + (v - subvec v b) := (add_sub_cancel (subvec v b) v).symm
  have hinner : inner ℂ v v = inner ℂ (subvec v b) (subvec v b) +
      inner ℂ (v - subvec v b) (v - subvec v b) := by
    conv_lhs => rw [hdecomp]
    rw [inner_add_left, inner_add_right, inner_add_right, hperp, hperp', add_zero, zero_add]
  have hre := congrArg (RCLike.re (K := ℂ)) hinner
  simpa only [map_add, ← norm_sq_eq_re_inner (𝕜 := ℂ)] using hre

/-- **Lemma 2.6** (`lemma:subvector-dot-product`):
for any pair of unit vectors `u` and `v` in a complex inner product space with equal subvectors
over a finite orthonormal family `b`, `‖⟪u, v⟫‖ ≥ 2 ‖subvec(u, b)‖² - 1`. -/
theorem subvector_dot_product [Fintype κ] {b : κ → E} (hb : Orthonormal ℂ b) {u v : E}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hsub : subvec u b = subvec v b) :
    2 * ‖subvec u b‖ ^ 2 - 1 ≤ ‖inner ℂ u v‖ := by
  let p := subvec u b
  let u' := u - p
  let v' := v - p
  have hpu : inner ℂ p u' = 0 := inner_subvec_sub hb u u
  have hpv : inner ℂ p v' = 0 := by
    simpa only [p, v', hsub] using inner_subvec_sub hb v v
  have hup : inner ℂ u' p = 0 := by
    rw [← inner_conj_symm, hpu, map_zero]
  have hinner : inner ℂ u v = ((‖p‖ ^ 2 : ℝ) : ℂ) + inner ℂ u' v' := by
    have hu_eq : u = p + u' := (add_sub_cancel p u).symm
    have hv_eq : v = p + v' := (add_sub_cancel p v).symm
    conv_lhs => rw [hu_eq, hv_eq]
    rw [inner_add_left, inner_add_right, inner_add_right, hpv, hup, add_zero, zero_add]
    congr 1
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have htri : ‖p‖ ^ 2 - ‖inner ℂ u' v'‖ ≤ ‖inner ℂ u v‖ := by
    have hle := norm_add_le (inner ℂ u v) (-inner ℂ u' v')
    have hsimp : inner ℂ u v + -inner ℂ u' v' = ((‖p‖ ^ 2 : ℝ) : ℂ) := by
      rw [hinner]
      ring
    rw [hsimp, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at hle
    linarith
  have hu'_sq : ‖u'‖ ^ 2 = 1 - ‖p‖ ^ 2 := by
    have hpyth := norm_sq_eq_norm_subvec_sq_add hb u
    rw [hu, one_pow] at hpyth
    linarith
  have hv'_sq : ‖v'‖ ^ 2 = 1 - ‖p‖ ^ 2 := by
    have hpyth := norm_sq_eq_norm_subvec_sq_add hb v
    rw [hv, one_pow, ← hsub] at hpyth
    linarith
  have hu'_eq_v' : ‖u'‖ = ‖v'‖ :=
    (sq_eq_sq₀ (norm_nonneg u') (norm_nonneg v')).mp (hu'_sq.trans hv'_sq.symm)
  have hcs : ‖inner ℂ u' v'‖ ≤ 1 - ‖p‖ ^ 2 := by
    calc ‖inner ℂ u' v'‖
        ≤ ‖u'‖ * ‖v'‖ := norm_inner_le_norm u' v'
      _ = ‖u'‖ ^ 2 := by rw [← hu'_eq_v', sq]
      _ = 1 - ‖p‖ ^ 2 := hu'_sq
  linarith

/-- Coordinate subvector projection on `EuclideanSpace ℂ ι` keeping coordinates in `S : Set ι`
and zeroing all coordinates outside `S` (Section 2, Definition 2.5 on the computational basis). -/
noncomputable def subvecCoords (v : EuclideanSpace ℂ ι) (S : Set ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i ↦ by
    classical
    exact if i ∈ S then v.ofLp i else 0

theorem subvecCoords_apply_of_mem (v : EuclideanSpace ℂ ι) {S : Set ι} {i : ι} (hi : i ∈ S) :
    (subvecCoords v S).ofLp i = v.ofLp i := by
  classical
  simp [subvecCoords, hi]

theorem subvecCoords_apply_of_not_mem (v : EuclideanSpace ℂ ι) {S : Set ι} {i : ι} (hi : i ∉ S) :
    (subvecCoords v S).ofLp i = 0 := by
  classical
  simp [subvecCoords, hi]

/-- On `EuclideanSpace ℂ ι`, `subvecCoords v S` coincides with `subvec v` over the orthonormal
computational basis subset `{ |s⟩ | s ∈ S }`. -/
theorem subvecCoords_eq_subvec [Fintype ι] [DecidableEq ι] (v : EuclideanSpace ℂ ι)
    (S : Set ι) [Fintype S] :
    subvecCoords v S = subvec v (fun s : S ↦ ket s.1) := by
  classical
  ext i
  rw [subvec, WithLp.ofLp_sum]
  simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
  have hinner : ∀ s : S, inner ℂ (ket s.1) v = v.ofLp s.1 := fun s ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single s.1]
    · simp [ket_apply]
    · intro j _ hj
      simp [ket_apply, hj]
    · intro h
      exact absurd (Finset.mem_univ s.1) h
  by_cases hi : i ∈ S
  · rw [subvecCoords_apply_of_mem v hi]
    rw [Finset.sum_eq_single (⟨i, hi⟩ : S)]
    · simp only [↓reduceIte, mul_one]
      exact (hinner ⟨i, hi⟩).symm
    · intro s _ hs
      have hne : i ≠ s.1 := fun h ↦ hs (Subtype.ext h.symm)
      simp only [hne, ↓reduceIte, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ (⟨i, hi⟩ : S)) h
  · rw [subvecCoords_apply_of_not_mem v hi]
    symm
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hne : i ≠ s.1 := fun h ↦ hi (h ▸ s.2)
    simp only [hne, ↓reduceIte, mul_zero]

/-- Squared norm of `subvecCoords v S` as a sum over `S`. -/
theorem norm_subvecCoords_sq [Fintype ι] (v : EuclideanSpace ℂ ι) (S : Set ι)
    [DecidablePred (· ∈ S)] :
    ‖subvecCoords v S‖ ^ 2 = ∑ i : ι, if i ∈ S then ‖v.ofLp i‖ ^ 2 else 0 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ S
  · simp [subvecCoords_apply_of_mem v hi, hi]
  · simp [subvecCoords_apply_of_not_mem v hi, hi]

/-- Coordinate specialization of Lemma 2.6 (`lemma:subvector-dot-product`) on
`EuclideanSpace ℂ ι`. -/
theorem subvector_dot_product_coords [Fintype ι] {u v : EuclideanSpace ℂ ι} {S : Set ι}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hsub : subvecCoords u S = subvecCoords v S) :
    2 * ‖subvecCoords u S‖ ^ 2 - 1 ≤ ‖inner ℂ u v‖ := by
  classical
  have hb : Orthonormal ℂ (fun s : S ↦ ket s.1) := by
    refine ⟨fun s ↦ norm_ket s.1, fun s t hst ↦ ?_⟩
    change inner ℂ (ket s.1) (ket t.1) = 0
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h1 : i = s.1
    · subst h1
      have hne : s.1 ≠ t.1 := fun h ↦ hst (Subtype.ext h)
      simp [ket_apply, hne]
    · simp [ket_apply, h1]
  rw [subvecCoords_eq_subvec u S, subvecCoords_eq_subvec v S] at hsub
  rw [subvecCoords_eq_subvec u S]
  exact subvector_dot_product hb hu hv hsub

end Subvector

section PureStateFidelity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For pure states `|ψ⟩⟨ψ|` and `|φ⟩⟨φ|`, the root fidelity `rootFidelity` equals `‖⟪ψ, φ⟫‖`. -/
theorem rootFidelity_pureState (ψ φ : EuclideanSpace ℂ ι) :
    rootFidelity (pureState ψ) (pureState φ) = ‖inner ℂ ψ φ‖ := by
  let ψ' : EuclideanSpace ℂ (ι × Unit) := WithLp.toLp 2 fun p ↦ ψ.ofLp p.1
  let φ' : EuclideanSpace ℂ (ι × Unit) := WithLp.toLp 2 fun p ↦ φ.ofLp p.1
  have hredψ : partialTraceRight (pureState ψ') = pureState ψ := by
    ext i j
    simp [partialTraceRight_apply, pureState_apply, ψ']
  have hredφ : partialTraceRight (pureState φ') = pureState φ := by
    ext i j
    simp [partialTraceRight_apply, pureState_apply, φ']
  rw [← hredψ, ← hredφ, ← traceNorm_coefficients_cross ψ' φ']
  have hmat : (coefficients ψ')ᴴ * coefficients φ' =
      (inner ℂ ψ φ) • (1 : Matrix Unit Unit ℂ) := by
    ext ⟨⟩ ⟨⟩
    simp only [Matrix.mul_apply, conjTranspose_apply, coefficients, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Pi.star_apply, ψ', φ']
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hmat, Matrix.traceNorm_smul]
  have hone : (1 : Matrix Unit Unit ℂ).traceNorm = 1 := by
    have hpol : (1 : Matrix Unit Unit ℂ) * CFC.sqrt ((1 : Matrix Unit Unit ℂ)ᴴ * 1) = 1 := by
      simp
    have htr := Matrix.trace_conjTranspose_mul_eq_traceNorm_of_polar
      (1 : Matrix Unit Unit ℂ) 1 (one_mem _) hpol
    simp only [conjTranspose_one, Matrix.mul_one, Matrix.trace_one, Fintype.card_unique,
      Nat.cast_one] at htr
    exact_mod_cast htr.symm
  rw [hone, mul_one]

/-- Pure-state trace-distance upper bound from inner-product fidelity:
`traceDistance |ψ⟩⟨ψ| |φ⟩⟨φ| ≤ √(1 - ‖⟪ψ, φ⟫‖²)`. -/
theorem traceDistance_pureState_le (ψ φ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    traceDistance (pureState ψ) (pureState φ) ≤ Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2) := by
  have h := traceDistance_le_sqrt_one_sub_rootFidelity_sq
    (isDensityMatrix_pureState hψ) (isDensityMatrix_pureState hφ)
  rwa [rootFidelity_pureState] at h

end PureStateFidelity

section QuantumCircuitStates

variable {G E C L ι : Type*}

/-- Uniform superposition `|+_C⟩ = |C|^{-1/2} ∑_{c ∈ C} |c⟩` over a finite set `C`. -/
noncomputable def uniformSuperposition (C : Type*) [Fintype C] : EuclideanSpace ℂ C :=
  WithLp.toLp 2 fun _ : C ↦ (((Real.sqrt (Fintype.card C))⁻¹ : ℝ) : ℂ)

theorem uniformSuperposition_apply [Fintype C] (c : C) :
    (uniformSuperposition C).ofLp c = (((Real.sqrt (Fintype.card C))⁻¹ : ℝ) : ℂ) := by rfl

/-- The uniform superposition over a nonempty finite set `C` is a unit vector. -/
theorem norm_uniformSuperposition [Fintype C] [Nonempty C] :
    ‖uniformSuperposition C‖ = 1 := by
  have hCpos : (0 : ℝ) < (Fintype.card C : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : ‖uniformSuperposition C‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [uniformSuperposition_apply, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt hCpos.le, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hCpos.ne'
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (uniformSuperposition C)])

/-- Unitary computational-basis permutation operator `∑ x, ψ_x |π(x)⟩` on `EuclideanSpace ℂ ι`,
mapping coordinate `y` to `ψ_{π⁻¹(y)}`. -/
noncomputable def applyPermState (π : Equiv.Perm ι) (ψ : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun y ↦ ψ.ofLp (π.symm y)

@[simp]
theorem applyPermState_apply (π : Equiv.Perm ι) (ψ : EuclideanSpace ℂ ι) (y : ι) :
    (applyPermState π ψ).ofLp y = ψ.ofLp (π.symm y) := by rfl

/-- Applying a computational-basis permutation preserves vector norm. -/
theorem norm_applyPermState [Fintype ι] (π : Equiv.Perm ι) (ψ : EuclideanSpace ℂ ι) :
    ‖applyPermState π ψ‖ = ‖ψ‖ := by
  have hsq : ‖applyPermState π ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simpa only [applyPermState_apply] using
      Equiv.sum_comp π.symm (fun x : ι ↦ ‖ψ.ofLp x‖ ^ 2)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Embedding a state on `G × C` into the decoded space `H = (G × C) ⊕ L` with zero amplitude
on the leakage sector `L`. -/
noncomputable def embedNonLeakage (ψ : EuclideanSpace ℂ (G × C)) :
    EuclideanSpace ℂ ((G × C) ⊕ L) :=
  WithLp.toLp 2 fun
    | .inl p => ψ.ofLp p
    | .inr _ => 0

@[simp]
theorem embedNonLeakage_inl (ψ : EuclideanSpace ℂ (G × C)) (p : G × C) :
    (embedNonLeakage (L := L) ψ).ofLp (.inl p) = ψ.ofLp p := by rfl

@[simp]
theorem embedNonLeakage_inr (ψ : EuclideanSpace ℂ (G × C)) (l : L) :
    (embedNonLeakage (L := L) ψ).ofLp (.inr l) = 0 := by rfl

theorem norm_embedNonLeakage [Fintype G] [Fintype C] [Fintype L]
    (ψ : EuclideanSpace ℂ (G × C)) :
    ‖embedNonLeakage (L := L) ψ‖ = ‖ψ‖ := by
  have hsq : ‖embedNonLeakage (L := L) ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Restriction of a state on `(G × C) ⊕ L` to its non-leakage sector `G × C`. -/
noncomputable def restrictNonLeakage (ψ : EuclideanSpace ℂ ((G × C) ⊕ L)) :
    EuclideanSpace ℂ (G × C) :=
  WithLp.toLp 2 fun p ↦ ψ.ofLp (.inl p)

@[simp]
theorem restrictNonLeakage_apply (ψ : EuclideanSpace ℂ ((G × C) ⊕ L)) (p : G × C) :
    (restrictNonLeakage ψ).ofLp p = ψ.ofLp (.inl p) := by rfl

/-- Prepared input state `|ψ_input⟩ = |ψ⟩ ⊗ |+_C⟩` embedded into `H = (G × C) ⊕ L`
(`main.tex:254, 267`). -/
noncomputable def preparedInputState (C L : Type*) [Fintype C]
    (ψ : EuclideanSpace ℂ G) : EuclideanSpace ℂ ((G × C) ⊕ L) :=
  embedNonLeakage (prodState ψ (uniformSuperposition C))

@[simp]
theorem preparedInputState_inl (C L : Type*) [Fintype C] (ψ : EuclideanSpace ℂ G) (g : G) (c : C) :
    (preparedInputState C L ψ).ofLp (.inl (g, c)) =
      ψ.ofLp g * ((Real.sqrt (Fintype.card C) : ℂ))⁻¹ := by
  simp [preparedInputState, uniformSuperposition_apply]

@[simp]
theorem preparedInputState_inr (C L : Type*) [Fintype C] (ψ : EuclideanSpace ℂ G) (l : L) :
    (preparedInputState C L ψ).ofLp (.inr l) = 0 := by
  simp [preparedInputState]

theorem norm_preparedInputState [Fintype G] [Fintype C] [Fintype L] [Nonempty C]
    {ψ : EuclideanSpace ℂ G} (hψ : ‖ψ‖ = 1) :
    ‖preparedInputState C L ψ‖ = 1 := by
  unfold preparedInputState
  rw [norm_embedNonLeakage, norm_prodState, hψ, norm_uniformSuperposition, mul_one]

/-- CPTP Kraus operators discarding the coset register `C` (and mapping any leakage `l ∈ L`
to `q l ∈ G`) from `H = (G × C) ⊕ L` to `G`. -/
noncomputable def discardCosetKraus [DecidableEq G] [DecidableEq C] [DecidableEq L]
    (q : L → G) : C ⊕ L → Matrix G ((G × C) ⊕ L) ℂ
  | .inl c => Matrix.of fun g h ↦ if h = .inl (g, c) then 1 else 0
  | .inr l => Matrix.of fun g h ↦ if g = q l ∧ h = .inr l then 1 else 0

/-- Completeness relation `∑ j, K_j† K_j = 1` for the coset-discarding Kraus operators. -/
theorem discardCosetKraus_complete [Fintype G] [Fintype C] [Fintype L]
    [DecidableEq G] [DecidableEq C] [DecidableEq L] (q : L → G) :
    ∑ j : C ⊕ L, (discardCosetKraus (C := C) q j)ᴴ * discardCosetKraus q j = 1 := by
  ext h₁ h₂
  rw [Matrix.sum_apply, Fintype.sum_sum_type]
  cases h₁ with
  | inl p₁ =>
      rcases p₁ with ⟨g₁, c₁⟩
      have hright : (∑ l : L, ((discardCosetKraus (C := C) q (.inr l))ᴴ *
          discardCosetKraus (C := C) q (.inr l)) (.inl (g₁, c₁)) h₂) = 0 := by
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun g _ ↦ ?_
        simp [discardCosetKraus]
      rw [hright, add_zero]
      rw [Finset.sum_eq_single c₁]
      · rw [Matrix.mul_apply, Finset.sum_eq_single g₁]
        · by_cases heq : h₂ = .inl (g₁, c₁)
          · subst heq; simp [discardCosetKraus]
          · simp [discardCosetKraus, heq, Ne.symm heq]
        · intro g _ hg
          have hne : (Sum.inl (g₁, c₁) : (G × C) ⊕ L) ≠ .inl (g, c₁) := by
            intro h; exact hg (Prod.mk.inj (Sum.inl.inj h)).1.symm
          simp [discardCosetKraus, hne]
        · intro h; exact absurd (Finset.mem_univ g₁) h
      · intro c _ hc
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun g _ ↦ ?_
        have hne : (Sum.inl (g₁, c₁) : (G × C) ⊕ L) ≠ .inl (g, c) := by
          intro h; exact hc (Prod.mk.inj (Sum.inl.inj h)).2.symm
        simp [discardCosetKraus, hne]
      · intro h; exact absurd (Finset.mem_univ c₁) h
  | inr l₁ =>
      have hleft : (∑ c : C, ((discardCosetKraus (C := C) q (.inl c))ᴴ *
          discardCosetKraus (C := C) q (.inl c)) (.inr l₁) h₂) = 0 := by
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun g _ ↦ ?_
        simp [discardCosetKraus]
      rw [hleft, zero_add]
      rw [Finset.sum_eq_single l₁]
      · rw [Matrix.mul_apply, Finset.sum_eq_single (q l₁)]
        · by_cases heq : h₂ = .inr l₁
          · subst heq; simp [discardCosetKraus]
          · simp [discardCosetKraus, heq, Ne.symm heq]
        · intro g _ hg
          simp [discardCosetKraus, hg]
        · intro h; exact absurd (Finset.mem_univ (q l₁)) h
      · intro l _ hl
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun g _ ↦ ?_
        simp [discardCosetKraus, hl.symm]
      · intro h; exact absurd (Finset.mem_univ l₁) h

/-- CPTP quantum channel discarding the coset register `C` (and mapping leakage `l ∈ L` to
`q l ∈ G`) via `discardCosetKraus`. -/
noncomputable def discardCosetChannel [Fintype G] [Fintype C] [Fintype L]
    [DecidableEq G] [DecidableEq C] [DecidableEq L]
    (q : L → G) (ρ : Matrix ((G × C) ⊕ L) ((G × C) ⊕ L) ℂ) : Matrix G G ℂ :=
  ∑ j : C ⊕ L, discardCosetKraus (C := C) q j * ρ * (discardCosetKraus (C := C) q j)ᴴ

/-- CPTP Kraus operators discarding the coset register `C` while keeping leakage `L` intact
as a separate orthogonal sector `G ⊕ L` (requiring no choice of map `L → G`). -/
noncomputable def discardCosetKeepLeakageKraus [DecidableEq G] [DecidableEq C] [DecidableEq L] :
    Option C → Matrix (G ⊕ L) ((G × C) ⊕ L) ℂ
  | some c => Matrix.of fun y h ↦ match y with
      | .inl g => if h = .inl (g, c) then 1 else 0
      | .inr _ => 0
  | none => Matrix.of fun y h ↦ match y with
      | .inl _ => 0
      | .inr l => if h = .inr l then 1 else 0

/-- Completeness relation for `discardCosetKeepLeakageKraus`. -/
theorem discardCosetKeepLeakageKraus_complete [Fintype G] [Fintype C] [Fintype L]
    [DecidableEq G] [DecidableEq C] [DecidableEq L] :
    ∑ j : Option C, (discardCosetKeepLeakageKraus (G := G) (C := C) (L := L) j)ᴴ *
      discardCosetKeepLeakageKraus (G := G) (C := C) (L := L) j = 1 := by
  ext h₁ h₂
  rw [Matrix.sum_apply, Fintype.sum_option]
  cases h₁ with
  | inl p₁ =>
      rcases p₁ with ⟨g₁, c₁⟩
      have hnone : ((discardCosetKeepLeakageKraus (G := G) (C := C) (L := L) none)ᴴ *
          discardCosetKeepLeakageKraus (G := G) (C := C) (L := L) none) (.inl (g₁, c₁)) h₂ = 0 := by
        rw [Matrix.mul_apply, Fintype.sum_sum_type]
        simp [discardCosetKeepLeakageKraus]
      rw [hnone, zero_add, Finset.sum_eq_single c₁]
      · rw [Matrix.mul_apply, Fintype.sum_sum_type]
        have hr : (∑ l : L, (discardCosetKeepLeakageKraus (G := G) (C := C) (L := L) (some c₁))ᴴ
            (.inl (g₁, c₁)) (.inr l) *
            discardCosetKeepLeakageKraus (G := G) (C := C) (L := L) (some c₁) (.inr l) h₂) = 0 := by
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          simp [discardCosetKeepLeakageKraus]
        rw [hr, add_zero, Finset.sum_eq_single g₁]
        · by_cases heq : h₂ = .inl (g₁, c₁)
          · subst heq; simp [discardCosetKeepLeakageKraus]
          · simp [discardCosetKeepLeakageKraus, heq, Ne.symm heq]
        · intro g _ hg
          have hne : (Sum.inl (g₁, c₁) : (G × C) ⊕ L) ≠ .inl (g, c₁) := by
            intro h; exact hg (Prod.mk.inj (Sum.inl.inj h)).1.symm
          simp [discardCosetKeepLeakageKraus, hne]
        · intro h; exact absurd (Finset.mem_univ g₁) h
      · intro c _ hc
        rw [Matrix.mul_apply, Fintype.sum_sum_type]
        have h1 : (∑ g : G, (discardCosetKeepLeakageKraus (G := G) (C := C) (L := L) (some c))ᴴ
            (.inl (g₁, c₁)) (.inl g) *
            discardCosetKeepLeakageKraus (G := G) (C := C) (L := L) (some c) (.inl g) h₂) = 0 := by
          refine Finset.sum_eq_zero fun g _ ↦ ?_
          have hne : (Sum.inl (g₁, c₁) : (G × C) ⊕ L) ≠ .inl (g, c) := by
            intro h; exact hc (Prod.mk.inj (Sum.inl.inj h)).2.symm
          simp [discardCosetKeepLeakageKraus, hne]
        have h2 : (∑ l : L, (discardCosetKeepLeakageKraus (G := G) (C := C) (L := L) (some c))ᴴ
            (.inl (g₁, c₁)) (.inr l) *
            discardCosetKeepLeakageKraus (G := G) (C := C) (L := L) (some c) (.inr l) h₂) = 0 := by
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          simp [discardCosetKeepLeakageKraus]
        rw [h1, h2, add_zero]
      · intro h; exact absurd (Finset.mem_univ c₁) h
  | inr l₁ =>
      have hsome : (∑ c : C,
          ((discardCosetKeepLeakageKraus (G := G) (C := C) (L := L) (some c))ᴴ *
            discardCosetKeepLeakageKraus (G := G) (C := C) (L := L) (some c))
            (.inr l₁) h₂) = 0 := by
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        rw [Matrix.mul_apply, Fintype.sum_sum_type]
        simp [discardCosetKeepLeakageKraus]
      rw [hsome, add_zero, Matrix.mul_apply, Fintype.sum_sum_type]
      have hl : (∑ g : G, (discardCosetKeepLeakageKraus (G := G) (C := C) (L := L) none)ᴴ
          (.inr l₁) (.inl g) *
          discardCosetKeepLeakageKraus (G := G) (C := C) (L := L) none (.inl g) h₂) = 0 := by
        refine Finset.sum_eq_zero fun g _ ↦ ?_
        simp [discardCosetKeepLeakageKraus]
      rw [hl, zero_add, Finset.sum_eq_single l₁]
      · by_cases heq : h₂ = .inr l₁
        · subst heq; simp [discardCosetKeepLeakageKraus]
        · simp [discardCosetKeepLeakageKraus, heq, Ne.symm heq]
      · intro l _ hl'
        simp [discardCosetKeepLeakageKraus, hl'.symm]
      · intro h; exact absurd (Finset.mem_univ l₁) h

/-- CPTP channel discarding `C` while keeping leakage `L` in the orthogonal sector `G ⊕ L`. -/
noncomputable def discardCosetKeepLeakageChannel [Fintype G] [Fintype C] [Fintype L]
    [DecidableEq G] [DecidableEq C] [DecidableEq L]
    (ρ : Matrix ((G × C) ⊕ L) ((G × C) ⊕ L) ℂ) : Matrix (G ⊕ L) (G ⊕ L) ℂ :=
  ∑ j : Option C, discardCosetKeepLeakageKraus (G := G) (C := C) (L := L) j * ρ *
    (discardCosetKeepLeakageKraus (G := G) (C := C) (L := L) j)ᴴ

/-- Ideal embedding of a state on `G` into `G ⊕ L` (zero leakage amplitude). -/
noncomputable def embedIdealOut (ψ : EuclideanSpace ℂ G) : EuclideanSpace ℂ (G ⊕ L) :=
  WithLp.toLp 2 fun
    | .inl g => ψ.ofLp g
    | .inr _ => 0

end QuantumCircuitStates

namespace ApproxEncodedPerm

section QuantumDeviation

variable {G E C L : Type*}

/-- Extension `w` of the unencoded permutation `u` to `H = (G × C) ⊕ L`, acting as `u` on `G`,
identity on `C`, and identity on `L` (`main.tex:262`). -/
def idealExtendedPerm (P : ApproxEncodedPerm G E C L) : Equiv.Perm ((G × C) ⊕ L) :=
  (P.unencodedPerm.prodCongr (Equiv.refl C)).sumCongr (Equiv.refl L)

/-- Actual circuit permutation `f⁻¹ ∘ v ∘ f` on `H = (G × C) ⊕ L` (`main.tex:277`). -/
def actualExtendedPerm (P : ApproxEncodedPerm G E C L) : Equiv.Perm ((G × C) ⊕ L) :=
  P.encoder.trans (P.encodedPerm.trans P.encoder.symm)

@[simp]
theorem idealExtendedPerm_inl (P : ApproxEncodedPerm G E C L) (g : G) (c : C) :
    P.idealExtendedPerm (.inl (g, c)) = .inl (P.unencodedPerm g, c) := by rfl

@[simp]
theorem idealExtendedPerm_symm_inl (P : ApproxEncodedPerm G E C L) (g : G) (c : C) :
    P.idealExtendedPerm.symm (.inl (g, c)) = .inl (P.unencodedPerm.symm g, c) := by rfl

@[simp]
theorem idealExtendedPerm_symm_inr (P : ApproxEncodedPerm G E C L) (l : L) :
    P.idealExtendedPerm.symm (.inr l) = .inr l := by rfl

@[simp]
theorem actualExtendedPerm_apply (P : ApproxEncodedPerm G E C L) (h : (G × C) ⊕ L) :
    P.actualExtendedPerm h = P.encoder.symm (P.encodedPerm (P.encoder h)) := by rfl

/-- Ideal circuit output `|ψ_desired_output⟩ = ∑ b_h |w(h)⟩` (`main.tex:271`). -/
noncomputable def desiredOutputState [Fintype C] (P : ApproxEncodedPerm G E C L)
    (ψ : EuclideanSpace ℂ G) : EuclideanSpace ℂ ((G × C) ⊕ L) :=
  applyPermState P.idealExtendedPerm (preparedInputState C L ψ)

/-- Actual circuit output `|ψ_actual_output⟩ = ∑ b_h |f⁻¹(v(f(h)))⟩` (`main.tex:275`). -/
noncomputable def actualOutputState [Fintype C] (P : ApproxEncodedPerm G E C L)
    (ψ : EuclideanSpace ℂ G) : EuclideanSpace ℂ ((G × C) ⊕ L) :=
  applyPermState P.actualExtendedPerm (preparedInputState C L ψ)

@[simp]
theorem desiredOutputState_inl [Fintype C] (P : ApproxEncodedPerm G E C L)
    (ψ : EuclideanSpace ℂ G) (g : G) (c : C) :
    (P.desiredOutputState ψ).ofLp (.inl (g, c)) =
      ψ.ofLp (P.unencodedPerm.symm g) * ((Real.sqrt (Fintype.card C) : ℂ))⁻¹ := by
  simp [desiredOutputState, preparedInputState_inl]

@[simp]
theorem desiredOutputState_inr [Fintype C] (P : ApproxEncodedPerm G E C L)
    (ψ : EuclideanSpace ℂ G) (l : L) :
    (P.desiredOutputState ψ).ofLp (.inr l) = 0 := by
  simp [desiredOutputState, preparedInputState_inr]

@[simp]
theorem actualOutputState_apply [Fintype C] (P : ApproxEncodedPerm G E C L)
    (ψ : EuclideanSpace ℂ G) (h : (G × C) ⊕ L) :
    (P.actualOutputState ψ).ofLp h =
      (preparedInputState C L ψ).ofLp (P.actualExtendedPerm.symm h) := by
  simp [actualOutputState]

theorem norm_desiredOutputState [Fintype G] [Fintype C] [Fintype L] [Nonempty C]
    (P : ApproxEncodedPerm G E C L) {ψ : EuclideanSpace ℂ G} (hψ : ‖ψ‖ = 1) :
    ‖P.desiredOutputState ψ‖ = 1 := by
  rw [desiredOutputState, norm_applyPermState, norm_preparedInputState hψ]

theorem norm_actualOutputState [Fintype G] [Fintype C] [Fintype L] [Nonempty C]
    (P : ApproxEncodedPerm G E C L) {ψ : EuclideanSpace ℂ G} (hψ : ‖ψ‖ = 1) :
    ‖P.actualOutputState ψ‖ = 1 := by
  rw [actualOutputState, norm_applyPermState, norm_preparedInputState hψ]

/-- Discarding the coset register from `pureState (desiredOutputState P ψ)` recovers the exact
ideal output `pureState (applyPermState P.unencodedPerm ψ)`. -/
theorem discardCosetChannel_desiredOutput [Fintype G] [Fintype C] [Fintype L] [Nonempty C]
    [DecidableEq G] [DecidableEq C] [DecidableEq L]
    (P : ApproxEncodedPerm G E C L) (q : L → G) (ψ : EuclideanSpace ℂ G) :
    discardCosetChannel q (pureState (P.desiredOutputState ψ)) =
      pureState (applyPermState P.unencodedPerm ψ) := by
  ext g₁ g₂
  unfold discardCosetChannel
  rw [Matrix.sum_apply, Fintype.sum_sum_type]
  have hleak : (∑ l : L, (discardCosetKraus (C := C) q (.inr l) *
      pureState (P.desiredOutputState ψ) *
      (discardCosetKraus (C := C) q (.inr l))ᴴ) g₁ g₂) = 0 := by
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun h₂ _ ↦ ?_
    rw [Matrix.mul_apply]
    have hzero : (∑ h₁ : (G × C) ⊕ L, discardCosetKraus (C := C) q (.inr l) g₁ h₁ *
        pureState (P.desiredOutputState ψ) h₁ h₂) = 0 := by
      refine Finset.sum_eq_zero fun h₁ _ ↦ ?_
      by_cases h1 : g₁ = q l ∧ h₁ = .inr l
      · rcases h1 with ⟨_, rfl⟩
        have hamp : (P.desiredOutputState ψ).ofLp (.inr l) = 0 := by
          simp [desiredOutputState, preparedInputState]
        simp [pureState_apply, hamp]
      · simp [discardCosetKraus, h1]
    rw [hzero, zero_mul]
  rw [hleak, add_zero]
  have hterm : ∀ c : C, (discardCosetKraus (C := C) q (.inl c) *
      pureState (P.desiredOutputState ψ) * (discardCosetKraus (C := C) q (.inl c))ᴴ) g₁ g₂ =
      (((Fintype.card C : ℝ)⁻¹ : ℝ) : ℂ) *
        pureState (applyPermState P.unencodedPerm ψ) g₁ g₂ := by
    intro c
    rw [Matrix.mul_apply, Finset.sum_eq_single (.inl (g₂, c))]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (.inl (g₁, c))]
      · have hCpos : (0 : ℝ) ≤ (Fintype.card C : ℝ) := Nat.cast_nonneg _
        simp only [discardCosetKraus, Matrix.of_apply, conjTranspose_apply, ↓reduceIte,
          star_one, one_mul, mul_one, pureState_apply, desiredOutputState, preparedInputState,
          applyPermState_apply, idealExtendedPerm_symm_inl, embedNonLeakage_inl,
          prodState_apply, uniformSuperposition_apply, star_mul', Complex.star_def,
          Complex.conj_ofReal]
        have hsqrt : ((((Real.sqrt (Fintype.card C))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt (Fintype.card C))⁻¹ : ℝ) : ℂ)) = (((Fintype.card C : ℝ)⁻¹ : ℝ) : ℂ) := by
          norm_cast
          rw [← mul_inv, Real.mul_self_sqrt hCpos]
        rw [← hsqrt]
        ring
      · intro h₁ _ hh₁
        simp [discardCosetKraus, hh₁]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro h₂ _ hh₂
      simp [discardCosetKraus, hh₂]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hCne : (Fintype.card C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [← mul_assoc]
  have hcancel : (Fintype.card C : ℂ) * (((Fintype.card C : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
    have : (((Fintype.card C : ℝ)⁻¹ : ℝ) : ℂ) = (Fintype.card C : ℂ)⁻¹ := by simp
    rw [this, mul_inv_cancel₀ hCne]
  rw [hcancel, one_mul]

/-- Discarding the coset register while preserving `L` sends `pureState (desiredOutputState P ψ)`
to `pureState (embedIdealOut (applyPermState P.unencodedPerm ψ))`. -/
theorem discardCosetKeepLeakageChannel_desiredOutput [Fintype G] [Fintype C] [Fintype L]
    [Nonempty C] [DecidableEq G] [DecidableEq C] [DecidableEq L]
    (P : ApproxEncodedPerm G E C L) (ψ : EuclideanSpace ℂ G) :
    discardCosetKeepLeakageChannel (pureState (P.desiredOutputState ψ)) =
      pureState (embedIdealOut (L := L) (applyPermState P.unencodedPerm ψ)) := by
  ext y₁ y₂
  unfold discardCosetKeepLeakageChannel
  rw [Matrix.sum_apply, Fintype.sum_option]
  have hnone : (discardCosetKeepLeakageKraus (G := G) (C := C) (L := L) none *
      pureState (P.desiredOutputState ψ) *
      (discardCosetKeepLeakageKraus (G := G) (C := C) (L := L) none)ᴴ) y₁ y₂ = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun h₂ _ ↦ ?_
    rw [Matrix.mul_apply]
    have hzero : (∑ h₁ : (G × C) ⊕ L, discardCosetKeepLeakageKraus (G := G) (C := C) (L := L)
        none y₁ h₁ * pureState (P.desiredOutputState ψ) h₁ h₂) = 0 := by
      refine Finset.sum_eq_zero fun h₁ _ ↦ ?_
      cases y₁ with
      | inl g₁ => simp [discardCosetKeepLeakageKraus]
      | inr l₁ =>
          by_cases h1 : h₁ = .inr l₁
          · subst h1
            have hamp : (P.desiredOutputState ψ).ofLp (.inr l₁) = 0 := by
              simp [desiredOutputState, preparedInputState]
            simp [pureState_apply, hamp]
          · simp [discardCosetKeepLeakageKraus, h1]
    rw [hzero, zero_mul]
  rw [hnone, zero_add]
  cases y₁ with
  | inr l₁ =>
      have h0 : (∑ c : C,
          (discardCosetKeepLeakageKraus (G := G) (C := C) (L := L) (some c) *
            pureState (P.desiredOutputState ψ) *
            (discardCosetKeepLeakageKraus (G := G) (C := C) (L := L) (some c))ᴴ)
            (.inr l₁) y₂) = 0 := by
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun h₂ _ ↦ ?_
        rw [Matrix.mul_apply]
        simp [discardCosetKeepLeakageKraus]
      rw [h0]
      simp [pureState_apply, embedIdealOut]
  | inl g₁ =>
      cases y₂ with
      | inr l₂ =>
          have h0 : (∑ c : C,
              (discardCosetKeepLeakageKraus (G := G) (C := C) (L := L) (some c) *
                pureState (P.desiredOutputState ψ) *
                (discardCosetKeepLeakageKraus (G := G) (C := C) (L := L) (some c))ᴴ)
                (.inl g₁) (.inr l₂)) = 0 := by
            refine Finset.sum_eq_zero fun c _ ↦ ?_
            rw [Matrix.mul_apply]
            refine Finset.sum_eq_zero fun h₂ _ ↦ ?_
            simp [discardCosetKeepLeakageKraus]
          rw [h0]
          simp [pureState_apply, embedIdealOut]
      | inl g₂ =>
          have hterm : ∀ c : C,
              (discardCosetKeepLeakageKraus (G := G) (C := C) (L := L) (some c) *
                pureState (P.desiredOutputState ψ) *
                (discardCosetKeepLeakageKraus (G := G) (C := C) (L := L) (some c))ᴴ)
                (.inl g₁) (.inl g₂) =
                (((Fintype.card C : ℝ)⁻¹ : ℝ) : ℂ) *
                  pureState (embedIdealOut (L := L) (applyPermState P.unencodedPerm ψ))
                    (.inl g₁) (.inl g₂) := by
            intro c
            rw [Matrix.mul_apply, Finset.sum_eq_single (.inl (g₂, c))]
            · rw [Matrix.mul_apply, Finset.sum_eq_single (.inl (g₁, c))]
              · have hCpos : (0 : ℝ) ≤ (Fintype.card C : ℝ) := Nat.cast_nonneg _
                simp only [discardCosetKeepLeakageKraus, Matrix.of_apply, conjTranspose_apply,
                  ↓reduceIte, star_one, one_mul, mul_one, pureState_apply, desiredOutputState,
                  preparedInputState, applyPermState_apply, idealExtendedPerm_symm_inl,
                  embedNonLeakage_inl, prodState_apply, uniformSuperposition_apply,
                  embedIdealOut, star_mul', Complex.star_def, Complex.conj_ofReal]
                have hsqrt : ((((Real.sqrt (Fintype.card C))⁻¹ : ℝ) : ℂ) *
                    (((Real.sqrt (Fintype.card C))⁻¹ : ℝ) : ℂ)) =
                    (((Fintype.card C : ℝ)⁻¹ : ℝ) : ℂ) := by
                  norm_cast
                  rw [← mul_inv, Real.mul_self_sqrt hCpos]
                rw [← hsqrt]
                ring
              · intro h₁ _ hh₁
                simp [discardCosetKeepLeakageKraus, hh₁]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro h₂ _ hh₂
              simp [discardCosetKeepLeakageKraus, hh₂]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hCne : (Fintype.card C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
          rw [← mul_assoc]
          have hcancel : (Fintype.card C : ℂ) * (((Fintype.card C : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
            have : (((Fintype.card C : ℝ)⁻¹ : ℝ) : ℂ) = (Fintype.card C : ℂ)⁻¹ := by simp
            rw [this, mul_inv_cancel₀ hCne]
          rw [hcancel, one_mul]

/-- Core fidelity lower bound in the proof of Theorem 2.7 (`main.tex:317-324`):
if `Dev(P) ≤ ε`, then the overlap between the ideal output state and actual output state
satisfies `‖⟪ψ_desired, ψ_actual⟫‖ ≥ 1 - 2ε`. -/
theorem quantum_deviation_fidelity [Fintype G] [Fintype C] [Fintype L] [Nonempty C]
    (P : ApproxEncodedPerm G E C L) {ε : ℝ} (hdev : P.dev ≤ ε)
    {ψ : EuclideanSpace ℂ G} (hψ : ‖ψ‖ = 1) :
    1 - 2 * ε ≤ ‖inner ℂ (P.desiredOutputState ψ) (P.actualOutputState ψ)‖ := by
  classical
  -- Step 1: Rewrite the inner product as ⟪b', b⟫ where p = w⁻¹ ∘ f⁻¹ ∘ v ∘ f.
  let b : EuclideanSpace ℂ ((G × C) ⊕ L) := preparedInputState C L ψ
  let p : Equiv.Perm ((G × C) ⊕ L) := P.actualExtendedPerm.trans P.idealExtendedPerm.symm
  let b' : EuclideanSpace ℂ ((G × C) ⊕ L) := applyPermState p.symm b
  have hb_norm : ‖b‖ = 1 := norm_preparedInputState hψ
  have hb'_norm : ‖b'‖ = 1 := by
    rw [show b' = applyPermState p.symm b from rfl, norm_applyPermState, hb_norm]
  have hinner_eq : inner ℂ (P.desiredOutputState ψ) (P.actualOutputState ψ) = inner ℂ b' b := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct]
    simp only [Pi.star_apply]
    have hreidx := Equiv.sum_comp P.actualExtendedPerm
      (fun y : (G × C) ⊕ L ↦
        (P.actualOutputState ψ).ofLp y * star ((P.desiredOutputState ψ).ofLp y))
    rw [← hreidx]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    simp only [desiredOutputState, actualOutputState, applyPermState_apply,
      Equiv.symm_apply_apply, b', p, b, Equiv.symm_symm, Equiv.trans_apply]
  -- Step 2: Show b' and b agree on the non-deviated set K = { inl (g, c) | c ∉ Deviated_g(P) }.
  let K : Set ((G × C) ⊕ L) := { h | ∃ g c, h = .inl (g, c) ∧ c ∉ P.deviated g }
  have hsub_eq : subvecCoords b' K = subvecCoords b K := by
    ext h
    by_cases hh : h ∈ K
    · rw [subvecCoords_apply_of_mem b' hh, subvecCoords_apply_of_mem b hh]
      rcases hh with ⟨g, c, rfl, hc⟩
      obtain ⟨c', hc'⟩ := (P.not_mem_deviated_iff_symm).mp hc
      have hp_eq : p (.inl (g, c)) = .inl (g, c') := by
        simp only [p, Equiv.trans_apply, actualExtendedPerm_apply]
        rw [hc', idealExtendedPerm_symm_inl, Equiv.symm_apply_apply]
      simp only [b', applyPermState_apply, Equiv.symm_symm, hp_eq, b, preparedInputState,
        embedNonLeakage_inl, prodState_apply, uniformSuperposition_apply]
    · rw [subvecCoords_apply_of_not_mem b' hh, subvecCoords_apply_of_not_mem b hh]
  -- Step 3: Apply Lemma 2.6 (`subvector_dot_product_coords`).
  have hlem : 2 * ‖subvecCoords b K‖ ^ 2 - 1 ≤ ‖inner ℂ b' b‖ := by
    rw [← hsub_eq]
    exact subvector_dot_product_coords hb'_norm hb_norm hsub_eq
  -- Step 4: Lower-bound ‖subvecCoords b K‖² by 1 - ε.
  have hCpos : (0 : ℝ) < (Fintype.card C : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hK_norm : 1 - ε ≤ ‖subvecCoords b K‖ ^ 2 := by
    rw [norm_subvecCoords_sq b K, Fintype.sum_sum_type]
    have hR : (∑ l : L, if (Sum.inr l : (G × C) ⊕ L) ∈ K then
        ‖b.ofLp (.inr l)‖ ^ 2 else 0) = 0 := by
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hnot : (Sum.inr l : (G × C) ⊕ L) ∉ K := by
        rintro ⟨_, _, h, _⟩
        cases h
      simp [hnot]
    rw [hR, add_zero, Fintype.sum_prod_type]
    have hinner_sum : ∀ g : G,
        (∑ c : C, if (Sum.inl (g, c) : (G × C) ⊕ L) ∈ K then
            ‖b.ofLp (.inl (g, c))‖ ^ 2 else 0) =
          (1 - ((P.deviated g).ncard : ℝ) / (Fintype.card C : ℝ)) * ‖ψ.ofLp g‖ ^ 2 := by
      intro g
      have hmem : ∀ c : C, ((Sum.inl (g, c) : (G × C) ⊕ L) ∈ K) ↔ c ∉ P.deviated g := by
        intro c
        constructor
        · rintro ⟨g', c', heq, hc'⟩
          rcases Prod.mk.inj (Sum.inl.inj heq) with ⟨rfl, rfl⟩
          exact hc'
        · intro hc
          exact ⟨g, c, rfl, hc⟩
      have hamp : ∀ c : C, ‖b.ofLp (.inl (g, c))‖ ^ 2 =
          ‖ψ.ofLp g‖ ^ 2 / (Fintype.card C : ℝ) := by
        intro c
        simp only [b, preparedInputState, embedNonLeakage_inl, prodState_apply,
          uniformSuperposition_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
          Real.sq_sqrt hCpos.le, div_eq_mul_inv]
      have hsum_eq : (∑ c : C, if (Sum.inl (g, c) : (G × C) ⊕ L) ∈ K then
            ‖b.ofLp (.inl (g, c))‖ ^ 2 else 0) =
          ((Finset.univ.filter fun c : C ↦ c ∉ P.deviated g).card : ℝ) *
            (‖ψ.ofLp g‖ ^ 2 / (Fintype.card C : ℝ)) := by
        rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        by_cases hc : c ∉ P.deviated g
        · simp [(hmem c).mpr hc, hc, hamp c]
        · simp [show ¬((Sum.inl (g, c) : (G × C) ⊕ L) ∈ K) from mt (hmem c).mp hc, hc]
      rw [hsum_eq]
      have hcompl : (Finset.univ.filter fun c : C ↦ c ∉ P.deviated g).card +
          (P.deviated g).ncard = Fintype.card C := by
        have hdisj : Disjoint (Finset.univ.filter fun c : C ↦ c ∉ P.deviated g)
            (Finset.univ.filter fun c : C ↦ c ∈ P.deviated g) := by
          rw [Finset.disjoint_filter]
          intro c _ hnot hmem
          exact hnot hmem
        have hunion : (Finset.univ.filter fun c : C ↦ c ∉ P.deviated g) ∪
            (Finset.univ.filter fun c : C ↦ c ∈ P.deviated g) = Finset.univ := by
          ext c
          simp [em']
        have h1 : (Finset.univ.filter fun c : C ↦ c ∉ P.deviated g).card +
            (Finset.univ.filter fun c : C ↦ c ∈ P.deviated g).card = Fintype.card C := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
        have h2 : (Finset.univ.filter fun c : C ↦ c ∈ P.deviated g).card =
            (P.deviated g).ncard := by
          rw [Set.ncard_eq_toFinset_card']
          congr 1
          ext c
          simp
        rw [← h2]
        exact h1
      have hcompl_real : ((Finset.univ.filter fun c : C ↦ c ∉ P.deviated g).card : ℝ) =
          (Fintype.card C : ℝ) - ((P.deviated g).ncard : ℝ) := by
        have : (((Finset.univ.filter fun c : C ↦ c ∉ P.deviated g).card : ℝ) +
            ((P.deviated g).ncard : ℝ)) = (Fintype.card C : ℝ) := by
          exact_mod_cast hcompl
        linarith
      rw [hcompl_real]
      field_simp [hCpos.ne']
    have hpsi_sum : ∑ g : G, ‖ψ.ofLp g‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
    calc 1 - ε
        = (1 - ε) * ∑ g : G, ‖ψ.ofLp g‖ ^ 2 := by rw [hpsi_sum, mul_one]
      _ = ∑ g : G, (1 - ε) * ‖ψ.ofLp g‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ ∑ g : G, (1 - ((P.deviated g).ncard : ℝ) / (Fintype.card C : ℝ)) * ‖ψ.ofLp g‖ ^ 2 := by
          refine Finset.sum_le_sum fun g _ ↦ ?_
          have hg : ((P.deviated g).ncard : ℝ) / (Fintype.card C : ℝ) ≤ ε :=
            (P.deviated_ncard_div_le_dev g).trans hdev
          gcongr
      _ = ∑ g : G, ∑ c : C,
            if (Sum.inl (g, c) : (G × C) ⊕ L) ∈ K then ‖b.ofLp (.inl (g, c))‖ ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun g _ ↦ (hinner_sum g).symm
  rw [hinner_eq]
  linarith

/-- Helper algebraic inequality: if `0 ≤ ε`, `0 ≤ d`, and `1 - 2ε ≤ d`, then
`√(1 - d²) ≤ 2√ε` (valid for all `ε ≥ 0`, including `ε > 1/2`). -/
private theorem sqrt_one_sub_sq_le_two_sqrt {ε d : ℝ} (hε : 0 ≤ ε) (hd0 : 0 ≤ d)
    (hd : 1 - 2 * ε ≤ d) : Real.sqrt (1 - d ^ 2) ≤ 2 * Real.sqrt ε := by
  by_cases hhalf : ε ≤ 1 / 2
  · have h12 : 0 ≤ 1 - 2 * ε := by linarith
    have hsq : (1 - 2 * ε) ^ 2 ≤ d ^ 2 := by nlinarith
    have hbound : 1 - d ^ 2 ≤ 4 * ε := by nlinarith
    calc Real.sqrt (1 - d ^ 2)
        ≤ Real.sqrt (4 * ε) := Real.sqrt_le_sqrt hbound
      _ = Real.sqrt (2 ^ 2 * ε) := by ring_nf
      _ = 2 * Real.sqrt ε := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  · push Not at hhalf
    have h1 : Real.sqrt (1 - d ^ 2) ≤ 1 := by
      calc Real.sqrt (1 - d ^ 2)
          ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith)
        _ = 1 := Real.sqrt_one
    have h2 : 1 ≤ 2 * Real.sqrt ε := by
      have hsq : (1 : ℝ) ≤ (2 * Real.sqrt ε) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hε]
        linarith
      nlinarith [Real.sqrt_nonneg ε]
    linarith

/-- **Theorem 2.7 (Pure-state form before discarding `C`)** (`theorem:quantum-deviation`,
`main.tex:331-336`):
if `Dev(P) ≤ ε`, then the trace distance between `|ψ_desired_output⟩` and `|ψ_actual_output⟩`
on `H = (G × C) ⊕ L` is at most `2 √ε`. -/
theorem quantum_deviation_pure [Fintype G] [Fintype C] [Fintype L] [Nonempty C]
    [DecidableEq G] [DecidableEq C] [DecidableEq L]
    (P : ApproxEncodedPerm G E C L) {ε : ℝ} (hdev : P.dev ≤ ε)
    {ψ : EuclideanSpace ℂ G} (hψ : ‖ψ‖ = 1) :
    traceDistance (pureState (P.desiredOutputState ψ)) (pureState (P.actualOutputState ψ)) ≤
      2 * Real.sqrt ε := by
  have hε : 0 ≤ ε := P.dev_nonneg.trans hdev
  have hf := P.quantum_deviation_fidelity hdev hψ
  calc traceDistance (pureState (P.desiredOutputState ψ)) (pureState (P.actualOutputState ψ))
      ≤ Real.sqrt (1 - ‖inner ℂ (P.desiredOutputState ψ) (P.actualOutputState ψ)‖ ^ 2) :=
        traceDistance_pureState_le _ _ (P.norm_desiredOutputState hψ) (P.norm_actualOutputState hψ)
    _ ≤ 2 * Real.sqrt ε := sqrt_one_sub_sq_le_two_sqrt hε (norm_nonneg _) hf

/-- **Theorem 2.7** (`theorem:quantum-deviation`):
a quantum circuit that prepares a uniform superposition over `C`, performs `f⁻¹ ∘ v ∘ f`, and
discards the coset register `C` has trace distance from the ideal output
`pureState (applyPermState P.unencodedPerm ψ)` of at most `2 √ε` whenever `Dev(P) ≤ ε`. -/
theorem quantum_deviation [Fintype G] [Fintype C] [Fintype L] [Nonempty C]
    [DecidableEq G] [DecidableEq C] [DecidableEq L]
    (P : ApproxEncodedPerm G E C L) {ε : ℝ} (hdev : P.dev ≤ ε)
    (q : L → G) {ψ : EuclideanSpace ℂ G} (hψ : ‖ψ‖ = 1) :
    traceDistance (pureState (applyPermState P.unencodedPerm ψ))
      (discardCosetChannel q (pureState (P.actualOutputState ψ))) ≤ 2 * Real.sqrt ε := by
  rw [← P.discardCosetChannel_desiredOutput q ψ]
  calc traceDistance (discardCosetChannel q (pureState (P.desiredOutputState ψ)))
        (discardCosetChannel q (pureState (P.actualOutputState ψ)))
      ≤ traceDistance (pureState (P.desiredOutputState ψ)) (pureState (P.actualOutputState ψ)) :=
        traceDistance_kraus_le Finset.univ (discardCosetKraus q)
          (discardCosetKraus_complete q) _ _
    _ ≤ 2 * Real.sqrt ε := P.quantum_deviation_pure hdev hψ

/-- **Theorem 2.7 (Leakage-preserving discard form)** (`theorem:quantum-deviation`):
discarding `C` while retaining any leakage `L` in the orthogonal sector `G ⊕ L` (requiring no
choice of map `L → G`) gives trace distance at most `2 √ε` from the ideal output. -/
theorem quantum_deviation_keepLeakage [Fintype G] [Fintype C] [Fintype L] [Nonempty C]
    [DecidableEq G] [DecidableEq C] [DecidableEq L]
    (P : ApproxEncodedPerm G E C L) {ε : ℝ} (hdev : P.dev ≤ ε)
    {ψ : EuclideanSpace ℂ G} (hψ : ‖ψ‖ = 1) :
    traceDistance (pureState (embedIdealOut (L := L) (applyPermState P.unencodedPerm ψ)))
      (discardCosetKeepLeakageChannel (pureState (P.actualOutputState ψ))) ≤ 2 * Real.sqrt ε := by
  rw [← P.discardCosetKeepLeakageChannel_desiredOutput ψ]
  calc traceDistance
        (discardCosetKeepLeakageChannel (pureState (P.desiredOutputState ψ)))
        (discardCosetKeepLeakageChannel (pureState (P.actualOutputState ψ)))
      ≤ traceDistance (pureState (P.desiredOutputState ψ)) (pureState (P.actualOutputState ψ)) :=
        traceDistance_kraus_le Finset.univ discardCosetKeepLeakageKraus
          discardCosetKeepLeakageKraus_complete _ _
    _ ≤ 2 * Real.sqrt ε := P.quantum_deviation_pure hdev hψ

/-- **Theorem 2.7 (Leakage-free partial-trace form)** (`theorem:quantum-deviation`):
whenever the leakage space `L` is empty (e.g. oblivious carry runways and nested non-modular
runways), discarding `C` is literally the standard partial trace
`Cslib.Quantum.partialTraceRight`, with trace distance at most `2 √ε`. -/
theorem quantum_deviation_partialTrace [Fintype G] [Fintype C] [Nonempty C] [DecidableEq G]
    [IsEmpty L] (P : ApproxEncodedPerm G E C L) {ε : ℝ} (hdev : P.dev ≤ ε)
    {ψ : EuclideanSpace ℂ G} (hψ : ‖ψ‖ = 1) :
    traceDistance (pureState (applyPermState P.unencodedPerm ψ))
      (partialTraceRight (pureState (restrictNonLeakage (P.actualOutputState ψ)))) ≤
        2 * Real.sqrt ε := by
  classical
  have : Fintype L := Fintype.ofIsEmpty
  have hchan :
      partialTraceRight (pureState (restrictNonLeakage (P.actualOutputState ψ))) =
        discardCosetChannel isEmptyElim (pureState (P.actualOutputState ψ)) := by
    ext g₁ g₂
    rw [partialTraceRight_apply, discardCosetChannel, Matrix.sum_apply, Fintype.sum_sum_type]
    have hR : (∑ l : L, (discardCosetKraus (G := G) (C := C) (L := L) isEmptyElim
        (.inr l) * pureState (P.actualOutputState ψ) *
        (discardCosetKraus (G := G) (C := C) (L := L) isEmptyElim (.inr l))ᴴ) g₁ g₂) = 0 := by
      simp
    rw [hR, add_zero]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single (.inl (g₂, c))]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (.inl (g₁, c))]
      · simp [discardCosetKraus, pureState_apply]
      · intro h₁ _ hh₁; simp [discardCosetKraus, hh₁]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro h₂ _ hh₂; simp [discardCosetKraus, hh₂]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hchan]
  exact P.quantum_deviation hdev isEmptyElim hψ

end QuantumDeviation

end ApproxEncodedPerm

end Papers.arxiv_1905_08488
