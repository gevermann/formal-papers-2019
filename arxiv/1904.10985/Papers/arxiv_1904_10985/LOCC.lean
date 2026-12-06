module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debbie Leung, Andreas Winter, Nengkun Yu,
   "LOCC protocols with bounded width per round optimize convex functions", arXiv:1904.10985,
   https://arxiv.org/abs/1904.10985, DOI: https://doi.org/10.1142/S0129055X21500136. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix.Isometry
import Papers.arxiv_1904_10985.MatrixSum
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Multipartite quantum systems, ensembles, and fine-grained LOCC protocol trees

This module formalizes Section 2 (`primer`) of Leung, Winter, and Yu (`arXiv:1904.10985`):

- **Multipartite systems**: `MultiIdx d` indexes the computational basis of
  `⨂_{j : Fin m} ℂ^{d j}`, with `localOp` embedding a local operator on party `p` via
  Kronecker product with the identity on all other parties (`RestIdx d p`).
- **Quantum state ensembles**: `StateEnsemble m d₀ n` models `{p₁ ρ₁, …, pₙ ρₙ}` using
  `Cslib.Quantum.IsDensityMatrix`.
- **Fine-grained LOCC protocols**: `FineGrainedLOCC m d₀ O` represents a (possibly infinite-depth,
  possibly countably-branching) rooted tree where each internal vertex assigns an acting party and
  a Kraus-rank-1 local measurement (`HasSum (fun k => (kraus v k)ᴴ * kraus v k) 1`) with
  potentially varying output local dimensions, and each leaf assigns a coarse-grained outcome in
  `O`. Paths `v : List ℕ` store the most recent branch at the head (`k :: v` is child `k` of `v`).
- **Cumulative CP maps, termination, and state discrimination**: `cumKraus`, `cumCP`, `Terminates`,
  `prefixSuccessProb`, `successProb`, `tendsto_prefixSuccessProb_successProb`, `scaleKraus`, and
  `totalWidth_le_of_hasDepthAtMost`.
-/

public section

namespace Papers.arxiv_1904_10985

open scoped BigOperators MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator Topology
open Matrix Finset Set

/-! ### 1. Multipartite Hilbert space indexing and local operators -/

section Multipartite

/-- Computational basis index type of the multipartite Hilbert space `⨂_{j : Fin m} ℂ^{d j}`. -/
abbrev MultiIdx {m : ℕ} (d : Fin m → ℕ) : Type :=
  (j : Fin m) → Fin (d j)

/-- Computational basis index type of all parties other than `p`. -/
abbrev RestIdx {m : ℕ} (d : Fin m → ℕ) (p : Fin m) : Type :=
  (j : {j : Fin m // j ≠ p}) → Fin (d j.1)

/-- Canonical bijection splitting party `p` from the remaining parties. -/
def splitParty {m : ℕ} (d : Fin m → ℕ) (p : Fin m) :
    MultiIdx d ≃ Fin (d p) × RestIdx d p where
  toFun x := (x p, fun j => x j.1)
  invFun y j := if h : j = p then h ▸ y.1 else y.2 ⟨j, h⟩
  left_inv x := by
    funext j
    by_cases h : j = p
    · subst h; simp
    · simp [h]
  right_inv y := by
    rcases y with ⟨a, b⟩
    ext
    · simp
    · rename_i j
      simp [j.2]

/-- Canonical bijection splitting party `p` (with updated dimension `d'`) from the remaining
parties (whose dimensions are unchanged). -/
def splitPartyUpdate {m : ℕ} (d : Fin m → ℕ) (p : Fin m) (d' : ℕ) :
    MultiIdx (Function.update d p d') ≃ Fin d' × RestIdx d p where
  toFun x :=
    (Fin.cast (Function.update_self p d' d) (x p),
     fun j => Fin.cast (Function.update_of_ne j.2 d' d) (x j.1))
  invFun y j :=
    if h : j = p then
      Fin.cast (by rw [h, Function.update_self]) y.1
    else
      Fin.cast (Function.update_of_ne h d' d).symm (y.2 ⟨j, h⟩)
  left_inv x := by
    funext j
    by_cases h : j = p
    · subst h
      simp [Fin.cast_cast]
    · simp [h, Fin.cast_cast]
  right_inv y := by
    rcases y with ⟨a, b⟩
    ext
    · simp
    · rename_i j
      simp [j.2]

theorem splitParty_fst {m : ℕ} (d : Fin m → ℕ) (p : Fin m) (x : MultiIdx d) :
    (splitParty d p x).1 = x p := by rfl

theorem splitParty_snd {m : ℕ} (d : Fin m → ℕ) (p : Fin m) (x : MultiIdx d)
    (j : {j : Fin m // j ≠ p}) : (splitParty d p x).2 j = x j.1 := by rfl

theorem splitPartyUpdate_fst {m : ℕ} (d : Fin m → ℕ) (p : Fin m) (d' : ℕ)
    (x : MultiIdx (Function.update d p d')) :
    (splitPartyUpdate d p d' x).1 = Fin.cast (Function.update_self p d' d) (x p) := by rfl

theorem splitPartyUpdate_snd {m : ℕ} (d : Fin m → ℕ) (p : Fin m) (d' : ℕ)
    (x : MultiIdx (Function.update d p d')) (j : {j : Fin m // j ≠ p}) :
    (splitPartyUpdate d p d' x).2 j = Fin.cast (Function.update_of_ne j.2 d' d) (x j.1) := by rfl

/-- Local operator `A : Matrix (Fin d') (Fin (d p)) ℂ` on party `p`, tensored with the identity
on all other parties. -/
noncomputable def localOp {m : ℕ} {d : Fin m → ℕ} (p : Fin m) {d' : ℕ}
    (A : Matrix (Fin d') (Fin (d p)) ℂ) :
    Matrix (MultiIdx (Function.update d p d')) (MultiIdx d) ℂ :=
  (A ⊗ₖ (1 : Matrix (RestIdx d p) (RestIdx d p) ℂ)).submatrix
    (splitPartyUpdate d p d') (splitParty d p)

/-- Local operator on party `p` preserving the local dimension `d p`. -/
noncomputable def localOpSame {m : ℕ} {d : Fin m → ℕ} (p : Fin m)
    (M : Matrix (Fin (d p)) (Fin (d p)) ℂ) :
    Matrix (MultiIdx d) (MultiIdx d) ℂ :=
  (M ⊗ₖ (1 : Matrix (RestIdx d p) (RestIdx d p) ℂ)).submatrix
    (splitParty d p) (splitParty d p)

/-- `localOpSame p` as a `ℂ`-linear map (hence also `ℝ`-linear and continuous). -/
noncomputable def localOpSameLinearMap {m : ℕ} {d : Fin m → ℕ} (p : Fin m) :
    Matrix (Fin (d p)) (Fin (d p)) ℂ →ₗ[ℂ] Matrix (MultiIdx d) (MultiIdx d) ℂ where
  toFun := localOpSame p
  map_add' A B := by
    ext x y
    simp only [localOpSame, submatrix_apply, kroneckerMap_apply, Matrix.add_apply, add_mul]
  map_smul' c A := by
    ext x y
    simp only [localOpSame, submatrix_apply, kroneckerMap_apply, Matrix.smul_apply,
      smul_eq_mul, RingHom.id_apply, mul_assoc]

theorem localOpSame_zero {m : ℕ} {d : Fin m → ℕ} (p : Fin m) :
    localOpSame p (0 : Matrix (Fin (d p)) (Fin (d p)) ℂ) = 0 :=
  (localOpSameLinearMap p).map_zero

theorem localOpSame_one {m : ℕ} {d : Fin m → ℕ} (p : Fin m) :
    localOpSame p (1 : Matrix (Fin (d p)) (Fin (d p)) ℂ) = 1 := by
  ext x y
  simp only [localOpSame, submatrix_apply, one_kronecker_one, Matrix.one_apply,
    (splitParty d p).injective.eq_iff]

theorem localOpSame_add {m : ℕ} {d : Fin m → ℕ} (p : Fin m)
    (A B : Matrix (Fin (d p)) (Fin (d p)) ℂ) :
    localOpSame p (A + B) = localOpSame p A + localOpSame p B :=
  (localOpSameLinearMap p).map_add A B

theorem localOpSame_smul_real {m : ℕ} {d : Fin m → ℕ} (p : Fin m) (c : ℝ)
    (A : Matrix (Fin (d p)) (Fin (d p)) ℂ) :
    localOpSame p (c • A) = c • localOpSame p A := by
  ext x y
  simp only [localOpSame, submatrix_apply, kroneckerMap_apply, Matrix.smul_apply,
    Complex.real_smul, mul_assoc]

theorem localOp_zero {m : ℕ} {d : Fin m → ℕ} (p : Fin m) {d' : ℕ} :
    localOp (d := d) p (0 : Matrix (Fin d') (Fin (d p)) ℂ) = 0 := by
  ext x y
  simp [localOp]

theorem localOp_smul_real {m : ℕ} {d : Fin m → ℕ} (p : Fin m) {d' : ℕ} (c : ℝ)
    (A : Matrix (Fin d') (Fin (d p)) ℂ) :
    localOp p (c • A) = c • localOp p A := by
  ext x y
  simp only [localOp, submatrix_apply, kroneckerMap_apply, Matrix.smul_apply,
    Complex.real_smul, mul_assoc]

/-- The Gram product `(localOp p A)ᴴ * localOp p B` equals `localOpSame p (Aᴴ * B)`. -/
theorem localOp_conjTranspose_mul {m : ℕ} {d : Fin m → ℕ} (p : Fin m) {d' : ℕ}
    (A B : Matrix (Fin d') (Fin (d p)) ℂ) :
    (localOp p A)ᴴ * localOp p B = localOpSame p (Aᴴ * B) := by
  simp only [localOp, localOpSame, conjTranspose_submatrix, conjTranspose_kronecker,
    conjTranspose_one]
  rw [submatrix_mul_equiv _ _ (splitParty d p) (splitPartyUpdate d p d') (splitParty d p),
    ← mul_kronecker_mul, Matrix.one_mul]

/-- Completeness of local Kraus operators lifts directly to global completeness. -/
theorem hasSum_localOp_conjTranspose_mul_self {m : ℕ} {d : Fin m → ℕ} (p : Fin m)
    {ι : Type*} {d' : ι → ℕ} {A : ∀ k, Matrix (Fin (d' k)) (Fin (d p)) ℂ}
    (hsum : HasSum (fun k => (A k)ᴴ * A k) 1) :
    HasSum (fun k => (localOp p (A k))ᴴ * localOp p (A k)) 1 := by
  have hL : Continuous (localOpSameLinearMap (d := d) p) :=
    ((localOpSameLinearMap (d := d) p).restrictScalars ℝ).continuous_of_finiteDimensional
  have h1 := hsum.map (localOpSameLinearMap (d := d) p) hL
  rw [show localOpSameLinearMap (d := d) p 1 = 1 from localOpSame_one p] at h1
  refine h1.congr_fun fun k => ?_
  exact localOp_conjTranspose_mul p (A k) (A k)

/-- Reduced density matrix of party `p` obtained by tracing out all other parties. -/
noncomputable def reducedState {m : ℕ} {d : Fin m → ℕ} (p : Fin m)
    (ρ : Matrix (MultiIdx d) (MultiIdx d) ℂ) : Matrix (Fin (d p)) (Fin (d p)) ℂ :=
  Cslib.Quantum.partialTraceRight
    (ρ.submatrix (splitParty d p).symm (splitParty d p).symm)

/-- The trace of a local operator against a multipartite state equals the local trace against
the reduced state of party `p`. -/
theorem trace_localOpSame_mul {m : ℕ} {d : Fin m → ℕ} (p : Fin m)
    (M : Matrix (Fin (d p)) (Fin (d p)) ℂ) (ρ : Matrix (MultiIdx d) (MultiIdx d) ℂ) :
    (localOpSame p M * ρ).trace = (M * reducedState p ρ).trace := by
  let e := splitParty d p
  have h1 : (localOpSame p M * ρ).trace =
      ((M ⊗ₖ (1 : Matrix (RestIdx d p) (RestIdx d p) ℂ)) *
        ρ.submatrix e.symm e.symm).trace := by
    have hmul : localOpSame p M * ρ =
        ((M ⊗ₖ (1 : Matrix (RestIdx d p) (RestIdx d p) ℂ)) *
          ρ.submatrix e.symm e.symm).submatrix e e := by
      have hρ : ρ = (ρ.submatrix e.symm e.symm).submatrix e e := by
        ext x y; simp [e]
      change ((M ⊗ₖ (1 : Matrix (RestIdx d p) (RestIdx d p) ℂ)).submatrix e e) * ρ = _
      conv_lhs => rw [hρ]
      exact submatrix_mul_equiv (M ⊗ₖ (1 : Matrix (RestIdx d p) (RestIdx d p) ℂ))
        (ρ.submatrix e.symm e.symm) e e e
    rw [hmul, Matrix.trace, Matrix.trace]
    simp only [diag_apply, submatrix_apply]
    let N : Matrix (Fin (d p) × RestIdx d p) (Fin (d p) × RestIdx d p) ℂ :=
      (M ⊗ₖ (1 : Matrix (RestIdx d p) (RestIdx d p) ℂ)) * ρ.submatrix e.symm e.symm
    exact e.sum_comp (fun y => N y y)
  rw [h1]
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, reducedState, Cslib.Quantum.partialTraceRight_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

/-- The trace of a reduced state equals the trace of the global state. -/
theorem trace_reducedState {m : ℕ} {d : Fin m → ℕ} (p : Fin m)
    (ρ : Matrix (MultiIdx d) (MultiIdx d) ℂ) :
    (reducedState p ρ).trace = ρ.trace := by
  rw [← Matrix.one_mul (reducedState p ρ), ← trace_localOpSame_mul, localOpSame_one,
    Matrix.one_mul]

/-- A local operator `localOp p A` commutes past an arbitrary operator `V` on another party
when we track local isometries per party. -/
noncomputable def prodOp {m : ℕ} {d r : Fin m → ℕ}
    (V : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r j)) ℂ) :
    Matrix (MultiIdx d) (MultiIdx r) ℂ :=
  Matrix.of fun y x => ∏ j : Fin m, V j (y j) (x j)

/-- Product of local isometries is a global isometry. -/
theorem prodOp_conjTranspose_mul_self {m : ℕ} {d r : Fin m → ℕ}
    (V : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r j)) ℂ)
    (hV : ∀ j, (V j)ᴴ * V j = 1) :
    (prodOp V)ᴴ * prodOp V = 1 := by
  ext x₁ x₂
  simp only [Matrix.mul_apply, conjTranspose_apply, prodOp, Matrix.of_apply, Matrix.one_apply,
    star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j k => star (V j k (x₁ j)) * V j k (x₂ j))]
  have hfac : ∀ j : Fin m,
      ∑ k : Fin (d j), star (V j k (x₁ j)) * V j k (x₂ j) = if x₁ j = x₂ j then 1 else 0 :=
    fun j => by
      have h := congrFun (congrFun (hV j) (x₁ j)) (x₂ j)
      simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using h
  simp_rw [hfac]
  by_cases hx : x₁ = x₂
  · subst hx; simp
  · rw [ite_eq_right_iff.mpr fun h => absurd h hx]
    have hex : ∃ j, x₁ j ≠ x₂ j := by
      by_contra hall
      push Not at hall
      exact hx (funext hall)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.mpr fun h => absurd h hj)

/-- Action of `localOp p A` on a product operator `prodOp V`: factors cleanly as
`prodOp (update V p W) * localOp p B` whenever `A * V p = W * B`. -/
theorem localOp_mul_prodOp {m : ℕ} {d r : Fin m → ℕ} (p : Fin m) {d' r' : ℕ}
    (V : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r j)) ℂ)
    (A : Matrix (Fin d') (Fin (d p)) ℂ)
    (W : Matrix (Fin d') (Fin r') ℂ)
    (B : Matrix (Fin r') (Fin (r p)) ℂ)
    (hAB : A * V p = W * B) :
    localOp (d := d) p A * prodOp V =
      prodOp (d := Function.update d p d') (r := Function.update r p r')
        (fun j => if h : j = p then
          W.submatrix (Fin.cast (by rw [h, Function.update_self]))
            (Fin.cast (by rw [h, Function.update_self]))
        else
          (V j).submatrix (Fin.cast (Function.update_of_ne h d' d))
            (Fin.cast (Function.update_of_ne h r' r))) *
      localOp (d := r) p B := by
  ext y x
  simp only [Matrix.mul_apply, localOp, prodOp, submatrix_apply, Matrix.of_apply,
    kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  -- Evaluate LHS: sum over `z : MultiIdx d` collapses to `z j = y j` for `j ≠ p`.
  have hLHS :
      (∑ z : MultiIdx d,
        if (splitPartyUpdate d p d' y).2 = (splitParty d p z).2 then
          A (splitPartyUpdate d p d' y).1 (splitParty d p z).1 * ∏ j : Fin m, V j (z j) (x j)
        else 0) =
      (∑ k : Fin (d p), A (splitPartyUpdate d p d' y).1 k * V p k (x p)) *
        ∏ j : {j : Fin m // j ≠ p}, V j.1 ((splitPartyUpdate d p d' y).2 j) (x j.1) := by
    rw [← (splitParty d p).symm.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single (splitPartyUpdate d p d' y).2]
    · simp only [↓reduceIte, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hprod : ∏ j : Fin m, V j ((splitParty d p).symm (k, (splitPartyUpdate d p d' y).2) j)
          (x j) = V p k (x p) *
            ∏ j : {j : Fin m // j ≠ p}, V j.1 ((splitPartyUpdate d p d' y).2 j) (x j.1) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
        congr 1
        · simp [splitParty]
        · refine Finset.prod_bij
            (fun j hj => (⟨j, (Finset.mem_erase.mp hj).1⟩ : {j : Fin m // j ≠ p}))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
            fun j hj => ?_
          have hne : j ≠ p := (Finset.mem_erase.mp hj).1
          simp [splitParty, hne]
      rw [hprod, mul_assoc]
    · intro r2 _ hr2
      simp [Ne.symm hr2]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Evaluate RHS: sum over `w : MultiIdx (update r p r')` collapses to `w j = x j` for `j ≠ p`.
  have hRHS :
      (∑ w : MultiIdx (Function.update r p r'),
        if (splitPartyUpdate r p r' w).2 = (splitParty r p x).2 then
          (∏ j : Fin m,
            (if h : j = p then
              W.submatrix (Fin.cast (by rw [h, Function.update_self]))
                (Fin.cast (by rw [h, Function.update_self]))
            else
              (V j).submatrix (Fin.cast (Function.update_of_ne h d' d))
                (Fin.cast (Function.update_of_ne h r' r))) (y j) (w j)) *
            B (splitPartyUpdate r p r' w).1 (splitParty r p x).1
        else 0) =
      (∑ k : Fin r', W (splitPartyUpdate d p d' y).1 k * B k (x p)) *
        ∏ j : {j : Fin m // j ≠ p}, V j.1 ((splitPartyUpdate d p d' y).2 j) (x j.1) := by
    rw [← (splitPartyUpdate r p r').symm.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single (splitParty r p x).2]
    · simp only [↓reduceIte, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hprod :
          (∏ j : Fin m,
            (if h : j = p then
              W.submatrix (Fin.cast (by rw [h, Function.update_self]))
                (Fin.cast (by rw [h, Function.update_self]))
            else
              (V j).submatrix (Fin.cast (Function.update_of_ne h d' d))
                (Fin.cast (Function.update_of_ne h r' r)))
              (y j) ((splitPartyUpdate r p r').symm (k, (splitParty r p x).2) j)) =
          W (splitPartyUpdate d p d' y).1 k *
            ∏ j : {j : Fin m // j ≠ p}, V j.1 ((splitPartyUpdate d p d' y).2 j) (x j.1) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
        congr 1
        · simp [splitPartyUpdate]
        · refine Finset.prod_bij
            (fun j hj => (⟨j, (Finset.mem_erase.mp hj).1⟩ : {j : Fin m // j ≠ p}))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
            fun j hj => ?_
          have hne : j ≠ p := (Finset.mem_erase.mp hj).1
          simp [splitPartyUpdate, splitParty, hne]
      rw [hprod]
      change W (splitPartyUpdate d p d' y).1 k *
        (∏ j : {j : Fin m // j ≠ p}, V j.1 ((splitPartyUpdate d p d' y).2 j) (x j.1)) *
        B k (x p) = _
      ring
    · intro r2 _ hr2
      simp [hr2]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hLHS, hRHS]
  congr 1
  have h := congrFun (congrFun hAB (splitPartyUpdate d p d' y).1) (x p)
  simpa only [Matrix.mul_apply] using h

/-- Entry formula for `localOp p A`. -/
theorem localOp_apply {m : ℕ} {d : Fin m → ℕ} (p : Fin m) {d' : ℕ}
    (A : Matrix (Fin d') (Fin (d p)) ℂ)
    (y : MultiIdx (Function.update d p d')) (x : MultiIdx d) :
    localOp p A y x =
      if (splitPartyUpdate d p d' y).2 = (splitParty d p x).2 then
        A (splitPartyUpdate d p d' y).1 (splitParty d p x).1
      else 0 := by
  simp [localOp, Matrix.one_apply]

/-- Entry formula for `prodOp V`. -/
theorem prodOp_apply {m : ℕ} {d r : Fin m → ℕ}
    (V : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r j)) ℂ)
    (y : MultiIdx d) (x : MultiIdx r) :
    prodOp V y x = ∏ j : Fin m, V j (y j) (x j) := by rfl

end Multipartite

/-! ### 2. Quantum state ensembles -/

section Ensembles

/-- An ensemble `S = {p₁ ρ₁, …, pₙ ρₙ}` of `n` multipartite quantum states on
`⨂_{j : Fin m} ℂ^{d₀ j}` (`p_k ≥ 0`, `∑ p_k ≤ 1`, each `ρ_k` a density matrix). -/
structure StateEnsemble (m : ℕ) (d₀ : Fin m → ℕ) (n : ℕ) where
  /-- Prior probabilities `p_k ≥ 0`. -/
  prob : Fin n → ℝ
  /-- Normalized quantum states `ρ_k`. -/
  state : Fin n → Matrix (MultiIdx d₀) (MultiIdx d₀) ℂ
  /-- Nonnegativity of weights. -/
  prob_nonneg : ∀ k, 0 ≤ prob k
  /-- Sub-normalization `∑ k, p_k ≤ 1`. -/
  sum_prob_le_one : ∑ k, prob k ≤ 1
  /-- Each `ρ_k` is a density matrix (`Cslib.Quantum.IsDensityMatrix`). -/
  isDensity : ∀ k, Cslib.Quantum.IsDensityMatrix (state k)

namespace StateEnsemble

variable {m n : ℕ} {d₀ : Fin m → ℕ}

/-- Total probability `∑ k, p_k` of the ensemble `S`. -/
def totalProb (S : StateEnsemble m d₀ n) : ℝ := ∑ k, S.prob k

/-- An ensemble is normalized when `∑ k, p_k = 1`. -/
def IsNormalized (S : StateEnsemble m d₀ n) : Prop := ∑ k, S.prob k = 1

/-- The average unnormalized state `∑ k, p_k • ρ_k`. -/
noncomputable def avgState (S : StateEnsemble m d₀ n) :
    Matrix (MultiIdx d₀) (MultiIdx d₀) ℂ :=
  ∑ k, S.prob k • S.state k

theorem avgState_posSemidef (S : StateEnsemble m d₀ n) : S.avgState.PosSemidef :=
  posSemidef_sum _ fun k _ => (S.isDensity k).posSemidef.smul (S.prob_nonneg k)

theorem trace_avgState (S : StateEnsemble m d₀ n) :
    S.avgState.trace = (S.totalProb : ℂ) := by
  simp only [avgState, totalProb, Matrix.trace_sum, Matrix.trace_smul,
    (S.isDensity _).trace_eq_one, Complex.real_smul, mul_one, Complex.ofReal_sum]

/-- Evaluation of `totalProb` as a finite sum. -/
theorem totalProb_eq_sum (S : StateEnsemble m d₀ n) : S.totalProb = ∑ k, S.prob k := by rfl

/-- Characterization of `IsNormalized`. -/
theorem isNormalized_iff (S : StateEnsemble m d₀ n) : S.IsNormalized ↔ ∑ k, S.prob k = 1 := by rfl

/-- Evaluation of `avgState` as a weighted sum of ensemble states. -/
theorem avgState_eq_sum (S : StateEnsemble m d₀ n) :
    S.avgState = ∑ k, S.prob k • S.state k := by rfl

/-- A normalized ensemble forces every local system to have positive dimension `0 < d₀ j`. -/
theorem pos_dim_of_isNormalized (S : StateEnsemble m d₀ n) (hnorm : S.IsNormalized)
    (j : Fin m) : 0 < d₀ j := by
  have hne_n : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : ∑ k : Fin n, S.prob k = 0 := Finset.sum_eq_zero fun k _ => h.elim k
    rw [IsNormalized] at hnorm
    linarith
  let k0 : Fin n := Classical.arbitrary (Fin n)
  have htr : (S.state k0).trace = 1 := (S.isDensity k0).trace_eq_one
  by_contra h0
  push Not at h0
  have hd0 : d₀ j = 0 := Nat.eq_zero_of_le_zero h0
  have hempty : IsEmpty (MultiIdx d₀) := ⟨fun x => (hd0 ▸ x j).elim0⟩
  have htr0 : (S.state k0).trace = 0 := by simp [Matrix.trace]
  rw [htr0] at htr
  exact zero_ne_one htr

end StateEnsemble

end Ensembles

/-! ### 3. Fine-grained LOCC protocols -/

section LOCCProtocol

/-- Local system dimensions at tree node `v : List ℕ` (where `[]` is the root and `k :: v` is
the `k`-th child of `v`). -/
@[expose, reducible] def dimsOf {m : ℕ} (d₀ : Fin m → ℕ) (party : List ℕ → Fin m)
    (nextDim : List ℕ → ℕ → ℕ) : List ℕ → Fin m → ℕ
  | [] => d₀
  | k :: v => Function.update (dimsOf d₀ party nextDim v) (party v) (nextDim v k)

/-- A fine-grained LOCC protocol on an `m`-party system with initial local dimensions `d₀` and
coarse-grained outcome set `O`. Nodes are indexed by `v : List ℕ` (`[]` is the root; `k :: v` is
the `k`-th outgoing child of `v`). Every internal node specifies an acting party and a countable
Kraus-rank-1 measurement with possibly varying output dimensions. -/
structure FineGrainedLOCC (m : ℕ) (d₀ : Fin m → ℕ) (O : Type*) where
  /-- `true` if node `v` is a leaf (terminating), `false` if internal (measuring). -/
  isLeaf : List ℕ → Bool
  /-- Coarse-grained classical outcome emitted at leaf node `v`. -/
  outcome : List ℕ → O
  /-- Party acting at internal node `v`. -/
  party : List ℕ → Fin m
  /-- Local post-measurement dimension of `party v` along outgoing edge `k`. -/
  nextDim : List ℕ → ℕ → ℕ
  /-- Local Kraus operator `A_{v,k}` at node `v` for outcome `k`. -/
  kraus : ∀ (v : List ℕ) (k : ℕ),
    Matrix (Fin (nextDim v k)) (Fin (dimsOf d₀ party nextDim v (party v))) ℂ
  /-- Completeness `∑' k, A_{v,k}ᴴ A_{v,k} = 1` at every internal node `v`. -/
  completeness : ∀ v, isLeaf v = false → HasSum (fun k => (kraus v k)ᴴ * kraus v k) 1

namespace FineGrainedLOCC

variable {m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}

/-- Local dimensions of all `m` parties at vertex `v`. -/
abbrev dims (P : FineGrainedLOCC m d₀ O) (v : List ℕ) : Fin m → ℕ :=
  dimsOf d₀ P.party P.nextDim v

/-- The local CP map `ρ ↦ A_{v,k} ρ A_{v,k}ᴴ` on edge `(v, k)`. -/
noncomputable def edgeCP (P : FineGrainedLOCC m d₀ O) (v : List ℕ) (k : ℕ) :
    Matrix (Fin (P.dims v (P.party v))) (Fin (P.dims v (P.party v))) ℂ →ₗ[ℂ]
      Matrix (Fin (P.nextDim v k)) (Fin (P.nextDim v k)) ℂ :=
  Cslib.Quantum.densityConj (P.kraus v k)

/-- Global Kraus operator `A_{v,k} ⊗ I_rest` on edge `(v, k)`. -/
noncomputable def globalKraus (P : FineGrainedLOCC m d₀ O) (v : List ℕ) (k : ℕ) :
    Matrix (MultiIdx (P.dims (k :: v))) (MultiIdx (P.dims v)) ℂ :=
  localOp (P.party v) (P.kraus v k)

/-- Cumulative global Kraus operator along the path from the root `[]` to node `v`. -/
noncomputable def cumKraus (P : FineGrainedLOCC m d₀ O) :
    ∀ v : List ℕ, Matrix (MultiIdx (P.dims v)) (MultiIdx d₀) ℂ
  | [] => 1
  | k :: v => P.globalKraus v k * P.cumKraus v

/-- Cumulative CP map `𝒩_v(ρ) = K_v ρ K_vᴴ` at vertex `v`. -/
noncomputable def cumCP (P : FineGrainedLOCC m d₀ O) (v : List ℕ) :
    Matrix (MultiIdx d₀) (MultiIdx d₀) ℂ →ₗ[ℂ]
      Matrix (MultiIdx (P.dims v)) (MultiIdx (P.dims v)) ℂ :=
  Cslib.Quantum.densityConj (P.cumKraus v)

/-- Whether vertex `v` is reachable in the protocol tree (all strict ancestors are non-leaves). -/
@[expose, reducible] def IsActive (P : FineGrainedLOCC m d₀ O) : List ℕ → Prop
  | [] => True
  | _ :: v => P.IsActive v ∧ P.isLeaf v = false

/-- Whether `v` is a reachable leaf node of the protocol tree. -/
@[expose, reducible] def IsLeafNode (P : FineGrainedLOCC m d₀ O) (v : List ℕ) : Prop :=
  P.IsActive v ∧ P.isLeaf v = true

/-- Two protocols have the same tree structure if they agree on leaves, coarse-grained outcomes,
acting parties, and local post-measurement dimensions at every vertex. -/
def HasSameTreeStructure (P Q : FineGrainedLOCC m d₀ O) : Prop :=
  P.isLeaf = Q.isLeaf ∧ P.outcome = Q.outcome ∧ P.party = Q.party ∧ P.nextDim = Q.nextDim

/-- Protocol `P` has depth at most `ℓ` (every active node at depth `ℓ` is a leaf). -/
def HasDepthAtMost (P : FineGrainedLOCC m d₀ O) (ℓ : ℕ) : Prop :=
  ∀ v : List ℕ, v.length = ℓ → P.IsActive v → P.isLeaf v = true

/-- Protocol `P` has width per measurement bounded by `B d_loc` at every active internal node. -/
def HasWidthAtMost (P : FineGrainedLOCC m d₀ O) (B : ℕ → ℕ) : Prop :=
  ∀ v : List ℕ, P.IsActive v → P.isLeaf v = false →
    {k : ℕ | P.kraus v k ≠ 0}.Finite ∧
    {k : ℕ | P.kraus v k ≠ 0}.ncard ≤ B (P.dims v (P.party v))

/-- A protocol is **slim** if every measurement on a `d_loc`-dimensional local system has at most
`d_loc^2` nonzero outgoing edge CP maps. -/
def IsSlim (P : FineGrainedLOCC m d₀ O) : Prop :=
  P.HasWidthAtMost (fun d => d ^ 2)

/-- An edge CP map `edgeCP P v k` vanishes if and only if its Kraus operator `P.kraus v k`
vanishes. -/
theorem edgeCP_eq_zero_iff (P : FineGrainedLOCC m d₀ O) (v : List ℕ) (k : ℕ) :
    P.edgeCP v k = 0 ↔ P.kraus v k = 0 := by
  constructor
  · intro h
    have h1 := congrArg (fun L => L 1) h
    simp only [edgeCP, Cslib.Quantum.densityConj_apply, Matrix.mul_one, LinearMap.zero_apply] at h1
    have htr : ((P.kraus v k)ᴴ * P.kraus v k).trace = 0 := by
      rw [Matrix.trace_mul_comm, h1, Matrix.trace_zero]
    exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp htr
  · intro h
    ext ρ i j
    simp [edgeCP, Cslib.Quantum.densityConj_apply, h]

/-- Scaling the Kraus operators of `P` at each node `(v, k)` by `√(c v k)` preserves the tree
structure and scales each edge CP map by `c v k`. -/
@[expose, reducible] noncomputable def scaleKraus (P : FineGrainedLOCC m d₀ O) (c : List ℕ → ℕ → ℝ)
    (hc0 : ∀ v k, 0 ≤ c v k)
    (hcomp : ∀ v, P.isLeaf v = false →
      HasSum (fun k => c v k • ((P.kraus v k)ᴴ * P.kraus v k)) 1) :
    FineGrainedLOCC m d₀ O where
  isLeaf := P.isLeaf
  outcome := P.outcome
  party := P.party
  nextDim := P.nextDim
  kraus v k := Real.sqrt (c v k) • P.kraus v k
  completeness v hv := by
    refine (hcomp v hv).congr_fun fun k => ?_
    rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Real.mul_self_sqrt (hc0 v k)]

/-- Product of scalar edge multipliers along the path from the root `[]` to `v`. -/
def pathScale (c : List ℕ → ℕ → ℝ) : List ℕ → ℝ
  | [] => 1
  | k :: v => c v k * pathScale c v

/-- Base case of `pathScale` at the root `[]`. -/
theorem pathScale_nil (c : List ℕ → ℕ → ℝ) : pathScale c [] = 1 := by rfl

/-- Step equation for `pathScale` along edge `(v, k)`. -/
theorem pathScale_cons (c : List ℕ → ℕ → ℝ) (k : ℕ) (v : List ℕ) :
    pathScale c (k :: v) = c v k * pathScale c v := by rfl

theorem pathScale_nonneg {c : List ℕ → ℕ → ℝ} (hc0 : ∀ v k, 0 ≤ c v k) :
    ∀ v, 0 ≤ pathScale c v
  | [] => zero_le_one
  | k :: v => mul_nonneg (hc0 v k) (pathScale_nonneg hc0 v)

theorem scaleKraus_hasSameTreeStructure (P : FineGrainedLOCC m d₀ O) (c : List ℕ → ℕ → ℝ)
    (hc0 : ∀ v k, 0 ≤ c v k)
    (hcomp : ∀ v, P.isLeaf v = false →
      HasSum (fun k => c v k • ((P.kraus v k)ᴴ * P.kraus v k)) 1) :
    (P.scaleKraus c hc0 hcomp).HasSameTreeStructure P :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem scaleKraus_edgeCP (P : FineGrainedLOCC m d₀ O) (c : List ℕ → ℕ → ℝ)
    (hc0 : ∀ v k, 0 ≤ c v k)
    (hcomp : ∀ v, P.isLeaf v = false →
      HasSum (fun k => c v k • ((P.kraus v k)ᴴ * P.kraus v k)) 1) (v : List ℕ) (k : ℕ) :
    (P.scaleKraus c hc0 hcomp).edgeCP v k = c v k • P.edgeCP v k := by
  apply LinearMap.ext fun ρ => by
    change Cslib.Quantum.densityConj (Real.sqrt (c v k) • P.kraus v k) ρ =
      c v k • Cslib.Quantum.densityConj (P.kraus v k) ρ
    simp only [Cslib.Quantum.densityConj_apply, conjTranspose_smul, star_trivial,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt (hc0 v k)]

theorem scaleKraus_cumKraus (P : FineGrainedLOCC m d₀ O) (c : List ℕ → ℕ → ℝ)
    (hc0 : ∀ v k, 0 ≤ c v k)
    (hcomp : ∀ v, P.isLeaf v = false →
      HasSum (fun k => c v k • ((P.kraus v k)ᴴ * P.kraus v k)) 1) (v : List ℕ) :
    (P.scaleKraus c hc0 hcomp).cumKraus v = Real.sqrt (pathScale c v) • P.cumKraus v := by
  induction v with
  | nil => simp [cumKraus, pathScale]
  | cons k v ih =>
    change localOp (P.party v) (Real.sqrt (c v k) • P.kraus v k) *
        (P.scaleKraus c hc0 hcomp).cumKraus v =
      Real.sqrt (c v k * pathScale c v) • (localOp (P.party v) (P.kraus v k) * P.cumKraus v)
    rw [localOp_smul_real, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Real.sqrt_mul (hc0 v k)]

theorem scaleKraus_cumCP (P : FineGrainedLOCC m d₀ O) (c : List ℕ → ℕ → ℝ)
    (hc0 : ∀ v k, 0 ≤ c v k)
    (hcomp : ∀ v, P.isLeaf v = false →
      HasSum (fun k => c v k • ((P.kraus v k)ᴴ * P.kraus v k)) 1) (v : List ℕ) :
    (P.scaleKraus c hc0 hcomp).cumCP v = pathScale c v • P.cumCP v := by
  apply LinearMap.ext fun ρ => by
    have hK := P.scaleKraus_cumKraus c hc0 hcomp v
    change Cslib.Quantum.densityConj ((P.scaleKraus c hc0 hcomp).cumKraus v) ρ =
      pathScale c v • Cslib.Quantum.densityConj (P.cumKraus v) ρ
    rw [hK]
    simp only [Cslib.Quantum.densityConj_apply, conjTranspose_smul, star_trivial,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt (pathScale_nonneg hc0 v)]

theorem scaleKraus_cumKraus_gram (P : FineGrainedLOCC m d₀ O) (c : List ℕ → ℕ → ℝ)
    (hc0 : ∀ v k, 0 ≤ c v k)
    (hcomp : ∀ v, P.isLeaf v = false →
      HasSum (fun k => c v k • ((P.kraus v k)ᴴ * P.kraus v k)) 1) (v : List ℕ) :
    ((P.scaleKraus c hc0 hcomp).cumKraus v)ᴴ * (P.scaleKraus c hc0 hcomp).cumKraus v =
      pathScale c v • ((P.cumKraus v)ᴴ * P.cumKraus v) := by
  have hK := P.scaleKraus_cumKraus c hc0 hcomp v
  have hEq : ((P.scaleKraus c hc0 hcomp).cumKraus v)ᴴ * (P.scaleKraus c hc0 hcomp).cumKraus v =
      (Real.sqrt (pathScale c v) • P.cumKraus v)ᴴ * (Real.sqrt (pathScale c v) • P.cumKraus v) := by
    exact congrArg (fun M : Matrix (MultiIdx (P.dims v)) (MultiIdx d₀) ℂ => Mᴴ * M) hK
  rw [hEq, conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Real.mul_self_sqrt (pathScale_nonneg hc0 v)]

/-! ### 4. Termination, Loewner bounds, and depth-`ℓ` prefix sums -/

/-- Any strict proper ancestor of an active node is an internal (non-leaf) node. -/
private theorem isLeaf_false_of_active_append (P : FineGrainedLOCC m d₀ O)
    {r x : List ℕ} (hact : P.IsActive (r ++ x)) (hne : r ≠ []) : P.isLeaf x = false := by
  induction r with
  | nil => exact absurd rfl hne
  | cons b r' ih =>
    cases r' with
    | nil => exact hact.2
    | cons c r'' => exact ih hact.1 (List.cons_ne_nil c r'')

/-- Exact subtree identity at an internal node `v`: the Gram matrices of its children sum to
the Gram matrix of `v`. -/
theorem hasSum_children_cumKraus_gram (P : FineGrainedLOCC m d₀ O) (v : List ℕ)
    (hv : P.isLeaf v = false) :
    HasSum (fun k : ℕ => (P.cumKraus (k :: v))ᴴ * P.cumKraus (k :: v))
      ((P.cumKraus v)ᴴ * P.cumKraus v) := by
  have hloc := hasSum_localOp_conjTranspose_mul_self (d := P.dims v) (P.party v)
    (P.completeness v hv)
  let L : Matrix (MultiIdx (P.dims v)) (MultiIdx (P.dims v)) ℂ →ₗ[ℝ]
      Matrix (MultiIdx d₀) (MultiIdx d₀) ℂ :=
    { toFun := fun M => (P.cumKraus v)ᴴ * M * P.cumKraus v
      map_add' := fun A B => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c A => by simp [Matrix.mul_smul, Matrix.smul_mul] }
  have h1 := hloc.map L L.continuous_of_finiteDimensional
  simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_one] at h1
  refine h1.congr_fun fun k => ?_
  simp only [Function.comp_apply, cumKraus, globalKraus, conjTranspose_mul, Matrix.mul_assoc]

/-- Any finite set `F` of pairwise non-ancestor active nodes (in particular, any finite set of
leaves) has Gram sum bounded by `1` in Loewner order. -/
theorem sum_cumKraus_gram_le_one_of_leaf_finset (P : FineGrainedLOCC m d₀ O)
    (F : Finset (List ℕ)) (hF : ∀ v ∈ F, P.IsLeafNode v) :
    ∑ v ∈ F, (P.cumKraus v)ᴴ * P.cumKraus v ≤ 1 := by
  -- Prove a stronger statement by induction on `N`: for any finite set `F` of active nodes of
  -- length `≤ N` that is prefix-free (no `u ∈ F` is a strict ancestor of `v ∈ F`),
  -- `∑ v ∈ F, K_vᴴ K_v ≤ 1`.
  let IsSuffixFree (G : Finset (List ℕ)) : Prop :=
    ∀ u ∈ G, ∀ v ∈ G, u ≠ v → ¬ u <:+ v
  suffices h : ∀ (N : ℕ) (G : Finset (List ℕ)),
      (∀ v ∈ G, P.IsActive v ∧ v.length ≤ N) →
      IsSuffixFree G →
      ∑ v ∈ G, (P.cumKraus v)ᴴ * P.cumKraus v ≤ 1 by
    have hN : ∀ v ∈ F, P.IsActive v ∧ v.length ≤ F.sup List.length := fun v hv =>
      ⟨(hF v hv).1, Finset.le_sup (f := List.length) hv⟩
    refine h (F.sup List.length) F hN ?_
    intro u hu v hv huv hsuf
    -- If `u <:+ v` and `u ≠ v`, write `v = w ++ u` with `w ≠ []`; then `IsActive v` forces
    -- `isLeaf u = false`, contradicting `IsLeafNode u`!
    obtain ⟨w, hw⟩ := hsuf
    cases w with
    | nil => exact huv (by simpa using hw)
    | cons a rest =>
      have hfalse := P.isLeaf_false_of_active_append (hw ▸ (hF v hv).1) (List.cons_ne_nil a rest)
      rw [(hF u hu).2] at hfalse
      exact Bool.noConfusion hfalse
  intro N
  induction N with
  | zero =>
    intro G hG _
    have hsub : G ⊆ {[]} := fun v hv => by
      rw [Finset.mem_singleton]
      exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hG v hv).2)
    calc ∑ v ∈ G, (P.cumKraus v)ᴴ * P.cumKraus v
        ≤ ∑ v ∈ ({[]} : Finset (List ℕ)), (P.cumKraus v)ᴴ * P.cumKraus v :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ =>
            (posSemidef_conjTranspose_mul_self _).nonneg
      _ = 1 := by simp [cumKraus]
  | succ N ih =>
    intro G hG hsf
    classical
    -- Split `G` into nodes of length `≤ N` (`G_lo`) and nodes of length `N + 1` (`G_hi`).
    let G_lo : Finset (List ℕ) := G.filter fun v => v.length ≤ N
    let G_hi : Finset (List ℕ) := G.filter fun v => v.length = N + 1
    let Parents : Finset (List ℕ) := G_hi.image List.tail
    have hG_part : G = G_lo ∪ G_hi := by
      ext v; simp only [G_lo, G_hi, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hv
        rcases Nat.lt_or_eq_of_le (hG v hv).2 with hlt | heq
        · exact Or.inl ⟨hv, Nat.lt_succ_iff.mp hlt⟩
        · exact Or.inr ⟨hv, heq⟩
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    have hG_disj : Disjoint G_lo G_hi := by
      rw [Finset.disjoint_filter]
      intro v _ h1 h2; omega
    -- `Parents` is disjoint from `G_lo` by suffix-freeness of `G`!
    have hPar_disj : Disjoint G_lo Parents := by
      rw [Finset.disjoint_left]
      intro u hu hpar
      rcases Finset.mem_image.mp hpar with ⟨v, hv, rfl⟩
      have hvG : v ∈ G := (Finset.mem_filter.mp hv).1
      have hvlen : v.length = N + 1 := (Finset.mem_filter.mp hv).2
      have huG : v.tail ∈ G := (Finset.mem_filter.mp hu).1
      cases v with
      | nil => simp at hvlen
      | cons k p =>
        exact hsf p huG (k :: p) hvG (by simp) ⟨[k], rfl⟩
    -- Group `G_hi` by parent `p ∈ Parents`: for each `p`, the sum over children `k :: p ∈ G_hi`
    -- is bounded by `K_pᴴ K_p`!
    have hhi_le : ∑ v ∈ G_hi, (P.cumKraus v)ᴴ * P.cumKraus v ≤
        ∑ p ∈ Parents, (P.cumKraus p)ᴴ * P.cumKraus p := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := List.tail) (t := Parents)
        (fun v hv => Finset.mem_image_of_mem _ hv)]
      refine Finset.sum_le_sum fun p hp => ?_
      rcases Finset.mem_image.mp hp with ⟨v0, hv0, hv0_eq⟩
      have hv0_len : v0.length = N + 1 := (Finset.mem_filter.mp hv0).2
      cases v0 with
      | nil => simp at hv0_len
      | cons k0 p0 =>
        simp only [List.tail_cons] at hv0_eq
        subst hv0_eq
        have hp_leaf : P.isLeaf p0 = false := ((hG (k0 :: p0) (Finset.mem_filter.mp hv0).1).1).2
        have hsum_ch := P.hasSum_children_cumKraus_gram p0 hp_leaf
        let S_k : Finset ℕ := (G_hi.filter fun v => v.tail = p0).image (fun v => v.headD 0)
        have hfib_eq : ∑ v ∈ G_hi.filter (fun v => v.tail = p0),
            (P.cumKraus v)ᴴ * P.cumKraus v =
            ∑ k ∈ S_k, (P.cumKraus (k :: p0))ᴴ * P.cumKraus (k :: p0) := by
          refine Finset.sum_bij (fun v _ => v.headD 0)
            (fun v hv => Finset.mem_image_of_mem _ hv)
            (fun v₁ hv₁ v₂ hv₂ heq => ?_)
            (fun k hk => by
              rcases Finset.mem_image.mp hk with ⟨v, hv, rfl⟩
              exact ⟨v, hv, rfl⟩)
            (fun v hv => ?_)
          · have hl1 : v₁.length = N + 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₁).1).2
            have hl2 : v₂.length = N + 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₂).1).2
            have ht1 : v₁.tail = p0 := (Finset.mem_filter.mp hv₁).2
            have ht2 : v₂.tail = p0 := (Finset.mem_filter.mp hv₂).2
            cases v₁ with
            | nil => simp at hl1
            | cons a₁ t₁ =>
              cases v₂ with
              | nil => simp at hl2
              | cons a₂ t₂ =>
                simp only [List.headD_cons] at heq
                simp only [List.tail_cons] at ht1 ht2
                rw [heq, ht1, ht2]
          · have hl : v.length = N + 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
            have ht : v.tail = p0 := (Finset.mem_filter.mp hv).2
            cases v with
            | nil => simp at hl
            | cons a t =>
              simp only [List.tail_cons] at ht
              subst ht; rfl
        rw [hfib_eq]
        -- Bound finite sub-sum of a convergent PSD series by its `HasSum` limit!
        have hdiff : HasSum (fun k => if k ∈ S_k then (0 : Matrix _ _ ℂ)
            else (P.cumKraus (k :: p0))ᴴ * P.cumKraus (k :: p0))
            ((P.cumKraus p0)ᴴ * P.cumKraus p0 -
              ∑ k ∈ S_k, (P.cumKraus (k :: p0))ᴴ * P.cumKraus (k :: p0)) := by
          have hfin : HasSum
              (fun k => if k ∈ S_k then (P.cumKraus (k :: p0))ᴴ * P.cumKraus (k :: p0) else 0)
              (∑ k ∈ S_k, if k ∈ S_k then (P.cumKraus (k :: p0))ᴴ * P.cumKraus (k :: p0) else 0) :=
            hasSum_sum_of_ne_finset_zero (s := S_k) (fun k hk => by simp [hk])
          have hfin' : ∑ k ∈ S_k,
              (if k ∈ S_k then (P.cumKraus (k :: p0))ᴴ * P.cumKraus (k :: p0) else 0) =
              ∑ k ∈ S_k, (P.cumKraus (k :: p0))ᴴ * P.cumKraus (k :: p0) :=
            Finset.sum_congr rfl fun k hk => by simp [hk]
          rw [hfin'] at hfin
          refine (hsum_ch.sub hfin).congr_fun fun k => ?_
          split_ifs <;> simp
        -- Every partial sum of `hdiff` is PSD, and PSD matrices are closed!
        rw [Matrix.le_iff]
        refine isClosed_setOfPred_posSemidef.mem_of_tendsto hdiff
          (Filter.Eventually.of_forall fun t => ?_)
        refine posSemidef_sum _ fun k _ => ?_
        split_ifs
        · exact PosSemidef.zero
        · exact posSemidef_conjTranspose_mul_self _
    -- Apply IH to `G_lo ∪ Parents` (all active, length `≤ N`, suffix-free!).
    have hnew_prop : ∀ v ∈ G_lo ∪ Parents, P.IsActive v ∧ v.length ≤ N := by
      intro v hv
      rcases Finset.mem_union.mp hv with hv1 | hv2
      · exact ⟨(hG v (Finset.mem_filter.mp hv1).1).1, (Finset.mem_filter.mp hv1).2⟩
      · rcases Finset.mem_image.mp hv2 with ⟨w, hw, rfl⟩
        have hw_len : w.length = N + 1 := (Finset.mem_filter.mp hw).2
        have hw_act : P.IsActive w := (hG w (Finset.mem_filter.mp hw).1).1
        cases w with
        | nil => simp at hw_len
        | cons k p =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hw_len
          exact ⟨hw_act.1, by simp [hw_len]⟩
    have hnew_sf : IsSuffixFree (G_lo ∪ Parents) := by
      intro u hu v hv huv hsuf
      rcases Finset.mem_union.mp hu with hu1 | hu2 <;>
      rcases Finset.mem_union.mp hv with hv1 | hv2
      · exact hsf u (Finset.mem_filter.mp hu1).1 v (Finset.mem_filter.mp hv1).1 huv hsuf
      · rcases Finset.mem_image.mp hv2 with ⟨w, hw, rfl⟩
        have hw_len : w.length = N + 1 := (Finset.mem_filter.mp hw).2
        cases w with
        | nil => simp at hw_len
        | cons k p =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hw_len
          have hsuf' : u <:+ (k :: p) := hsuf.trans ⟨[k], rfl⟩
          have hne' : u ≠ k :: p := fun h => by
            have := (Finset.mem_filter.mp hu1).2
            rw [h] at this; simp at this; omega
          exact hsf u (Finset.mem_filter.mp hu1).1 (k :: p)
            (Finset.mem_filter.mp hw).1 hne' hsuf'
      · -- `u ∈ Parents` has length `N`, `v ∈ G_lo` has length `≤ N`, so `u <:+ v` forces `u = v`!
        rcases Finset.mem_image.mp hu2 with ⟨w, hw, rfl⟩
        have hw_len : w.length = N + 1 := (Finset.mem_filter.mp hw).2
        have hv_len : v.length ≤ N := (Finset.mem_filter.mp hv1).2
        have hu_len : w.tail.length = N := by cases w <;> simp at hw_len ⊢; omega
        obtain ⟨r, hr⟩ := hsuf
        have hr_len : r.length + w.tail.length = v.length := by
          rw [← List.length_append, hr]
        have hr0 : r = [] := List.eq_nil_of_length_eq_zero (by omega)
        exact huv (by simpa [hr0] using hr)
      · -- Both `u, v ∈ Parents` have length `N`, so `u <:+ v` forces `u = v`!
        rcases Finset.mem_image.mp hu2 with ⟨w1, hw1, rfl⟩
        rcases Finset.mem_image.mp hv2 with ⟨w2, hw2, rfl⟩
        have hw1_len : w1.length = N + 1 := (Finset.mem_filter.mp hw1).2
        have hw2_len : w2.length = N + 1 := (Finset.mem_filter.mp hw2).2
        have hu_len : w1.tail.length = N := by cases w1 <;> simp at hw1_len ⊢; omega
        have hv_len : w2.tail.length = N := by cases w2 <;> simp at hw2_len ⊢; omega
        obtain ⟨r, hr⟩ := hsuf
        have hr_len : r.length + w1.tail.length = w2.tail.length := by
          rw [← List.length_append, hr]
        have hr0 : r = [] := List.eq_nil_of_length_eq_zero (by omega)
        exact huv (by simpa [hr0] using hr)
    have hadd_le :
        ∑ v ∈ G_lo, (P.cumKraus v)ᴴ * P.cumKraus v +
          ∑ v ∈ G_hi, (P.cumKraus v)ᴴ * P.cumKraus v ≤
        ∑ v ∈ G_lo, (P.cumKraus v)ᴴ * P.cumKraus v +
          ∑ p ∈ Parents, (P.cumKraus p)ᴴ * P.cumKraus p := by
      rw [Matrix.le_iff]
      simpa only [add_sub_add_left_eq_sub] using Matrix.le_iff.mp hhi_le
    calc ∑ v ∈ G, (P.cumKraus v)ᴴ * P.cumKraus v
        = ∑ v ∈ G_lo, (P.cumKraus v)ᴴ * P.cumKraus v +
          ∑ v ∈ G_hi, (P.cumKraus v)ᴴ * P.cumKraus v := by
            rw [hG_part, Finset.sum_union hG_disj]
      _ ≤ ∑ v ∈ G_lo, (P.cumKraus v)ᴴ * P.cumKraus v +
          ∑ p ∈ Parents, (P.cumKraus p)ᴴ * P.cumKraus p := hadd_le
      _ = ∑ v ∈ G_lo ∪ Parents, (P.cumKraus v)ᴴ * P.cumKraus v :=
            (Finset.sum_union hPar_disj).symm
      _ ≤ 1 := ih (G_lo ∪ Parents) hnew_prop hnew_sf

/-- Operator norm bound `‖M‖ ≤ M.trace.re` for positive semidefinite complex matrices `M`. -/
theorem norm_le_of_posSemidef_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) : ‖M‖ ≤ M.trace.re := by
  have hle : M ≤ M.trace.re • (1 : Matrix ι ι ℂ) := by
    rw [Matrix.le_iff]
    set t : ℝ := M.trace.re with ht_def
    have hH := hM.isHermitian
    have hdiag_const : (diagonal fun _ : ι => (t : ℂ)) = t • (1 : Matrix ι ι ℂ) := by
      ext i j; simp [diagonal_apply, Matrix.one_apply, Complex.real_smul]
    have h1 : t • (1 : Matrix ι ι ℂ) =
        Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary
          (diagonal fun _ => (t : ℂ)) := by
      rw [Unitary.conjStarAlgAut_apply, hdiag_const, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, ← Unitary.coe_star, Unitary.coe_mul_star_self]
    have hspec : M = Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary
        (diagonal (RCLike.ofReal ∘ hH.eigenvalues)) := hH.spectral_theorem
    have hdiff_eq : t • (1 : Matrix ι ι ℂ) - M =
        Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary
          (diagonal (fun _ : ι => (t : ℂ)) - diagonal (RCLike.ofReal ∘ hH.eigenvalues)) := by
      rw [map_sub, ← h1, ← hspec]
    rw [hdiff_eq]
    have hdiag : (diagonal (fun _ : ι => (t : ℂ)) -
        diagonal (RCLike.ofReal ∘ hH.eigenvalues)).PosSemidef := by
      rw [diagonal_sub, posSemidef_diagonal_iff]
      intro i
      change 0 ≤ (t : ℂ) - (hH.eigenvalues i : ℂ)
      rw [← Complex.ofReal_sub, Complex.zero_le_real, sub_nonneg, ht_def]
      have htr : M.trace = ∑ j, (hH.eigenvalues j : ℂ) := by
        conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
          Unitary.coe_star_mul_self, Matrix.one_mul, trace_diagonal]
        rfl
      rw [htr, Complex.re_sum]
      simp only [Complex.ofReal_re]
      exact Finset.single_le_sum (fun j _ => hM.eigenvalues_nonneg j) (Finset.mem_univ i)
    rw [Unitary.conjStarAlgAut_apply]
    exact hdiag.mul_mul_conjTranspose_same (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have htr_nn : 0 ≤ M.trace.re := (Complex.nonneg_iff.mp hM.trace_nonneg).1
  by_cases h0 : M.trace.re = 0
  · have hM0 : M = 0 :=
      hM.trace_eq_zero_iff.mp (by rw [← IsHermitian.ofReal_re_trace hM.isHermitian, h0]; simp)
    rw [hM0, norm_zero, Matrix.trace_zero, Complex.zero_re]
  · have htr_pos : 0 < M.trace.re := lt_of_le_of_ne htr_nn (Ne.symm h0)
    have hle1 : (M.trace.re)⁻¹ • M ≤ 1 := by
      have := (Matrix.le_iff.mp hle).smul (inv_nonneg.mpr htr_pos.le)
      rw [smul_sub, smul_smul, inv_mul_cancel₀ htr_pos.ne', one_smul] at this
      exact Matrix.le_iff.mpr this
    have hnorm1 : ‖(M.trace.re)⁻¹ • M‖ ≤ 1 :=
      (CStarAlgebra.norm_le_one_iff_of_nonneg _
        (hM.smul (inv_nonneg.mpr htr_pos.le)).nonneg).mpr hle1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htr_pos.le),
      inv_mul_le_iff₀ htr_pos, mul_one] at hnorm1
    exact hnorm1

/-- The leaf Gram family `v ↦ K_vᴴ K_v` is always summable (and its sum is `≤ 1` in Loewner
order). -/
theorem summable_leaf_cumKraus_gram (P : FineGrainedLOCC m d₀ O) :
    Summable (fun v : {v : List ℕ // P.IsLeafNode v} => (P.cumKraus v.1)ᴴ * P.cumKraus v.1) := by
  classical
  refine Summable.of_norm ?_
  refine summable_of_sum_le (fun _ => norm_nonneg _)
    (c := (Fintype.card (MultiIdx d₀) : ℝ)) fun F => ?_
  calc ∑ v ∈ F, ‖(P.cumKraus v.1)ᴴ * P.cumKraus v.1‖
      ≤ ∑ v ∈ F, ((P.cumKraus v.1)ᴴ * P.cumKraus v.1).trace.re :=
        Finset.sum_le_sum fun v _ =>
          norm_le_of_posSemidef_trace (posSemidef_conjTranspose_mul_self _)
    _ = (∑ v ∈ F.image Subtype.val, (P.cumKraus v)ᴴ * P.cumKraus v).trace.re := by
        rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h), Matrix.trace_sum, Complex.re_sum]
    _ ≤ ((1 : Matrix (MultiIdx d₀) (MultiIdx d₀) ℂ).trace).re := by
        have hle := P.sum_cumKraus_gram_le_one_of_leaf_finset (F.image Subtype.val) (by
          intro v hv; rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩; exact w.2)
        have htr := (Complex.nonneg_iff.mp (Matrix.le_iff.mp hle).trace_nonneg).1
        rw [Matrix.trace_sub, Complex.sub_re] at htr
        linarith
    _ = (Fintype.card (MultiIdx d₀) : ℝ) := by rw [Matrix.trace_one, Complex.natCast_re]

/-- For any protocol `P`, the sum of all leaf Gram operators is `≤ 1` in Loewner order. -/
theorem tsum_leaf_cumKraus_gram_le_one (P : FineGrainedLOCC m d₀ O) :
    (∑' v : {v : List ℕ // P.IsLeafNode v}, (P.cumKraus v.1)ᴴ * P.cumKraus v.1) ≤ 1 := by
  classical
  rw [Matrix.le_iff]
  have hlim : Filter.Tendsto
      (fun F : Finset {v : List ℕ // P.IsLeafNode v} =>
        (1 : Matrix (MultiIdx d₀) (MultiIdx d₀) ℂ) -
          ∑ v ∈ F, (P.cumKraus v.1)ᴴ * P.cumKraus v.1)
      Filter.atTop
      (𝓝 (1 - ∑' v : {v : List ℕ // P.IsLeafNode v}, (P.cumKraus v.1)ᴴ * P.cumKraus v.1)) :=
    tendsto_const_nhds.sub (P.summable_leaf_cumKraus_gram.hasSum)
  refine isClosed_setOfPred_posSemidef.mem_of_tendsto hlim
    (Filter.Eventually.of_forall fun F => ?_)
  have hle := P.sum_cumKraus_gram_le_one_of_leaf_finset (F.image Subtype.val) (by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩; exact w.2)
  rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)] at hle
  exact Matrix.le_iff.mp hle

/-- Termination with probability 1 on every input state: `∑' v ∈ Leaves, K_vᴴ K_v = 1`. -/
def Terminates (P : FineGrainedLOCC m d₀ O) : Prop :=
  HasSum (fun v : {v : List ℕ // P.IsLeafNode v} => (P.cumKraus v.1)ᴴ * P.cumKraus v.1) 1

/-- Termination is equivalent to the trace of the sum of leaf Gram matrices equaling `D₀`. -/
theorem terminates_iff_tsum_trace_eq_card (P : FineGrainedLOCC m d₀ O) :
    P.Terminates ↔
      (∑' v : {v : List ℕ // P.IsLeafNode v}, ((P.cumKraus v.1)ᴴ * P.cumKraus v.1).trace.re) =
        (Fintype.card (MultiIdx d₀) : ℝ) := by
  let L : Matrix (MultiIdx d₀) (MultiIdx d₀) ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun M => M.trace.re
      map_add' := fun A B => by simp [Matrix.trace_add]
      map_smul' := fun c A => by simp [Matrix.trace_smul] }
  constructor
  · intro h
    have htr := h.map L L.continuous_of_finiteDimensional
    simpa only [L, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_one,
      Complex.natCast_re] using htr.tsum_eq
  · intro htr
    have hsum := P.summable_leaf_cumKraus_gram
    set S := ∑' v : {v : List ℕ // P.IsLeafNode v}, (P.cumKraus v.1)ᴴ * P.cumKraus v.1
    have hS_le : S ≤ 1 := P.tsum_leaf_cumKraus_gram_le_one
    have hS_tr : S.trace.re = (Fintype.card (MultiIdx d₀) : ℝ) := by
      have h1 := hsum.hasSum.map L L.continuous_of_finiteDimensional
      simpa only [L, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, htr] using
        h1.tsum_eq.symm
    have hdiff_psd : (1 - S).PosSemidef := Matrix.le_iff.mp hS_le
    have hdiff_tr_re : (1 - S).trace.re = 0 := by
      rw [Matrix.trace_sub, Complex.sub_re, Matrix.trace_one, Complex.natCast_re, hS_tr, sub_self]
    have hdiff_zero : 1 - S = 0 :=
      hdiff_psd.trace_eq_zero_iff.mp
        (by rw [← IsHermitian.ofReal_re_trace hdiff_psd.isHermitian, hdiff_tr_re]; simp)
    have hS_one : S = 1 := (sub_eq_zero.mp hdiff_zero).symm
    rw [Terminates, ← hS_one]
    exact hsum.hasSum

/-- Every finite-depth LOCC protocol terminates with probability 1. -/
theorem terminates_of_hasDepthAtMost (P : FineGrainedLOCC m d₀ O) {ℓ : ℕ}
    (hdepth : P.HasDepthAtMost ℓ) : P.Terminates := by
  suffices h : ∀ (k : ℕ) (v : List ℕ), P.IsActive v → v.length + k = ℓ →
      HasSum (fun w : {w : List ℕ // P.IsLeafNode w ∧ v <:+ w} =>
        (P.cumKraus w.1)ᴴ * P.cumKraus w.1) ((P.cumKraus v)ᴴ * P.cumKraus v) by
    have h0 := h ℓ [] trivial (by simp)
    let heqv : {w : List ℕ // P.IsLeafNode w} ≃ {w : List ℕ // P.IsLeafNode w ∧ [] <:+ w} :=
      { toFun := fun w => ⟨w.1, w.2, List.nil_suffix⟩
        invFun := fun w => ⟨w.1, w.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h1 := heqv.hasSum_iff.mpr h0
    simp only [cumKraus, conjTranspose_one, Matrix.one_mul] at h1
    exact h1.congr_fun fun _ => rfl
  have hleaf_case : ∀ (v : List ℕ), P.IsActive v → P.isLeaf v = true →
      HasSum (fun w : {w : List ℕ // P.IsLeafNode w ∧ v <:+ w} =>
        (P.cumKraus w.1)ᴴ * P.cumKraus w.1) ((P.cumKraus v)ᴴ * P.cumKraus v) := by
    intro v hv hleaf
    have huniq : ∀ w : {w : List ℕ // P.IsLeafNode w ∧ v <:+ w}, w.1 = v := by
      rintro ⟨w, hwleaf, r, hr⟩
      cases r with
      | nil => simpa using hr.symm
      | cons a rest =>
        have hfalse :=
          P.isLeaf_false_of_active_append (hr.symm ▸ hwleaf.1) (List.cons_ne_nil a rest)
        rw [hleaf] at hfalse
        exact Bool.noConfusion hfalse
    have hv_mem : P.IsLeafNode v ∧ v <:+ v := ⟨⟨hv, hleaf⟩, List.suffix_refl v⟩
    refine (hasSum_ite_eq ⟨v, hv_mem⟩ ((P.cumKraus v)ᴴ * P.cumKraus v)).congr_fun fun w => ?_
    have hw : w = ⟨v, hv_mem⟩ := Subtype.ext (huniq w)
    subst hw
    simp
  intro k
  induction k with
  | zero =>
    intro v hv hlen
    exact hleaf_case v hv (hdepth v (by omega) hv)
  | succ k ih =>
    intro v hv hlen
    by_cases hleaf : P.isLeaf v = true
    · exact hleaf_case v hv hleaf
    · have hfalse : P.isLeaf v = false := Bool.eq_false_iff.mpr hleaf
      have hch := P.hasSum_children_cumKraus_gram v hfalse
      have hsub : ∀ c : ℕ,
          HasSum (fun w : {w : List ℕ // P.IsLeafNode w ∧ (c :: v) <:+ w} =>
            (P.cumKraus w.1)ᴴ * P.cumKraus w.1)
            ((P.cumKraus (c :: v))ᴴ * P.cumKraus (c :: v)) := fun c =>
        ih (c :: v) ⟨hv, hfalse⟩ (by simp; omega)
      let e : (Σ c : ℕ, {w : List ℕ // P.IsLeafNode w ∧ (c :: v) <:+ w}) ≃
          {w : List ℕ // P.IsLeafNode w ∧ v <:+ w} :=
        { toFun := fun ⟨_, w⟩ => ⟨w.1, w.2.1, (List.suffix_cons _ _).trans w.2.2⟩
          invFun := fun w =>
            let r := w.1.take (w.1.length - v.length)
            have hr_eq : r ++ v = w.1 := by
              obtain ⟨r', hr'⟩ := w.2.2
              have hlen_r : r'.length = w.1.length - v.length := by
                rw [← hr', List.length_append]; omega
              dsimp only [r]
              rw [← hlen_r, ← hr', List.take_left]
            have hr_ne : r ≠ [] := by
              intro h0
              have hwv : w.1 = v := by simpa [h0] using hr_eq.symm
              have htrue := w.2.1.2
              rw [hwv, hfalse] at htrue
              exact Bool.noConfusion htrue
            ⟨r.getLast hr_ne, w.1, w.2.1, r.dropLast, by
              change r.dropLast ++ ([r.getLast hr_ne] ++ v) = w.1
              rw [← List.append_assoc, List.dropLast_append_getLast hr_ne, hr_eq]⟩
          left_inv := by
            rintro ⟨c, ⟨w, hwl, r, hr⟩⟩
            dsimp only
            have h1 : (r ++ [c]) ++ v = w := by simpa [List.append_assoc] using hr
            have hlen_r : (r ++ [c]).length = w.length - v.length := by
              rw [← h1]; simp [List.length_append]; omega
            have htake : w.take (w.length - v.length) = r ++ [c] := by
              calc w.take (w.length - v.length)
                  = ((r ++ [c]) ++ v).take (r ++ [c]).length := by rw [← hlen_r, h1]
                _ = r ++ [c] := List.take_left
            have hne : w.take (w.length - v.length) ≠ [] := by rw [htake]; simp
            have hc : (w.take (w.length - v.length)).getLast hne = c := by simp [htake]
            refine Sigma.ext hc ?_
            exact (Subtype.heq_iff_coe_eq (fun _ => by dsimp only; rw [hc])).mpr rfl
          right_inv := fun w => Subtype.ext rfl }
      rw [← e.hasSum_iff]
      have hsummable_all :
          Summable (fun p : Σ c : ℕ, {w : List ℕ // P.IsLeafNode w ∧ (c :: v) <:+ w} =>
            (P.cumKraus p.2.1)ᴴ * P.cumKraus p.2.1) := by
        let g : (Σ c : ℕ, {w : List ℕ // P.IsLeafNode w ∧ (c :: v) <:+ w}) →
            {w : List ℕ // P.IsLeafNode w} := fun p => ⟨p.2.1, p.2.2.1⟩
        have hinj : Function.Injective g := fun p₁ p₂ h => by
          have hval : p₁.2.1 = p₂.2.1 := congrArg (fun z : {w : List ℕ // P.IsLeafNode w} => z.1) h
          exact e.injective (Subtype.ext hval)
        have hcomp : Summable ((fun w : {w : List ℕ // P.IsLeafNode w} =>
            (P.cumKraus w.1)ᴴ * P.cumKraus w.1) ∘ g) :=
          P.summable_leaf_cumKraus_gram.comp_injective hinj
        exact hcomp.congr fun _ => rfl
      exact hsummable_all.hasSum_iff.mpr (by
        rw [hsummable_all.tsum_sigma' (fun c => (hsub c).summable)]
        simp_rw [(hsub _).tsum_eq]
        exact hch.tsum_eq)

/-! ### 5. State discrimination success probability and prefix convergence -/

/-- Success probability of protocol `P` on ensemble `S`:
`P(P, S) = ∑' v ∈ Leaves, S.prob (P.outcome v) * (P.cumCP v (S.state (P.outcome v))).trace.re`. -/
noncomputable def successProb {n : ℕ} (P : FineGrainedLOCC m d₀ (Fin n))
    (S : StateEnsemble m d₀ n) : ℝ :=
  ∑' v : {v : List ℕ // P.IsLeafNode v},
    S.prob (P.outcome v.1) * (P.cumCP v.1 (S.state (P.outcome v.1))).trace.re

/-- `ℓ`-round prefix success probability `P(P_ℓ, S)`: sum over all leaves of depth `≤ ℓ`. -/
noncomputable def prefixSuccessProb {n : ℕ} (P : FineGrainedLOCC m d₀ (Fin n)) (ℓ : ℕ)
    (S : StateEnsemble m d₀ n) : ℝ :=
  ∑' v : {v : List ℕ // P.IsLeafNode v ∧ v.length ≤ ℓ},
    S.prob (P.outcome v.1) * (P.cumCP v.1 (S.state (P.outcome v.1))).trace.re

/-- Each leaf term in `successProb` is nonnegative and bounded by the trace against `avgState`. -/
theorem leaf_success_term_nonneg {n : ℕ} (P : FineGrainedLOCC m d₀ (Fin n))
    (S : StateEnsemble m d₀ n) (v : List ℕ) :
    0 ≤ S.prob (P.outcome v) * (P.cumCP v (S.state (P.outcome v))).trace.re := by
  refine mul_nonneg (S.prob_nonneg _) ?_
  simp only [cumCP, Cslib.Quantum.densityConj_apply]
  have hpsd := (S.isDensity (P.outcome v)).posSemidef.mul_mul_conjTranspose_same (P.cumKraus v)
  exact (Complex.nonneg_iff.mp hpsd.trace_nonneg).1

theorem leaf_success_term_le_avg {n : ℕ} (P : FineGrainedLOCC m d₀ (Fin n))
    (S : StateEnsemble m d₀ n) (v : List ℕ) :
    S.prob (P.outcome v) * (P.cumCP v (S.state (P.outcome v))).trace.re ≤
      (P.cumCP v S.avgState).trace.re := by
  have hsum : (P.cumCP v S.avgState).trace.re =
      ∑ k, S.prob k * (P.cumCP v (S.state k)).trace.re := by
    rw [StateEnsemble.avgState, map_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearMap.map_smul_of_tower, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
  rw [hsum]
  refine Finset.single_le_sum (f := fun k => S.prob k * (P.cumCP v (S.state k)).trace.re)
    (fun k _ => mul_nonneg (S.prob_nonneg k) ?_) (Finset.mem_univ (P.outcome v))
  rw [cumCP, Cslib.Quantum.densityConj_apply]
  exact (Complex.nonneg_iff.mp
    ((S.isDensity k).posSemidef.mul_mul_conjTranspose_same _).trace_nonneg).1

theorem summable_successProb {n : ℕ} (P : FineGrainedLOCC m d₀ (Fin n))
    (S : StateEnsemble m d₀ n) :
    Summable (fun v : {v : List ℕ // P.IsLeafNode v} =>
      S.prob (P.outcome v.1) * (P.cumCP v.1 (S.state (P.outcome v.1))).trace.re) := by
  have havg : Summable (fun v : {v : List ℕ // P.IsLeafNode v} =>
      (P.cumCP v.1 S.avgState).trace.re) := by
    let L : Matrix (MultiIdx d₀) (MultiIdx d₀) ℂ →ₗ[ℝ] ℝ :=
      { toFun := fun M => (M * S.avgState).trace.re
        map_add' := fun A B => by simp [Matrix.add_mul, Matrix.trace_add]
        map_smul' := fun c A => by simp [Matrix.trace_smul] }
    have h1 := P.summable_leaf_cumKraus_gram.map L L.continuous_of_finiteDimensional
    refine h1.congr fun v => ?_
    simp only [Function.comp_apply, L, LinearMap.coe_mk, AddHom.coe_mk, cumCP,
      Cslib.Quantum.densityConj_apply]
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  exact Summable.of_nonneg_of_le (fun v => leaf_success_term_nonneg P S v.1)
    (fun v => leaf_success_term_le_avg P S v.1) havg

/-- The `ℓ`-round prefix success probability converges to `successProb P S` as `ℓ → ∞`
(matching Section 2, `P(P, S) = lim_{ℓ → ∞} P(P_ℓ, S)`). -/
theorem tendsto_prefixSuccessProb_successProb {n : ℕ} (P : FineGrainedLOCC m d₀ (Fin n))
    (S : StateEnsemble m d₀ n) :
    Filter.Tendsto (fun ℓ => P.prefixSuccessProb ℓ S) Filter.atTop (𝓝 (P.successProb S)) := by
  let f : {v : List ℕ // P.IsLeafNode v} → ℝ := fun v =>
    S.prob (P.outcome v.1) * (P.cumCP v.1 (S.state (P.outcome v.1))).trace.re
  have hsum : Summable f := P.summable_successProb S
  have hpref : ∀ ℓ, P.prefixSuccessProb ℓ S =
      ∑' v : {v : List ℕ // P.IsLeafNode v}, if v.1.length ≤ ℓ then f v else 0 := by
    intro ℓ
    let g : {v : List ℕ // P.IsLeafNode v ∧ v.length ≤ ℓ} → {v : List ℕ // P.IsLeafNode v} :=
      fun v => ⟨v.1, v.2.1⟩
    have hginj : Function.Injective g := fun x y h =>
      Subtype.ext (congrArg (fun z : {v : List ℕ // P.IsLeafNode v} => z.1) h)
    have hrange : Set.range g = {v : {v : List ℕ // P.IsLeafNode v} | v.1.length ≤ ℓ} := by
      ext v
      simp only [Set.mem_range, Set.mem_ofPred_eq, g]
      exact ⟨fun ⟨a, ha⟩ => ha ▸ a.2.2, fun h => ⟨⟨v.1, v.2, h⟩, rfl⟩⟩
    have := tsum_subtype_eq_of_support_subset (f := fun v : {v : List ℕ // P.IsLeafNode v} =>
      if v.1.length ≤ ℓ then f v else 0) (s := Set.range g) (by
        intro v hv
        simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hv
        rw [hrange]; exact hv.1)
    rw [← this]
    let e : {v : List ℕ // P.IsLeafNode v ∧ v.length ≤ ℓ} ≃ Set.range g :=
      Equiv.ofInjective g hginj
    rw [← e.tsum_eq]
    refine tsum_congr fun v => ?_
    simp only [e, Equiv.ofInjective_apply, g, v.2.2, ↓reduceIte]
    rfl
  simp_rw [hpref]
  refine tendsto_tsum_of_dominated_convergence hsum ?_ ?_
  · intro v
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop v.1.length] with ℓ hℓ
    simp [hℓ]
    rfl
  · refine Filter.Eventually.of_forall fun ℓ v => ?_
    split_ifs
    · rw [Real.norm_of_nonneg (leaf_success_term_nonneg P S v.1)]
    · rw [norm_zero]; exact leaf_success_term_nonneg P S v.1

/-! ### 6. Total width bound for finite-depth protocols -/

/-- If `P` has depth at most `ℓ`, width per measurement bounded by `c * d_loc^2` (with `1 ≤ c`),
and all active local dimensions bounded by `d` (with `1 ≤ d`), then the set of nonzero leaves is
finite with cardinality at most `c^ℓ * d^(2*ℓ)`. -/
theorem totalWidth_le_of_hasDepthAtMost (P : FineGrainedLOCC m d₀ O) {ℓ c d : ℕ}
    (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hdepth : P.HasDepthAtMost ℓ)
    (hwidth : P.HasWidthAtMost (fun dloc => c * dloc ^ 2))
    (hdims : ∀ v j, P.IsActive v → P.dims v j ≤ d) :
    {v : List ℕ | P.IsLeafNode v ∧ P.cumKraus v ≠ 0}.Finite ∧
      {v : List ℕ | P.IsLeafNode v ∧ P.cumKraus v ≠ 0}.ncard ≤ c ^ ℓ * d ^ (2 * ℓ) := by
  classical
  suffices h : ∀ (k : ℕ) (v : List ℕ), P.IsActive v → v.length + k = ℓ →
      {w : List ℕ | P.IsLeafNode w ∧ P.cumKraus w ≠ 0 ∧ v <:+ w}.Finite ∧
      {w : List ℕ | P.IsLeafNode w ∧ P.cumKraus w ≠ 0 ∧ v <:+ w}.ncard ≤ (c * d ^ 2) ^ k by
    obtain ⟨hfin, hcard⟩ := h ℓ [] trivial (by simp)
    have heq : {w : List ℕ | P.IsLeafNode w ∧ P.cumKraus w ≠ 0 ∧ [] <:+ w} =
        {w : List ℕ | P.IsLeafNode w ∧ P.cumKraus w ≠ 0} := by
      ext w; simp [List.nil_suffix]
    rw [heq] at hfin hcard
    refine ⟨hfin, hcard.trans (le_of_eq ?_)⟩
    rw [mul_pow, ← pow_mul]
  have hleaf_sub : ∀ (v : List ℕ), P.isLeaf v = true →
      {w : List ℕ | P.IsLeafNode w ∧ P.cumKraus w ≠ 0 ∧ v <:+ w} ⊆ {v} := by
    intro v hleaf
    rintro w ⟨hwleaf, _, r, hr⟩
    cases r with
    | nil => simpa using hr.symm
    | cons a rest =>
      have hfalse := P.isLeaf_false_of_active_append (hr.symm ▸ hwleaf.1) (List.cons_ne_nil a rest)
      rw [hleaf] at hfalse
      exact Bool.noConfusion hfalse
  intro k
  induction k with
  | zero =>
    intro v hv hlen
    have hsub := hleaf_sub v (hdepth v (by omega) hv)
    exact ⟨(Set.finite_singleton v).subset hsub,
      (Set.ncard_le_ncard hsub (Set.finite_singleton v)).trans (by simp)⟩
  | succ k ih =>
    intro v hv hlen
    by_cases hleaf : P.isLeaf v = true
    · have hsub := hleaf_sub v hleaf
      have hpos : 1 ≤ (c * d ^ 2) ^ (k + 1) :=
        Nat.one_le_pow _ _ (by nlinarith)
      exact ⟨(Set.finite_singleton v).subset hsub,
        (Set.ncard_le_ncard hsub (Set.finite_singleton v)).trans (by simpa using hpos)⟩
    · have hfalse : P.isLeaf v = false := Bool.eq_false_iff.mpr hleaf
      obtain ⟨hK_fin, hK_card⟩ := hwidth v hv hfalse
      let K : Finset ℕ := hK_fin.toFinset
      have hK_le : K.card ≤ c * d ^ 2 := by
        have h1 : K.card = {j : ℕ | P.kraus v j ≠ 0}.ncard := by
          rw [Set.ncard_eq_toFinset_card _ hK_fin]
        have hdloc : P.dims v (P.party v) ≤ d := hdims v (P.party v) hv
        calc K.card ≤ c * (P.dims v (P.party v)) ^ 2 := h1 ▸ hK_card
          _ ≤ c * d ^ 2 := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hdloc 2)
      have hcum_zero_of_step_zero : ∀ (r : List ℕ) (j : ℕ), P.kraus v j = 0 →
          P.cumKraus (r ++ (j :: v)) = 0 := by
        intro r j hj
        induction r with
        | nil =>
          rw [List.nil_append, cumKraus, globalKraus, hj, localOp_zero, Matrix.zero_mul]
        | cons a rest ihr =>
          simp only [List.cons_append, cumKraus, ihr, Matrix.mul_zero]
      have hsub_union : {w : List ℕ | P.IsLeafNode w ∧ P.cumKraus w ≠ 0 ∧ v <:+ w} ⊆
          ⋃ j ∈ (K : Set ℕ),
            {w : List ℕ | P.IsLeafNode w ∧ P.cumKraus w ≠ 0 ∧ (j :: v) <:+ w} := by
        rintro w ⟨hwleaf, hwne, r, hr⟩
        cases r with
        | nil =>
          have hwv : w = v := by simpa using hr.symm
          have htrue := hwleaf.2
          rw [hwv, hfalse] at htrue
          exact Bool.noConfusion htrue
        | cons a rest =>
          let j := (a :: rest).getLast (List.cons_ne_nil a rest)
          let r' := (a :: rest).dropLast
          have hr' : r' ++ (j :: v) = w := by
            change r' ++ ([j] ++ v) = w
            rw [← List.append_assoc, List.dropLast_append_getLast (List.cons_ne_nil a rest), hr]
          have hj_ne : P.kraus v j ≠ 0 := by
            intro hj0
            exact hwne (hr' ▸ hcum_zero_of_step_zero r' j hj0)
          exact Set.mem_biUnion (by simpa [K] using hj_ne) ⟨hwleaf, hwne, r', hr'⟩
      have hfib : ∀ j ∈ K,
          {w : List ℕ | P.IsLeafNode w ∧ P.cumKraus w ≠ 0 ∧ (j :: v) <:+ w}.Finite ∧
          {w : List ℕ | P.IsLeafNode w ∧ P.cumKraus w ≠ 0 ∧ (j :: v) <:+ w}.ncard ≤
            (c * d ^ 2) ^ k := fun j _ => ih (j :: v) ⟨hv, hfalse⟩ (by simp; omega)
      have hunion_fin : (⋃ j ∈ (K : Set ℕ),
          {w : List ℕ | P.IsLeafNode w ∧ P.cumKraus w ≠ 0 ∧ (j :: v) <:+ w}).Finite :=
        K.finite_toSet.biUnion fun j hj => (hfib j hj).1
      refine ⟨hunion_fin.subset hsub_union, ?_⟩
      calc {w : List ℕ | P.IsLeafNode w ∧ P.cumKraus w ≠ 0 ∧ v <:+ w}.ncard
          ≤ (⋃ j ∈ (K : Set ℕ),
              {w : List ℕ | P.IsLeafNode w ∧ P.cumKraus w ≠ 0 ∧ (j :: v) <:+ w}).ncard :=
            Set.ncard_le_ncard hsub_union hunion_fin
        _ ≤ ∑ j ∈ K, {w : List ℕ | P.IsLeafNode w ∧ P.cumKraus w ≠ 0 ∧ (j :: v) <:+ w}.ncard := by
            classical
            let g : ℕ → Finset (List ℕ) := fun j =>
              if hj : j ∈ K then (hfib j hj).1.toFinset else ∅
            have hEq : (⋃ j ∈ (K : Set ℕ),
                {w : List ℕ | P.IsLeafNode w ∧ P.cumKraus w ≠ 0 ∧ (j :: v) <:+ w}) =
                ((K.biUnion g : Finset (List ℕ)) : Set (List ℕ)) := by
              ext w
              simp only [Set.mem_iUnion, Finset.mem_coe, Finset.coe_biUnion, g]
              constructor
              · rintro ⟨j, hj, hw⟩
                exact ⟨j, hj, by simp [hj, hw]⟩
              · rintro ⟨j, hj, hw⟩
                simp only [hj, ↓reduceDIte, Set.Finite.mem_toFinset] at hw
                exact ⟨j, hj, hw⟩
            rw [hEq, Set.ncard_coe_finset]
            calc (K.biUnion g).card ≤ ∑ j ∈ K, (g j).card := Finset.card_biUnion_le
              _ = ∑ j ∈ K,
                  {w : List ℕ | P.IsLeafNode w ∧ P.cumKraus w ≠ 0 ∧ (j :: v) <:+ w}.ncard :=
                  Finset.sum_congr rfl fun j hj => by
                    simp [g, hj, Set.ncard_eq_toFinset_card _ (hfib j hj).1]
        _ ≤ ∑ _ ∈ K, (c * d ^ 2) ^ k := Finset.sum_le_sum fun j hj => (hfib j hj).2
        _ = K.card * (c * d ^ 2) ^ k := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (c * d ^ 2) * (c * d ^ 2) ^ k := Nat.mul_le_mul_right _ hK_le
        _ = (c * d ^ 2) ^ (k + 1) := by ring

/-- Pointwise evaluation of `edgeCP`. -/
theorem edgeCP_apply (P : FineGrainedLOCC m d₀ O) (v : List ℕ) (k : ℕ)
    (ρ : Matrix (Fin (P.dims v (P.party v))) (Fin (P.dims v (P.party v))) ℂ) :
    P.edgeCP v k ρ = P.kraus v k * ρ * (P.kraus v k)ᴴ :=
  Cslib.Quantum.densityConj_apply (P.kraus v k) ρ

/-- Base case of `cumKraus` at the root `[]`. -/
theorem cumKraus_nil (P : FineGrainedLOCC m d₀ O) :
    P.cumKraus [] = (1 : Matrix (MultiIdx d₀) (MultiIdx d₀) ℂ) := by rfl

/-- Step equation for `cumKraus` along edge `(v, k)`. -/
theorem cumKraus_cons (P : FineGrainedLOCC m d₀ O) (k : ℕ) (v : List ℕ) :
    P.cumKraus (k :: v) = localOp (P.party v) (P.kraus v k) * P.cumKraus v := by rfl

/-- Pointwise evaluation of `cumCP`. -/
theorem cumCP_apply (P : FineGrainedLOCC m d₀ O) (v : List ℕ)
    (ρ : Matrix (MultiIdx d₀) (MultiIdx d₀) ℂ) :
    P.cumCP v ρ = P.cumKraus v * ρ * (P.cumKraus v)ᴴ :=
  Cslib.Quantum.densityConj_apply (P.cumKraus v) ρ

/-- `IsActive` at the root `[]`. -/
theorem isActive_nil (P : FineGrainedLOCC m d₀ O) : P.IsActive [] :=
  (rfl : P.IsActive [] = True) ▸ trivial

/-- `IsActive` at child `k :: v`. -/
theorem isActive_cons (P : FineGrainedLOCC m d₀ O) (k : ℕ) (v : List ℕ) :
    P.IsActive (k :: v) ↔ P.IsActive v ∧ P.isLeaf v = false := by rfl

/-- Characterization of `IsLeafNode`. -/
theorem isLeafNode_iff (P : FineGrainedLOCC m d₀ O) (v : List ℕ) :
    P.IsLeafNode v ↔ P.IsActive v ∧ P.isLeaf v = true := by rfl

/-- Characterization of `HasSameTreeStructure`. -/
theorem hasSameTreeStructure_iff (P Q : FineGrainedLOCC m d₀ O) :
    P.HasSameTreeStructure Q ↔
      P.isLeaf = Q.isLeaf ∧ P.outcome = Q.outcome ∧ P.party = Q.party ∧ P.nextDim = Q.nextDim := by
  rfl

/-- Characterization of `HasDepthAtMost`. -/
theorem hasDepthAtMost_iff (P : FineGrainedLOCC m d₀ O) (ℓ : ℕ) :
    P.HasDepthAtMost ℓ ↔ ∀ v : List ℕ, v.length = ℓ → P.IsActive v → P.isLeaf v = true := by rfl

/-- Characterization of `HasWidthAtMost`. -/
theorem hasWidthAtMost_iff (P : FineGrainedLOCC m d₀ O) (B : ℕ → ℕ) :
    P.HasWidthAtMost B ↔
      ∀ v : List ℕ, P.IsActive v → P.isLeaf v = false →
        {k : ℕ | P.kraus v k ≠ 0}.Finite ∧
        {k : ℕ | P.kraus v k ≠ 0}.ncard ≤ B (P.dims v (P.party v)) := by rfl

/-- Characterization of `IsSlim`. -/
theorem isSlim_iff (P : FineGrainedLOCC m d₀ O) :
    P.IsSlim ↔ P.HasWidthAtMost (fun d => d ^ 2) := by rfl

/-- Characterization of `Terminates`. -/
theorem terminates_iff (P : FineGrainedLOCC m d₀ O) :
    P.Terminates ↔
      HasSum
        (fun v : {v : List ℕ // P.IsLeafNode v} => (P.cumKraus v.1)ᴴ * P.cumKraus v.1) 1 :=
  by rfl

/-- Evaluation of `successProb` as a `tsum` over reachable leaves. -/
theorem successProb_eq_tsum {n : ℕ} (P : FineGrainedLOCC m d₀ (Fin n))
    (S : StateEnsemble m d₀ n) :
    P.successProb S = ∑' v : {v : List ℕ // P.IsLeafNode v},
      S.prob (P.outcome v.1) * (P.cumCP v.1 (S.state (P.outcome v.1))).trace.re := by rfl

/-- Evaluation of `prefixSuccessProb` as a `tsum` over reachable leaves of depth `≤ ℓ`. -/
theorem prefixSuccessProb_eq_tsum {n : ℕ} (P : FineGrainedLOCC m d₀ (Fin n)) (ℓ : ℕ)
    (S : StateEnsemble m d₀ n) :
    P.prefixSuccessProb ℓ S = ∑' v : {v : List ℕ // P.IsLeafNode v ∧ v.length ≤ ℓ},
      S.prob (P.outcome v.1) * (P.cumCP v.1 (S.state (P.outcome v.1))).trace.re := by rfl

end FineGrainedLOCC

/-- Cardinality of the multipartite basis index type `MultiIdx d`. -/
theorem card_multiIdx {m : ℕ} (d : Fin m → ℕ) :
    Fintype.card (MultiIdx d) = ∏ j, d j := by
  simp [MultiIdx]

/-- Local dimensions at the root node `[]`. -/
theorem dimsOf_nil {m : ℕ} (d₀ : Fin m → ℕ) (party : List ℕ → Fin m)
    (nextDim : List ℕ → ℕ → ℕ) :
    dimsOf d₀ party nextDim [] = d₀ := by rfl

/-- Local dimensions at child node `k :: v`. -/
theorem dimsOf_cons {m : ℕ} (d₀ : Fin m → ℕ) (party : List ℕ → Fin m)
    (nextDim : List ℕ → ℕ → ℕ) (k : ℕ) (v : List ℕ) :
    dimsOf d₀ party nextDim (k :: v) =
      Function.update (dimsOf d₀ party nextDim v) (party v) (nextDim v k) := by rfl

end LOCCProtocol

end Papers.arxiv_1904_10985
