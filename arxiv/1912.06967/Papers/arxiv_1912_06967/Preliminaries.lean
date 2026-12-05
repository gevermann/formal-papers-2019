module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malgorzata Stawiska, "A generalized
   eigenvector-eigenvalue identity from the viewpoint of exterior algebra", arXiv:1912.06967,
   https://arxiv.org/abs/1912.06967, DOI: https://doi.org/10.1007/s00006-025-01375-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Preliminaries: Vectors, Linear Transformations, Dual Bases, and Matrix Rank

This module formalizes Section 2.1 ("Vectors, linear transformations and matrices",
`main.tex:170–206`) of Malgorzata Stawiska, *"A generalized eigenvector-eigenvalue identity
from the viewpoint of exterior algebra"* (`arXiv:1912.06967v2`, *Advances in Applied Clifford
Algebras* (2025) 35:15), under standard Lean axioms.

## Main Definitions and Results

* `ker_dualMap_eq_dualAnnihilator_range` and `ker_eq_dualCoannihilator_range_dualMap`:
  the fundamental theorem of linear algebra relating the kernels of $T$ and $T^*$ to the
  annihilators of $\mathrm{im}(T^*)$ and $\mathrm{im}(T)$.
* `dotOrthogonal`, `ker_mulVecLin_eq_dotOrthogonal_range_transpose`, and
  `ker_transpose_mulVecLin_eq_dotOrthogonal_range`: coordinate matrix formulation of the
  fundamental theorem of linear algebra with respect to the dot product pairing.
* `dualPairingMap`, `inf_dualCoannihilator_eq_bot_iff_exists_biorthogonal_basis`,
  `dualAnnihilator_inf_eq_bot_iff_exists_biorthogonal_basis`,
  `inf_dualCoannihilator_eq_bot_iff_dualAnnihilator_inf_eq_bot`,
  `exists_dual_basis_of_dualAnnihilator_inf_eq_bot`,
  `exists_dual_basis_of_inf_dualCoannihilator_eq_bot`,
  `subspace_biorthogonal_bases_tfae`, and `subspace_biorthogonal_dotProduct_bases_tfae`:
  Proposition 2.1 (`main.tex:184–188`), proving the equivalence of
  $U \cap W^\perp = \{0\}$, $U^\perp \cap W = \{0\}$, and the existence of biorthogonal bases
  of two $m$-dimensional subspaces $U \subset V$ and $W \subset V^*$.
* `rank_add_nullity_eq`: the rank-nullity theorem for $m \times n$ matrices.
* `exists_rank_decomposition` and `vecMulVec_sum_units_smul`: outer-product rank-$r$
  decomposition $A = \sum_{i=1}^r u_i v_i^T$ into linearly independent vectors and its
  rescaling invariance.
* `rank_eq_one_iff_exists_vecMulVec`, `vecMulVec_eq_vecMulVec_iff`, `trace_vecMulVec`, and
  `dual_basis_range_of_rank_one_trace_ne_zero`: outer-product characterization of rank-$1$
  matrices, uniqueness up to nonzero scalar multiple, trace formula $\mathrm{tr}(u v^T) = v^T u$,
  and dual bases $u$ and $(\mathrm{tr}\,A)^{-1} v$ of $\mathrm{im}(A)$ and $\mathrm{im}(A^T)$
  when $\mathrm{tr}\,A \neq 0$.
-/

public section

namespace Papers.arxiv_1912_06967

open Module Submodule LinearMap Matrix
open scoped Matrix

/-! ### Dual transformations and the fundamental theorem of linear algebra -/

/-- For any linear map `T : V →ₗ[R] U`, the kernel of the dual map `T.dualMap` is equal to the
dual annihilator of the range of `T`. -/
theorem ker_dualMap_eq_dualAnnihilator_range
    {R V U : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    [AddCommMonoid U] [Module R U] (T : V →ₗ[R] U) :
    LinearMap.ker T.dualMap = (LinearMap.range T).dualAnnihilator := by
  ext φ
  simp only [LinearMap.mem_ker, Submodule.mem_dualAnnihilator, LinearMap.mem_range,
    forall_exists_index, forall_apply_eq_imp_iff, LinearMap.ext_iff, LinearMap.dualMap_apply,
    LinearMap.zero_apply]

/-- Over a field `K`, the kernel of a linear map `T : V →ₗ[K] U` is equal to the dual
coannihilator of the range of its dual map `T.dualMap`. -/
theorem ker_eq_dualCoannihilator_range_dualMap
    {K V U : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup U] [Module K U] (T : V →ₗ[K] U) :
    LinearMap.ker T = (LinearMap.range T.dualMap).dualCoannihilator := by
  ext v
  simp only [LinearMap.mem_ker, Submodule.mem_dualCoannihilator, LinearMap.mem_range,
    forall_exists_index, forall_apply_eq_imp_iff, LinearMap.dualMap_apply]
  exact (Module.forall_dual_apply_eq_zero_iff K (T v)).symm

/-- The orthogonal complement of a submodule `S` of `n → K` with respect to the standard
dot product pairing `y ⬝ᵥ x`. -/
def dotOrthogonal {K n : Type*} [CommRing K] [Fintype n]
    (S : Submodule K (n → K)) : Submodule K (n → K) where
  carrier := {y : n → K | ∀ x ∈ S, y ⬝ᵥ x = 0}
  add_mem' {y₁ y₂} hy₁ hy₂ x hx := by rw [add_dotProduct, hy₁ x hx, hy₂ x hx, add_zero]
  zero_mem' x _ := zero_dotProduct x
  smul_mem' c {y} hy x hx := by rw [smul_dotProduct, hy x hx, smul_eq_mul, mul_zero]

theorem dotOrthogonal_def {K n : Type*} [CommRing K] [Fintype n] (S : Submodule K (n → K)) :
    (dotOrthogonal S : Set (n → K)) = {y : n → K | ∀ x ∈ S, y ⬝ᵥ x = 0} := by rfl

@[simp]
theorem mem_dotOrthogonal_iff {K n : Type*} [CommRing K] [Fintype n]
    {S : Submodule K (n → K)} {y : n → K} :
    y ∈ dotOrthogonal S ↔ ∀ x ∈ S, y ⬝ᵥ x = 0 := by rfl

@[simp]
theorem dotOrthogonal_bot {K n : Type*} [CommRing K] [Fintype n] :
    dotOrthogonal (⊥ : Submodule K (n → K)) = ⊤ := by ext y; simp

@[simp]
theorem dotOrthogonal_top {K n : Type*} [CommRing K] [Fintype n] :
    dotOrthogonal (⊤ : Submodule K (n → K)) = ⊥ := by
  ext y
  simp only [mem_dotOrthogonal_iff, Submodule.mem_top, forall_true_left, Submodule.mem_bot]
  refine ⟨fun hy ↦ funext fun i ↦ ?_, ?_⟩
  · classical simpa using hy (Pi.single i 1)
  · rintro rfl x; exact zero_dotProduct x

/-- For an `m × n` matrix `A`, the kernel of `A.mulVecLin` is the dot-product orthogonal
complement of the column space (range) of the transpose `Aᵀ`. -/
theorem ker_mulVecLin_eq_dotOrthogonal_range_transpose
    {K : Type*} [CommRing K] {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    LinearMap.ker A.mulVecLin = dotOrthogonal (LinearMap.range Aᵀ.mulVecLin) := by
  ext x
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, mem_dotOrthogonal_iff,
    LinearMap.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  refine ⟨fun hx z ↦ ?_, fun hx ↦ funext fun i ↦ ?_⟩
  · rw [dotProduct_comm, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hx, dotProduct_zero]
  · have h := hx (Pi.single i 1)
    rw [dotProduct_comm, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec] at h
    simpa using h

/-- For an `m × n` matrix `A`, the kernel of `Aᵀ.mulVecLin` is the dot-product orthogonal
complement of the column space (range) of `A`. -/
theorem ker_transpose_mulVecLin_eq_dotOrthogonal_range
    {K : Type*} [CommRing K] {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    LinearMap.ker Aᵀ.mulVecLin = dotOrthogonal (LinearMap.range A.mulVecLin) := by
  simpa only [Matrix.transpose_transpose] using
    ker_mulVecLin_eq_dotOrthogonal_range_transpose Aᵀ

/-! ### Biorthogonal bases of subspaces and dual subspaces -/

/-- The natural restriction map from a subspace `W` of the dual space `Module.Dual K V` to the
dual space `Module.Dual K U` of a subspace `U` of `V`. -/
def dualPairingMap {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (U : Submodule K V) (W : Submodule K (Module.Dual K V)) :
    W →ₗ[K] Module.Dual K U :=
  U.dualRestrict.comp W.subtype

theorem dualPairingMap_def {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (U : Submodule K V) (W : Submodule K (Module.Dual K V)) :
    dualPairingMap U W = U.dualRestrict.comp W.subtype := by rfl

@[simp]
theorem dualPairingMap_apply {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (U : Submodule K V) (W : Submodule K (Module.Dual K V)) (f : W) (u : U) :
    dualPairingMap U W f u = (f : Module.Dual K V) (u : V) := by rfl

/-- The kernel of `dualPairingMap U W` is the preimage in `W` of `U.dualAnnihilator ⊓ W`. -/
theorem ker_dualPairingMap {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (U : Submodule K V) (W : Submodule K (Module.Dual K V)) :
    LinearMap.ker (dualPairingMap U W) = (U.dualAnnihilator ⊓ W).comap W.subtype := by
  ext ⟨f, hf⟩; simp [LinearMap.ext_iff, Submodule.mem_dualAnnihilator]

/-- The pairing map `dualPairingMap U W` has trivial kernel if and only if
`U.dualAnnihilator ⊓ W = ⊥`. -/
theorem ker_dualPairingMap_eq_bot_iff {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (U : Submodule K V) (W : Submodule K (Module.Dual K V)) :
    LinearMap.ker (dualPairingMap U W) = ⊥ ↔ U.dualAnnihilator ⊓ W = ⊥ := by
  simp only [Submodule.eq_bot_iff, LinearMap.mem_ker, Submodule.mem_inf]
  refine ⟨fun h f ⟨hfU, hfW⟩ ↦ ?_, fun h ⟨f, hfW⟩ hf ↦ Subtype.ext ?_⟩
  · exact congrArg Subtype.val (h ⟨f, hfW⟩ (by
      ext ⟨u, hu⟩; exact (Submodule.mem_dualAnnihilator f).mp hfU u hu))
  · exact h f ⟨(Submodule.mem_dualAnnihilator f).mpr fun u hu ↦ DFunLike.congr_fun hf ⟨u, hu⟩, hfW⟩

/-- The evaluation pairing map from a subspace `U` of `V` to the dual space `Module.Dual K W`
of a subspace `W` of `Module.Dual K V`. -/
private def evalPairingMap {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (U : Submodule K V) (W : Submodule K (Module.Dual K V)) :
    U →ₗ[K] Module.Dual K W :=
  (W.dualRestrict.comp (Module.Dual.eval K V)).comp U.subtype

@[simp]
private theorem evalPairingMap_apply {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (U : Submodule K V) (W : Submodule K (Module.Dual K V)) (u : U) (f : W) :
    evalPairingMap U W u f = (f : Module.Dual K V) (u : V) := rfl

private theorem ker_evalPairingMap_eq_bot_iff
    {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (U : Submodule K V) (W : Submodule K (Module.Dual K V)) :
    LinearMap.ker (evalPairingMap U W) = ⊥ ↔ U ⊓ W.dualCoannihilator = ⊥ := by
  simp only [Submodule.eq_bot_iff, LinearMap.mem_ker, Submodule.mem_inf]
  refine ⟨fun h u ⟨huU, huW⟩ ↦ ?_, fun h ⟨u, huU⟩ hu ↦ Subtype.ext ?_⟩
  · exact congrArg Subtype.val (h ⟨u, huU⟩ (by
      ext ⟨f, hf⟩; exact (Submodule.mem_dualCoannihilator u).mp huW f hf))
  · exact h u ⟨huU, (Submodule.mem_dualCoannihilator u).mpr fun f hf ↦
      DFunLike.congr_fun hu ⟨f, hf⟩⟩

/-- If `U.dualAnnihilator ⊓ W = ⊥` and `U, W` both have dimension `m`, then for any basis `u`
of `U` indexed by `Fin m`, there exists a dual basis `f` of `W` such that
`f i (u j) = if i = j then 1 else 0`. -/
theorem exists_dual_basis_of_dualAnnihilator_inf_eq_bot
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {U : Submodule K V} {W : Submodule K (Module.Dual K V)} {m : ℕ}
    [FiniteDimensional K U] [FiniteDimensional K W]
    (hU : Module.finrank K U = m) (hW : Module.finrank K W = m)
    (hUW : U.dualAnnihilator ⊓ W = ⊥) (u : Module.Basis (Fin m) K U) :
    ∃ f : Module.Basis (Fin m) K W,
      ∀ i j : Fin m, (f i : Module.Dual K V) (u j : V) = if i = j then 1 else 0 := by
  let _ : AddCommGroup W := inferInstance
  have hinj : Function.Injective (dualPairingMap U W) :=
    LinearMap.ker_eq_bot.mp ((ker_dualPairingMap_eq_bot_iff U W).mpr hUW)
  have hfin : Module.finrank K W = Module.finrank K (Module.Dual K U) := by
    rw [Subspace.dual_finrank_eq, hW, hU]
  let e : W ≃ₗ[K] Module.Dual K U := LinearEquiv.ofBijective (dualPairingMap U W)
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
  refine ⟨u.dualBasis.map e.symm, fun i j ↦ ?_⟩
  change dualPairingMap U W (e.symm (u.dualBasis i)) (u j) = if i = j then 1 else 0
  have he : dualPairingMap U W (e.symm (u.dualBasis i)) = u.dualBasis i :=
    e.apply_symm_apply (u.dualBasis i)
  simp only [he, u.dualBasis_apply_self, eq_comm]

/-- If there exist biorthogonal bases of `U` and `W`, then `U ⊓ W.dualCoannihilator = ⊥`. -/
private theorem inf_dualCoannihilator_eq_bot_of_exists_biorthogonal_basis
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {U : Submodule K V} {W : Submodule K (Module.Dual K V)} {m : ℕ}
    (h : ∃ (u : Module.Basis (Fin m) K U) (f : Module.Basis (Fin m) K W),
      ∀ i j : Fin m, (f j : Module.Dual K V) (u i : V) = if i = j then 1 else 0) :
    U ⊓ W.dualCoannihilator = ⊥ := by
  rcases h with ⟨u, f, huf⟩
  rw [Submodule.eq_bot_iff]
  rintro x ⟨hxU, hxW⟩
  suffices h0 : (⟨x, hxU⟩ : U) = 0 from congrArg Subtype.val h0
  refine u.ext_elem fun j ↦ ?_
  rw [map_zero, Finsupp.zero_apply]
  have hfj : dualPairingMap U W (f j) ⟨x, hxU⟩ = 0 :=
    (Submodule.mem_dualCoannihilator x).mp hxW (f j) (f j).2
  rw [← u.sum_repr ⟨x, hxU⟩, map_sum] at hfj
  simp only [map_smul, dualPairingMap_apply, smul_eq_mul, huf] at hfj
  simpa [Finset.sum_ite_eq'] using hfj

/-- If there exist biorthogonal bases of `U` and `W`, then `U.dualAnnihilator ⊓ W = ⊥`. -/
private theorem dualAnnihilator_inf_eq_bot_of_exists_biorthogonal_basis
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {U : Submodule K V} {W : Submodule K (Module.Dual K V)} {m : ℕ}
    (h : ∃ (u : Module.Basis (Fin m) K U) (f : Module.Basis (Fin m) K W),
      ∀ i j : Fin m, (f j : Module.Dual K V) (u i : V) = if i = j then 1 else 0) :
    U.dualAnnihilator ⊓ W = ⊥ := by
  rcases h with ⟨u, f, huf⟩
  rw [Submodule.eq_bot_iff]
  rintro φ ⟨hφU, hφW⟩
  suffices h0 : (⟨φ, hφW⟩ : W) = 0 from congrArg Subtype.val h0
  refine f.ext_elem fun i ↦ ?_
  rw [map_zero, Finsupp.zero_apply]
  have hφu : evalPairingMap U W (u i) ⟨φ, hφW⟩ = 0 :=
    (Submodule.mem_dualAnnihilator φ).mp hφU (u i) (u i).2
  rw [← f.sum_repr ⟨φ, hφW⟩, map_sum] at hφu
  simp only [map_smul, evalPairingMap_apply, smul_eq_mul, huf] at hφu
  simpa [Finset.sum_ite_eq] using hφu

/-- For `m`-dimensional subspaces `U` of `V` and `W` of `Module.Dual K V`,
`U.dualAnnihilator ⊓ W = ⊥` holds if and only if there exist biorthogonal bases `u` of `U` and
`f` of `W` satisfying `f j (u i) = δ_{ij}`. -/
theorem dualAnnihilator_inf_eq_bot_iff_exists_biorthogonal_basis
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {U : Submodule K V} {W : Submodule K (Module.Dual K V)} {m : ℕ}
    [FiniteDimensional K U] [FiniteDimensional K W]
    (hU : Module.finrank K U = m) (hW : Module.finrank K W = m) :
    U.dualAnnihilator ⊓ W = ⊥ ↔
      ∃ (u : Module.Basis (Fin m) K U) (f : Module.Basis (Fin m) K W),
        ∀ i j : Fin m, (f j : Module.Dual K V) (u i : V) = if i = j then 1 else 0 := by
  refine ⟨fun hUW ↦ ?_, dualAnnihilator_inf_eq_bot_of_exists_biorthogonal_basis⟩
  let u : Module.Basis (Fin m) K U := (Module.finBasis K U).reindex (finCongr hU)
  obtain ⟨f, hf⟩ := exists_dual_basis_of_dualAnnihilator_inf_eq_bot hU hW hUW u
  refine ⟨u, f, fun i j ↦ ?_⟩
  simp only [hf j i, eq_comm]

/-- For `m`-dimensional subspaces `U` of `V` and `W` of `Module.Dual K V`,
`U ⊓ W.dualCoannihilator = ⊥` holds if and only if there exist biorthogonal bases `u` of `U` and
`f` of `W` satisfying `f j (u i) = δ_{ij}`. -/
theorem inf_dualCoannihilator_eq_bot_iff_exists_biorthogonal_basis
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {U : Submodule K V} {W : Submodule K (Module.Dual K V)} {m : ℕ}
    [FiniteDimensional K U] [FiniteDimensional K W]
    (hU : Module.finrank K U = m) (hW : Module.finrank K W = m) :
    U ⊓ W.dualCoannihilator = ⊥ ↔
      ∃ (u : Module.Basis (Fin m) K U) (f : Module.Basis (Fin m) K W),
        ∀ i j : Fin m, (f j : Module.Dual K V) (u i : V) = if i = j then 1 else 0 := by
  let _ : AddCommGroup W := inferInstance
  refine ⟨fun hUW ↦ ?_, inf_dualCoannihilator_eq_bot_of_exists_biorthogonal_basis⟩
  have hinj : Function.Injective (evalPairingMap U W) :=
    LinearMap.ker_eq_bot.mp ((ker_evalPairingMap_eq_bot_iff U W).mpr hUW)
  have hfin : Module.finrank K U = Module.finrank K (Module.Dual K W) := by
    rw [Subspace.dual_finrank_eq, hU, hW]
  let e : U ≃ₗ[K] Module.Dual K W := LinearEquiv.ofBijective (evalPairingMap U W)
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
  let f : Module.Basis (Fin m) K W := (Module.finBasis K W).reindex (finCongr hW)
  refine ⟨f.dualBasis.map e.symm, f, fun i j ↦ ?_⟩
  change evalPairingMap U W (e.symm (f.dualBasis i)) (f j) = if i = j then 1 else 0
  have he : evalPairingMap U W (e.symm (f.dualBasis i)) = f.dualBasis i :=
    e.apply_symm_apply (f.dualBasis i)
  simp only [he, f.dualBasis_apply_self, eq_comm]

/-- For `m`-dimensional subspaces `U` of `V` and `W` of `Module.Dual K V`,
`U ⊓ W.dualCoannihilator = ⊥` is equivalent to `U.dualAnnihilator ⊓ W = ⊥`. -/
theorem inf_dualCoannihilator_eq_bot_iff_dualAnnihilator_inf_eq_bot
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {U : Submodule K V} {W : Submodule K (Module.Dual K V)} {m : ℕ}
    [FiniteDimensional K U] [FiniteDimensional K W]
    (hU : Module.finrank K U = m) (hW : Module.finrank K W = m) :
    U ⊓ W.dualCoannihilator = ⊥ ↔ U.dualAnnihilator ⊓ W = ⊥ :=
  (inf_dualCoannihilator_eq_bot_iff_exists_biorthogonal_basis hU hW).trans
    (dualAnnihilator_inf_eq_bot_iff_exists_biorthogonal_basis hU hW).symm

/-- If `U ⊓ W.dualCoannihilator = ⊥` and `U, W` both have dimension `m`, then for any basis `u`
of `U` indexed by `Fin m`, there exists a dual basis `f` of `W` such that
`f i (u j) = if i = j then 1 else 0`. -/
theorem exists_dual_basis_of_inf_dualCoannihilator_eq_bot
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {U : Submodule K V} {W : Submodule K (Module.Dual K V)} {m : ℕ}
    [FiniteDimensional K U] [FiniteDimensional K W]
    (hU : Module.finrank K U = m) (hW : Module.finrank K W = m)
    (hUW : U ⊓ W.dualCoannihilator = ⊥) (u : Module.Basis (Fin m) K U) :
    ∃ f : Module.Basis (Fin m) K W,
      ∀ i j : Fin m, (f i : Module.Dual K V) (u j : V) = if i = j then 1 else 0 :=
  exists_dual_basis_of_dualAnnihilator_inf_eq_bot hU hW
    ((inf_dualCoannihilator_eq_bot_iff_dualAnnihilator_inf_eq_bot hU hW).mp hUW) u

/-- Equivalence of the three conditions for `m`-dimensional subspaces `U ⊂ V` and `W ⊂ V*`:
(i) `U ⊓ W.dualCoannihilator = ⊥`;
(ii) `U.dualAnnihilator ⊓ W = ⊥`;
(iii) there exist bases `u` of `U` and `f` of `W` such that `f j (u i) = δ_{ij}`. -/
theorem subspace_biorthogonal_bases_tfae
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (U : Submodule K V) (W : Submodule K (Module.Dual K V)) (m : ℕ)
    [FiniteDimensional K U] [FiniteDimensional K W]
    (hU : Module.finrank K U = m) (hW : Module.finrank K W = m) :
    List.TFAE
      [U ⊓ W.dualCoannihilator = ⊥,
       U.dualAnnihilator ⊓ W = ⊥,
       ∃ (u : Module.Basis (Fin m) K U) (f : Module.Basis (Fin m) K W),
         ∀ i j : Fin m, (f j : Module.Dual K V) (u i : V) = if i = j then 1 else 0] := by
  tfae_have 1 ↔ 3 := inf_dualCoannihilator_eq_bot_iff_exists_biorthogonal_basis hU hW
  tfae_have 2 ↔ 3 := dualAnnihilator_inf_eq_bot_iff_exists_biorthogonal_basis hU hW
  tfae_finish

/-- The dot-product pairing on `Fin n → K` viewed as a linear map into the dual space. -/
private def dotProductToDual {K : Type*} [CommRing K] (n : ℕ) :
    (Fin n → K) →ₗ[K] Module.Dual K (Fin n → K) where
  toFun w :=
    { toFun := fun u ↦ w ⬝ᵥ u
      map_add' := fun u₁ u₂ ↦ dotProduct_add w u₁ u₂
      map_smul' := fun c u ↦ by simp [dotProduct_smul] }
  map_add' w₁ w₂ := LinearMap.ext fun u ↦ add_dotProduct w₁ w₂ u
  map_smul' c w := LinearMap.ext fun u ↦ smul_dotProduct c w u

@[simp]
private theorem dotProductToDual_apply {K : Type*} [CommRing K] {n : ℕ} (w u : Fin n → K) :
    dotProductToDual n w u = w ⬝ᵥ u := rfl

private theorem dotProductToDual_injective {K : Type*} [CommRing K] (n : ℕ) :
    Function.Injective (dotProductToDual (K := K) n) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro w hw; ext i; simpa using DFunLike.congr_fun hw (Pi.single i 1)

private theorem dualCoannihilator_map_dotProductToDual {K : Type*} [CommRing K] {n : ℕ}
    (W : Submodule K (Fin n → K)) :
    (W.map (dotProductToDual n)).dualCoannihilator = dotOrthogonal W := by
  ext x
  simp only [Submodule.mem_dualCoannihilator, Submodule.mem_map, mem_dotOrthogonal_iff]
  constructor
  · intro h y hy
    rw [dotProduct_comm]; exact h (dotProductToDual n y) ⟨y, hy, rfl⟩
  · rintro h _ ⟨y, hy, rfl⟩
    rw [dotProductToDual_apply, dotProduct_comm]; exact h y hy

/-- For `m`-dimensional subspaces `U, W` of `Fin n → K` with `U ⊓ dotOrthogonal W = ⊥` and any
given basis `u` of `U`, there exists a basis `w` of `W` biorthogonal to `u` under the dot
product pairing: `(w i) ⬝ᵥ (u j) = δ_{ij}`. -/
theorem exists_dotProduct_dual_basis
    {K : Type*} [Field K] {n m : ℕ} {U W : Submodule K (Fin n → K)}
    (hU : Module.finrank K U = m) (hW : Module.finrank K W = m)
    (hUW : U ⊓ dotOrthogonal W = ⊥) (u : Module.Basis (Fin m) K U) :
    ∃ w : Module.Basis (Fin m) K W,
      ∀ i j : Fin m, (w i : Fin n → K) ⬝ᵥ (u j : Fin n → K) = if i = j then 1 else 0 := by
  let W' : Submodule K (Module.Dual K (Fin n → K)) := W.map (dotProductToDual n)
  let eW : W ≃ₗ[K] W' :=
    Submodule.equivMapOfInjective (dotProductToDual n) (dotProductToDual_injective n) W
  have hW' : Module.finrank K W' = m := by rw [← eW.finrank_eq, hW]
  have hUW' : U ⊓ W'.dualCoannihilator = ⊥ := by
    rwa [dualCoannihilator_map_dotProductToDual]
  obtain ⟨f, hf⟩ := exists_dual_basis_of_inf_dualCoannihilator_eq_bot hU hW' hUW' u
  refine ⟨f.map eW.symm, fun i j ↦ ?_⟩
  have hfi : ((eW.symm (f i) : W) : Fin n → K) ⬝ᵥ (u j : Fin n → K) =
      (f i : Module.Dual K (Fin n → K)) (u j : Fin n → K) :=
    DFunLike.congr_fun (congrArg Subtype.val (eW.apply_symm_apply (f i))) (u j : Fin n → K)
  simpa only [Module.Basis.map_apply] using hfi.trans (hf i j)

/-- Coordinate specialization of biorthogonal subspace bases on `Fin n → K` with the dot-product
pairing: for `m`-dimensional subspaces `U, W` of `Fin n → K`, the following are equivalent:
(i) `U ⊓ dotOrthogonal W = ⊥`;
(ii) `dotOrthogonal U ⊓ W = ⊥`;
(iii) there exist bases `u` of `U` and `w` of `W` such that `(w j) ⬝ᵥ (u i) = δ_{ij}`. -/
theorem subspace_biorthogonal_dotProduct_bases_tfae
    {K : Type*} [Field K] {n m : ℕ} (U W : Submodule K (Fin n → K))
    (hU : Module.finrank K U = m) (hW : Module.finrank K W = m) :
    List.TFAE
      [U ⊓ dotOrthogonal W = ⊥,
       dotOrthogonal U ⊓ W = ⊥,
       ∃ (u : Module.Basis (Fin m) K U) (w : Module.Basis (Fin m) K W),
         ∀ i j : Fin m, (w j : Fin n → K) ⬝ᵥ (u i : Fin n → K) = if i = j then 1 else 0] := by
  let W' : Submodule K (Module.Dual K (Fin n → K)) := W.map (dotProductToDual n)
  let eW : W ≃ₗ[K] W' :=
    Submodule.equivMapOfInjective (dotProductToDual n) (dotProductToDual_injective n) W
  have hW' : Module.finrank K W' = m := by rw [← eW.finrank_eq, hW]
  have hann : U.dualAnnihilator ⊓ W' = ⊥ ↔ dotOrthogonal U ⊓ W = ⊥ := by
    simp only [Submodule.eq_bot_iff, Submodule.mem_inf, Submodule.mem_dualAnnihilator,
      mem_dotOrthogonal_iff, W', Submodule.mem_map]
    constructor
    · rintro h w ⟨hwU, hwW⟩
      have h0 := h (dotProductToDual n w) ⟨fun u hu ↦ hwU u hu, ⟨w, hwW, rfl⟩⟩
      exact dotProductToDual_injective n (h0.trans (map_zero _).symm)
    · rintro h φ ⟨hφU, w, hwW, rfl⟩
      simp [h w ⟨fun u hu ↦ hφU u hu, hwW⟩]
  have h1 : U ⊓ dotOrthogonal W = ⊥ ↔ U ⊓ W'.dualCoannihilator = ⊥ := by
    rw [dualCoannihilator_map_dotProductToDual]
  have h3 : (∃ (u : Module.Basis (Fin m) K U) (w : Module.Basis (Fin m) K W),
      ∀ i j : Fin m, (w j : Fin n → K) ⬝ᵥ (u i : Fin n → K) = if i = j then 1 else 0) ↔
    (∃ (u : Module.Basis (Fin m) K U) (f : Module.Basis (Fin m) K W'),
      ∀ i j : Fin m, (f j : Module.Dual K (Fin n → K)) (u i : Fin n → K) =
        if i = j then 1 else 0) := by
    refine ⟨fun ⟨u, w, huw⟩ ↦ ⟨u, w.map eW, fun i j ↦ ?_⟩,
      fun ⟨u, f, huf⟩ ↦ ⟨u, f.map eW.symm, fun i j ↦ ?_⟩⟩
    · have hval : (eW (w j) : Module.Dual K (Fin n → K)) = dotProductToDual n (w j : Fin n → K) :=
        rfl
      simpa only [Module.Basis.map_apply] using
        (DFunLike.congr_fun hval (u i : Fin n → K)).trans (huw i j)
    · have hfj : ((eW.symm (f j) : W) : Fin n → K) ⬝ᵥ (u i : Fin n → K) =
          (f j : Module.Dual K (Fin n → K)) (u i : Fin n → K) :=
        DFunLike.congr_fun (congrArg Subtype.val (eW.apply_symm_apply (f j))) (u i : Fin n → K)
      simpa only [Module.Basis.map_apply] using hfj.trans (huf i j)
  tfae_have 1 ↔ 3 := by
    rw [h1, h3]; exact inf_dualCoannihilator_eq_bot_iff_exists_biorthogonal_basis hU hW'
  tfae_have 2 ↔ 3 := by
    rw [← hann, h3]; exact dualAnnihilator_inf_eq_bot_iff_exists_biorthogonal_basis hU hW'
  tfae_finish

/-! ### Rank-nullity, outer-product rank decomposition, and rank-one matrices -/

/-- The rank-nullity theorem for an `m × n` matrix `A` over a field `K`: the rank of `A` plus
the dimension of the kernel of `A.mulVecLin` equals the number of columns `n`. -/
theorem rank_add_nullity_eq {K : Type*} [Field K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) :
    A.rank + Module.finrank K (LinearMap.ker A.mulVecLin) = n := by
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  rwa [← Matrix.rank, Module.finrank_fin_fun] at h

/-- Every matrix `A : Matrix (Fin m) (Fin n) K` of rank `r` over a field `K` admits an outer-product
rank decomposition `A = ∑ i : Fin r, Matrix.vecMulVec (u i) (v i)` where `u : Fin r → Fin m → K`
and `v : Fin r → Fin n → K` are both linearly independent families. -/
theorem exists_rank_decomposition {K : Type*} [Field K] {m n r : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (hr : A.rank = r) :
    ∃ (u : Fin r → Fin m → K) (v : Fin r → Fin n → K),
      LinearIndependent K u ∧ LinearIndependent K v ∧
      A = ∑ i : Fin r, Matrix.vecMulVec (u i) (v i) := by
  obtain ⟨L, R, hA⟩ := A.exists_eq_mul_of_rank_le hr.le
  have hcard : A.rank = Fintype.card (Fin r) := by rw [hr, Fintype.card_fin]
  have hLrank : L.rank = Fintype.card (Fin r) := Matrix.rank_left_factor_eq hcard hA
  have hL_li : LinearIndependent K L.col :=
    Matrix.mulVec_injective_iff.mp ((Matrix.rank_eq_card_iff_mulVec_injective L).mp hLrank)
  have hAT : Aᵀ = Rᵀ * Lᵀ := by rw [hA, Matrix.transpose_mul]
  have hAT_rank : Aᵀ.rank = Fintype.card (Fin r) := by rw [Matrix.rank_transpose, hcard]
  have hRTrank : Rᵀ.rank = Fintype.card (Fin r) := Matrix.rank_left_factor_eq hAT_rank hAT
  have hRrank : R.rank = Fintype.card (Fin r) := by rwa [Matrix.rank_transpose] at hRTrank
  have hR_li : LinearIndependent K R.row :=
    Matrix.vecMul_injective_iff.mp ((Matrix.rank_eq_card_iff_vecMul_injective R).mp hRrank)
  refine ⟨L.col, R.row, hL_li, hR_li, ?_⟩
  ext i j; rw [hA, Matrix.mul_apply, Matrix.sum_apply]; rfl

/-- Pointwise rescaling invariance of an outer product `vecMulVec`: scaling `u` by `t⁻¹` and
`v` by `t` for a unit `t : Kˣ` leaves `Matrix.vecMulVec u v` unchanged. -/
theorem vecMulVec_units_smul {K m n : Type*} [CommRing K]
    (u : m → K) (v : n → K) (t : Kˣ) :
    Matrix.vecMulVec (t⁻¹ • u) (t • v) = Matrix.vecMulVec u v := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Pi.smul_apply, Units.smul_def, smul_eq_mul]
  calc
    (↑t⁻¹ : K) * u i * ((↑t : K) * v j) = ((↑t⁻¹ : K) * (↑t : K)) * (u i * v j) := by ring
    _ = u i * v j := by rw [Units.inv_mul, one_mul]

/-- Rescaling invariance of a rank-`r` outer-product sum: replacing `u i` by `(t i)⁻¹ • u i` and
`v i` by `(t i) • v i` for any `t : r → Kˣ` preserves the sum of outer products. -/
theorem vecMulVec_sum_units_smul {K m n r : Type*} [CommRing K] [Fintype r]
    (u : r → m → K) (v : r → n → K) (t : r → Kˣ) :
    ∑ i : r, Matrix.vecMulVec ((t i)⁻¹ • u i) (t i • v i) =
      ∑ i : r, Matrix.vecMulVec (u i) (v i) :=
  Finset.sum_congr rfl fun i _ ↦ vecMulVec_units_smul (u i) (v i) (t i)

/-- Matrix-vector multiplication by a rank-one outer product `Matrix.vecMulVec u v` scales `u`
by the dot product `v ⬝ᵥ x`. -/
@[scoped simp]
theorem mulVec_vecMulVec {K m n : Type*} [CommRing K] [Fintype n]
    (u : m → K) (v x : n → K) :
    Matrix.vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, mul_comm,
    mul_left_comm]

/-- For nonzero vectors `u` and `v` over a field `K`, the column space (range) of
`(Matrix.vecMulVec u v).mulVecLin` is the line spanned by `u`. -/
theorem range_mulVecLin_vecMulVec {K m n : Type*} [Field K] [Fintype n]
    {u : m → K} {v : n → K} (hv : v ≠ 0) :
    LinearMap.range (Matrix.vecMulVec u v).mulVecLin = Submodule.span K {u} := by
  ext y
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, mulVec_vecMulVec,
    Submodule.mem_span_singleton]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨v ⬝ᵥ x, hx⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  rcases Function.ne_iff.mp hv with ⟨j, hj⟩
  classical
  refine ⟨Pi.single j (c * (v j)⁻¹), ?_⟩
  rw [dotProduct_single, mul_comm (v j), inv_mul_cancel_right₀ hj, hc]

/-- An `m × n` matrix `A` over a field `K` has rank `1` if and only if `A = Matrix.vecMulVec u v`
for some nonzero vectors `u : Fin m → K` and `v : Fin n → K`. -/
theorem rank_eq_one_iff_exists_vecMulVec {K : Type*} [Field K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) :
    A.rank = 1 ↔
      ∃ (u : Fin m → K) (v : Fin n → K), u ≠ 0 ∧ v ≠ 0 ∧ A = Matrix.vecMulVec u v := by
  refine ⟨fun hA ↦ ?_, fun ⟨u, v, hu, hv, hA⟩ ↦ ?_⟩
  · obtain ⟨u, v, hu, hv, hdecomp⟩ := exists_rank_decomposition A hA
    exact ⟨u 0, v 0, hu.ne_zero 0, hv.ne_zero 0, by simpa using hdecomp⟩
  · rw [hA, Matrix.rank, range_mulVecLin_vecMulVec hv, finrank_span_singleton hu]

/-- For nonzero vectors `u₁, u₂ : Fin m → K` and `v₁, v₂ : Fin n → K`, the rank-one outer
products `Matrix.vecMulVec u₁ v₁` and `Matrix.vecMulVec u₂ v₂` are equal if and only if there
exists a nonzero scalar `t : Kˣ` such that `u₂ = t⁻¹ • u₁` and `v₂ = t • v₁`. -/
theorem vecMulVec_eq_vecMulVec_iff {K : Type*} [Field K] {m n : ℕ}
    {u₁ u₂ : Fin m → K} {v₁ v₂ : Fin n → K}
    (hu₁ : u₁ ≠ 0) (hv₁ : v₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hv₂ : v₂ ≠ 0) :
    Matrix.vecMulVec u₁ v₁ = Matrix.vecMulVec u₂ v₂ ↔
      ∃ t : Kˣ, u₂ = (t⁻¹ : Kˣ) • u₁ ∧ v₂ = (t : K) • v₁ := by
  constructor
  · intro h
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu₁
    obtain ⟨j₁, hj₁⟩ := Function.ne_iff.mp hv₁
    obtain ⟨i₂, hi₂⟩ := Function.ne_iff.mp hu₂
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv₂
    have entry : ∀ i j, u₁ i * v₁ j = u₂ i * v₂ j := fun i j ↦ by
      simpa [Matrix.vecMulVec_apply] using congrFun (congrFun h i) j
    have hv₁_j₀ : v₁ j₀ ≠ 0 :=
      right_ne_zero_of_mul (by rw [entry i₂ j₀]; exact mul_ne_zero hi₂ hj₀)
    have hu₂_i₀ : u₂ i₀ ≠ 0 :=
      left_ne_zero_of_mul (by rw [← entry i₀ j₁]; exact mul_ne_zero hi₀ hj₁)
    let t₀ : K := v₂ j₀ * (v₁ j₀)⁻¹
    have ht₀ : t₀ ≠ 0 := mul_ne_zero hj₀ (inv_ne_zero hv₁_j₀)
    let t : Kˣ := Units.mk0 t₀ ht₀
    have ht_inv : ((t⁻¹ : Kˣ) : K) = v₁ j₀ * (v₂ j₀)⁻¹ := by
      rw [Units.val_inv_eq_inv_val, Units.val_mk0]; dsimp [t₀]; rw [_root_.mul_inv_rev, inv_inv]
    refine ⟨t, funext fun i ↦ ?_, funext fun j ↦ ?_⟩
    · simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, ht_inv]
      calc
        u₂ i = u₂ i * v₂ j₀ * (v₂ j₀)⁻¹ := by rw [mul_inv_cancel_right₀ hj₀]
        _ = u₁ i * v₁ j₀ * (v₂ j₀)⁻¹ := by rw [entry i j₀]
        _ = v₁ j₀ * (v₂ j₀)⁻¹ * u₁ i := by ring
    · simp only [Pi.smul_apply, smul_eq_mul, t, Units.val_mk0, t₀]
      have hu₁_i₀ : u₁ i₀ = u₂ i₀ * v₂ j₀ * (v₁ j₀)⁻¹ := by
        calc
          u₁ i₀ = u₁ i₀ * v₁ j₀ * (v₁ j₀)⁻¹ := by rw [mul_inv_cancel_right₀ hv₁_j₀]
          _ = u₂ i₀ * v₂ j₀ * (v₁ j₀)⁻¹ := by rw [entry i₀ j₀]
      apply mul_left_cancel₀ hu₂_i₀
      calc
        u₂ i₀ * v₂ j = u₁ i₀ * v₁ j := (entry i₀ j).symm
        _ = u₂ i₀ * v₂ j₀ * (v₁ j₀)⁻¹ * v₁ j := by rw [hu₁_i₀]
        _ = u₂ i₀ * (v₂ j₀ * (v₁ j₀)⁻¹ * v₁ j) := by ring
  · rintro ⟨t, rfl, rfl⟩
    exact (vecMulVec_units_smul u₁ v₁ t).symm

/-- The trace of a rank-one outer-product matrix `Matrix.vecMulVec u v` is the dot product
`v ⬝ᵥ u`. -/
theorem trace_vecMulVec {K n : Type*} [CommRing K] [Fintype n] (u v : n → K) :
    (Matrix.vecMulVec u v).trace = v ⬝ᵥ u := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (u i) (v i)

/-- If `A = Matrix.vecMulVec u v` has nonzero trace `A.trace ≠ 0`, then `u` spans
`LinearMap.range A.mulVecLin`, `(A.trace)⁻¹ • v` spans `LinearMap.range Aᵀ.mulVecLin`, and
`((A.trace)⁻¹ • v) ⬝ᵥ u = 1`, so `u` and `(A.trace)⁻¹ • v` form dual bases of `im A` and
`im Aᵀ`. -/
theorem dual_basis_range_of_rank_one_trace_ne_zero
    {K : Type*} [Field K] {n : ℕ} {u v : Fin n → K} {A : Matrix (Fin n) (Fin n) K}
    (hA : A = Matrix.vecMulVec u v) (htr : A.trace ≠ 0) :
    u ∈ LinearMap.range A.mulVecLin ∧
      (A.trace)⁻¹ • v ∈ LinearMap.range Aᵀ.mulVecLin ∧
      Submodule.span K {u} = LinearMap.range A.mulVecLin ∧
      Submodule.span K {(A.trace)⁻¹ • v} = LinearMap.range Aᵀ.mulVecLin ∧
      ((A.trace)⁻¹ • v) ⬝ᵥ u = 1 := by
  have htr_eq : A.trace = v ⬝ᵥ u := by rw [hA, trace_vecMulVec]
  have hvu : v ⬝ᵥ u ≠ 0 := htr_eq ▸ htr
  have hu : u ≠ 0 := by rintro rfl; exact hvu (dotProduct_zero v)
  have hv : v ≠ 0 := by rintro rfl; exact hvu (zero_dotProduct u)
  have hAT : Aᵀ = Matrix.vecMulVec v u := by rw [hA, Matrix.transpose_vecMulVec]
  have hrangeA : Submodule.span K {u} = LinearMap.range A.mulVecLin := by
    rw [hA, range_mulVecLin_vecMulVec hv]
  have hrangeAT_v : Submodule.span K {v} = LinearMap.range Aᵀ.mulVecLin := by
    rw [hAT, range_mulVecLin_vecMulVec hu]
  have hunit : IsUnit (A.trace)⁻¹ := Ne.isUnit (inv_ne_zero htr)
  have hrangeAT : Submodule.span K {(A.trace)⁻¹ • v} = LinearMap.range Aᵀ.mulVecLin := by
    rw [Submodule.span_singleton_smul_eq hunit, hrangeAT_v]
  refine ⟨?_, ?_, hrangeA, hrangeAT, ?_⟩
  · rw [← hrangeA]; exact Submodule.subset_span (Set.mem_singleton u)
  · rw [← hrangeAT]; exact Submodule.subset_span (Set.mem_singleton ((A.trace)⁻¹ • v))
  · rw [smul_dotProduct, smul_eq_mul, ← htr_eq, inv_mul_cancel₀ htr]

end Papers.arxiv_1912_06967
