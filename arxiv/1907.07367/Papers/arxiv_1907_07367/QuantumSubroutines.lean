module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zekun Ye, Yunqi Huang, Lvzhou Li, and
   Yuyi Wang, "Query complexity of generalized Simon's problem", arXiv:1907.07367v6
   (Information and Computation, 104790, 2021; DOI: 10.1016/j.ic.2021.104790),
   https://arxiv.org/abs/1907.07367v6. Original paper copyright (c) 2019-2021 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Computability.QueryComplexity.ExactAmplification
public import Papers.arxiv_1907_07367.Preliminaries

import Mathlib.Algebra.Module.Pi
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Quantum Subroutines for Generalized Simon's Problem

This module formalizes the Hilbert-space tensor-product and register-lifting primitives, quantum
query oracle $O_f$, coset transversals and subgroup phase states $|\phi_g H\rangle$, the
1-query Simon subroutine, and the 0-query subgroup-shrinking subroutine for generalized Simon's
problem $\mathsf{GSP}(p, n, k)$ (`arXiv:1907.07367v6`, Appendix A) under standard Lean axioms.

## Main definitions

- `Papers.arxiv_1907_07367.tensorProd`, `Papers.arxiv_1907_07367.prodVec`,
  `Papers.arxiv_1907_07367.unitaryOnFirst`, `Papers.arxiv_1907_07367.unitaryOnSecond`,
  `Papers.arxiv_1907_07367.qftZModOnFirst`, `Papers.arxiv_1907_07367.qftZModOneOnSecond`,
  `Papers.arxiv_1907_07367.liftReg12`, `Papers.arxiv_1907_07367.liftReg13`,
  `Papers.arxiv_1907_07367.liftShrinkStep`: register tensor products and unitary register
  liftings.
- `Papers.arxiv_1907_07367.oracleUnitary`, `Papers.arxiv_1907_07367.negSecondRegUnitary`:
  quantum oracle $O_f : |g\rangle|y\rangle \mapsto |g\rangle|y + f(g)\rangle$ over any finite
  additive group `Y` (specializing to bitwise XOR when `Y = Fin m → ZMod 2`) and second-register
  negation $V : |g\rangle|y\rangle \mapsto |g\rangle|-y\rangle$.
- `Papers.arxiv_1907_07367.IsTransversal`, `Papers.arxiv_1907_07367.phaseSubgroupState`:
  coset transversals and unit-norm subgroup phase states $|\phi_g H\rangle$.
- `Papers.arxiv_1907_07367.simonSubroutine`: 1-query generalized Simon subroutine.
- `Papers.arxiv_1907_07367.shrinkU1`, `Papers.arxiv_1907_07367.shrinkU2`,
  `Papers.arxiv_1907_07367.shrinkSubgroup`, `Papers.arxiv_1907_07367.coordKernel`: 0-query
  subgroup-shrinking unitaries and coordinate-vanishing kernels.

## Main results

- `Papers.arxiv_1907_07367.oracleUnitary_sq_eq_refl_of_two_smul_eq_zero`,
  `Papers.arxiv_1907_07367.negSecondReg_conj_oracleUnitary`: $O_f^2 = I$ whenever $2y = 0$ on
  `Y` (e.g., bitwise-XOR bitstrings `Fin m → ZMod 2`), and exact 1-query inversion
  $O_f^{-1} = V O_f V$ over any finite additive group `Y`.
- `Papers.arxiv_1907_07367.exists_isTransversal`,
  `Papers.arxiv_1907_07367.card_of_isTransversal`,
  `Papers.arxiv_1907_07367.norm_phaseSubgroupState`: existence and cardinality of coset
  transversals, and unit Euclidean norm of $|\phi_g H\rangle$.
- `Papers.arxiv_1907_07367.simonSubroutine_apply_zero`,
  `Papers.arxiv_1907_07367.simonSubroutine_prob_zmodOrtho_eq_one`: exact output state of the
  1-query Simon subroutine and proof that measuring the first register returns an element of
  $S^\perp$ with probability $1$.
- `Papers.arxiv_1907_07367.isComplementSubgroup_coordKernel`,
  `Papers.arxiv_1907_07367.shrinkSubgroup_apply_phaseSubgroupState`: 0-query subgroup-shrinking
  action sending $|\phi_g H\rangle|0\rangle \mapsto |\phi_g K\rangle|g \cdot y\rangle$ for every
  prime $p$ and nonzero pivot coordinate $y_j \neq 0$.

## Implementation notes

In `arXiv:1907.07367v6` (`GSP_new.tex:852-956`), the Appendix A
state normalizations ($1/\sqrt{|X|}$, $1/\sqrt{|G|}$, $1/\sqrt{|T_0|}$), the bitwise-XOR oracle
convention ($O_f^2 = I$), the Step 2 shift $U_2 |x\rangle|i\rangle = |x - i y\rangle|i\rangle$,
and the Step 3 inverse QFT $F_{\mathbb{Z}_p}^\dagger$ match the exact unitary constructions here.
In Algorithm  (`GSP_new.tex:906-910`), Step 1 writes
$U_1 |x\rangle|z\rangle = |x\rangle|x + z\rangle$ without the factor $y_j^{-1}$ (which agrees
when $y_j = 1$, including $p = 2$, but omits $y_j^{-1}$ when $p > 2$ and $y_j \neq 1$);
`Papers.arxiv_1907_07367.shrinkU1` includes $y_j^{-1}$ so that
`Papers.arxiv_1907_07367.shrinkSubgroup` handles all primes $p$ and all $y_j \neq 0$.

## Source correspondence

- `GSP_new.tex` (`arXiv:1907.07367v6`, Appendix A,
  , `GSP_new.tex:852-956`):
  -  (`GSP_new.tex:870-895`): `Papers.arxiv_1907_07367.simonSubroutine`,
    `Papers.arxiv_1907_07367.simonSubroutine_apply_zero`,
    `Papers.arxiv_1907_07367.simonSubroutine_prob_zmodOrtho_eq_one`.
  -  (`GSP_new.tex:899-927`): `Papers.arxiv_1907_07367.shrinkU1`,
    `Papers.arxiv_1907_07367.shrinkU2`, `Papers.arxiv_1907_07367.shrinkSubgroup`,
    `Papers.arxiv_1907_07367.shrinkSubgroup_apply_phaseSubgroupState`.
-/

public section

namespace Papers.arxiv_1907_07367

open PaperLib.QuantumQuery

section TensorAndLifting

/-- Tensor product $u \otimes v$ in `EuclideanSpace ℂ (α × β)` of two quantum state vectors. -/
noncomputable def tensorProd {α β : Type*}
    (u : EuclideanSpace ℂ α) (v : EuclideanSpace ℂ β) : EuclideanSpace ℂ (α × β) :=
  WithLp.toLp 2 (fun q ↦ u.ofLp q.1 * v.ofLp q.2)

/-- Definitional equality for `Papers.arxiv_1907_07367.tensorProd`. -/
lemma tensorProd_def {α β : Type*}
    (u : EuclideanSpace ℂ α) (v : EuclideanSpace ℂ β) :
    tensorProd u v = WithLp.toLp 2 (fun q ↦ u.ofLp q.1 * v.ofLp q.2) := by
  rfl

/-- Coordinate evaluation of `Papers.arxiv_1907_07367.tensorProd`. -/
@[simp, grind =]
lemma tensorProd_apply {α β : Type*}
    (u : EuclideanSpace ℂ α) (v : EuclideanSpace ℂ β) (q : α × β) :
    (tensorProd u v).ofLp q = u.ofLp q.1 * v.ofLp q.2 := by
  rfl

lemma tensorProd_single {α β : Type*} [DecidableEq α] [DecidableEq β]
    (a : α) (b : β) (c d : ℂ) :
    tensorProd (EuclideanSpace.single a c) (EuclideanSpace.single b d) =
      EuclideanSpace.single (a, b) (c * d) := by
  ext ⟨a', b'⟩
  by_cases ha : a' = a <;> by_cases hb : b' = b <;>
    simp [EuclideanSpace.single, ha, hb]

lemma smul_tensorProd {α β : Type*} (c : ℂ)
    (u : EuclideanSpace ℂ α) (v : EuclideanSpace ℂ β) :
    c • tensorProd u v = tensorProd (c • u) v := by
  ext ⟨a, b⟩
  simp [mul_assoc]

lemma tensorProd_smul {α β : Type*} (c : ℂ)
    (u : EuclideanSpace ℂ α) (v : EuclideanSpace ℂ β) :
    c • tensorProd u v = tensorProd u (c • v) := by
  ext ⟨a, b⟩
  simp [mul_left_comm]

lemma sum_tensorProd_left {α β ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℂ α) (v : EuclideanSpace ℂ β) :
    tensorProd (∑ i ∈ s, f i) v = ∑ i ∈ s, tensorProd (f i) v := by
  ext ⟨a, b⟩
  simp [Finset.sum_mul]

/-- Multi-qudit product state $\bigotimes_{r} w_r$ in `EuclideanSpace ℂ (Fin m → ZMod p)`. -/
noncomputable def prodVec {p m : ℕ} (w : Fin m → EuclideanSpace ℂ (ZMod p)) :
    EuclideanSpace ℂ (Fin m → ZMod p) :=
  WithLp.toLp 2 (fun s ↦ ∏ r : Fin m, (w r).ofLp (s r))

/-- Definitional equality for `Papers.arxiv_1907_07367.prodVec`. -/
lemma prodVec_def {p m : ℕ} (w : Fin m → EuclideanSpace ℂ (ZMod p)) :
    prodVec w = WithLp.toLp 2 (fun s ↦ ∏ r : Fin m, (w r).ofLp (s r)) := by
  rfl

/-- Coordinate evaluation of `Papers.arxiv_1907_07367.prodVec`. -/
@[simp, grind =]
lemma prodVec_apply {p m : ℕ} (w : Fin m → EuclideanSpace ℂ (ZMod p))
    (s : Fin m → ZMod p) :
    (prodVec w).ofLp s = ∏ r : Fin m, (w r).ofLp (s r) := by
  rfl

lemma prodVec_single {p m : ℕ} (c : Fin m → ZMod p) :
    prodVec (fun r ↦ EuclideanSpace.single (c r) (1 : ℂ)) = EuclideanSpace.single c (1 : ℂ) := by
  ext s
  by_cases hs : s = c
  · subst hs
    simp [EuclideanSpace.single]
  · have hex : ∃ r : Fin m, s r ≠ c r := by
      by_contra hall
      push Not at hall
      exact hs (funext hall)
    obtain ⟨r₀, hr₀⟩ := hex
    rw [prodVec_apply,
      Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [EuclideanSpace.single, hr₀])]
    simp [EuclideanSpace.single, hs]

/-- Unitary lifting $U \otimes I$ acting on the first factor of `EuclideanSpace ℂ (α × β)`. -/
noncomputable def unitaryOnFirst {α β : Type*} [Fintype α] [Fintype β]
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) :
    EuclideanSpace ℂ (α × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × β) where
  toFun v := WithLp.toLp 2 (fun q ↦ (U (WithLp.toLp 2 (fun a ↦ v.ofLp (a, q.2)))).ofLp q.1)
  invFun v := WithLp.toLp 2 (fun q ↦ (U.symm (WithLp.toLp 2 (fun a ↦ v.ofLp (a, q.2)))).ofLp q.1)
  map_add' u v := by
    ext ⟨a, b⟩
    change (U (WithLp.toLp 2 (fun a' ↦ u.ofLp (a', b)) +
      WithLp.toLp 2 (fun a' ↦ v.ofLp (a', b)))).ofLp a = _
    rw [map_add]
    rfl
  map_smul' c v := by
    ext ⟨a, b⟩
    change (U (c • WithLp.toLp 2 (fun a' ↦ v.ofLp (a', b)))).ofLp a = _
    rw [map_smul]
    rfl
  left_inv v := by
    ext ⟨a, b⟩
    simp
  right_inv v := by
    ext ⟨a, b⟩
    simp
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have h := EuclideanSpace.norm_sq_eq (U (WithLp.toLp 2 (fun a ↦ v.ofLp (a, b))))
    rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq] at h
    exact h.symm

/-- Definitional equality for `Papers.arxiv_1907_07367.unitaryOnFirst`. -/
lemma unitaryOnFirst_def {α β : Type*} [Fintype α] [Fintype β]
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (v : EuclideanSpace ℂ (α × β)) :
    unitaryOnFirst U v =
      WithLp.toLp 2 (fun q ↦ (U (WithLp.toLp 2 (fun a ↦ v.ofLp (a, q.2)))).ofLp q.1) := by
  rfl

/-- Coordinate evaluation of `Papers.arxiv_1907_07367.unitaryOnFirst`. -/
@[simp, grind =]
lemma unitaryOnFirst_apply {α β : Type*} [Fintype α] [Fintype β]
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (v : EuclideanSpace ℂ (α × β)) (q : α × β) :
    (unitaryOnFirst U v).ofLp q =
      (U (WithLp.toLp 2 (fun a ↦ v.ofLp (a, q.2)))).ofLp q.1 := by
  rfl

/-- Inverse of `Papers.arxiv_1907_07367.unitaryOnFirst` lifts `U.symm`. -/
@[simp, grind =]
lemma unitaryOnFirst_symm {α β : Type*} [Fintype α] [Fintype β]
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) :
    (unitaryOnFirst (β := β) U).symm = unitaryOnFirst U.symm := by
  rfl

lemma unitaryOnFirst_tensorProd {α β : Type*} [Fintype α] [Fintype β]
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (u : EuclideanSpace ℂ α) (v : EuclideanSpace ℂ β) :
    unitaryOnFirst U (tensorProd u v) = tensorProd (U u) v := by
  ext ⟨a, b⟩
  have hslice : WithLp.toLp 2 (fun a' ↦ (tensorProd u v).ofLp (a', b)) = v.ofLp b • u := by
    ext a'
    simp [mul_comm]
  rw [unitaryOnFirst_apply, hslice, map_smul, PiLp.smul_apply, smul_eq_mul, tensorProd_apply,
    mul_comm]

/-- Unitary lifting $I \otimes V$ acting on the second factor of `EuclideanSpace ℂ (α × β)`. -/
noncomputable def unitaryOnSecond {α β : Type*} [Fintype α] [Fintype β]
    (V : EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β) :
    EuclideanSpace ℂ (α × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × β) where
  toFun v := WithLp.toLp 2 (fun q ↦ (V (WithLp.toLp 2 (fun b ↦ v.ofLp (q.1, b)))).ofLp q.2)
  invFun v := WithLp.toLp 2 (fun q ↦ (V.symm (WithLp.toLp 2 (fun b ↦ v.ofLp (q.1, b)))).ofLp q.2)
  map_add' u v := by
    ext ⟨a, b⟩
    change (V (WithLp.toLp 2 (fun b' ↦ u.ofLp (a, b')) +
      WithLp.toLp 2 (fun b' ↦ v.ofLp (a, b')))).ofLp b = _
    rw [map_add]
    rfl
  map_smul' c v := by
    ext ⟨a, b⟩
    change (V (c • WithLp.toLp 2 (fun b' ↦ v.ofLp (a, b')))).ofLp b = _
    rw [map_smul]
    rfl
  left_inv v := by
    ext ⟨a, b⟩
    simp
  right_inv v := by
    ext ⟨a, b⟩
    simp
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have h := EuclideanSpace.norm_sq_eq (V (WithLp.toLp 2 (fun b ↦ v.ofLp (a, b))))
    rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq] at h
    exact h.symm

/-- Definitional equality for `Papers.arxiv_1907_07367.unitaryOnSecond`. -/
lemma unitaryOnSecond_def {α β : Type*} [Fintype α] [Fintype β]
    (V : EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β)
    (v : EuclideanSpace ℂ (α × β)) :
    unitaryOnSecond V v =
      WithLp.toLp 2 (fun q ↦ (V (WithLp.toLp 2 (fun b ↦ v.ofLp (q.1, b)))).ofLp q.2) := by
  rfl

/-- Coordinate evaluation of `Papers.arxiv_1907_07367.unitaryOnSecond`. -/
@[simp, grind =]
lemma unitaryOnSecond_apply {α β : Type*} [Fintype α] [Fintype β]
    (V : EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β)
    (v : EuclideanSpace ℂ (α × β)) (q : α × β) :
    (unitaryOnSecond V v).ofLp q =
      (V (WithLp.toLp 2 (fun b ↦ v.ofLp (q.1, b)))).ofLp q.2 := by
  rfl

/-- Inverse of `Papers.arxiv_1907_07367.unitaryOnSecond` lifts `V.symm`. -/
@[simp, grind =]
lemma unitaryOnSecond_symm {α β : Type*} [Fintype α] [Fintype β]
    (V : EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β) :
    (unitaryOnSecond (α := α) V).symm = unitaryOnSecond V.symm := by
  rfl

lemma unitaryOnSecond_tensorProd {α β : Type*} [Fintype α] [Fintype β]
    (V : EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β)
    (u : EuclideanSpace ℂ α) (v : EuclideanSpace ℂ β) :
    unitaryOnSecond V (tensorProd u v) = tensorProd u (V v) := by
  ext ⟨a, b⟩
  have hslice : WithLp.toLp 2 (fun b' ↦ (tensorProd u v).ofLp (a, b')) = u.ofLp a • v := by
    ext b'
    simp
  rw [unitaryOnSecond_apply, hslice, map_smul, PiLp.smul_apply, smul_eq_mul, tensorProd_apply]

/-- The $n$-qudit discrete QFT acting on the first register of `(Fin n → ZMod p) × Y`. -/
noncomputable def qftZModOnFirst (p n : ℕ) [Fact p.Prime] (Y : Type*) [Fintype Y] :
    EuclideanSpace ℂ ((Fin n → ZMod p) × Y) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin n → ZMod p) × Y) :=
  unitaryOnFirst (qftZMod p n)

/-- Definitional equality for `Papers.arxiv_1907_07367.qftZModOnFirst`. -/
lemma qftZModOnFirst_def (p n : ℕ) [Fact p.Prime] (Y : Type*) [Fintype Y] :
    qftZModOnFirst p n Y = unitaryOnFirst (qftZMod p n) := by
  rfl

/-- The $1$-qudit discrete QFT acting on the second register of `(Fin n → ZMod p) × ZMod p`. -/
noncomputable def qftZModOneOnSecond (p n : ℕ) [Fact p.Prime] :
    EuclideanSpace ℂ ((Fin n → ZMod p) × ZMod p) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin n → ZMod p) × ZMod p) :=
  unitaryOnSecond (qftZModOne p)

/-- Definitional equality for `Papers.arxiv_1907_07367.qftZModOneOnSecond`. -/
lemma qftZModOneOnSecond_def (p n : ℕ) [Fact p.Prime] :
    qftZModOneOnSecond p n = unitaryOnSecond (qftZModOne p) := by
  rfl

/-- Product state splitting registers 1–2 from register 3 in `α × β × γ`. -/
noncomputable def prodSplit12 {α β γ : Type*}
    (z : EuclideanSpace ℂ (α × β)) (w : EuclideanSpace ℂ γ) :
    EuclideanSpace ℂ (α × β × γ) :=
  WithLp.toLp 2 (fun q ↦ z.ofLp (q.1, q.2.1) * w.ofLp q.2.2)

lemma prodSplit12_tensorProd {α β γ : Type*}
    (u : EuclideanSpace ℂ α) (v : EuclideanSpace ℂ β) (w : EuclideanSpace ℂ γ) :
    prodSplit12 (tensorProd u v) w = tensorProd u (tensorProd v w) := by
  ext ⟨a, b, c⟩
  simp [prodSplit12, mul_assoc]

lemma prodSplit12_single {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (a : α) (b : β) (c : γ) :
    prodSplit12 (EuclideanSpace.single (a, b) (1 : ℂ)) (EuclideanSpace.single c (1 : ℂ)) =
      EuclideanSpace.single (a, b, c) (1 : ℂ) := by
  rw [← one_mul (1 : ℂ), ← tensorProd_single, prodSplit12_tensorProd, tensorProd_single,
    tensorProd_single]
  simp

lemma smul_prodSplit12 {α β γ : Type*} (c : ℂ)
    (z : EuclideanSpace ℂ (α × β)) (w : EuclideanSpace ℂ γ) :
    c • prodSplit12 z w = prodSplit12 (c • z) w := by
  ext ⟨a, b, d⟩
  simp [prodSplit12, mul_assoc]

lemma sum_prodSplit12 {α β γ ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℂ (α × β)) (w : EuclideanSpace ℂ γ) :
    prodSplit12 (∑ i ∈ s, f i) w = ∑ i ∈ s, prodSplit12 (f i) w := by
  ext ⟨a, b, d⟩
  simp [prodSplit12, Finset.sum_mul]

/-- Product state splitting registers 1 and 3 from register 2 in `α × β × γ`. -/
noncomputable def prodSplit13 {α β γ : Type*}
    (z : EuclideanSpace ℂ (α × γ)) (v : EuclideanSpace ℂ β) :
    EuclideanSpace ℂ (α × β × γ) :=
  WithLp.toLp 2 (fun q ↦ z.ofLp (q.1, q.2.2) * v.ofLp q.2.1)

lemma prodSplit13_tensorProd {α β γ : Type*}
    (u : EuclideanSpace ℂ α) (v : EuclideanSpace ℂ β) (w : EuclideanSpace ℂ γ) :
    prodSplit13 (tensorProd u w) v = tensorProd u (tensorProd v w) := by
  ext ⟨a, b, c⟩
  simp only [prodSplit13, tensorProd_apply, WithLp.ofLp_toLp]
  ring

/-- Unitary lifting a two-register operator on `α × β` to the first two registers of `α × β × γ`. -/
noncomputable def liftReg12 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (U : EuclideanSpace ℂ (α × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × β)) :
    EuclideanSpace ℂ (α × β × γ) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × β × γ) :=
  ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodAssoc α β γ).symm).trans
    (unitaryOnFirst U)).trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodAssoc α β γ))

lemma liftReg12_symm {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (U : EuclideanSpace ℂ (α × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × β)) :
    (liftReg12 (γ := γ) U).symm = liftReg12 U.symm := by
  ext v q
  simp [liftReg12, LinearIsometryEquiv.symm_trans]

lemma liftReg12_trans {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (U V : EuclideanSpace ℂ (α × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × β)) :
    (liftReg12 (γ := γ) U).trans (liftReg12 V) = liftReg12 (U.trans V) := by
  ext v q
  simp [liftReg12, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
    unitaryOnFirst_apply]

lemma liftReg12_prodSplit12 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (U : EuclideanSpace ℂ (α × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × β))
    (z : EuclideanSpace ℂ (α × β)) (w : EuclideanSpace ℂ γ) :
    liftReg12 U (prodSplit12 z w) = prodSplit12 (U z) w := by
  have heq : LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodAssoc α β γ).symm
      (prodSplit12 z w) = tensorProd z w := by
    ext ⟨⟨a, b⟩, c⟩
    simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, prodSplit12]
  rw [liftReg12, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, heq,
    unitaryOnFirst_tensorProd]
  ext ⟨a, b, c⟩
  simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, prodSplit12]

/-- Coordinate equivalence regrouping `α × β × γ` as `(α × γ) × β`. -/
def reg13Equiv (α β γ : Type*) : (α × β × γ) ≃ ((α × γ) × β) where
  toFun q := ((q.1, q.2.2), q.2.1)
  invFun q := (q.1.1, q.2, q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Unitary lifting a two-register operator on `α × γ` to registers `1` and `3` of `α × β × γ`. -/
noncomputable def liftReg13 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (U : EuclideanSpace ℂ (α × γ) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × γ)) :
    EuclideanSpace ℂ (α × β × γ) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × β × γ) :=
  ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (reg13Equiv α β γ)).trans
    (unitaryOnFirst U)).trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (reg13Equiv α β γ).symm)

lemma liftReg13_symm {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (U : EuclideanSpace ℂ (α × γ) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × γ)) :
    (liftReg13 (β := β) U).symm = liftReg13 U.symm := by
  ext v q
  simp [liftReg13, LinearIsometryEquiv.symm_trans]

lemma liftReg13_prodSplit13 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (U : EuclideanSpace ℂ (α × γ) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × γ))
    (z : EuclideanSpace ℂ (α × γ)) (v : EuclideanSpace ℂ β) :
    liftReg13 U (prodSplit13 z v) = prodSplit13 (U z) v := by
  have heq : LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (reg13Equiv α β γ)
      (prodSplit13 z v) = tensorProd z v := by
    ext ⟨⟨a, c⟩, b⟩
    simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, reg13Equiv,
      prodSplit13]
  rw [liftReg13, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, heq,
    unitaryOnFirst_tensorProd]
  ext ⟨a, b, c⟩
  simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, reg13Equiv,
    prodSplit13]

/-- Isolating coordinate `i` of the ancilla register alongside the primary register. -/
def splitFirstAndCoord {p n m : ℕ} (i : Fin m) :
    ((Fin n → ZMod p) × (Fin m → ZMod p)) ≃
      (((Fin n → ZMod p) × ZMod p) × ({r : Fin m // r ≠ i} → ZMod p)) where
  toFun q := ((q.1, q.2 i), fun r ↦ q.2 r.1)
  invFun q := (q.1.1, fun r ↦ if hr : r = i then q.1.2 else q.2 ⟨r, hr⟩)
  left_inv q := by
    ext r
    · rfl
    · dsimp only
      split_ifs with h
      · subst h; rfl
      · rfl
  right_inv q := by
    ext r
    · rfl
    · simp
    · simp [r.2]

/-- Lifting a 2-register operator on `(Fin n → ZMod p) × ZMod p` to act on the primary register
and coordinate `i` of the `m`-qudit ancilla register. -/
noncomputable def liftShrinkStep {p n m : ℕ} [Fact p.Prime] (i : Fin m)
    (U : EuclideanSpace ℂ ((Fin n → ZMod p) × ZMod p) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin n → ZMod p) × ZMod p)) :
    EuclideanSpace ℂ ((Fin n → ZMod p) × (Fin m → ZMod p)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin n → ZMod p) × (Fin m → ZMod p)) :=
  ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (splitFirstAndCoord i)).trans
    (unitaryOnFirst U)).trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (splitFirstAndCoord i).symm)

lemma liftShrinkStep_tensorProd_prodVec {p n m : ℕ} [Fact p.Prime] (i : Fin m)
    (U : EuclideanSpace ℂ ((Fin n → ZMod p) × ZMod p) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin n → ZMod p) × ZMod p))
    (u u' : EuclideanSpace ℂ (Fin n → ZMod p))
    (w : Fin m → EuclideanSpace ℂ (ZMod p)) (w' : EuclideanSpace ℂ (ZMod p))
    (hU : U (tensorProd u (w i)) = tensorProd u' w') :
    liftShrinkStep i U (tensorProd u (prodVec w)) =
      tensorProd u' (prodVec (Function.update w i w')) := by
  classical
  ext ⟨x, s⟩
  let e := splitFirstAndCoord (p := p) (n := n) i
  have hL : (liftShrinkStep i U (tensorProd u (prodVec w))).ofLp (x, s) =
      (U (WithLp.toLp 2 (fun q : (Fin n → ZMod p) × ZMod p ↦
        u.ofLp q.1 * ((w i).ofLp q.2 *
          ∏ r ∈ Finset.univ.erase i, (w r).ofLp (s r))))).ofLp (x, s i) := by
    simp only [liftShrinkStep, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
      Equiv.symm_symm, unitaryOnFirst_apply]
    have hfst : (e (x, s)).1 = (x, s i) := rfl
    rw [hfst]
    have harg :
        WithLp.toLp 2 (fun a : (Fin n → ZMod p) × ZMod p ↦
          (tensorProd u (prodVec w)).ofLp (e.symm (a, (e (x, s)).2))) =
        WithLp.toLp 2 (fun q : (Fin n → ZMod p) × ZMod p ↦
          u.ofLp q.1 * ((w i).ofLp q.2 *
            ∏ r ∈ Finset.univ.erase i, (w r).ofLp (s r))) := by
      ext ⟨a, z⟩
      simp only [e, splitFirstAndCoord, Equiv.coe_fn_symm_mk, tensorProd_apply, prodVec_apply]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceDIte]
      congr 2
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hrne : r ≠ i := (Finset.mem_erase.mp hr).1
      simp only [hrne, ↓reduceDIte]
      rfl
    rw [harg]
  have hslice :
      WithLp.toLp 2 (fun q : (Fin n → ZMod p) × ZMod p ↦
        u.ofLp q.1 * ((w i).ofLp q.2 * ∏ r ∈ Finset.univ.erase i, (w r).ofLp (s r))) =
        (∏ r ∈ Finset.univ.erase i, (w r).ofLp (s r)) • tensorProd u (w i) := by
    ext ⟨a, z⟩
    simp only [PiLp.smul_apply, smul_eq_mul, tensorProd_apply]
    ring
  rw [hL, hslice, map_smul, hU, PiLp.smul_apply, smul_eq_mul, tensorProd_apply, tensorProd_apply,
    prodVec_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    Function.update_self]
  have hrest :
      ∏ r ∈ Finset.univ.erase i, (Function.update w i w' r).ofLp (s r) =
        ∏ r ∈ Finset.univ.erase i, (w r).ofLp (s r) := by
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hr).1]
  rw [hrest]
  ring

end TensorAndLifting

section OracleTransversalAndPhaseStates

variable {p n : ℕ} [Fact p.Prime]

/-- Quantum query oracle $O_f : |g\rangle|y\rangle \mapsto |g\rangle|y + f(g)\rangle$ as a
unitary operator on `EuclideanSpace ℂ ((Fin n → ZMod p) × Y)`. -/
noncomputable def oracleUnitary {Y : Type*} [AddCommGroup Y] [Fintype Y]
    (f : (Fin n → ZMod p) → Y) :
    EuclideanSpace ℂ ((Fin n → ZMod p) × Y) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin n → ZMod p) × Y) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    { toFun := fun q ↦ (q.1, q.2 + f q.1)
      invFun := fun q ↦ (q.1, q.2 - f q.1)
      left_inv := fun q ↦ by simp
      right_inv := fun q ↦ by simp }

/-- Definitional equality for `Papers.arxiv_1907_07367.oracleUnitary`. -/
lemma oracleUnitary_def {Y : Type*} [AddCommGroup Y] [Fintype Y]
    (f : (Fin n → ZMod p) → Y) :
    oracleUnitary f =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        { toFun := fun q ↦ (q.1, q.2 + f q.1)
          invFun := fun q ↦ (q.1, q.2 - f q.1)
          left_inv := fun q ↦ by simp
          right_inv := fun q ↦ by simp } := by
  rfl

/-- Coordinate action of `Papers.arxiv_1907_07367.oracleUnitary`. -/
@[simp, grind =]
lemma oracleUnitary_apply {Y : Type*} [AddCommGroup Y] [Fintype Y]
    (f : (Fin n → ZMod p) → Y)
    (v : EuclideanSpace ℂ ((Fin n → ZMod p) × Y))
    (g : Fin n → ZMod p) (y : Y) :
    (oracleUnitary f v).ofLp (g, y) = v.ofLp (g, y - f g) := by
  simp [oracleUnitary_def, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

/-- Coordinate action of the inverse oracle `(oracleUnitary f).symm`. -/
@[simp, grind =]
lemma oracleUnitary_symm_apply {Y : Type*} [AddCommGroup Y] [Fintype Y]
    (f : (Fin n → ZMod p) → Y)
    (v : EuclideanSpace ℂ ((Fin n → ZMod p) × Y))
    (g : Fin n → ZMod p) (y : Y) :
    ((oracleUnitary f).symm v).ofLp (g, y) = v.ofLp (g, y + f g) := by
  simp [oracleUnitary_def, LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

/-- Computational-basis action of `Papers.arxiv_1907_07367.oracleUnitary`. -/
@[simp, grind =]
lemma oracleUnitary_single {Y : Type*} [AddCommGroup Y] [Fintype Y] [DecidableEq Y]
    (f : (Fin n → ZMod p) → Y) (g : Fin n → ZMod p) (y : Y) (c : ℂ) :
    oracleUnitary f (EuclideanSpace.single (g, y) c) =
      EuclideanSpace.single (g, y + f g) c := by
  rw [oracleUnitary_def]
  exact EuclideanSpace.piLpCongrLeft_single _ (g, y) c

/-- Computational-basis action of `(oracleUnitary f).symm`. -/
@[simp, grind =]
lemma oracleUnitary_symm_single {Y : Type*} [AddCommGroup Y] [Fintype Y] [DecidableEq Y]
    (f : (Fin n → ZMod p) → Y) (g : Fin n → ZMod p) (y : Y) (c : ℂ) :
    (oracleUnitary f).symm (EuclideanSpace.single (g, y) c) =
      EuclideanSpace.single (g, y - f g) c := by
  rw [oracleUnitary_def, LinearIsometryEquiv.piLpCongrLeft_symm]
  exact EuclideanSpace.piLpCongrLeft_single _ (g, y) c

/-- When $Y$ has exponent dividing $2$ (i.e., $y + y = 0$ for all $y \in Y$), the oracle unitary
$O_f$ is self-inverse: $O_f^2 = I$. -/
theorem oracleUnitary_sq_eq_refl_of_two_smul_eq_zero {Y : Type*} [AddCommGroup Y] [Fintype Y]
    (hY : ∀ y : Y, y + y = 0) (f : (Fin n → ZMod p) → Y) :
    (oracleUnitary f).trans (oracleUnitary f) =
      LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ ((Fin n → ZMod p) × Y)) := by
  ext v ⟨g, y⟩
  simp only [LinearIsometryEquiv.trans_apply, oracleUnitary_apply,
    LinearIsometryEquiv.coe_refl, id_eq]
  have hy : y - f g - f g = y := by
    have hneg : -(f g) = f g := (eq_neg_of_add_eq_zero_right (hY (f g))).symm
    rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, hneg, hY (f g), add_zero]
  rw [hy]

/-- Unitary operator negating the second register:
$|g\rangle|y\rangle \mapsto |g\rangle|-y\rangle$. -/
noncomputable def negSecondRegUnitary {Y : Type*} [AddCommGroup Y] [Fintype Y] :
    EuclideanSpace ℂ ((Fin n → ZMod p) × Y) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin n → ZMod p) × Y) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    ({ toFun := fun q : (Fin n → ZMod p) × Y ↦ (q.1, -q.2)
       invFun := fun q : (Fin n → ZMod p) × Y ↦ (q.1, -q.2)
       left_inv := fun q ↦ by simp
       right_inv := fun q ↦ by simp } :
      ((Fin n → ZMod p) × Y) ≃ ((Fin n → ZMod p) × Y))

/-- Definitional equality for `Papers.arxiv_1907_07367.negSecondRegUnitary`. -/
lemma negSecondRegUnitary_def {Y : Type*} [AddCommGroup Y] [Fintype Y] :
    (negSecondRegUnitary :
      EuclideanSpace ℂ ((Fin n → ZMod p) × Y) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ ((Fin n → ZMod p) × Y)) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        ({ toFun := fun q : (Fin n → ZMod p) × Y ↦ (q.1, -q.2)
           invFun := fun q : (Fin n → ZMod p) × Y ↦ (q.1, -q.2)
           left_inv := fun q ↦ by simp
           right_inv := fun q ↦ by simp } :
          ((Fin n → ZMod p) × Y) ≃ ((Fin n → ZMod p) × Y)) := by
  rfl

/-- Coordinate evaluation of `Papers.arxiv_1907_07367.negSecondRegUnitary`. -/
@[simp, grind =]
lemma negSecondRegUnitary_apply {Y : Type*} [AddCommGroup Y] [Fintype Y]
    (v : EuclideanSpace ℂ ((Fin n → ZMod p) × Y))
    (g : Fin n → ZMod p) (y : Y) :
    ((negSecondRegUnitary :
        EuclideanSpace ℂ ((Fin n → ZMod p) × Y) ≃ₗᵢ[ℂ]
          EuclideanSpace ℂ ((Fin n → ZMod p) × Y)) v).ofLp (g, y) =
      v.ofLp (g, -y) := by
  simp [negSecondRegUnitary_def]

/-- Conjugating $O_f$ by second-register negation yields $O_f^{-1}$ on any finite additive group
`Y`, implementing $O_f^{-1}$ with a single query to $O_f$. -/
theorem negSecondReg_conj_oracleUnitary {Y : Type*} [AddCommGroup Y] [Fintype Y]
    (f : (Fin n → ZMod p) → Y) :
    negSecondRegUnitary.trans ((oracleUnitary f).trans negSecondRegUnitary) =
      (oracleUnitary f).symm := by
  ext v ⟨g, y⟩
  simp only [LinearIsometryEquiv.trans_apply, negSecondRegUnitary_apply, oracleUnitary_apply,
    oracleUnitary_symm_apply]
  have hy : -((-y) - f g) = y + f g := by abel
  rw [hy]

/-- A finite subset $T_0 \subseteq \mathbb{F}_p^n$ is a transversal of a subspace $S$ if every
coset of $S$ contains a unique representative in $T_0$. -/
@[expose] def IsTransversal (S : Submodule (ZMod p) (Fin n → ZMod p))
    (T₀ : Finset (Fin n → ZMod p)) : Prop :=
  ∀ x : Fin n → ZMod p, ∃! t ∈ T₀, x - t ∈ S

/-- Definitional equality for `Papers.arxiv_1907_07367.IsTransversal`. -/
lemma isTransversal_def (S : Submodule (ZMod p) (Fin n → ZMod p))
    (T₀ : Finset (Fin n → ZMod p)) :
    IsTransversal S T₀ = ∀ x : Fin n → ZMod p, ∃! t ∈ T₀, x - t ∈ S :=
  rfl

/-- Unfolding characterization of `Papers.arxiv_1907_07367.IsTransversal`. -/
lemma isTransversal_iff {S : Submodule (ZMod p) (Fin n → ZMod p)}
    {T₀ : Finset (Fin n → ZMod p)} :
    IsTransversal S T₀ ↔ ∀ x : Fin n → ZMod p, ∃! t ∈ T₀, x - t ∈ S :=
  Iff.rfl

/-- Every subspace $S \le \mathbb{F}_p^n$ admits a finite coset transversal. -/
theorem exists_isTransversal (S : Submodule (ZMod p) (Fin n → ZMod p)) :
    ∃ T₀ : Finset (Fin n → ZMod p), IsTransversal S T₀ := by
  classical
  let T₀ : Finset (Fin n → ZMod p) :=
    Finset.univ.image (fun q : (Fin n → ZMod p) ⧸ S ↦ Quotient.out q)
  refine ⟨T₀, fun x ↦ ?_⟩
  let q : (Fin n → ZMod p) ⧸ S := Submodule.Quotient.mk x
  refine ⟨Quotient.out q, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ q), ?_⟩, ?_⟩
  · rw [← Submodule.Quotient.eq S]
    exact (Quotient.out_eq q).symm
  · rintro t ⟨ht, hxt⟩
    obtain ⟨q', _, rfl⟩ := Finset.mem_image.mp ht
    have hmk : (Submodule.Quotient.mk (Quotient.out q') : (Fin n → ZMod p) ⧸ S) = q :=
      (Submodule.Quotient.eq S).mpr (by simpa [sub_eq_add_neg] using S.neg_mem hxt)
    have hq' : (Submodule.Quotient.mk (Quotient.out q') : (Fin n → ZMod p) ⧸ S) = q' :=
      Quotient.out_eq q'
    rw [hq'] at hmk
    subst hmk
    rfl

/-- Any transversal $T_0$ of $S \le \mathbb{F}_p^n$ has cardinality
$p^{n - \dim_{\mathbb{F}_p} S}$. -/
theorem card_of_isTransversal {S : Submodule (ZMod p) (Fin n → ZMod p)}
    {T₀ : Finset (Fin n → ZMod p)} (hT : IsTransversal S T₀) :
    T₀.card = p ^ (n - Module.finrank (ZMod p) S) := by
  rw [← card_quotient_eq S]
  refine Finset.card_bij (fun t _ ↦ Submodule.Quotient.mk t)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · intro t₁ ht₁ t₂ ht₂ heq
    have hsub : t₁ - t₂ ∈ S := (Submodule.Quotient.eq S).mp heq
    obtain ⟨t, _, huniq⟩ := hT t₁
    have h1 := huniq t₁ ⟨ht₁, by simp⟩
    have h2 := huniq t₂ ⟨ht₂, hsub⟩
    exact h1.trans h2.symm
  · intro q _
    induction q using Quotient.inductionOn with
    | h x =>
      obtain ⟨t, ⟨ht, hxt⟩, _⟩ := hT x
      refine ⟨t, ht, (Submodule.Quotient.eq S).mpr ?_⟩
      simpa using S.neg_mem hxt

lemma IsTransversal.nonempty {S : Submodule (ZMod p) (Fin n → ZMod p)}
    {T₀ : Finset (Fin n → ZMod p)} (hT : IsTransversal S T₀) :
    T₀.Nonempty := by
  obtain ⟨t, ⟨ht, _⟩, _⟩ := hT 0
  exact ⟨t, ht⟩

lemma IsTransversal.card_pos {S : Submodule (ZMod p) (Fin n → ZMod p)}
    {T₀ : Finset (Fin n → ZMod p)} (hT : IsTransversal S T₀) :
    0 < T₀.card :=
  Finset.card_pos.mpr hT.nonempty

lemma IsTransversal.injOn_of_isGSPFunction {k : ℕ} {Y : Type*}
    {S : Submodule (ZMod p) (Fin n → ZMod p)} {f : (Fin n → ZMod p) → Y}
    (hf : IsGSPFunction p n k S f) {T₀ : Finset (Fin n → ZMod p)}
    (hT : IsTransversal S T₀) :
    Set.InjOn f (T₀ : Set (Fin n → ZMod p)) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have hsub : t₁ - t₂ ∈ S := (hf.eq_iff t₁ t₂).mp heq
  obtain ⟨_, _, huniq⟩ := hT t₁
  exact (huniq t₁ ⟨ht₁, by simp⟩).trans (huniq t₂ ⟨ht₂, hsub⟩).symm

private lemma IsTransversal.sum_eq_sum_coset {S : Submodule (ZMod p) (Fin n → ZMod p)}
    [Fintype S] {T₀ : Finset (Fin n → ZMod p)} (hT : IsTransversal S T₀)
    {M : Type*} [AddCommMonoid M] (φ : (Fin n → ZMod p) → M) :
    ∑ g : Fin n → ZMod p, φ g = ∑ t ∈ T₀, ∑ s : S, φ (t + s.1) := by
  rw [← Finset.sum_coe_sort T₀]
  have hprod : (∑ t : T₀, ∑ s : S, φ (t.1 + s.1)) =
      ∑ q : ↥T₀ × ↥S, φ (q.1.1 + q.2.1) :=
    (Fintype.sum_prod_type (fun q : ↥T₀ × ↥S ↦ φ (q.1.1 + q.2.1))).symm
  rw [hprod]
  refine (Fintype.sum_equiv
    ({ toFun := fun q : ↥T₀ × ↥S ↦ q.1.1 + q.2.1
       invFun := fun g ↦
         let t := Classical.choose (hT g)
         ⟨⟨t, (Classical.choose_spec (hT g)).1.1⟩,
           ⟨g - t, (Classical.choose_spec (hT g)).1.2⟩⟩
       left_inv := fun ⟨⟨t, ht⟩, ⟨s, hs⟩⟩ ↦ by
         have hspec := Classical.choose_spec (hT (t + s))
         have hteq : t = Classical.choose (hT (t + s)) :=
           hspec.2 t ⟨ht, by simpa using hs⟩
         exact Prod.ext (Subtype.ext hteq.symm) (Subtype.ext (by dsimp only; rw [← hteq]; simp))
       right_inv := fun g ↦ by
         dsimp only
         abel } : (↥T₀ × ↥S) ≃ (Fin n → ZMod p))
    (fun q ↦ φ (q.1.1 + q.2.1)) φ fun _ ↦ rfl).symm

/-- Normalized subgroup phase state
$|\phi_g H\rangle = |H|^{-1/2} \sum_{h \in H} \chi_p(g \cdot h)\,|h\rangle$ on
`EuclideanSpace ℂ (Fin n → ZMod p)`. -/
noncomputable def phaseSubgroupState (g : Fin n → ZMod p)
    (H : Submodule (ZMod p) (Fin n → ZMod p)) :
    EuclideanSpace ℂ (Fin n → ZMod p) := by
  classical
  exact WithLp.toLp 2 (fun h ↦
    if h ∈ H then
      (Real.sqrt (Nat.card H : ℝ) : ℂ)⁻¹ *
        zmodChar p (zmodDot g h)
    else 0)

/-- Definitional equality for `Papers.arxiv_1907_07367.phaseSubgroupState`. -/
lemma phaseSubgroupState_def (g : Fin n → ZMod p)
    (H : Submodule (ZMod p) (Fin n → ZMod p)) :
    phaseSubgroupState g H = by
      classical
      exact WithLp.toLp 2 (fun h ↦
        if h ∈ H then
          (Real.sqrt (Nat.card H : ℝ) : ℂ)⁻¹ *
            zmodChar p (zmodDot g h)
        else 0) := by
  rfl

/-- Coordinate evaluation of `Papers.arxiv_1907_07367.phaseSubgroupState` inside `H`. -/
@[simp, grind =]
lemma phaseSubgroupState_apply_mem (g : Fin n → ZMod p)
    {H : Submodule (ZMod p) (Fin n → ZMod p)} {h : Fin n → ZMod p} (hh : h ∈ H) :
    (phaseSubgroupState g H).ofLp h =
      (Real.sqrt (Nat.card H : ℝ) : ℂ)⁻¹ *
        zmodChar p (zmodDot g h) := by
  classical
  simp [phaseSubgroupState_def, hh]

/-- Coordinate evaluation of `Papers.arxiv_1907_07367.phaseSubgroupState` outside `H`. -/
@[simp, grind =]
lemma phaseSubgroupState_apply_notMem (g : Fin n → ZMod p)
    {H : Submodule (ZMod p) (Fin n → ZMod p)} {h : Fin n → ZMod p} (hh : h ∉ H) :
    (phaseSubgroupState g H).ofLp h = 0 := by
  classical
  simp [phaseSubgroupState_def, hh]

/-- Coordinate evaluation of `Papers.arxiv_1907_07367.phaseSubgroupState` using
`Fintype.card H`. -/
lemma phaseSubgroupState_apply (g : Fin n → ZMod p)
    (H : Submodule (ZMod p) (Fin n → ZMod p)) [Fintype H]
    (h : Fin n → ZMod p) [Decidable (h ∈ H)] :
    (phaseSubgroupState g H).ofLp h =
      if h ∈ H then
        (Real.sqrt (Fintype.card H : ℝ) : ℂ)⁻¹ *
          zmodChar p (zmodDot g h)
      else 0 := by
  rw [← Nat.card_eq_fintype_card]
  split_ifs with hh
  · exact phaseSubgroupState_apply_mem g hh
  · exact phaseSubgroupState_apply_notMem g hh

/-- Every subgroup phase state $|\phi_g H\rangle$ has unit Euclidean norm. -/
theorem norm_phaseSubgroupState (g : Fin n → ZMod p)
    (H : Submodule (ZMod p) (Fin n → ZMod p)) :
    ‖phaseSubgroupState g H‖ = 1 := by
  classical
  have _ : Fintype H := Fintype.ofFinite H
  have hcard_pos : (0 : ℝ) < (Nat.card H : ℝ) := by
    rw [natCard_submodule]
    exact_mod_cast Nat.pow_pos (Fact.out : p.Prime).pos
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  have hterm : ∀ h : Fin n → ZMod p,
      ‖(phaseSubgroupState g H).ofLp h‖ ^ 2 =
        if h ∈ H then (Nat.card H : ℝ)⁻¹ else 0 := fun h ↦ by
    by_cases hh : h ∈ H
    · simp only [hh, ↓reduceIte, phaseSubgroupState_apply_mem g hh, norm_mul, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        norm_zmodChar, mul_one, inv_pow,
        Real.sq_sqrt (le_of_lt hcard_pos)]
    · simp [hh]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcnt : (Finset.univ.filter (fun h : Fin n → ZMod p ↦ h ∈ H)).card = Nat.card H := by
    rw [Nat.card_eq_fintype_card]
    symm
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun h _ ↦ h.1)
      (fun h _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun h hh ↦ ⟨⟨h, (Finset.mem_filter.mp hh).2⟩, Finset.mem_univ _, rfl⟩)
  rw [hcnt, mul_inv_cancel₀ (ne_of_gt hcard_pos)]

end OracleTransversalAndPhaseStates

section SimonSubroutine

variable {p n : ℕ} [Fact p.Prime]

/-- Simon subroutine: applies $F_G^{-1}$ on the first register, one query to $O_f$, and $F_G$ on
the first register. -/
noncomputable def simonSubroutine {Y : Type*} [AddCommGroup Y] [Fintype Y]
    (f : (Fin n → ZMod p) → Y) :
    EuclideanSpace ℂ ((Fin n → ZMod p) × Y) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin n → ZMod p) × Y) :=
  (qftZModOnFirst p n Y).symm.trans ((oracleUnitary f).trans (qftZModOnFirst p n Y))

/-- Definitional equality for `Papers.arxiv_1907_07367.simonSubroutine`. -/
lemma simonSubroutine_def {Y : Type*} [AddCommGroup Y] [Fintype Y]
    (f : (Fin n → ZMod p) → Y) :
    simonSubroutine f =
      (qftZModOnFirst p n Y).symm.trans ((oracleUnitary f).trans (qftZModOnFirst p n Y)) := by
  rfl

lemma simonSubroutine_symm_eq {Y : Type*} [AddCommGroup Y] [Fintype Y]
    (f : (Fin n → ZMod p) → Y) :
    (simonSubroutine f).symm =
      (qftZModOnFirst p n Y).symm.trans
        ((negSecondRegUnitary.trans ((oracleUnitary f).trans negSecondRegUnitary)).trans
          (qftZModOnFirst p n Y)) := by
  rw [simonSubroutine_def, negSecondReg_conj_oracleUnitary, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.trans_assoc]

/-- Exact output amplitude of `Papers.arxiv_1907_07367.simonSubroutine` on
$|0^n\rangle|0\rangle$ under the $\mathsf{GSP}(p, n, k)$ promise with transversal $T_0$. -/
theorem simonSubroutine_apply_zero {k : ℕ} {Y : Type*} [AddCommGroup Y] [Fintype Y]
    [DecidableEq Y] {S : Submodule (ZMod p) (Fin n → ZMod p)} {f : (Fin n → ZMod p) → Y}
    (hf : IsGSPFunction p n k S f) {T₀ : Finset (Fin n → ZMod p)}
    (hT : IsTransversal S T₀) (h : Fin n → ZMod p) (y : Y) :
    (simonSubroutine f (EuclideanSpace.single (0, 0) 1)).ofLp (h, y) =
      (Real.sqrt (T₀.card : ℝ) : ℂ)⁻¹ *
        ∑ t ∈ T₀, if f t = y then
          (phaseSubgroupState t (zmodOrtho S)).ofLp h
        else 0 := by
  classical
  have _ : Fintype S := Fintype.ofFinite S
  have hp_pow_pos : (0 : ℝ) < ((p ^ n : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_pos (Fact.out : p.Prime).pos
  have hsqrt_pn_sq :
      ((Real.sqrt ((p ^ n : ℕ) : ℝ) : ℂ)⁻¹) * ((Real.sqrt ((p ^ n : ℕ) : ℝ) : ℂ)⁻¹) =
        ((p ^ n : ℕ) : ℂ)⁻¹ := by
    have hr : (Real.sqrt ((p ^ n : ℕ) : ℝ))⁻¹ * (Real.sqrt ((p ^ n : ℕ) : ℝ))⁻¹ =
        ((p ^ n : ℕ) : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hp_pow_pos)]
    simpa [Complex.ofReal_inv] using congrArg ((↑) : ℝ → ℂ) hr
  have hstep1 :
      ((qftZModOnFirst p n Y).symm (EuclideanSpace.single (0, 0) 1)) =
        tensorProd ((qftZMod p n).symm (EuclideanSpace.single 0 1))
          (EuclideanSpace.single 0 1) := by
    rw [← one_mul (1 : ℂ), ← tensorProd_single, qftZModOnFirst_def, unitaryOnFirst_symm,
      unitaryOnFirst_tensorProd, one_mul]
  have hstep2 :
      ∀ g y', (oracleUnitary f
          ((qftZModOnFirst p n Y).symm (EuclideanSpace.single (0, 0) 1))).ofLp (g, y') =
        if f g = y' then ((Real.sqrt ((p ^ n : ℕ) : ℝ) : ℂ)⁻¹) else 0 := fun g y' ↦ by
    rw [oracleUnitary_apply, hstep1, tensorProd_apply, qftZMod_symm_single_zero]
    by_cases hfg : f g = y'
    · subst hfg
      simp [EuclideanSpace.single]
    · have hne : y' - f g ≠ 0 := sub_ne_zero.mpr (Ne.symm hfg)
      simp [hfg, EuclideanSpace.single, hne]
  have hstep3 :
      (simonSubroutine f (EuclideanSpace.single (0, 0) 1)).ofLp (h, y) =
        ((p ^ n : ℕ) : ℂ)⁻¹ *
          ∑ g : Fin n → ZMod p, if f g = y then
            zmodChar p (zmodDot h g)
          else 0 := by
    rw [simonSubroutine_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply]
    nth_rw 1 [qftZModOnFirst_def]
    rw [unitaryOnFirst_apply, qftZMod_apply]
    simp only [hstep2]
    have hmul : ∀ g : Fin n → ZMod p,
        zmodChar p (zmodDot h g) *
            (if f g = y then (Real.sqrt ((p ^ n : ℕ) : ℝ) : ℂ)⁻¹ else 0) =
          (Real.sqrt ((p ^ n : ℕ) : ℝ) : ℂ)⁻¹ *
            (if f g = y then zmodChar p (zmodDot h g) else 0) :=
      fun g ↦ by split_ifs <;> ring
    simp_rw [hmul, ← Finset.mul_sum, ← mul_assoc, hsqrt_pn_sq]
  rw [hstep3, hT.sum_eq_sum_coset]
  have hcoset : ∀ t ∈ T₀,
      (∑ s : S, if f (t + s.1) = y then
          zmodChar p (zmodDot h (t + s.1))
        else 0) =
      (if f t = y then
        zmodChar p (zmodDot h t) *
          (if h ∈ zmodOrtho S then (Fintype.card S : ℂ) else 0)
      else 0) := fun t _ ↦ by
    have hsum : ∀ s : S,
        (if f (t + s.1) = y then
            zmodChar p (zmodDot h (t + s.1))
          else 0) =
        (if f t = y then zmodChar p (zmodDot h t) else 0) *
          zmodChar p (zmodDot h s.1) := fun s ↦ by
      have hft : f (t + s.1) = f t := (hf.eq_iff (t + s.1) t).mpr (by simp [s.2])
      rw [hft, zmodDot_add_right, zmodChar_add]
      split_ifs <;> ring
    simp_rw [hsum, ← Finset.mul_sum, sum_zmodChar_dot_subspace]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hcoset]
  have hrank_le : Module.finrank (ZMod p) S ≤ n := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le S
  have hcard_prod : Fintype.card S * T₀.card = p ^ n := by
    rw [card_submodule S, card_of_isTransversal hT, ← pow_add,
      Nat.add_sub_cancel' hrank_le]
  have hcard_ortho : Nat.card (zmodOrtho S) = T₀.card := by
    rw [natCard_submodule, finrank_zmodOrtho, card_of_isTransversal hT]
  have hT_pos : (0 : ℝ) < (T₀.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
  have hsqrt_T_sq :
      ((Real.sqrt (T₀.card : ℝ) : ℂ)⁻¹) * ((Real.sqrt (T₀.card : ℝ) : ℂ)⁻¹) =
        (T₀.card : ℂ)⁻¹ := by
    have hr : (Real.sqrt (T₀.card : ℝ))⁻¹ * (Real.sqrt (T₀.card : ℝ))⁻¹ = (T₀.card : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hT_pos)]
    simpa [Complex.ofReal_inv] using congrArg ((↑) : ℝ → ℂ) hr
  have hcoeff : ((p ^ n : ℕ) : ℂ)⁻¹ * (Fintype.card S : ℂ) = (T₀.card : ℂ)⁻¹ := by
    have hC : (Fintype.card S : ℂ) * (T₀.card : ℂ) = ((p ^ n : ℕ) : ℂ) := by
      exact_mod_cast hcard_prod
    have hp_pos : 0 < p ^ n := Nat.pow_pos (Fact.out : p.Prime).pos
    have hpn_ne : ((p ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hp_pos)
    have hT_ne : (T₀.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hT.card_pos)
    rw [← hC, mul_inv, mul_comm (Fintype.card S : ℂ)⁻¹ (T₀.card : ℂ)⁻¹, mul_assoc]
    have hS_ne : (Fintype.card S : ℂ) ≠ 0 := by
      rw [card_submodule S]
      exact Nat.cast_ne_zero.mpr (ne_of_gt (Nat.pow_pos (Fact.out : p.Prime).pos))
    rw [inv_mul_cancel₀ hS_ne, mul_one]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hmem : h ∈ zmodOrtho S
  · simp only [hmem, ↓reduceIte, phaseSubgroupState_apply_mem t hmem, hcard_ortho]
    split_ifs with hft
    · rw [zmodDot_comm h t]
      calc ((p ^ n : ℕ) : ℂ)⁻¹ *
            (zmodChar p (zmodDot t h) * (Fintype.card S : ℂ))
          = (((p ^ n : ℕ) : ℂ)⁻¹ * (Fintype.card S : ℂ)) *
              zmodChar p (zmodDot t h) := by ring
        _ = (T₀.card : ℂ)⁻¹ * zmodChar p (zmodDot t h) := by
            rw [hcoeff]
        _ = (Real.sqrt (T₀.card : ℝ) : ℂ)⁻¹ *
              ((Real.sqrt (T₀.card : ℝ) : ℂ)⁻¹ *
                zmodChar p (zmodDot t h)) := by
            rw [← mul_assoc, hsqrt_T_sq]
    · simp
  · simp [hmem]

/-- Vector form of `Papers.arxiv_1907_07367.simonSubroutine_apply_zero`. -/
theorem simonSubroutine_apply_zero_eq {k : ℕ} {Y : Type*} [AddCommGroup Y] [Fintype Y]
    [DecidableEq Y] {S : Submodule (ZMod p) (Fin n → ZMod p)} {f : (Fin n → ZMod p) → Y}
    (hf : IsGSPFunction p n k S f) {T₀ : Finset (Fin n → ZMod p)}
    (hT : IsTransversal S T₀) :
    simonSubroutine f (EuclideanSpace.single (0, 0) 1) =
      (Real.sqrt (T₀.card : ℝ) : ℂ)⁻¹ •
        ∑ t ∈ T₀,
          tensorProd (phaseSubgroupState t (zmodOrtho S))
            (EuclideanSpace.single (f t) 1) := by
  ext ⟨h, y⟩
  rw [simonSubroutine_apply_zero hf hT h y, PiLp.smul_apply, smul_eq_mul,
    WithLp.ofLp_sum, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [tensorProd_apply]
  by_cases hft : f t = y
  · subst hft
    simp [EuclideanSpace.single]
  · simp [hft, EuclideanSpace.single, Ne.symm hft]

/-- Every outcome `(h, y)` with nonzero amplitude in `simonSubroutine f |0, 0⟩` satisfies
$h \in S^\perp$. -/
theorem simonSubroutine_support_zmodOrtho {k : ℕ} {Y : Type*} [AddCommGroup Y] [Fintype Y]
    [DecidableEq Y] {S : Submodule (ZMod p) (Fin n → ZMod p)} {f : (Fin n → ZMod p) → Y}
    (hf : IsGSPFunction p n k S f) {h : Fin n → ZMod p} {y : Y}
    (hne : (simonSubroutine f (EuclideanSpace.single (0, 0) 1)).ofLp (h, y) ≠ 0) :
    h ∈ zmodOrtho S := by
  by_contra hmem
  obtain ⟨T₀, hT⟩ := exists_isTransversal S
  rw [simonSubroutine_apply_zero hf hT h y] at hne
  have hzero : (∑ t ∈ T₀, if f t = y then
      (phaseSubgroupState t (zmodOrtho S)).ofLp h else 0) = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by
      simp [phaseSubgroupState_apply_notMem t hmem]
  exact hne (by simp [hzero])

/-- Measuring the first register after `Papers.arxiv_1907_07367.simonSubroutine` yields an
element of $S^\perp$ with probability $1$. -/
theorem simonSubroutine_prob_zmodOrtho_eq_one {k : ℕ} {Y : Type*} [AddCommGroup Y] [Fintype Y]
    [DecidableEq Y] {S : Submodule (ZMod p) (Fin n → ZMod p)} {f : (Fin n → ZMod p) → Y}
    (hf : IsGSPFunction p n k S f)
    [DecidablePred (fun w : (Fin n → ZMod p) × Y ↦ w.1 ∈ zmodOrtho S)] :
    ∑ w ∈ Finset.univ.filter (fun w : (Fin n → ZMod p) × Y ↦ w.1 ∈ zmodOrtho S),
      ‖(simonSubroutine f (EuclideanSpace.single (0, 0) 1)).ofLp w‖ ^ 2 = 1 := by
  set ψ := simonSubroutine f (EuclideanSpace.single (0, 0) 1)
  have htot : ∑ w : (Fin n → ZMod p) × Y, ‖ψ.ofLp w‖ ^ 2 = 1 := by
    have hsq := EuclideanSpace.norm_sq_eq ψ
    have h1 : ‖ψ‖ = 1 := by
      rw [show ψ = simonSubroutine f (EuclideanSpace.single (0, 0) 1) from rfl,
        LinearIsometryEquiv.norm_map]
      simp [EuclideanSpace.single, PiLp.norm_single]
    rw [h1, one_pow] at hsq
    exact hsq.symm
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset ((Fin n → ZMod p) × Y)))
    (p := fun w ↦ w.1 ∈ zmodOrtho S)
    (f := fun w ↦ ‖ψ.ofLp w‖ ^ 2)
  have hbad :
      ∑ w ∈ Finset.univ.filter (fun w : (Fin n → ZMod p) × Y ↦
          ¬ w.1 ∈ zmodOrtho S),
        ‖ψ.ofLp w‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun ⟨h, y⟩ hw ↦ by
      have hnot : h ∉ zmodOrtho S := (Finset.mem_filter.mp hw).2
      have hzero : ψ.ofLp (h, y) = 0 := by
        by_contra hne
        exact hnot (simonSubroutine_support_zmodOrtho hf hne)
      simp [hzero]
  rw [htot, hbad, add_zero] at hsplit
  exact hsplit

end SimonSubroutine

section ShrinkSubgroup

variable {p n : ℕ} [Fact p.Prime]

/-- First unitary $U_1$ of the subgroup-shrinking routine, mapping
$|h\rangle|z\rangle \mapsto |h\rangle|z + y_j^{-1} h_j\rangle$. -/
noncomputable def shrinkU1 (y : Fin n → ZMod p) (j : Fin n) :
    EuclideanSpace ℂ ((Fin n → ZMod p) × ZMod p) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin n → ZMod p) × ZMod p) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    ({ toFun := fun q : (Fin n → ZMod p) × ZMod p ↦ (q.1, q.2 + (y j)⁻¹ * q.1 j)
       invFun := fun q : (Fin n → ZMod p) × ZMod p ↦ (q.1, q.2 - (y j)⁻¹ * q.1 j)
       left_inv := fun q ↦ by simp
       right_inv := fun q ↦ by simp } :
      ((Fin n → ZMod p) × ZMod p) ≃ ((Fin n → ZMod p) × ZMod p))

/-- Definitional equality for `Papers.arxiv_1907_07367.shrinkU1`. -/
lemma shrinkU1_def (y : Fin n → ZMod p) (j : Fin n) :
    shrinkU1 y j =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        ({ toFun := fun q : (Fin n → ZMod p) × ZMod p ↦ (q.1, q.2 + (y j)⁻¹ * q.1 j)
           invFun := fun q : (Fin n → ZMod p) × ZMod p ↦ (q.1, q.2 - (y j)⁻¹ * q.1 j)
           left_inv := fun q ↦ by simp
           right_inv := fun q ↦ by simp } :
          ((Fin n → ZMod p) × ZMod p) ≃ ((Fin n → ZMod p) × ZMod p)) := by
  rfl

/-- Coordinate evaluation of `Papers.arxiv_1907_07367.shrinkU1`. -/
@[simp, grind =]
lemma shrinkU1_apply (y : Fin n → ZMod p) (j : Fin n)
    (v : EuclideanSpace ℂ ((Fin n → ZMod p) × ZMod p)) (h : Fin n → ZMod p) (z : ZMod p) :
    (shrinkU1 y j v).ofLp (h, z) = v.ofLp (h, z - (y j)⁻¹ * h j) := by
  simp [shrinkU1_def]

/-- Computational-basis action of `Papers.arxiv_1907_07367.shrinkU1`. -/
@[simp, grind =]
lemma shrinkU1_single (y : Fin n → ZMod p) (j : Fin n)
    (h : Fin n → ZMod p) (z : ZMod p) (c : ℂ) :
    shrinkU1 y j (EuclideanSpace.single (h, z) c) =
      EuclideanSpace.single (h, z + (y j)⁻¹ * h j) c := by
  rw [shrinkU1_def]
  exact EuclideanSpace.piLpCongrLeft_single _ (h, z) c

/-- Second unitary $U_2$ of the subgroup-shrinking routine, mapping
$|x\rangle|i\rangle \mapsto |x - i \cdot y\rangle|i\rangle$. -/
noncomputable def shrinkU2 (y : Fin n → ZMod p) :
    EuclideanSpace ℂ ((Fin n → ZMod p) × ZMod p) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin n → ZMod p) × ZMod p) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    ({ toFun := fun q : (Fin n → ZMod p) × ZMod p ↦ (q.1 - q.2 • y, q.2)
       invFun := fun q : (Fin n → ZMod p) × ZMod p ↦ (q.1 + q.2 • y, q.2)
       left_inv := fun q ↦ by simp
       right_inv := fun q ↦ by simp } :
      ((Fin n → ZMod p) × ZMod p) ≃ ((Fin n → ZMod p) × ZMod p))

/-- Definitional equality for `Papers.arxiv_1907_07367.shrinkU2`. -/
lemma shrinkU2_def (y : Fin n → ZMod p) :
    shrinkU2 y =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        ({ toFun := fun q : (Fin n → ZMod p) × ZMod p ↦ (q.1 - q.2 • y, q.2)
           invFun := fun q : (Fin n → ZMod p) × ZMod p ↦ (q.1 + q.2 • y, q.2)
           left_inv := fun q ↦ by simp
           right_inv := fun q ↦ by simp } :
          ((Fin n → ZMod p) × ZMod p) ≃ ((Fin n → ZMod p) × ZMod p)) := by
  rfl

/-- Coordinate evaluation of `Papers.arxiv_1907_07367.shrinkU2`. -/
@[simp, grind =]
lemma shrinkU2_apply (y : Fin n → ZMod p)
    (v : EuclideanSpace ℂ ((Fin n → ZMod p) × ZMod p)) (x : Fin n → ZMod p) (i : ZMod p) :
    (shrinkU2 y v).ofLp (x, i) = v.ofLp (x + i • y, i) := by
  simp [shrinkU2_def]

/-- Computational-basis action of `Papers.arxiv_1907_07367.shrinkU2`. -/
@[simp, grind =]
lemma shrinkU2_single (y : Fin n → ZMod p)
    (x : Fin n → ZMod p) (i : ZMod p) (c : ℂ) :
    shrinkU2 y (EuclideanSpace.single (x, i) c) =
      EuclideanSpace.single (x - i • y, i) c := by
  rw [shrinkU2_def]
  exact EuclideanSpace.piLpCongrLeft_single _ (x, i) c

/-- 0-query subgroup-shrinking unitary mapping
$|\phi_g H\rangle|0\rangle \mapsto |\phi_g K\rangle|g \cdot y\rangle$ for any prime $p$. -/
noncomputable def shrinkSubgroup (y : Fin n → ZMod p) (j : Fin n) :
    EuclideanSpace ℂ ((Fin n → ZMod p) × ZMod p) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin n → ZMod p) × ZMod p) :=
  (shrinkU1 y j).trans ((shrinkU2 y).trans (qftZModOneOnSecond p n).symm)

/-- Definitional equality for `Papers.arxiv_1907_07367.shrinkSubgroup`. -/
lemma shrinkSubgroup_def (y : Fin n → ZMod p) (j : Fin n) :
    shrinkSubgroup y j =
      (shrinkU1 y j).trans ((shrinkU2 y).trans (qftZModOneOnSecond p n).symm) := by
  rfl

/-- Coordinate-vanishing kernel $K = \{h \in H \mid h_j = 0\}$ of a subspace
$H \le \mathbb{F}_p^n$. -/
def coordKernel (H : Submodule (ZMod p) (Fin n → ZMod p)) (j : Fin n) :
    Submodule (ZMod p) (Fin n → ZMod p) :=
  H ⊓ Submodule.comap (LinearMap.proj (R := ZMod p) (φ := fun _ : Fin n ↦ ZMod p) j) ⊥

/-- Definitional equality for `Papers.arxiv_1907_07367.coordKernel`. -/
lemma coordKernel_def (H : Submodule (ZMod p) (Fin n → ZMod p)) (j : Fin n) :
    coordKernel H j =
      H ⊓ Submodule.comap (LinearMap.proj (R := ZMod p) (φ := fun _ : Fin n ↦ ZMod p) j) ⊥ := by
  rfl

/-- Membership characterization of `Papers.arxiv_1907_07367.coordKernel`. -/
lemma mem_coordKernel_iff {H : Submodule (ZMod p) (Fin n → ZMod p)} {j : Fin n}
    {h : Fin n → ZMod p} :
    h ∈ coordKernel H j ↔ h ∈ H ∧ h j = 0 := by
  simp [coordKernel_def]

lemma natCard_coordKernel {H : Submodule (ZMod p) (Fin n → ZMod p)}
    {y : Fin n → ZMod p} (hyH : y ∈ H) {j : Fin n} (hyj : y j ≠ 0) :
    Nat.card H = p * Nat.card (coordKernel H j) := by
  have _ : Fintype H := Fintype.ofFinite H
  have _ : Fintype (coordKernel H j) := Fintype.ofFinite (coordKernel H j)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hequiv : ↥H ≃ ↥(coordKernel H j) × ZMod p :=
    { toFun := fun h ↦
        (⟨h.1 - ((y j)⁻¹ * h.1 j) • y,
          mem_coordKernel_iff.mpr
            ⟨H.sub_mem h.2 (H.smul_mem _ hyH),
              by
                simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
                rw [mul_right_comm, inv_mul_cancel₀ hyj, one_mul, sub_self]⟩⟩,
          (y j)⁻¹ * h.1 j)
      invFun := fun q ↦ ⟨q.1.1 + q.2 • y,
        H.add_mem (mem_coordKernel_iff.mp q.1.2).1 (H.smul_mem _ hyH)⟩
      left_inv := fun h ↦ Subtype.ext (by simp)
      right_inv := fun ⟨⟨k, hk⟩, i⟩ ↦ by
        have hkj : k j = 0 := (mem_coordKernel_iff.mp hk).2
        refine Prod.ext (Subtype.ext ?_) ?_
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hkj, zero_add]
          rw [mul_left_comm, inv_mul_cancel₀ hyj, mul_one, add_sub_cancel_right]
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hkj, zero_add]
          rw [mul_left_comm, inv_mul_cancel₀ hyj, mul_one] }
  calc Fintype.card ↥H
      = Fintype.card (↥(coordKernel H j) × ZMod p) := Fintype.card_congr hequiv
    _ = Fintype.card ↥(coordKernel H j) * Fintype.card (ZMod p) := Fintype.card_prod _ _
    _ = p * Fintype.card ↥(coordKernel H j) := by rw [ZMod.card, mul_comm]

/-- When $y \in H$ satisfies $y_j \neq 0$, `coordKernel H j` and $\mathbb{F}_p \cdot y$ form
complementary subgroups in $H$, and $|H| = p \cdot |K|$. -/
theorem isComplementSubgroup_coordKernel {H : Submodule (ZMod p) (Fin n → ZMod p)}
    {y : Fin n → ZMod p} (hyH : y ∈ H) {j : Fin n} (hyj : y j ≠ 0)
    [Fintype H] [Fintype (coordKernel H j)] :
    IsComplementSubgroup H (coordKernel H j) (ZMod p ∙ y) ∧
      Fintype.card H = p * Fintype.card (coordKernel H j) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine le_antisymm
      (sup_le inf_le_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hyH))) ?_
    intro h hh
    let i : ZMod p := (y j)⁻¹ * h j
    have hk : h - i • y ∈ coordKernel H j :=
      mem_coordKernel_iff.mpr
        ⟨H.sub_mem hh (H.smul_mem i hyH), by
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, i]
          rw [mul_right_comm, inv_mul_cancel₀ hyj, one_mul, sub_self]⟩
    have hi : i • y ∈ ZMod p ∙ y := Submodule.smul_mem _ i (Submodule.subset_span rfl)
    simpa only [sub_add_cancel] using Submodule.add_mem_sup hk hi
  · rw [eq_bot_iff]
    rintro z ⟨hzK, hzy⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hzy
    obtain ⟨i, rfl⟩ := hzy
    have hzj : (i • y) j = 0 := (mem_coordKernel_iff.mp hzK).2
    simp only [Pi.smul_apply, smul_eq_mul] at hzj
    have hi0 : i = 0 := (mul_eq_zero.mp hzj).resolve_right hyj
    simp [hi0]
  · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact natCard_coordKernel hyH hyj

/-- Vector form of the action of `Papers.arxiv_1907_07367.shrinkSubgroup` on
$|\phi_g H\rangle|0\rangle$. -/
theorem shrinkSubgroup_apply_phaseSubgroupState_eq {H : Submodule (ZMod p) (Fin n → ZMod p)}
    {y : Fin n → ZMod p} (hyH : y ∈ H) {j : Fin n} (hyj : y j ≠ 0) (g : Fin n → ZMod p) :
    shrinkSubgroup y j (tensorProd (phaseSubgroupState g H) (EuclideanSpace.single 0 1)) =
      tensorProd (phaseSubgroupState g (coordKernel H j))
        (EuclideanSpace.single (zmodDot g y) 1) := by
  let K := coordKernel H j
  let φ : EuclideanSpace ℂ (ZMod p) :=
    (Real.sqrt (p : ℝ) : ℂ)⁻¹ • WithLp.toLp 2 (fun i : ZMod p ↦
      zmodChar p (i * zmodDot g y))
  have hcardH : (Nat.card H : ℝ) = (p : ℝ) * (Nat.card K : ℝ) := by
    exact_mod_cast natCard_coordKernel hyH hyj
  have hsqrtH :
      (Real.sqrt (Nat.card H : ℝ) : ℂ)⁻¹ =
        (Real.sqrt (Nat.card K : ℝ) : ℂ)⁻¹ * (Real.sqrt (p : ℝ) : ℂ)⁻¹ := by
    have hreal : (Real.sqrt (Nat.card H : ℝ))⁻¹ =
        (Real.sqrt (Nat.card K : ℝ))⁻¹ * (Real.sqrt (p : ℝ))⁻¹ := by
      rw [hcardH, Real.sqrt_mul (Nat.cast_nonneg p), mul_inv, mul_comm]
    simpa [Complex.ofReal_inv] using congrArg ((↑) : ℝ → ℂ) hreal
  have hstep12 :
      shrinkU2 y (shrinkU1 y j
        (tensorProd (phaseSubgroupState g H) (EuclideanSpace.single 0 1))) =
        tensorProd (phaseSubgroupState g K) φ := by
    ext ⟨x, i⟩
    rw [shrinkU2_apply, shrinkU1_apply, tensorProd_apply, tensorProd_apply]
    have hcoord : (y j)⁻¹ * (x + i • y) j = (y j)⁻¹ * x j + i := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add]
      rw [mul_left_comm, inv_mul_cancel₀ hyj, mul_one]
    have heq_iff : i - (y j)⁻¹ * (x + i • y) j = 0 ↔ x j = 0 := by
      rw [hcoord]
      constructor
      · intro h0
        have h1 : (y j)⁻¹ * x j = 0 := by linear_combination -h0
        exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hyj)
      · intro hx0
        simp [hx0]
    have hmem_iff : x + i • y ∈ H ↔ x ∈ H := by
      constructor
      · intro hsum
        simpa only [add_sub_cancel_right] using H.sub_mem hsum (H.smul_mem i hyH)
      · intro hx
        exact H.add_mem hx (H.smul_mem i hyH)
    by_cases hxK : x ∈ K
    · obtain ⟨hxH, hxj⟩ := mem_coordKernel_iff.mp hxK
      have hxiy : x + i • y ∈ H := hmem_iff.mpr hxH
      have hi0 : i - (y j)⁻¹ * (x + i • y) j = 0 := heq_iff.mpr hxj
      simp only [phaseSubgroupState_apply_mem g hxiy, phaseSubgroupState_apply_mem g hxK,
        EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply, hi0, ↓reduceIte, mul_one,
        φ, PiLp.smul_apply, smul_eq_mul,
        zmodDot_add_right, zmodDot_smul_right,
        zmodChar_add, hsqrtH]
      ring
    · have hnot : ¬ (x ∈ H ∧ x j = 0) := fun h ↦ hxK (mem_coordKernel_iff.mpr h)
      rw [phaseSubgroupState_apply_notMem g hxK, zero_mul]
      by_cases hxH : x ∈ H
      · have hxj : x j ≠ 0 := fun h0 ↦ hnot ⟨hxH, h0⟩
        have hne : i - (y j)⁻¹ * (x + i • y) j ≠ 0 := fun h0 ↦ hxj (heq_iff.mp h0)
        simp only [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply, hne, ↓reduceIte,
          mul_zero]
      · have hxiy : x + i • y ∉ H := fun hmem ↦ hxH (hmem_iff.mp hmem)
        rw [phaseSubgroupState_apply_notMem g hxiy, zero_mul]
  rw [shrinkSubgroup_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    hstep12, qftZModOneOnSecond_def, unitaryOnSecond_symm, unitaryOnSecond_tensorProd,
    qftZModOne_symm_phaseVec]

/-- Coordinate evaluation of `Papers.arxiv_1907_07367.shrinkSubgroup` on
$|\phi_g H\rangle|0\rangle$, producing $|\phi_g K\rangle|g \cdot y\rangle$ for every prime $p$. -/
theorem shrinkSubgroup_apply_phaseSubgroupState {H : Submodule (ZMod p) (Fin n → ZMod p)}
    {y : Fin n → ZMod p} (hyH : y ∈ H) {j : Fin n} (hyj : y j ≠ 0) (g x : Fin n → ZMod p)
    (c : ZMod p) :
    (shrinkSubgroup y j
        (tensorProd (phaseSubgroupState g H) (EuclideanSpace.single 0 1))).ofLp (x, c) =
      (phaseSubgroupState g (coordKernel H j)).ofLp x *
        (if c = zmodDot g y then 1 else 0) := by
  rw [shrinkSubgroup_apply_phaseSubgroupState_eq hyH hyj g, tensorProd_apply]
  congr 1
  simp [EuclideanSpace.single]

end ShrinkSubgroup

end Papers.arxiv_1907_07367
