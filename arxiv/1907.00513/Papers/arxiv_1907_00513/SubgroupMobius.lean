module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthé van der Lee, "Elementary Proof of a
   Theorem of Hawkes, Isaacs and Özaydın", arXiv:1907.00513, https://arxiv.org/abs/1907.00513.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import PaperLib.Order.MobiusInversion.Inversion
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Ring.GeomSum

/-!
# Finite-Poset Neumann Series and the Subgroup-Lattice Möbius Function

This module formalizes the incidence-algebra foundations and subgroup-lattice Möbius calculus from
Matthé van der Lee, *Elementary Proof of a Theorem of Hawkes, Isaacs and Özaydın*
(`arXiv:1907.00513`, `main.tex`, Section 4 lines 206–282, Section 5
lines 287–290 and 321, and Section 6 line 391), building on
`Mathlib.Combinatorics.Enumerative.IncidenceAlgebra`,
`TauCeti.Combinatorics.Enumerative.IncidenceAlgebra`,
`PaperLib.Combinatorics.Enumerative.IncidenceAlgebra`, and
`PaperLib.Order.MobiusInversion.Inversion`.

## Main declarations

* **Global finite-poset nilpotence and Neumann series**:
  - `Papers.arxiv_1907_00513.zeta_sq_apply` and
    `Papers.arxiv_1907_00513.strictZeta_pow_apply_eq_natCard_strictChainTuple`: interval-size
    identity $\zeta^2(x, y) = |[x, y]|$ and length-$k$ strict-chain tuple formula for
    $\eta^k(x, y)$.
  - `Papers.arxiv_1907_00513.strictZeta_pow_card_eq_zero`: global nilpotence $\eta^{|P|} = 0$ of
    `IncidenceAlgebra.strictZeta A` on any finite partial order $P$ over any semiring $A$.
  - `Papers.arxiv_1907_00513.mu_eq_sum_range_card_neg_strictZeta_pow`,
    `Papers.arxiv_1907_00513.mu_eq_sum_range_card_alternating_strictZeta_pow`,
    `Papers.arxiv_1907_00513.mu_eq_alternating_sum_strictChains`, and
    `Papers.arxiv_1907_00513.mu_eq_even_sub_odd_strictChains`: global Neumann series
    $\mu = \sum_{k=0}^{|P|-1} (-\eta)^k$ and P. Hall's alternating strict-chain formula on any
    finite partial order $P$ over any ring $A$.
* **Canonical subgroup Möbius function and subgroup incidence algebra $\mathcal{W}(G)$**:
  - `Papers.arxiv_1907_00513.SubgroupOrder.instLocallyFiniteOrderSubgroup`,
    `Papers.arxiv_1907_00513.subgroupFinset`,
    `Papers.arxiv_1907_00513.subgroupZetaElem`,
    `Papers.arxiv_1907_00513.subgroupMuElem`,
    `Papers.arxiv_1907_00513.subgroupMu`: canonical subgroup-lattice incidence-algebra structure
    and integer Möbius function $\mu_G(H, K)$.
  - `Papers.arxiv_1907_00513.subgroupMu_eq_mu`,
    `Papers.arxiv_1907_00513.subgroupMu_of_covBy`,
    `Papers.arxiv_1907_00513.subgroupMu_map_mulEquiv`,
    `Papers.arxiv_1907_00513.subgroupMu_pointwise_smul`,
    `Papers.arxiv_1907_00513.subgroupMu_conj_smul`,
    `Papers.arxiv_1907_00513.subgroupMu_conjAct_smul`,
    `Papers.arxiv_1907_00513.subgroupMu_map_subtype`,
    `Papers.arxiv_1907_00513.subgroupMu_subgroupOf`,
    `Papers.arxiv_1907_00513.mu_subtype_eq_subgroupMu_of_ordConnected`: instance independence,
    covering value $-1$, isomorphism/conjugation invariance, subgroup restriction invariance, and
    convex subposet localization.

## Source correspondence

All references are to `main.tex`:
* **Section 4 (lines 206–282)**:
  - Ring, $A$-algebra, and diagonal-unit group structure of $W_{P, A}$: `IncidenceAlgebra`,
    `IncidenceAlgebra.algebraRight`, `IncidenceAlgebra.isUnit_iff_forall_isUnit_diag`,
    `IncidenceAlgebra.diagInv`, `IncidenceAlgebra.diagInv_eq_neg_mul_sum_Ioc_of_ne`,
    `IncidenceAlgebra.diagInv_eq_neg_sum_Ico_mul_of_ne`.
  - Equation (2) (lines 257–264): `IncidenceAlgebra.mu_self`,
    `IncidenceAlgebra.mu_eq_neg_sum_Ioc_of_ne`, `IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne`,
    `IncidenceAlgebra.sum_Icc_mu_right`, `IncidenceAlgebra.sum_Icc_mu_left`, and subgroup
    counterparts `Papers.arxiv_1907_00513.subgroupMu_self`,
    `Papers.arxiv_1907_00513.subgroupMu_eq_neg_sum_Ioc_of_lt`,
    `Papers.arxiv_1907_00513.subgroupMu_eq_neg_sum_Ico_of_lt`,
    `Papers.arxiv_1907_00513.sum_Icc_subgroupMu_right`,
    `Papers.arxiv_1907_00513.sum_Icc_subgroupMu_left`.
  - Interval and chain powers $\zeta^2(x, y) = |[x, y]|$ and $\eta^k(x, y)$ (lines 269–271):
    `Papers.arxiv_1907_00513.zeta_sq_apply`,
    `Papers.arxiv_1907_00513.strictZeta_pow_apply_eq_natCard_strictChainTuple`,
    `IncidenceAlgebra.zeta_mul_zeta`, `IncidenceAlgebra.strictZeta_pow_succ_apply`.
  - Global nilpotence $\eta^{|P|} = 0$ and Neumann series $\mu = \sum_{k=0}^{|P|-1} (-\eta)^k$
    (lines 273–277): `Papers.arxiv_1907_00513.strictZeta_pow_card_eq_zero`,
    `Papers.arxiv_1907_00513.mu_eq_sum_range_card_neg_strictZeta_pow`,
    `Papers.arxiv_1907_00513.mu_eq_sum_range_card_alternating_strictZeta_pow`.
  - Remark 4.1 (lines 279–281):
    `Papers.arxiv_1907_00513.mu_eq_alternating_sum_strictChains`,
    `Papers.arxiv_1907_00513.mu_eq_even_sub_odd_strictChains`,
    `IncidenceAlgebra.mu_apply_eq_alternating_sum_strictChains`.
* **Section 5 (lines 287–290 and 321)**:
  - Subgroup incidence algebra $\mathcal{W}(G)$, $\mu_G$, and convex subposet invariance on
    $\mathcal{F} \subseteq \mathcal{L}(G)$: `Papers.arxiv_1907_00513.subgroupMu`,
    `Papers.arxiv_1907_00513.mu_subtype_eq_subgroupMu_of_ordConnected`.
* **Section 6 (line 391)**:
  - Covering Möbius value $\mu_G(H, K) = -1$: `Papers.arxiv_1907_00513.subgroupMu_of_covBy`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1907_00513

open scoped Pointwise

private lemma mu_eq_of_rec {α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]
    (m : α → α → ℤ) (hself : ∀ a, m a a = 1)
    (hne : ∀ {a b}, a ≠ b → m a b = -∑ x ∈ Finset.Ico a b, m a x) (a b : α) :
    m a b = IncidenceAlgebra.mu ℤ a b := by
  induction hn : (Finset.Icc a b).card using Nat.strong_induction_on generalizing b with
  | _ n ih =>
    by_cases hab : a = b
    · subst hab
      rw [hself, IncidenceAlgebra.mu_self]
    · rw [hne hab, IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hab]
      congr 1
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      obtain ⟨hax, hxb⟩ := Finset.mem_Ico.mp hx
      have hlt : (Finset.Icc a x).card < n := by
        rw [← hn]
        exact Finset.card_lt_card (Finset.Icc_ssubset_Icc_right (hax.trans hxb.le) le_rfl hxb)
      exact ih _ hlt x rfl

/-! ### 1. Finite-poset nilpotence and Neumann series for the Möbius element -/

section FinitePosetNeumann

private lemma card_Ioc_lt_card {P : Type*} [PartialOrder P] [LocallyFiniteOrder P] [Fintype P]
    (x y : P) : (Finset.Ioc x y).card < Fintype.card P := by
  rw [← Finset.card_univ]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩)
  intro heq
  have hx : x ∈ Finset.Ioc x y := heq ▸ Finset.mem_univ x
  exact (Finset.mem_Ioc.mp hx).1.false

/-- On any locally finite partial order `P` and over any semiring `A`, the square of the zeta
function counts interval elements: `ζ²(x, y) = |[x, y]|`. -/
theorem zeta_sq_apply {A P : Type*} [Semiring A] [PartialOrder P] [LocallyFiniteOrder P]
    [DecidableEq P] [DecidableLE P] (x y : P) :
    ((IncidenceAlgebra.zeta A : IncidenceAlgebra A P) ^ 2) x y = ((Finset.Icc x y).card : A) := by
  rw [sq, IncidenceAlgebra.zeta_mul_zeta]

private lemma natCard_strictChainTuple_zero_self {P : Type*} [PartialOrder P] (x : P) :
    Nat.card {z : Fin 1 → P // z 0 = x ∧ z (Fin.last 0) = x ∧ StrictMono z} = 1 := by
  have _ : Unique {z : Fin 1 → P // z 0 = x ∧ z (Fin.last 0) = x ∧ StrictMono z} :=
    { default :=
        ⟨fun _ ↦ x, rfl, rfl, fun i j hij ↦ (lt_irrefl i (Subsingleton.elim i j ▸ hij)).elim⟩
      uniq := fun ⟨z, hz0, _, _⟩ ↦ Subtype.ext (funext fun i ↦ by
        simpa [Fin.eq_zero i] using hz0) }
  exact Nat.card_unique

private lemma natCard_strictChainTuple_zero_ne {P : Type*} [PartialOrder P] {x y : P}
    (hxy : x ≠ y) :
    Nat.card {z : Fin 1 → P // z 0 = x ∧ z (Fin.last 0) = y ∧ StrictMono z} = 0 := by
  have hemp : IsEmpty {z : Fin 1 → P // z 0 = x ∧ z (Fin.last 0) = y ∧ StrictMono z} :=
    ⟨fun ⟨z, hx, hy, _⟩ ↦ hxy (hx.symm.trans (by simpa using hy))⟩
  exact Nat.card_of_isEmpty

private lemma natCard_strictChainTuple_succ {P : Type*} [PartialOrder P] [LocallyFiniteOrder P]
    [DecidableLT P] (x y : P) (m : ℕ) :
    Nat.card {z : Fin (m + 2) → P // z 0 = x ∧ z (Fin.last (m + 1)) = y ∧ StrictMono z} =
      (IncidenceAlgebra.strictChains x y m).card := by
  rw [← Fintype.card_coe (IncidenceAlgebra.strictChains x y m), ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun ⟨z, hz0, hzl, hsm⟩ ↦
        ⟨fun i ↦ z i.succ.castSucc, IncidenceAlgebra.mem_strictChains.mpr
          ⟨by simpa [hz0, hzl] using hsm (show (0 : Fin (m + 2)) < Fin.last (m + 1) from by
              simp [Fin.lt_def]),
            fun i ↦ Finset.mem_Ioo.mpr
              ⟨by simpa [hz0] using hsm (show (0 : Fin (m + 2)) < i.succ.castSucc from by
                  simp [Fin.lt_def]),
               by simpa [hzl] using hsm (Fin.castSucc_lt_last i.succ)⟩,
            fun i j hij ↦ hsm (Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mpr hij))⟩⟩
      invFun := fun ⟨w, hw⟩ ↦
        let hch := IncidenceAlgebra.mem_strictChains.mp hw
        ⟨Fin.cons x (Fin.snoc w y), rfl,
          by rw [← Fin.succ_last, Fin.cons_succ, Fin.snoc_last],
          fun i j hij ↦ by
            induction i using Fin.cases with
            | zero =>
              induction j using Fin.cases with
              | zero => exact (lt_irrefl _ hij).elim
              | succ j' =>
                simp only [Fin.cons_zero, Fin.cons_succ]
                induction j' using Fin.lastCases with
                | last => simpa [Fin.snoc_last] using hch.1
                | cast k => simpa [Fin.snoc_castSucc] using (Finset.mem_Ioo.mp (hch.2.1 k)).1
            | succ i' =>
              induction j using Fin.cases with
              | zero => exact (Fin.not_lt_zero _ hij).elim
              | succ j' =>
                have hij' : i' < j' := Fin.succ_lt_succ_iff.mp hij
                simp only [Fin.cons_succ]
                induction j' using Fin.lastCases with
                | last =>
                  induction i' using Fin.lastCases with
                  | last => exact (lt_irrefl _ hij').elim
                  | cast k => simpa [Fin.snoc_castSucc, Fin.snoc_last] using
                    (Finset.mem_Ioo.mp (hch.2.1 k)).2
                | cast k =>
                  induction i' using Fin.lastCases with
                  | last =>
                    exfalso
                    rw [Fin.lt_def] at hij'
                    have hk : k.1 < m := k.isLt
                    simp only [Fin.val_last, Fin.val_castSucc] at hij'
                    omega
                  | cast l =>
                    simp only [Fin.snoc_castSucc]
                    exact hch.2.2 (Fin.castSucc_lt_castSucc_iff.mp hij')⟩
      left_inv := fun ⟨z, hz0, hzl, _⟩ ↦ Subtype.ext (funext fun j ↦ by
        induction j using Fin.cases with
        | zero => simp [hz0]
        | succ i =>
          simp only [Fin.cons_succ]
          induction i using Fin.lastCases with
          | last =>
            rw [Fin.snoc_last]
            exact hzl.symm
          | cast k =>
            simp only [Fin.snoc_castSucc]
            congr 1)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (funext fun i ↦ by
        simp [Fin.cons_succ, Fin.snoc_castSucc]) }

/-- For any `k : ℕ`, the `(x, y)` entry of `strictZeta A ^ k` equals the number of strict
`<`-chains `x = z₀ < z₁ < ⋯ < z_k = y` of length `k` from `x` to `y`. -/
theorem strictZeta_pow_apply_eq_natCard_strictChainTuple {A P : Type*} [Semiring A] [PartialOrder P]
    [LocallyFiniteOrder P] [DecidableEq P] [DecidableLT P] (k : ℕ) (x y : P) :
    ((IncidenceAlgebra.strictZeta A : IncidenceAlgebra A P) ^ k) x y =
      (Nat.card {z : Fin (k + 1) → P // z 0 = x ∧ z (Fin.last k) = y ∧ StrictMono z} : A) := by
  cases k with
  | zero =>
    rw [pow_zero, IncidenceAlgebra.one_apply]
    split_ifs with hxy
    · subst hxy
      rw [natCard_strictChainTuple_zero_self, Nat.cast_one]
    · rw [natCard_strictChainTuple_zero_ne hxy, Nat.cast_zero]
  | succ m =>
    rw [IncidenceAlgebra.strictZeta_pow_succ_apply, natCard_strictChainTuple_succ]

/-- On any finite partial order `P` and over any semiring `A`, the `|P|`-th convolution power of
the strict incidence element `IncidenceAlgebra.strictZeta A` vanishes identically (handling both
empty and nonempty finite posets). -/
theorem strictZeta_pow_card_eq_zero {A P : Type*} [Semiring A] [PartialOrder P]
    [LocallyFiniteOrder P] [Fintype P] [DecidableEq P] [DecidableLT P] :
    (IncidenceAlgebra.strictZeta A : IncidenceAlgebra A P) ^ Fintype.card P = 0 := by
  refine IncidenceAlgebra.ext fun x y _ ↦ ?_
  exact IncidenceAlgebra.strictZeta_pow_apply_eq_zero_of_card_Ioc_lt (card_Ioc_lt_card x y)

/-- On any finite partial order `P` and over any ring `A`, the Möbius element
`IncidenceAlgebra.mu A` equals the truncated Neumann series
`∑ k ∈ Finset.range (Fintype.card P), (-IncidenceAlgebra.strictZeta A) ^ k`. -/
theorem mu_eq_sum_range_card_neg_strictZeta_pow {A P : Type*} [Ring A] [PartialOrder P]
    [LocallyFiniteOrder P] [Fintype P] [DecidableEq P] [DecidableLT P] :
    (IncidenceAlgebra.mu A : IncidenceAlgebra A P) =
      ∑ k ∈ Finset.range (Fintype.card P),
        (-IncidenceAlgebra.strictZeta A : IncidenceAlgebra A P) ^ k := by
  classical
  set η : IncidenceAlgebra A P := IncidenceAlgebra.strictZeta A
  set S : IncidenceAlgebra A P := ∑ k ∈ Finset.range (Fintype.card P), (-η) ^ k
  have hpow : (-η) ^ Fintype.card P = 0 := by
    rw [neg_pow, strictZeta_pow_card_eq_zero, mul_zero]
  have hzetaS : (IncidenceAlgebra.zeta A : IncidenceAlgebra A P) * S = 1 := by
    calc
      (IncidenceAlgebra.zeta A : IncidenceAlgebra A P) * S
        = (1 - -η) * S := by rw [sub_neg_eq_add, IncidenceAlgebra.one_add_strictZeta]
      _ = 1 - (-η) ^ Fintype.card P := mul_neg_geom_sum (-η) (Fintype.card P)
      _ = 1 := by rw [hpow, sub_zero]
  exact left_inv_eq_right_inv (IncidenceAlgebra.mu_mul_zeta A P) hzetaS

/-- Alternating-sign form of the finite-poset Neumann series
`mu A = ∑ k ∈ Finset.range (Fintype.card P), (-1 : ℤ) ^ k • strictZeta A ^ k`. -/
theorem mu_eq_sum_range_card_alternating_strictZeta_pow {A P : Type*} [Ring A] [PartialOrder P]
    [LocallyFiniteOrder P] [Fintype P] [DecidableEq P] [DecidableLT P] :
    (IncidenceAlgebra.mu A : IncidenceAlgebra A P) =
      ∑ k ∈ Finset.range (Fintype.card P),
        (-1 : ℤ) ^ k • (IncidenceAlgebra.strictZeta A : IncidenceAlgebra A P) ^ k := by
  rw [mu_eq_sum_range_card_neg_strictZeta_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [neg_pow, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- P. Hall's alternating strict-chain formula (Remark 4.1): for any `x, y` in a finite
partial order `P` and any ring `A`, `mu A x y` equals the `k = 0` Kronecker term plus
`∑ k ∈ Ico 1 |P|, (-1)^k • #(strictChains x y (k - 1))`. -/
theorem mu_eq_alternating_sum_strictChains {A P : Type*} [Ring A] [PartialOrder P]
    [LocallyFiniteOrder P] [Fintype P] [DecidableEq P] [DecidableLT P] (x y : P) :
    (IncidenceAlgebra.mu A : IncidenceAlgebra A P) x y =
      (if x = y then 1 else 0) +
        ∑ k ∈ Finset.Ico 1 (Fintype.card P),
          (-1 : ℤ) ^ k • ((IncidenceAlgebra.strictChains x y (k - 1)).card : A) :=
  IncidenceAlgebra.mu_apply_eq_alternating_sum_strictChains (card_Ioc_lt_card x y)

private def strictChainPredEquiv {P : Type*} [PartialOrder P] [Fintype P] (x y : P)
    (pred : ℕ → Prop) :
    {c : Σ k : ℕ, {z : Fin (k + 1) → P // z 0 = x ∧ z (Fin.last k) = y ∧ StrictMono z} //
        pred c.1} ≃
      Σ k : {k : Fin (Fintype.card P) // pred k.1},
        {z : Fin (k.1.1 + 1) → P // z 0 = x ∧ z (Fin.last k.1.1) = y ∧ StrictMono z} where
  toFun c :=
    let hlt : c.1.1 < Fintype.card P := by
      have hle := Fintype.card_le_of_injective c.1.2.1 c.1.2.2.2.2.injective
      rw [Fintype.card_fin] at hle
      omega
    ⟨⟨⟨c.1.1, hlt⟩, c.2⟩, c.1.2⟩
  invFun d := ⟨⟨d.1.1.1, d.2⟩, d.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma natCard_strictChainPred_eq_sum {P : Type*} [PartialOrder P] [Fintype P]
    (x y : P) (pred : ℕ → Prop) [DecidablePred pred] :
    Nat.card {c : Σ k : ℕ, {z : Fin (k + 1) → P //
        z 0 = x ∧ z (Fin.last k) = y ∧ StrictMono z} // pred c.1} =
      ∑ k ∈ (Finset.range (Fintype.card P)).filter pred,
        Nat.card {z : Fin (k + 1) → P // z 0 = x ∧ z (Fin.last k) = y ∧ StrictMono z} := by
  classical
  rw [Nat.card_congr (strictChainPredEquiv x y pred), Nat.card_sigma]
  refine Finset.sum_bij (fun k _ ↦ k.1.1)
    (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.1.2, k.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (Fin.ext h))
    (fun k hk ↦ ⟨⟨⟨k, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩,
      (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- P. Hall's theorem (Remark 4.1): on any finite partial order `P` and over any ring `A`,
`mu A x y` equals the image under `ℤ →+* A` of the number of even-length strict chains
`x = z₀ < ⋯ < z_k = y` minus the number of odd-length ones (counting `x = y` as a chain of
length `0`). -/
theorem mu_eq_even_sub_odd_strictChains {A P : Type*} [Ring A] [PartialOrder P]
    [LocallyFiniteOrder P] [Finite P] [DecidableEq P] (x y : P) :
    (IncidenceAlgebra.mu A : IncidenceAlgebra A P) x y =
      (((Nat.card {c : Σ k : ℕ, {z : Fin (k + 1) → P //
          z 0 = x ∧ z (Fin.last k) = y ∧ StrictMono z} // Even c.1} : ℤ) -
        (Nat.card {c : Σ k : ℕ, {z : Fin (k + 1) → P //
          z 0 = x ∧ z (Fin.last k) = y ∧ StrictMono z} // Odd c.1} : ℤ) : ℤ) : A) := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  have hpos : 0 < Fintype.card P := Fintype.card_pos_iff.mpr ⟨x⟩
  let N := Fintype.card P
  have hr : Finset.range N = Finset.cons 0 (Finset.Ico 1 N)
      (fun h0 ↦ Nat.not_succ_le_zero 0 (Finset.mem_Ico.mp h0).1) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_cons, Finset.mem_Ico]
    omega
  have hmu : (IncidenceAlgebra.mu A : IncidenceAlgebra A P) x y =
      ((∑ k ∈ Finset.range N, (-1 : ℤ) ^ k *
        (Nat.card {z : Fin (k + 1) → P //
          z 0 = x ∧ z (Fin.last k) = y ∧ StrictMono z} : ℤ) : ℤ) : A) := by
    rw [mu_eq_alternating_sum_strictChains, hr, Finset.sum_cons, pow_zero, one_mul, Int.cast_add]
    congr 1
    · by_cases hxy : x = y
      · subst hxy
        rw [ite_eq_left rfl, natCard_strictChainTuple_zero_self, Int.cast_natCast, Nat.cast_one]
      · rw [ite_eq_right hxy, natCard_strictChainTuple_zero_ne hxy, Int.cast_natCast, Nat.cast_zero]
    · rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk1).symm⟩
      rw [hm, Nat.add_sub_cancel, natCard_strictChainTuple_succ, Int.cast_mul, Int.cast_pow,
        Int.cast_neg, Int.cast_one, Int.cast_natCast, zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
        Int.cast_one]
  have hsplit : Finset.range N = (Finset.range N).filter Even ∪ (Finset.range N).filter Odd := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hk ↦ (Nat.even_or_odd k).imp (fun he ↦ ⟨hk, he⟩) (fun ho ↦ ⟨hk, ho⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint ((Finset.range N).filter Even) ((Finset.range N).filter Odd) :=
    Finset.disjoint_filter.mpr fun _ _ he ho ↦ (Nat.not_odd_iff_even.mpr he) ho
  have heven := natCard_strictChainPred_eq_sum x y Even
  have hodd := natCard_strictChainPred_eq_sum x y Odd
  have hint :
      ∑ k ∈ Finset.range N, (-1 : ℤ) ^ k *
          (Nat.card {z : Fin (k + 1) → P //
            z 0 = x ∧ z (Fin.last k) = y ∧ StrictMono z} : ℤ) =
        (Nat.card {c : Σ k : ℕ, {z : Fin (k + 1) → P //
            z 0 = x ∧ z (Fin.last k) = y ∧ StrictMono z} // Even c.1} : ℤ) -
          (Nat.card {c : Σ k : ℕ, {z : Fin (k + 1) → P //
            z 0 = x ∧ z (Fin.last k) = y ∧ StrictMono z} // Odd c.1} : ℤ) := by
    rw [hsplit, Finset.sum_union hdisj, heven, hodd, Nat.cast_sum, Nat.cast_sum, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [((Finset.mem_filter.mp hk).2).neg_one_pow, one_mul]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [((Finset.mem_filter.mp hk).2).neg_one_pow, neg_one_mul]
  rw [hmu, hint]

end FinitePosetNeumann

/-! ### 2. Canonical subgroup Möbius function and subgroup incidence algebra -/

namespace SubgroupOrder

/-- Classical equality decidability on `Subgroup G`, scoped to `SubgroupOrder`. -/
noncomputable scoped instance instDecidableEqSubgroup {G : Type*} [Group G] :
    DecidableEq (Subgroup G) :=
  Classical.decEq _

/-- Classical order decidability on `Subgroup G`, scoped to `SubgroupOrder`. -/
noncomputable scoped instance instDecidableLESubgroup {G : Type*} [Group G] :
    DecidableLE (Subgroup G) :=
  Classical.decRel _

/-- Classical strict-order decidability on `Subgroup G`, scoped to `SubgroupOrder`. -/
noncomputable scoped instance instDecidableLTSubgroup {G : Type*} [Group G] :
    DecidableLT (Subgroup G) :=
  Classical.decRel _

/-- Canonical `LocallyFiniteOrder` instance on `Subgroup G` for a finite group `G`, scoped to
`SubgroupOrder`. -/
noncomputable scoped instance instLocallyFiniteOrderSubgroup {G : Type*} [Group G] [Finite G] :
    LocallyFiniteOrder (Subgroup G) :=
  let _ : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  Fintype.toLocallyFiniteOrder

/-- Classical membership decidability for subgroups of `G`, scoped to `SubgroupOrder`. -/
noncomputable scoped instance instDecidableMemSubgroup {G : Type*} [Group G] (g : G)
    (H : Subgroup G) : Decidable (g ∈ H) :=
  Classical.dec _

/-- Classical cyclicity decidability on subgroups of `G`, scoped to `SubgroupOrder`. -/
noncomputable scoped instance instDecidableIsCyclicSubgroup {G : Type*} [Group G]
    (H : Subgroup G) : Decidable (IsCyclic H) :=
  Classical.dec _

end SubgroupOrder

section SubgroupMoebiusAPI

open scoped SubgroupOrder

/-- The finite set `Finset.Icc ⊥ ⊤` of all subgroups of a finite group `G`. -/
noncomputable def subgroupFinset (G : Type*) [Group G] [Finite G] : Finset (Subgroup G) :=
  Finset.Icc ⊥ ⊤

/-- Definitional unfolding of `subgroupFinset`. -/
theorem subgroupFinset_def (G : Type*) [Group G] [Finite G] :
    subgroupFinset G = Finset.Icc ⊥ ⊤ := rfl

/-- Every subgroup of `G` belongs to `subgroupFinset G`. -/
@[simp]
theorem mem_subgroupFinset {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    H ∈ subgroupFinset G :=
  Finset.mem_Icc.mpr ⟨bot_le, le_top⟩

/-- Summing any additive-monoid-valued function over `subgroupFinset G` agrees with `finsum`. -/
theorem sum_subgroupFinset_eq_finsum {G M : Type*} [Group G] [Finite G] [AddCommMonoid M]
    (f : Subgroup G → M) :
    ∑ H ∈ subgroupFinset G, f H = ∑ᶠ H : Subgroup G, f H := by
  let _ : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  have huniv : subgroupFinset G = Finset.univ := by
    ext H
    simp
  rw [huniv, finsum_eq_sum_of_fintype]

/-- The zeta element `ζ` of the subgroup incidence algebra `IncidenceAlgebra ℤ (Subgroup G)`. -/
noncomputable def subgroupZetaElem (G : Type*) [Group G] : IncidenceAlgebra ℤ (Subgroup G) :=
  IncidenceAlgebra.zeta ℤ

/-- Definitional unfolding of `subgroupZetaElem`. -/
theorem subgroupZetaElem_def (G : Type*) [Group G] :
    subgroupZetaElem G = IncidenceAlgebra.zeta ℤ := rfl

/-- Pointwise evaluation of `subgroupZetaElem`. -/
@[simp, grind =]
theorem subgroupZetaElem_apply {G : Type*} [Group G] (H K : Subgroup G) :
    subgroupZetaElem G H K = if H ≤ K then 1 else 0 := rfl

/-- On comparable subgroups `H ≤ K`, `subgroupZetaElem G H K = 1`. -/
theorem subgroupZetaElem_of_le {G : Type*} [Group G] {H K : Subgroup G} (h : H ≤ K) :
    subgroupZetaElem G H K = 1 :=
  ite_eq_left h

/-- The Möbius element `μ_G` as an element of `IncidenceAlgebra ℤ (Subgroup G)`. -/
noncomputable def subgroupMuElem (G : Type*) [Group G] [Finite G] :
    IncidenceAlgebra ℤ (Subgroup G) :=
  IncidenceAlgebra.mu ℤ

/-- Definitional unfolding of `subgroupMuElem`. -/
theorem subgroupMuElem_def (G : Type*) [Group G] [Finite G] :
    subgroupMuElem G = IncidenceAlgebra.mu ℤ := rfl

/-- The canonical integer Möbius function `μ_G(H, K)` of the subgroup lattice of a finite group
`G`. -/
noncomputable def subgroupMu (G : Type*) [Group G] [Finite G] (H K : Subgroup G) : ℤ :=
  subgroupMuElem G H K

/-- Definitional unfolding of `subgroupMu`. -/
theorem subgroupMu_def (G : Type*) [Group G] [Finite G] (H K : Subgroup G) :
    subgroupMu G H K = subgroupMuElem G H K := rfl

/-- Pointwise evaluation of `subgroupMuElem` as `subgroupMu`. -/
@[simp, grind =]
theorem subgroupMuElem_apply {G : Type*} [Group G] [Finite G] (H K : Subgroup G) :
    subgroupMuElem G H K = subgroupMu G H K := rfl

/-- Right inverse identity `μ_G * ζ = 1` in `IncidenceAlgebra ℤ (Subgroup G)`. -/
@[simp]
theorem subgroupMuElem_mul_subgroupZetaElem (G : Type*) [Group G] [Finite G] :
    subgroupMuElem G * subgroupZetaElem G = 1 :=
  IncidenceAlgebra.mu_mul_zeta ℤ (Subgroup G)

/-- Left inverse identity `ζ * μ_G = 1` in `IncidenceAlgebra ℤ (Subgroup G)`. -/
@[simp]
theorem subgroupZetaElem_mul_subgroupMuElem (G : Type*) [Group G] [Finite G] :
    subgroupZetaElem G * subgroupMuElem G = 1 :=
  IncidenceAlgebra.zeta_mul_mu

/-- Diagonal evaluation `μ_G(H, H) = 1` of `subgroupMu`. -/
@[simp, grind =]
theorem subgroupMu_self {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    subgroupMu G H H = 1 :=
  IncidenceAlgebra.mu_self H

/-- When `H` is not contained in `K`, `subgroupMu G H K = 0`. -/
theorem subgroupMu_of_not_le {G : Type*} [Group G] [Finite G] {H K : Subgroup G} (h : ¬ H ≤ K) :
    subgroupMu G H K = 0 :=
  IncidenceAlgebra.apply_eq_zero_of_not_le h (subgroupMuElem G)

/-- Downward interval recurrence for `subgroupMu` when `H ≠ K`. -/
theorem subgroupMu_eq_neg_sum_Ico_of_ne {G : Type*} [Group G] [Finite G] {H K : Subgroup G}
    (h : H ≠ K) :
    subgroupMu G H K = -∑ L ∈ Finset.Ico H K, subgroupMu G H L :=
  IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne h

/-- Downward interval recurrence for `subgroupMu` when `H < K`. -/
theorem subgroupMu_eq_neg_sum_Ico_of_lt {G : Type*} [Group G] [Finite G] {H K : Subgroup G}
    (h : H < K) :
    subgroupMu G H K = -∑ L ∈ Finset.Ico H K, subgroupMu G H L :=
  subgroupMu_eq_neg_sum_Ico_of_ne h.ne

/-- Upward interval recurrence for `subgroupMu` when `H ≠ K`. -/
theorem subgroupMu_eq_neg_sum_Ioc_of_ne {G : Type*} [Group G] [Finite G] {H K : Subgroup G}
    (h : H ≠ K) :
    subgroupMu G H K = -∑ L ∈ Finset.Ioc H K, subgroupMu G L K :=
  IncidenceAlgebra.mu_eq_neg_sum_Ioc_of_ne h

/-- Upward interval recurrence for `subgroupMu` when `H < K`. -/
theorem subgroupMu_eq_neg_sum_Ioc_of_lt {G : Type*} [Group G] [Finite G] {H K : Subgroup G}
    (h : H < K) :
    subgroupMu G H K = -∑ L ∈ Finset.Ioc H K, subgroupMu G L K :=
  subgroupMu_eq_neg_sum_Ioc_of_ne h.ne

/-- Right Kronecker cancellation `∑_{H ≤ L ≤ K} μ_G(H, L) = δ(H, K)`. -/
theorem sum_Icc_subgroupMu_right {G : Type*} [Group G] [Finite G] (H K : Subgroup G) :
    ∑ L ∈ Finset.Icc H K, subgroupMu G H L = if H = K then 1 else 0 :=
  IncidenceAlgebra.sum_Icc_mu_right H K

/-- Left Kronecker cancellation `∑_{H ≤ L ≤ K} μ_G(L, K) = δ(H, K)`. -/
theorem sum_Icc_subgroupMu_left {G : Type*} [Group G] [Finite G] (H K : Subgroup G) :
    ∑ L ∈ Finset.Icc H K, subgroupMu G L K = if H = K then 1 else 0 :=
  IncidenceAlgebra.sum_Icc_mu_left H K

/-- Whenever `K` covers `H` in the subgroup lattice (`H ⋖ K`), `subgroupMu G H K = -1`. -/
theorem subgroupMu_of_covBy {G : Type*} [Group G] [Finite G] {H K : Subgroup G} (h : H ⋖ K) :
    subgroupMu G H K = -1 := by
  rw [subgroupMu_eq_neg_sum_Ico_of_lt h.lt]
  have hIco : Finset.Ico H K = {H} := by
    ext L
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    refine ⟨fun ⟨hHL, hLK⟩ ↦ eq_of_le_of_not_lt' hHL fun hlt ↦ h.2 hlt hLK, ?_⟩
    rintro rfl
    exact ⟨le_rfl, h.lt⟩
  rw [hIco, Finset.sum_singleton, subgroupMu_self]

/-- Group isomorphisms preserve the subgroup Möbius function `subgroupMu`. -/
theorem subgroupMu_map_mulEquiv {G G' : Type*} [Group G] [Finite G] [Group G'] [Finite G']
    (e : G ≃* G') (H K : Subgroup G) :
    subgroupMu G' (H.map e.toMonoidHom) (K.map e.toMonoidHom) = subgroupMu G H K :=
  e.mapSubgroup.mu_map H K

/-- Any `MulDistribMulAction` of a group `α` on `G` preserves `subgroupMu`. -/
theorem subgroupMu_pointwise_smul {α G : Type*} [Group α] [Group G] [Finite G]
    [MulDistribMulAction α G] (a : α) (H K : Subgroup G) :
    subgroupMu G (a • H) (a • K) = subgroupMu G H K := by
  rw [Subgroup.pointwise_smul_def, Subgroup.pointwise_smul_def]
  exact subgroupMu_map_mulEquiv (MulDistribMulAction.toMulEquiv G a) H K

/-- Conjugating subgroups by `MulAut.conj g` preserves `subgroupMu`. -/
@[simp]
theorem subgroupMu_conj_smul {G : Type*} [Group G] [Finite G] (g : G) (H K : Subgroup G) :
    subgroupMu G (MulAut.conj g • H) (MulAut.conj g • K) = subgroupMu G H K :=
  subgroupMu_pointwise_smul (MulAut.conj g) H K

/-- The `ConjAct G` action on `Subgroup G` preserves `subgroupMu`. -/
@[simp]
theorem subgroupMu_conjAct_smul {G : Type*} [Group G] [Finite G] (g : ConjAct G)
    (H K : Subgroup G) :
    subgroupMu G (g • H) (g • K) = subgroupMu G H K :=
  subgroupMu_pointwise_smul g H K

/-- Subgroup restriction invariance of `subgroupMu` along `L.subtype : L →* G`. -/
theorem subgroupMu_map_subtype {G : Type*} [Group G] [Finite G] (L : Subgroup G)
    (H K : Subgroup L) :
    subgroupMu L H K = subgroupMu G (H.map L.subtype) (K.map L.subtype) := by
  change IncidenceAlgebra.mu ℤ H K = IncidenceAlgebra.mu ℤ (H.map L.subtype) (K.map L.subtype)
  have h1 := (Subgroup.MapSubtype.orderIso L).mu_map (𝕜 := ℤ) H K
  have h2 : IncidenceAlgebra.mu ℤ (Subgroup.MapSubtype.orderIso L H)
      (Subgroup.MapSubtype.orderIso L K) =
      IncidenceAlgebra.mu ℤ (H.map L.subtype) (K.map L.subtype) :=
    IncidenceAlgebra.mu_subtype_of_ordConnected Set.ordConnected_Iic
      (Subgroup.MapSubtype.orderIso L H) (Subgroup.MapSubtype.orderIso L K)
  exact h1.symm.trans h2

/-- Pullback form of subgroup restriction invariance: for `H ≤ L` and `K ≤ L`, the Möbius function
of `Subgroup L` at `(H.subgroupOf L, K.subgroupOf L)` equals `subgroupMu G H K`. -/
theorem subgroupMu_subgroupOf {G : Type*} [Group G] [Finite G] {L H K : Subgroup G}
    (hHL : H ≤ L) (hKL : K ≤ L) :
    subgroupMu L (H.subgroupOf L) (K.subgroupOf L) = subgroupMu G H K := by
  rw [subgroupMu_map_subtype, Subgroup.map_subgroupOf_eq_of_le hHL,
    Subgroup.map_subgroupOf_eq_of_le hKL]

/-- Convex subposet invariance on `Subgroup G`: on any order-convex subset `U : Set (Subgroup G)`
(`U.OrdConnected`), the intrinsic Möbius function of `U` agrees with `subgroupMu G`. -/
theorem mu_subtype_eq_subgroupMu_of_ordConnected {G : Type*} [Group G] [Finite G]
    {U : Set (Subgroup G)} [DecidablePred (· ∈ U)] (hU : U.OrdConnected) (x y : U) :
    (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ U) x y = subgroupMu G x.1 y.1 :=
  IncidenceAlgebra.mu_subtype_of_ordConnected hU x y

end SubgroupMoebiusAPI

/-- Instance-independence of `subgroupMu`: for any `LocallyFiniteOrder (Subgroup G)` and
`DecidableEq (Subgroup G)` instances, `subgroupMu G H K` agrees with `IncidenceAlgebra.mu ℤ H K`. -/
theorem subgroupMu_eq_mu {G : Type*} [Group G] [Finite G]
    {instOrder : LocallyFiniteOrder (Subgroup G)} {instDec : DecidableEq (Subgroup G)}
    (H K : Subgroup G) :
    subgroupMu G H K = @IncidenceAlgebra.mu ℤ (Subgroup G) _ _ _ instOrder instDec H K := by
  let _ := instOrder
  let _ := instDec
  refine mu_eq_of_rec (subgroupMu G) subgroupMu_self (fun {A B} hne ↦ ?_) H K
  rw [subgroupMu_eq_neg_sum_Ico_of_ne hne]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext L
  rw [@Finset.mem_Ico (Subgroup G) _ SubgroupOrder.instLocallyFiniteOrderSubgroup, Finset.mem_Ico]

end Papers.arxiv_1907_00513
