module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Randazzo, "Arboretum for a
   generalization of Ramanujan polynomials", arXiv:1905.02083, https://arxiv.org/abs/1905.02083.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1905_02083.CayleyPhiBijection
public import Papers.arxiv_1905_02083.GregTheorem
public import Papers.arxiv_1905_02083.PlanarBijection
public import Papers.arxiv_1905_02083.PlanarTheorem
public import Papers.arxiv_1905_02083.Polynomials

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Ring

/-!
# Cayley Tree Expansion of $R_n$, $H_n$, Shor's Theorem, and Algebraic Bridge

This module completes the formalization of Sections 2, 4, and 5 of Lucas Randazzo, *"Arboretum for
a generalization of Ramanujan polynomials"* (`arXiv:1905.02083v1`), under standard Lean axioms:

1. **Fiber sums over `Sel T` (`greg.tex:348–356`)**: `gregWeight_phi`, `sum_sel_unl_impp`, and
   `sum_sel_gregWeight_phi`.
2. **Theorem 4.1 (Eq. (10), `greg.tex:325–331`)**:
   `shiftGenRamanujanPoly_eq_sum_cayleyTree`.
3. **Proposition 2.7 (Eq. (5), second equality, `greg.tex:205–211`)**:
   `sum_gregTree_eq_sum_cayleyTree` and `gregTreePoly_eq_sum_cayleyTree`.
4. **Shor's Theorem on Rooted Labelled Trees (`greg.tex:88`)**:
   `RootedTree`, `card_rootedTree`, `RootedTree.beta`, `RootedTree.impe`,
   `rootedTreeEquivCayleyTreeDegRootOne`, `impe_rootedTreeEquivCayleyTreeDegRootOne`,
   `cayleyPoly_eq_sum_cayleyTree_degRoot_one`, and `cayleyPoly_eq_sum_rootedTree`.
5. **Algebraic Bridge to Proposition 5.1 (`greg.tex:440`)**:
   `prop_capla_of_th_qn_main2`.

## Main declarations

- `gregWeight_phi`, `sum_sel_unl_impp`, `sum_sel_gregWeight_phi`
- `shiftGenRamanujanPoly_eq_sum_cayleyTree`
- `sum_gregTree_eq_sum_cayleyTree`, `gregTreePoly_eq_sum_cayleyTree`
- `RootedTree`, `instFintypeRootedTree`, `card_rootedTree`, `RootedTree.beta`, `RootedTree.impe`
- `rootedTreeEquivCayleyTreeDegRootOne`, `impe_rootedTreeEquivCayleyTreeDegRootOne`
- `cayleyPoly_eq_sum_cayleyTree_degRoot_one`, `cayleyPoly_eq_sum_rootedTree`
- `prop_capla_of_th_qn_main2`

## Source correspondence

- `greg.tex`:
  - Section 1 (`greg.tex:88`, Shor's theorem on rooted labelled trees and $C_n(y)$):
    `RootedTree`, `card_rootedTree`, `rootedTreeEquivCayleyTreeDegRootOne`,
    `cayleyPoly_eq_sum_cayleyTree_degRoot_one`, `cayleyPoly_eq_sum_rootedTree`.
  - Section 2 (Proposition 2.7, Eq. (5), second equality, `greg.tex:205–211`):
    `sum_gregTree_eq_sum_cayleyTree`, `gregTreePoly_eq_sum_cayleyTree`.
  - Section 4 (Theorem 4.1, Eq. (10), `greg.tex:325–356`):
    `gregWeight_phi`, `sum_sel_unl_impp`, `sum_sel_gregWeight_phi`,
    `shiftGenRamanujanPoly_eq_sum_cayleyTree`.
  - Section 5 (Proposition 5.1, change-of-variables derivation, `greg.tex:440`):
    `prop_capla_of_th_qn_main2`.

## Formalization notes

None for the definitions and theorems formalized in this module.
-/

public section

namespace Papers.arxiv_1905_02083

open Finset MvPolynomial

/-! ### 1. Fiber Sums over `Sel T` and Theorem 4.1 -/

section MainTheoremTwo

/-- Four-variable monomial weight of `phi S` expressed in terms of `T` and `S`
(`greg.tex:348–353`). -/
theorem gregWeight_phi {n : ℕ} {T : CayleyTree (n + 1)} (S : Sel T) :
    gregWeight (phi S) =
      X 1 ^ (∑ a ∈ T.imppSet, (S.1 a).card) *
        X 3 ^ (T.imppSet.filter fun a ↦
          ∃ ha : a ∈ T.imppSet, T.maxImproperChild a ha ∉ S.1 a).card *
        X 0 ^ (T.degRoot - 1) * X 2 ^ (T.lead - T.degRoot - 1) := by
  rw [gregWeight_apply, unl_phi, impp_phi, degRoot_phi, lead_phi]

private noncomputable def selImppPiEquiv {n : ℕ} (T : CayleyTree n) :
    Sel T ≃ ∀ a : T.imppSet, (T.improperChildren a.1).powerset where
  toFun S a := ⟨S.1 a.1, Finset.mem_powerset.mpr (S.2 a.1)⟩
  invFun g := ⟨fun a ↦ if ha : a ∈ T.imppSet then (g ⟨a, ha⟩).1 else ∅, fun a ↦ by
    dsimp only; split_ifs with ha
    · exact Finset.mem_powerset.mp (g ⟨a, ha⟩).2
    · exact Finset.empty_subset _⟩
  left_inv S := Sel.ext fun a ↦ by
    dsimp only; split_ifs with ha
    · rfl
    · exact (S.apply_eq_empty_of_notMem_imppSet ha).symm
  right_inv g := funext fun ⟨a, ha⟩ ↦ Subtype.ext (by dsimp only; rw [dite_eq_left ha])

/-- Fiber sum of `y ^ (phi S).unl * t ^ (phi S).impp` over `S : Sel T` (`greg.tex:354–356`). -/
theorem sum_sel_unl_impp {n : ℕ} (T : CayleyTree n) :
    (∑ S : Sel T, (X 1 : MvPolynomial (Fin 4) ℤ) ^ (phi S).unl * X 3 ^ (phi S).impp) =
      (X 1 + 1) ^ (T.impe - T.impp) * (X 1 + X 3) ^ T.impp := by
  classical
  let e : Sel T ≃ ∀ a : T.imppSet, (T.improperChildren a.1).powerset := selImppPiEquiv T
  have himpp_card : ∀ S : Sel T,
      (T.imppSet.filter fun a ↦ ∃ ha : a ∈ T.imppSet, T.maxImproperChild a ha ∉ S.1 a).card =
        ∑ a : T.imppSet, if T.maxImproperChild a.1 a.2 ∉ (e S a).1 then 1 else 0 := fun S ↦ by
    rw [Finset.card_filter, Finset.univ_eq_attach, ← Finset.sum_attach T.imppSet
      (fun a ↦ if ∃ ha : a ∈ T.imppSet, T.maxImproperChild a ha ∉ S.1 a then 1 else 0)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [e, selImppPiEquiv]
    simp only [a.2, exists_true_left]
    rfl
  have hunl_card : ∀ S : Sel T,
      (∑ a ∈ T.imppSet, (S.1 a).card) = ∑ a : T.imppSet, (e S a).1.card := fun S ↦ by
    rw [Finset.univ_eq_attach, ← Finset.sum_attach T.imppSet fun a ↦ (S.1 a).card]
    rfl
  have hterm : ∀ S : Sel T,
      (X 1 : MvPolynomial (Fin 4) ℤ) ^ (phi S).unl * X 3 ^ (phi S).impp =
        ∏ a : T.imppSet, (X 1 : MvPolynomial (Fin 4) ℤ) ^ (e S a).1.card *
          (if T.maxImproperChild a.1 a.2 ∉ (e S a).1 then X 3 else 1) := fun S ↦ by
    rw [unl_phi, impp_phi, hunl_card S, himpp_card S, Finset.prod_mul_distrib,
      ← Finset.prod_pow_eq_pow_sum]
    congr 1
    simp only [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      Finset.card_filter]
  rw [Finset.sum_congr rfl fun S _ ↦ hterm S]
  rw [Fintype.sum_equiv e _ (fun f ↦ ∏ a : T.imppSet,
      (X 1 : MvPolynomial (Fin 4) ℤ) ^ (f a).1.card *
        (if T.maxImproperChild a.1 a.2 ∉ (f a).1 then X 3 else 1)) (fun _ ↦ rfl)]
  rw [← Fintype.prod_sum (fun (a : T.imppSet) (U : (T.improperChildren a.1).powerset) ↦
    (X 1 : MvPolynomial (Fin 4) ℤ) ^ U.1.card *
      (if T.maxImproperChild a.1 a.2 ∉ U.1 then X 3 else 1))]
  have hfac : ∀ a : T.imppSet,
      (∑ U : (T.improperChildren a.1).powerset,
        (X 1 : MvPolynomial (Fin 4) ℤ) ^ U.1.card *
          (if T.maxImproperChild a.1 a.2 ∉ U.1 then X 3 else 1)) =
        (X 1 + 1) ^ ((T.improperChildren a.1).card - 1) * (X 1 + X 3) := fun a ↦ by
    let m := T.maxImproperChild a.1 a.2
    have hm_mem : m ∈ T.improperChildren a.1 := T.maxImproperChild_mem a.1 a.2
    let P := (T.improperChildren a.1).erase m
    have hm_notin : m ∉ P := Finset.notMem_erase m _
    have hins : insert m P = T.improperChildren a.1 := Finset.insert_erase hm_mem
    have hPcard : P.card = (T.improperChildren a.1).card - 1 := Finset.card_erase_of_mem hm_mem
    have hsum_pow : ∀ (Q : Finset (LabVert n)) (x : MvPolynomial (Fin 4) ℤ),
        ∑ U ∈ Q.powerset, x ^ U.card = (x + 1) ^ Q.card := by
      intro Q x; induction Q using Finset.induction_on with
      | empty => simp
      | insert z s hz ih =>
        rw [Finset.sum_powerset_insert hz, Finset.card_insert_of_notMem hz, pow_succ, ih]
        have h2 : ∑ t ∈ s.powerset, x ^ (insert z t).card =
            (∑ t ∈ s.powerset, x ^ t.card) * x := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          rw [Finset.card_insert_of_notMem fun h ↦ hz (Finset.mem_powerset.mp ht h), pow_succ]
        rw [h2, ih]; ring
    rw [Finset.sum_coe_sort (T.improperChildren a.1).powerset (fun U ↦
      (X 1 : MvPolynomial (Fin 4) ℤ) ^ U.card * (if m ∉ U then X 3 else 1)),
      ← hins, Finset.sum_powerset_insert hm_notin]
    have hs1 : ∑ t ∈ P.powerset, (X 1 : MvPolynomial (Fin 4) ℤ) ^ t.card *
        (if m ∉ t then X 3 else 1) = (X 1 + 1) ^ P.card * X 3 := by
      have hc : ∑ t ∈ P.powerset, (X 1 : MvPolynomial (Fin 4) ℤ) ^ t.card *
          (if m ∉ t then X 3 else 1) =
          ∑ t ∈ P.powerset, (X 1 : MvPolynomial (Fin 4) ℤ) ^ t.card * X 3 := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hmt : m ∉ t := fun h ↦ hm_notin (Finset.mem_powerset.mp ht h)
        simp [hmt]
      rw [hc, ← Finset.sum_mul, hsum_pow]
    have hs2 : ∑ t ∈ P.powerset, (X 1 : MvPolynomial (Fin 4) ℤ) ^ (insert m t).card *
        (if m ∉ insert m t then X 3 else 1) = (X 1 + 1) ^ P.card * X 1 := by
      have hc : ∑ t ∈ P.powerset, (X 1 : MvPolynomial (Fin 4) ℤ) ^ (insert m t).card *
          (if m ∉ insert m t then X 3 else 1) =
          ∑ t ∈ P.powerset, (X 1 : MvPolynomial (Fin 4) ℤ) ^ t.card * X 1 := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hmt : m ∉ t := fun h ↦ hm_notin (Finset.mem_powerset.mp ht h)
        rw [Finset.card_insert_of_notMem hmt, pow_succ]
        simp
      rw [hc, ← Finset.sum_mul, hsum_pow]
    rw [hs1, hs2, hPcard, hins]; ring
  have hprod_pow :
      (∏ a : T.imppSet, (X 1 + 1 : MvPolynomial (Fin 4) ℤ) ^ ((T.improperChildren a.1).card - 1)) =
        (X 1 + 1) ^ ∑ a : T.imppSet, ((T.improperChildren a.1).card - 1) := by
    induction (Finset.univ : Finset T.imppSet) using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx, pow_add, ih]
  rw [Finset.prod_congr rfl fun a _ ↦ hfac a, Finset.prod_mul_distrib, hprod_pow,
    Finset.prod_const, Finset.card_univ, Fintype.card_coe, T.card_imppSet]
  congr 1
  have hle : ∀ a ∈ T.imppSet, 1 ≤ (T.improperChildren a).card := fun a ha ↦
    Finset.one_le_card.mpr ((T.mem_imppSet_iff_improperChildren_nonempty).mp ha)
  have hsum_sub : (∑ a : T.imppSet, ((T.improperChildren a.1).card - 1)) =
      T.impe - T.impp := by
    rw [Finset.univ_eq_attach,
      Finset.sum_attach T.imppSet (fun a ↦ (T.improperChildren a).card - 1),
      Finset.sum_tsub_distrib T.imppSet hle,
      T.sum_card_improperChildren_eq_impe, Finset.sum_const, T.card_imppSet, smul_eq_mul, mul_one]
  rw [hsum_sub]

/-- Full four-variable monomial fiber sum over `S : Sel T` for `T : CayleyTree (n + 1)`
(`greg.tex:353–356`). -/
theorem sum_sel_gregWeight_phi {n : ℕ} (T : CayleyTree (n + 1)) :
    (∑ S : Sel T, gregWeight (phi S)) =
      (X 1 + 1) ^ (T.impe - T.impp) * (X 1 + X 3) ^ T.impp *
        X 0 ^ (T.degRoot - 1) * X 2 ^ (T.lead - T.degRoot - 1) := by
  have hcongr : (∑ S : Sel T, gregWeight (phi S)) =
      (∑ S : Sel T, (X 1 : MvPolynomial (Fin 4) ℤ) ^ (phi S).unl * X 3 ^ (phi S).impp) *
        (X 0 ^ (T.degRoot - 1) * X 2 ^ (T.lead - T.degRoot - 1)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [gregWeight_apply, degRoot_phi, lead_phi]
    ring
  rw [hcongr, sum_sel_unl_impp]
  ring

/-- Theorem 4.1 (Eq. (10), `greg.tex:325–331`): Cayley tree
generating function expansion of `shiftGenRamanujanPoly n` for all `n ≥ 1`. -/
theorem shiftGenRamanujanPoly_eq_sum_cayleyTree {n : ℕ} (hn : 1 ≤ n) :
    shiftGenRamanujanPoly n =
      ∑ T : CayleyTree (n + 1),
        (X 1 + 1) ^ (T.impe - T.impp) * (X 1 + X 3) ^ T.impp *
          X 0 ^ (T.degRoot - 1) * X 2 ^ (T.lead - T.degRoot - 1) := by
  rw [shiftGenRamanujanPoly_eq_sum_gregTree hn]
  simp_rw [← gregWeight_apply]
  rw [Fintype.sum_equiv (cayleySelEquivGregTree (n + 1)).symm
    (fun G ↦ gregWeight G)
    (fun p : (Σ T : CayleyTree (n + 1), Sel T) ↦ gregWeight (phi p.2))
    (fun G ↦ congrArg gregWeight
      (((cayleySelEquivGregTree_apply (n + 1) _).symm).trans
        ((cayleySelEquivGregTree (n + 1)).apply_symm_apply G)).symm)]
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun T _ ↦ sum_sel_gregWeight_phi T

end MainTheoremTwo

/-! ### 2. Proposition 2.7 (Eq. (5), Second Equality) -/

section PropositionH

/-- Combinatorial identity `\sum_{T ∈ G_n} y^{unl(T)} = \sum_{T ∈ C_n} (1 + y)^{impe(T)}`
for all `n : ℕ` (`greg.tex:209`). -/
theorem sum_gregTree_eq_sum_cayleyTree (n : ℕ) :
    (∑ T : GregTree n, (Polynomial.X : Polynomial ℤ) ^ T.unl) =
      ∑ T : CayleyTree n, (1 + Polynomial.X) ^ T.impe := by
  rw [Fintype.sum_equiv (cayleySelEquivGregTree n).symm
    (fun G : GregTree n ↦ (Polynomial.X : Polynomial ℤ) ^ G.unl)
    (fun p : (Σ T : CayleyTree n, Sel T) ↦ (Polynomial.X : Polynomial ℤ) ^ (phi p.2).unl)
    (fun G ↦ congrArg (fun T : GregTree n ↦ (Polynomial.X : Polynomial ℤ) ^ T.unl)
      (((cayleySelEquivGregTree_apply n _).symm).trans
        ((cayleySelEquivGregTree n).apply_symm_apply G)).symm)]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hev := congrArg (eval₂ Polynomial.C ![1, Polynomial.X, 1, 1]) (sum_sel_unl_impp T)
  simp only [eval₂_sum, eval₂_mul, eval₂_pow, eval₂_add, eval₂_X, eval₂_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.tail_cons, Matrix.cons_val_three, one_pow, mul_one] at hev
  rw [hev, add_comm (Polynomial.X : Polynomial ℤ) 1, ← pow_add,
    Nat.sub_add_cancel T.impp_le_impe]

/-- Proposition 2.7 (Eq. (5), second equality, `greg.tex:205–211`):
`H_n(y) = \sum_{T ∈ C_n} (1 + y)^{impe(T)}` for all `n ≥ 1`. -/
theorem gregTreePoly_eq_sum_cayleyTree {n : ℕ} (hn : 1 ≤ n) :
    gregTreePoly n = ∑ T : CayleyTree n, (1 + Polynomial.X) ^ T.impe :=
  (gregTreePoly_eq_sum_gregTree hn).trans (sum_gregTree_eq_sum_cayleyTree n)

end PropositionH

/-! ### 3. Shor's Theorem on Rooted Labelled Trees (`greg.tex:88`) -/

section ShorTheorem

/-- A rooted labelled tree on `LabVert n` with an arbitrary root vertex `root : LabVert n`. -/
@[ext] structure RootedTree (n : ℕ) : Type where
  /-- Chosen root vertex in `LabVert n`. -/
  root : LabVert n
  /-- Underlying `SimpleGraph` on `LabVert n`. -/
  graph : SimpleGraph (LabVert n)
  /-- Witness that `graph` is a tree. -/
  isTree : graph.IsTree

/-- Equivalence between `RootedTree n` and `LabVert n × CayleyTree n`. -/
def rootedTreeEquivProdCayleyTree (n : ℕ) :
    RootedTree n ≃ LabVert n × CayleyTree n where
  toFun T := ⟨T.root, ⟨T.graph, T.isTree⟩⟩
  invFun p := ⟨p.1, p.2.graph, p.2.isTree⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFintypeRootedTree (n : ℕ) : Fintype (RootedTree n) :=
  Fintype.ofEquiv (LabVert n × CayleyTree n) (rootedTreeEquivProdCayleyTree n).symm

/-- Enumeration of rooted labelled trees on `[n]`: for `1 ≤ n`,
`Fintype.card (RootedTree n) = n ^ (n - 1)`. -/
theorem card_rootedTree {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (RootedTree n) = n ^ (n - 1) := by
  rw [Fintype.card_congr (rootedTreeEquivProdCayleyTree n), Fintype.card_prod,
    card_labVert, card_cayleyTree n hn]
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => simp
    | succ k =>
      rw [show k + 1 + 1 - 2 = k by omega, show k + 1 + 1 - 1 = k + 1 by omega, pow_succ']

namespace RootedTree

/-- Finset of descendants of `i` in `T : RootedTree n`. -/
@[expose] noncomputable def descendants {n : ℕ} (T : RootedTree n) (i : LabVert n) :
    Finset (LabVert n) := by
  classical exact Finset.univ.filter fun j ↦ T.isTree.IsAncestor T.root i j

@[simp, grind =]
theorem mem_descendants_iff {n : ℕ} (T : RootedTree n) {i j : LabVert n} :
    j ∈ T.descendants i ↔ T.isTree.IsAncestor T.root i j := by
  classical simp [descendants]

theorem self_mem_descendants {n : ℕ} (T : RootedTree n) (i : LabVert n) :
    i ∈ T.descendants i :=
  (mem_descendants_iff T).mpr (T.isTree.isAncestor_refl T.root i)

/-- Minimum descendant label $\beta_T(i)$ of vertex `i` in `T : RootedTree n`. -/
@[expose] noncomputable def beta {n : ℕ} (T : RootedTree n) (i : LabVert n) : ℕ :=
  ((T.descendants i).min' ⟨i, T.self_mem_descendants i⟩).1

/-- Definitional characterization of `RootedTree.beta`. -/
theorem beta_def {n : ℕ} (T : RootedTree n) (i : LabVert n) :
    T.beta i = ((T.descendants i).min' ⟨i, T.self_mem_descendants i⟩).1 := rfl

theorem beta_eq_iff {n : ℕ} (T : RootedTree n) {i : LabVert n} {m : ℕ} :
    T.beta i = m ↔
      (∃ j ∈ T.descendants i, j.1 = m) ∧ ∀ j ∈ T.descendants i, m ≤ j.1 := by
  refine ⟨fun h ↦ ⟨⟨_, Finset.min'_mem _ _, h⟩, fun j hj ↦ h ▸ Finset.min'_le _ j hj⟩, ?_⟩
  rintro ⟨⟨j, hj, rfl⟩, hle⟩
  exact le_antisymm (Finset.min'_le _ j hj) (hle _ (Finset.min'_mem _ _))

/-- Number of improper edges $\mathrm{impe}(T)$ in a rooted labelled tree `T : RootedTree n`. -/
noncomputable def impe {n : ℕ} (T : RootedTree n) : ℕ := by
  classical
  exact (Finset.univ.filter fun j : LabVert n ↦
    j ≠ T.root ∧ T.beta j < (T.isTree.treeParent T.root j).1).card

/-- Characterization of `RootedTree.impe` as the cardinality of non-root vertices with
`T.beta j < (T.isTree.treeParent T.root j).1`. -/
theorem impe_eq_ncard {n : ℕ} (T : RootedTree n) :
    T.impe = {j : LabVert n | j ≠ T.root ∧ T.beta j < (T.isTree.treeParent T.root j).1}.ncard := by
  classical
  rw [impe, Set.ncard_eq_toFinset_card']
  congr 1; ext j; simp

end RootedTree

private def shiftLabVert {n : ℕ} (i : LabVert n) : LabVert (n + 1) :=
  ⟨i.1 + 1, by have := i.2; omega, by have := i.2; omega⟩

private theorem shiftLabVert_val {n : ℕ} (i : LabVert n) : (shiftLabVert i).1 = i.1 + 1 := rfl

private theorem shiftLabVert_injective (n : ℕ) : Function.Injective (@shiftLabVert n) :=
  fun _ _ h ↦ Subtype.ext (Nat.succ.inj (congrArg Subtype.val h))

private theorem shiftLabVert_ne_root (n : ℕ) (i : LabVert n) :
    shiftLabVert i ≠ rootVert (Nat.succ_pos n) := fun h ↦ by
  have := congrArg Subtype.val h
  change i.1 + 1 = 1 at this
  have := i.2.1
  omega

private def shiftLabVertEquivCompl (n : ℕ) :
    LabVert n ≃ {x : LabVert (n + 1) // x ≠ rootVert (Nat.succ_pos n)} where
  toFun i := ⟨shiftLabVert i, shiftLabVert_ne_root n i⟩
  invFun x := ⟨x.1.1 - 1, by
    have hx := x.1.2
    have hne : x.1.1 ≠ 1 := fun h ↦ x.2 (Subtype.ext h)
    omega, by have hx := x.1.2; omega⟩
  left_inv i := Subtype.ext (Nat.add_sub_cancel i.1 1)
  right_inv x := Subtype.ext (Subtype.ext (by
    have hx := x.1.2
    have hne : x.1.1 ≠ 1 := fun h ↦ x.2 (Subtype.ext h)
    change (x.1.1 - 1) + 1 = x.1.1
    omega))

@[simp]
private theorem shiftLabVertEquivCompl_apply_val (n : ℕ) (i : LabVert n) :
    (shiftLabVertEquivCompl n i).1 = shiftLabVert i := rfl

private theorem cayleyTree_degRoot_eq_one_iff {n : ℕ} (T : CayleyTree (n + 1)) :
    T.degRoot = 1 ↔ ∃ w : LabVert (n + 1), T.graph.neighborSet T.root = {w} := by
  classical
  have hset : (T.children T.root : Set (LabVert (n + 1))) = T.graph.neighborSet T.root := by
    ext x
    rw [Finset.mem_coe, T.mem_children_iff, SimpleGraph.mem_neighborSet, T.isTree.isChild_def]
    exact ⟨fun h ↦ h.1, fun hadj ↦ ⟨hadj, T.isTree.isAncestor_root T.root x⟩⟩
  rw [T.degRoot_def, ← Set.ncard_coe_finset, hset, Set.ncard_eq_one]

private noncomputable def cayleyDegRootOneEquivSigma (n : ℕ) :
    {T : CayleyTree (n + 1) // T.degRoot = 1} ≃
      (_w : {x : LabVert (n + 1) // x ≠ rootVert (Nat.succ_pos n)}) ×
        {G' : SimpleGraph {x : LabVert (n + 1) // x ≠ rootVert (Nat.succ_pos n)} //
          G'.IsTree} where
  toFun T :=
    let h := (cayleyTree_degRoot_eq_one_iff T.1).mp T.2
    let w := Classical.choose h
    have hw_set : T.1.graph.neighborSet (rootVert (Nat.succ_pos n)) = {w} :=
      Classical.choose_spec h
    have hadj : T.1.graph.Adj (rootVert (Nat.succ_pos n)) w := by
      rw [← SimpleGraph.mem_neighborSet, hw_set]; exact Set.mem_singleton w
    let hw : w ≠ rootVert (Nat.succ_pos n) := hadj.ne'
    ⟨⟨w, hw⟩, SimpleGraph.attachLeafTreeEquiv hw ⟨T.1.graph, T.1.isTree, hw_set⟩⟩
  invFun p :=
    let T' := (SimpleGraph.attachLeafTreeEquiv p.1.2).symm p.2
    ⟨⟨T'.1, T'.2.1⟩, (cayleyTree_degRoot_eq_one_iff ⟨T'.1, T'.2.1⟩).mpr ⟨p.1.1, T'.2.2⟩⟩
  left_inv := fun ⟨T, hT⟩ ↦ by
    dsimp only
    let h := (cayleyTree_degRoot_eq_one_iff T).mp hT
    let w := Classical.choose h
    have hw_set : T.graph.neighborSet (rootVert (Nat.succ_pos n)) = {w} :=
      Classical.choose_spec h
    have hadj : T.graph.Adj (rootVert (Nat.succ_pos n)) w := by
      rw [← SimpleGraph.mem_neighborSet, hw_set]; exact Set.mem_singleton w
    have hw : w ≠ rootVert (Nat.succ_pos n) := hadj.ne'
    ext x y
    change ((SimpleGraph.attachLeafTreeEquiv hw).symm
      (SimpleGraph.attachLeafTreeEquiv hw ⟨T.graph, T.isTree, hw_set⟩)).1.Adj x y ↔
      T.graph.Adj x y
    rw [Equiv.symm_apply_apply]
  right_inv := fun ⟨⟨w, hw⟩, G'⟩ ↦ by
    dsimp only
    set T' := (SimpleGraph.attachLeafTreeEquiv hw).symm G'
    have h : (⟨T'.1, T'.2.1⟩ : CayleyTree (n + 1)).degRoot = 1 :=
      (cayleyTree_degRoot_eq_one_iff ⟨T'.1, T'.2.1⟩).mpr ⟨w, T'.2.2⟩
    let hex := (cayleyTree_degRoot_eq_one_iff ⟨T'.1, T'.2.1⟩).mp h
    let w₁ := Classical.choose hex
    have hw₁_set : T'.1.neighborSet (rootVert (Nat.succ_pos n)) = {w₁} :=
      Classical.choose_spec hex
    have hw_eq : w₁ = w := Set.singleton_eq_singleton_iff.mp (hw₁_set.symm.trans T'.2.2)
    have hadj₁ : T'.1.Adj (rootVert (Nat.succ_pos n)) w₁ := by
      rw [← SimpleGraph.mem_neighborSet, hw₁_set]; exact Set.mem_singleton w₁
    have hfst : (⟨w₁, hadj₁.ne'⟩ : {x : LabVert (n + 1) // x ≠ rootVert (Nat.succ_pos n)}) =
        ⟨w, hw⟩ := Subtype.ext hw_eq
    refine Sigma.ext hfst ?_
    clear_value w₁
    subst w₁
    exact heq_of_eq ((SimpleGraph.attachLeafTreeEquiv hw).apply_symm_apply G')

private noncomputable def simpleGraphEquivOfEquiv {V W : Type*} (e : V ≃ W) :
    {G : SimpleGraph V // G.IsTree} ≃ {H : SimpleGraph W // H.IsTree} where
  toFun G := ⟨G.1.map e.toEmbedding, (SimpleGraph.Iso.map e G.1).isTree_iff.mp G.2⟩
  invFun H := ⟨H.1.map e.symm.toEmbedding, (SimpleGraph.Iso.map e.symm H.1).isTree_iff.mp H.2⟩
  left_inv G := Subtype.ext <| SimpleGraph.ext <| funext₂ fun (x y : V) ↦ propext <| by
    have h1 := (SimpleGraph.Iso.map e.symm (G.1.map e.toEmbedding)).map_rel_iff
      (a := e x) (b := e y)
    have h2 := (SimpleGraph.Iso.map e G.1).map_rel_iff (a := x) (b := y)
    simp only [SimpleGraph.Iso.map_apply, Equiv.symm_apply_apply] at h1 h2
    exact h1.trans h2
  right_inv H := Subtype.ext <| SimpleGraph.ext <| funext₂ fun (x y : W) ↦ propext <| by
    have h1 := (SimpleGraph.Iso.map e (H.1.map e.symm.toEmbedding)).map_rel_iff
      (a := e.symm x) (b := e.symm y)
    have h2 := (SimpleGraph.Iso.map e.symm H.1).map_rel_iff (a := x) (b := y)
    simp only [SimpleGraph.Iso.map_apply, Equiv.apply_symm_apply] at h1 h2
    exact h1.trans h2

/-- Bijection between `RootedTree n` and `{T : CayleyTree (n + 1) // T.degRoot = 1}`
attaching vertex `1` as the unique child-parent of `T.root + 1` and shifting labels `i ↦ i + 1`
(`greg.tex:88`). -/
noncomputable def rootedTreeEquivCayleyTreeDegRootOne (n : ℕ) :
    RootedTree n ≃ {T : CayleyTree (n + 1) // T.degRoot = 1} :=
  let e1 : RootedTree n ≃
      (_w : {x : LabVert (n + 1) // x ≠ rootVert (Nat.succ_pos n)}) ×
        {G' : SimpleGraph {x : LabVert (n + 1) // x ≠ rootVert (Nat.succ_pos n)} //
          G'.IsTree} :=
    { toFun := fun T ↦
        ⟨shiftLabVertEquivCompl n T.root,
          simpleGraphEquivOfEquiv (shiftLabVertEquivCompl n) ⟨T.graph, T.isTree⟩⟩
      invFun := fun p ↦
        let G := (simpleGraphEquivOfEquiv (shiftLabVertEquivCompl n)).symm p.2
        ⟨(shiftLabVertEquivCompl n).symm p.1, G.1, G.2⟩
      left_inv := fun T ↦ by
        rcases T with ⟨r, G, hG⟩
        dsimp only
        have hG' : ((simpleGraphEquivOfEquiv (shiftLabVertEquivCompl n)).symm
            (simpleGraphEquivOfEquiv (shiftLabVertEquivCompl n) ⟨G, hG⟩)).1 = G :=
          congrArg Subtype.val
            ((simpleGraphEquivOfEquiv (shiftLabVertEquivCompl n)).left_inv ⟨G, hG⟩)
        exact RootedTree.ext ((shiftLabVertEquivCompl n).left_inv r) hG'
      right_inv := fun ⟨w, G'⟩ ↦ by
        dsimp only
        refine Sigma.ext ((shiftLabVertEquivCompl n).right_inv w) ?_
        exact heq_of_eq ((simpleGraphEquivOfEquiv (shiftLabVertEquivCompl n)).right_inv G') }
  e1.trans (cayleyDegRootOneEquivSigma n).symm

private theorem rootedTreeEquivCayleyTreeDegRootOne_graph_eq {n : ℕ} (T : RootedTree n) :
    (rootedTreeEquivCayleyTreeDegRootOne n T).1.graph =
      SimpleGraph.attachLeaf (rootVert (Nat.succ_pos n)) (shiftLabVert T.root)
        (T.graph.map (shiftLabVertEquivCompl n).toEmbedding) := by
  dsimp [rootedTreeEquivCayleyTreeDegRootOne, cayleyDegRootOneEquivSigma, simpleGraphEquivOfEquiv]
  rfl

private theorem attachLeaf_adj_shift {n : ℕ} (T : RootedTree n) {u v : LabVert n}
    (huv : T.graph.Adj u v) :
    (SimpleGraph.attachLeaf (rootVert (Nat.succ_pos n)) (shiftLabVert T.root)
      (T.graph.map (shiftLabVertEquivCompl n).toEmbedding)).Adj
        (shiftLabVert u) (shiftLabVert v) := by
  have hcoe := SimpleGraph.attachLeaf_adj_coe (rootVert (Nat.succ_pos n)) (shiftLabVert T.root)
    (T.graph.map (shiftLabVertEquivCompl n).toEmbedding)
    (shiftLabVertEquivCompl n u) (shiftLabVertEquivCompl n v)
  change (SimpleGraph.attachLeaf (rootVert (Nat.succ_pos n)) (shiftLabVert T.root)
      (T.graph.map (shiftLabVertEquivCompl n).toEmbedding)).Adj
    (shiftLabVertEquivCompl n u) (shiftLabVertEquivCompl n v)
  rw [hcoe, SimpleGraph.map_adj (shiftLabVertEquivCompl n).toEmbedding]
  exact ⟨u, v, huv, rfl, rfl⟩

private theorem attachLeaf_uniquePath_shift {n : ℕ} (T : RootedTree n) (i : LabVert n) :
    let T' := (rootedTreeEquivCayleyTreeDegRootOne n T).1
    let r₀ := rootVert (Nat.succ_pos n)
    let hom : T.graph →g T'.graph :=
      { toFun := shiftLabVert
        map_rel' := fun huv ↦ by
          rw [rootedTreeEquivCayleyTreeDegRootOne_graph_eq T]
          exact attachLeaf_adj_shift T huv }
    (T'.isTree.uniquePath (shiftLabVert T.root) (shiftLabVert i) =
        (T.isTree.uniquePath T.root i).map hom) ∧
      ∃ hadj : T'.graph.Adj r₀ (shiftLabVert T.root),
        T'.isTree.uniquePath r₀ (shiftLabVert i) =
          SimpleGraph.Walk.cons hadj ((T.isTree.uniquePath T.root i).map hom) := by
  intro T' r₀ hom
  have hp_map : ((T.isTree.uniquePath T.root i).map hom).IsPath :=
    (T.isTree.uniquePath_isPath T.root i).map (shiftLabVert_injective n)
  have h1 : T'.isTree.uniquePath (shiftLabVert T.root) (shiftLabVert i) =
      (T.isTree.uniquePath T.root i).map hom :=
    (T'.isTree.uniquePath_eq_of_isPath hp_map).symm
  have hr₀_notin : r₀ ∉ ((T.isTree.uniquePath T.root i).map hom).support := by
    rw [SimpleGraph.Walk.support_map, List.mem_map]
    rintro ⟨v, _, hv⟩
    exact shiftLabVert_ne_root n v hv
  have hadj : T'.graph.Adj r₀ (shiftLabVert T.root) := by
    rw [rootedTreeEquivCayleyTreeDegRootOne_graph_eq T, SimpleGraph.attachLeaf_adj_left]
    exact ⟨rfl, (shiftLabVert_ne_root n T.root).symm⟩
  have h2 : T'.isTree.uniquePath r₀ (shiftLabVert i) =
      SimpleGraph.Walk.cons hadj ((T.isTree.uniquePath T.root i).map hom) :=
    (T'.isTree.uniquePath_eq_of_isPath (hp_map.cons hr₀_notin)).symm
  exact ⟨h1, hadj, h2⟩

private theorem shift_mem_descendants_iff {n : ℕ} (T : RootedTree n) (i j : LabVert n) :
    shiftLabVert j ∈ (rootedTreeEquivCayleyTreeDegRootOne n T).1.descendants (shiftLabVert i) ↔
      j ∈ T.descendants i := by
  rw [(rootedTreeEquivCayleyTreeDegRootOne n T).1.mem_descendants_iff, T.mem_descendants_iff,
    (rootedTreeEquivCayleyTreeDegRootOne n T).1.isTree.isAncestor_def, T.isTree.isAncestor_def]
  have hroot : (rootedTreeEquivCayleyTreeDegRootOne n T).1.root = rootVert (Nat.succ_pos n) := rfl
  obtain ⟨_, hadj, hpath⟩ := attachLeaf_uniquePath_shift T j
  rw [hroot, hpath, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_map, List.mem_cons]
  constructor
  · rintro (h | h)
    · exact absurd h (shiftLabVert_ne_root n i)
    · rcases List.mem_map.mp h with ⟨v, hv, hvi⟩
      exact (shiftLabVert_injective n hvi) ▸ hv
  · intro hi
    exact Or.inr (List.mem_map_of_mem hi)

private theorem descendants_shiftLabVert {n : ℕ} (T : RootedTree n) (i : LabVert n) :
    (rootedTreeEquivCayleyTreeDegRootOne n T).1.descendants (shiftLabVert i) =
      (T.descendants i).image shiftLabVert := by
  ext x
  rw [Finset.mem_image]
  rcases eq_or_ne x (rootVert (Nat.succ_pos n)) with rfl | hx
  · constructor
    · intro hmem
      have hroot : (rootedTreeEquivCayleyTreeDegRootOne n T).1.root =
          rootVert (Nat.succ_pos n) := rfl
      rw [CayleyTree.mem_descendants_iff, hroot] at hmem
      exact absurd
        ((rootedTreeEquivCayleyTreeDegRootOne n T).1.isTree.isAncestor_root_iff.mp hmem)
        (shiftLabVert_ne_root n i)
    · rintro ⟨j, _, hj⟩
      exact absurd hj (shiftLabVert_ne_root n j)
  · obtain ⟨j, hj⟩ := (shiftLabVertEquivCompl n).surjective ⟨x, hx⟩
    have hj_val : shiftLabVert j = x := congrArg Subtype.val hj
    subst hj_val
    rw [shift_mem_descendants_iff]
    exact ⟨fun hi ↦ ⟨j, hi, rfl⟩, fun ⟨k, hk, hkj⟩ ↦ (shiftLabVert_injective n hkj) ▸ hk⟩

private theorem beta_shiftLabVert {n : ℕ} (T : RootedTree n) (i : LabVert n) :
    (rootedTreeEquivCayleyTreeDegRootOne n T).1.beta (shiftLabVert i) = T.beta i + 1 := by
  let T' := (rootedTreeEquivCayleyTreeDegRootOne n T).1
  change T'.beta (shiftLabVert i) = T.beta i + 1
  rw [T'.beta_def]
  have hmem := T'.betaVert_mem_descendants (shiftLabVert i)
  rw [descendants_shiftLabVert] at hmem
  obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp hmem
  rw [← hj_eq, shiftLabVert_val]
  congr 1
  refine (T.beta_eq_iff.mpr ⟨⟨j, hj, rfl⟩, fun k hk ↦ ?_⟩).symm
  have hk' : shiftLabVert k ∈ T'.descendants (shiftLabVert i) :=
    (shift_mem_descendants_iff T i k).mpr hk
  have hle := T'.beta_le_of_mem_descendants hk'
  rw [T'.beta_def, ← hj_eq, shiftLabVert_val, shiftLabVert_val] at hle
  omega

private theorem parent_shiftLabVert_of_ne {n : ℕ} (T : RootedTree n) {i : LabVert n}
    (hi : i ≠ T.root) :
    (rootedTreeEquivCayleyTreeDegRootOne n T).1.parent (shiftLabVert i) =
      shiftLabVert (T.isTree.treeParent T.root i) := by
  have hi' : shiftLabVert i ≠ (rootedTreeEquivCayleyTreeDegRootOne n T).1.root :=
    shiftLabVert_ne_root n i
  rw [(rootedTreeEquivCayleyTreeDegRootOne n T).1.parent_def,
    (rootedTreeEquivCayleyTreeDegRootOne n T).1.isTree.treeParent_eq_iff hi',
    (rootedTreeEquivCayleyTreeDegRootOne n T).1.isTree.isChild_def,
    (rootedTreeEquivCayleyTreeDegRootOne n T).1.isTree.isAncestor_def]
  have hc := T.isTree.isChild_treeParent hi
  refine ⟨?_, ?_⟩
  · rw [rootedTreeEquivCayleyTreeDegRootOne_graph_eq T]
    exact attachLeaf_adj_shift T hc.adj
  · have hroot : (rootedTreeEquivCayleyTreeDegRootOne n T).1.root =
        rootVert (Nat.succ_pos n) := rfl
    obtain ⟨_, _, hpath⟩ := attachLeaf_uniquePath_shift T i
    rw [hroot, hpath, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_map]
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem hc.isAncestor)

private theorem parent_shiftLabVert_root {n : ℕ} (T : RootedTree n) :
    (rootedTreeEquivCayleyTreeDegRootOne n T).1.parent (shiftLabVert T.root) =
      (rootedTreeEquivCayleyTreeDegRootOne n T).1.root := by
  have hr' : shiftLabVert T.root ≠ (rootedTreeEquivCayleyTreeDegRootOne n T).1.root :=
    shiftLabVert_ne_root n T.root
  rw [(rootedTreeEquivCayleyTreeDegRootOne n T).1.parent_def,
    (rootedTreeEquivCayleyTreeDegRootOne n T).1.isTree.treeParent_eq_iff hr',
    (rootedTreeEquivCayleyTreeDegRootOne n T).1.isTree.isChild_def,
    (rootedTreeEquivCayleyTreeDegRootOne n T).1.isTree.isAncestor_def]
  have hroot : (rootedTreeEquivCayleyTreeDegRootOne n T).1.root =
      rootVert (Nat.succ_pos n) := rfl
  refine ⟨?_, ?_⟩
  · rw [hroot, rootedTreeEquivCayleyTreeDegRootOne_graph_eq T, SimpleGraph.attachLeaf_adj_left]
    exact ⟨rfl, (shiftLabVert_ne_root n T.root).symm⟩
  · obtain ⟨_, _, hpath⟩ := attachLeaf_uniquePath_shift T T.root
    rw [hroot, hpath, SimpleGraph.Walk.support_cons]
    exact List.mem_cons_self

/-- `rootedTreeEquivCayleyTreeDegRootOne` preserves `impe`. -/
theorem impe_rootedTreeEquivCayleyTreeDegRootOne (n : ℕ) (T : RootedTree n) :
    (rootedTreeEquivCayleyTreeDegRootOne n T).1.impe = T.impe := by
  classical
  let T' := (rootedTreeEquivCayleyTreeDegRootOne n T).1
  change T'.impe = T.impe
  rw [T'.impe_eq_ncard, T.impe_eq_ncard, Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  symm
  refine Finset.card_bij (fun (j : LabVert n) _ ↦ shiftLabVert j)
    ?_ (fun _ _ _ _ h ↦ shiftLabVert_injective n h) ?_
  · intro j hj
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hj ⊢
    refine ⟨shiftLabVert_ne_root n j, ?_⟩
    rw [beta_shiftLabVert, parent_shiftLabVert_of_ne T hj.1, shiftLabVert_val]
    have hj2 := hj.2
    omega
  · intro x hx
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hx
    obtain ⟨j, hj⟩ := (shiftLabVertEquivCompl n).surjective ⟨x, hx.1⟩
    have hj_val : shiftLabVert j = x := congrArg Subtype.val hj
    subst hj_val
    have hj_ne : j ≠ T.root := by
      intro hjr
      subst hjr
      have h1 := hx.2
      rw [parent_shiftLabVert_root T, T'.root_val] at h1
      have h2 := (T'.betaVert (shiftLabVert T.root)).2.1
      rw [T'.beta_def] at h1
      omega
    refine ⟨j, ?_, rfl⟩
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq]
    have hlt := hx.2
    rw [beta_shiftLabVert, parent_shiftLabVert_of_ne T hj_ne, shiftLabVert_val] at hlt
    exact ⟨hj_ne, by omega⟩

/-- Cayley tree sum formula for `cayleyPoly n`: for `1 ≤ n`, `C_n(y)` is the sum of `y ^ T.impe`
over `T : CayleyTree (n + 1)` with `T.degRoot = 1` (`greg.tex:88`). -/
theorem cayleyPoly_eq_sum_cayleyTree_degRoot_one {n : ℕ} (hn : 1 ≤ n) :
    cayleyPoly n =
      ∑ T ∈ Finset.univ.filter (fun T : CayleyTree (n + 1) ↦ T.degRoot = 1),
        Polynomial.X ^ T.impe := by
  classical
  have hlhs : eval₂ Polynomial.C ![0, Polynomial.X - 1, 1, 1] (shiftGenRamanujanPoly n) =
      cayleyPoly n := by
    rw [shiftGenRamanujanPoly_def, ← ramanujanPoly_eval_zero_y n,
      ← genRamanujanPoly_eval_one_zero n]
    change (eval₂Hom Polynomial.C ![0, Polynomial.X - 1, 1, 1])
        (bind₁ ![X 0, X 1 + 1, X 2, X 3 - 1] (genRamanujanPoly n)) =
      (eval₂Hom Polynomial.C ![0, Polynomial.X])
        (bind₁ ![X 0, X 1, (1 : MvPolynomial (Fin 2) ℤ), 0] (genRamanujanPoly n))
    rw [eval₂Hom_bind₁, eval₂Hom_bind₁]
    congr 2
    funext i
    fin_cases i <;> simp [map_sub, map_add, map_one]
  have hev := congrArg (eval₂ Polynomial.C ![0, Polynomial.X - 1, 1, 1])
    (shiftGenRamanujanPoly_eq_sum_cayleyTree hn)
  rw [hlhs, eval₂_sum] at hev
  rw [hev, Finset.sum_filter]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  simp only [eval₂_mul, eval₂_pow, eval₂_add, eval₂_X, eval₂_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_three, one_pow, mul_one]
  have hd1 : 1 ≤ T.degRoot := T.one_le_degRoot hn
  by_cases hd : T.degRoot = 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hd h), hd, Nat.sub_self, pow_zero, mul_one,
      sub_add_cancel, ← pow_add, Nat.sub_add_cancel T.impp_le_impe]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd),
      show (0 : Polynomial ℤ) ^ (T.degRoot - 1) = 0 from zero_pow (by omega), mul_zero]

/-- Shor's theorem (`greg.tex:88`): for all `n ≥ 1`,
`C_n(y) = \sum_{T ∈ RootedTree n} y^{impe(T)}`. -/
theorem cayleyPoly_eq_sum_rootedTree {n : ℕ} (hn : 1 ≤ n) :
    cayleyPoly n = ∑ T : RootedTree n, Polynomial.X ^ T.impe := by
  classical
  have hsub :
      (∑ T ∈ Finset.univ.filter (fun T : CayleyTree (n + 1) ↦ T.degRoot = 1),
          (Polynomial.X : Polynomial ℤ) ^ T.impe) =
        ∑ T : {T : CayleyTree (n + 1) // T.degRoot = 1},
          (Polynomial.X : Polynomial ℤ) ^ T.1.impe :=
    Finset.sum_subtype (Finset.univ.filter (fun T : CayleyTree (n + 1) ↦ T.degRoot = 1))
      (fun T ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ T)))
      (fun T ↦ (Polynomial.X : Polynomial ℤ) ^ T.impe)
  rw [cayleyPoly_eq_sum_cayleyTree_degRoot_one hn, hsub]
  symm
  exact Fintype.sum_equiv (rootedTreeEquivCayleyTreeDegRootOne n)
    (fun T : RootedTree n ↦ (Polynomial.X : Polynomial ℤ) ^ T.impe)
    (fun T : {T : CayleyTree (n + 1) // T.degRoot = 1} ↦ (Polynomial.X : Polynomial ℤ) ^ T.1.impe)
    (fun T ↦ by rw [impe_rootedTreeEquivCayleyTreeDegRootOne])

end ShorTheorem

/-! ### 4. Algebraic Bridge to Proposition 5.1 (`greg.tex:440`) -/

section AlgebraicBridge

/-- Algebraic derivation of Proposition 5.1 (`greg.tex:431–440`) from Theorem 2.5
(`genRamanujanPoly_eq_sum_planarTree`), Theorem 4.1
(`shiftGenRamanujanPoly_eq_sum_cayleyTree`), and the change of variables
$R_n(x, y - 1, z, y t + 1) = Q_n(x, y, z, y t)$ (`shiftGenRamanujanPoly_change_prop`). -/
theorem prop_capla_of_th_qn_main2 {n : ℕ} (hn : 1 < n) :
    ∑ T : CayleyTree (n + 1),
        (X 1 : MvPolynomial (Fin 4) ℤ) ^ T.impe * (X 3 + 1) ^ T.impp *
          X 0 ^ (T.degRoot - 1) * X 2 ^ (T.lead - T.degRoot - 1) =
      ∑ U : PlanarTree (n + 1),
        X 1 ^ (impe U.1 + eld U.1) * X 3 ^ eld U.1 * X 0 ^ (youngRoot U.1 - 1) *
          X 2 ^ (n - impe U.1 - youngRoot U.1 - eld U.1) := by
  have hn1 : 1 ≤ n := le_of_lt hn
  rw [← bind₁_cayleyRamanujanSum n, ← bind₁_planarRamanujanSum n,
    ← shiftGenRamanujanPoly_eq_sum_cayleyTree hn1, ← genRamanujanPoly_eq_sum_planarTree hn1]
  have hchg := congrArg
    (MvPolynomial.rename (fun i : ℕ ↦ (⟨i % 4, Nat.mod_lt i (by decide)⟩ : Fin 4)))
    (shiftGenRamanujanPoly_change_prop n)
  simp only [rename_bind₁] at hchg
  convert hchg using 3
  · funext i; fin_cases i <;> simp
  · funext i; fin_cases i <;> simp

end AlgebraicBridge

end Papers.arxiv_1905_02083

end
