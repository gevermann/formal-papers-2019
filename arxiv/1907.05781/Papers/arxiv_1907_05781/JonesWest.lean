module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alberto Roverato and Robert Castelo, "Path Weights in Concentration Graphs", arXiv:1907.05781v2,
https://arxiv.org/abs/1907.05781 (Biometrika, 107:705-722, 2020, DOI: 10.1093/biomet/asaa010).
Original paper copyright (c) 2019–2020 Alberto Roverato and Robert Castelo, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# The Jones–West Covariance Path-Decomposition Theorem

This file proves the algebraic path-decomposition formula of Jones and West (2005) for the
adjugate and inverse of a matrix whose off-diagonal sparsity pattern is encoded by a simple graph
(Theorem 2.1 of Roverato and Castelo, `arXiv:1907.05781v2`).

Given a square matrix `K : Matrix V V R` over a commutative ring `R`, every entry `(x, y)` of its
adjugate decomposes as a sum over all simple paths `p` from `x` to `y` in the complete graph on
`V`:
$$
(\mathrm{adj}\,K)_{xy}
  = \sum_{p \in \Pi_{xy}} (-1)^{|V(p)| + 1} \det(K_{\overline{V(p)}, \overline{V(p)}})
      \prod_{e \in E(p)} K_e.
$$
When `K` is adapted to a simple graph `G` (meaning `u ≠ v` and `K u v ≠ 0` implies `G.Adj u v`),
paths using edges outside `G` contribute zero and the sum restricts to `G.Path x y`. Over a field
with `K.det ≠ 0`, dividing by `K.det` yields the Jones–West path decomposition of `K⁻¹`.

## Main declarations

* `edgeProd`: product of matrix entries along the directed edges of a walk.
* `edgeProd_append`, `edgeProd_reverse`, `edgeProd_map`, `edgeProd_mapLe`, `edgeProd_transfer`:
  structural identities for `edgeProd`.
* `edgeProd_diagonal_mul_mul_diagonal_mul_endpoints`: scaling law for `edgeProd` under congruence
  `diagonal d * K * diagonal d` along a path between distinct vertices.
* `edgeProd_eq_prod_edgeFinset`: expresses `edgeProd` as a product over `p.edges.toFinset` when
  `K` is symmetric and `p` is a path.
* `adjugate_eq_sum_path_top`: path decomposition of `K.adjugate x y` over the complete graph
  `(⊤ : SimpleGraph V)`.
* `adjugate_eq_sum_path`: path decomposition of `K.adjugate x y` over any graph `G` to which `K`
  is adapted.
* `inv_eq_sum_path`: path decomposition of `K⁻¹ x y` over a field when `K` is adapted to `G`
  (when `K.det = 0`, both sides vanish under Mathlib's inverse/division conventions).

## Source correspondence

* Theorem 2.1 (Eqs. (1)–(2)): `inv_eq_sum_path` (with integral/ring forms
  `adjugate_eq_sum_path_top` and `adjugate_eq_sum_path`).
-/

public section

open Matrix

namespace Papers.arxiv_1907_05781

section EdgeProd

open SimpleGraph SimpleGraph.Walk

variable {V : Type*} {G : SimpleGraph V}

/-- The product of entries of a matrix `K` along the consecutive edges of a walk `p`. -/
def edgeProd {R : Type*} [MulOneClass R] (K : Matrix V V R) :
    ∀ {x y : V}, G.Walk x y → R
  | _, _, .nil => 1
  | _, _, .cons (u := u) (v := v) _ q => K u v * edgeProd K q

/-- Definitional expansion of `edgeProd`. -/
lemma edgeProd_def {R : Type*} [MulOneClass R] (K : Matrix V V R) :
    (edgeProd (G := G) K : ∀ {x y : V}, G.Walk x y → R) =
      fun {x _} p ↦ match p with
        | .nil => 1
        | .cons (u := u) (v := v) _ q => K u v * edgeProd K q := by
  funext x y p
  cases p <;> rfl

@[scoped simp, scoped grind =]
lemma edgeProd_nil {R : Type*} [MulOneClass R] (K : Matrix V V R) (x : V) :
    edgeProd K (Walk.nil : G.Walk x x) = 1 := by rfl

@[scoped simp, scoped grind =]
lemma edgeProd_cons {R : Type*} [MulOneClass R] (K : Matrix V V R)
    {u v w : V} (h : G.Adj u v) (q : G.Walk v w) :
    edgeProd K (Walk.cons h q) = K u v * edgeProd K q := by rfl

@[scoped simp]
lemma edgeProd_append {R : Type*} [Monoid R] (K : Matrix V V R)
    {x y z : V} (p : G.Walk x y) (q : G.Walk y z) :
    edgeProd K (p.append q) = edgeProd K p * edgeProd K q := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, mul_assoc]

/-- Reversing a walk preserves `edgeProd` whenever the edge-weight matrix `K` is symmetric. -/
lemma edgeProd_reverse {R : Type*} [CommMonoid R] {K : Matrix V V R} (hK : K.IsSymm)
    {x y : V} (p : G.Walk x y) :
    edgeProd K p.reverse = edgeProd K p := by
  induction p with
  | nil => simp
  | cons h p ih =>
    simp only [reverse_cons, edgeProd_append, ih, edgeProd_cons, edgeProd_nil, mul_one]
    rw [mul_comm, hK.apply]

/-- Mapping a walk along a graph homomorphism pulls back `edgeProd` to the submatrix. -/
lemma edgeProd_map {W : Type*} {G' : SimpleGraph W} {R : Type*} [MulOneClass R]
    (f : G →g G') (K : Matrix W W R) {x y : V} (p : G.Walk x y) :
    edgeProd K (p.map f) = edgeProd (K.submatrix f f) p := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih]

@[scoped simp]
lemma edgeProd_mapLe {H : SimpleGraph V} {R : Type*} [MulOneClass R]
    (hGH : G ≤ H) (K : Matrix V V R) {x y : V} (p : G.Walk x y) :
    edgeProd K (p.mapLe hGH) = edgeProd K p := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih]

@[scoped simp]
lemma edgeProd_transfer {H : SimpleGraph V} {R : Type*} [MulOneClass R]
    (K : Matrix V V R) {x y : V} (p : G.Walk x y) (hp : ∀ e ∈ p.edges, e ∈ H.edgeSet) :
    edgeProd K (p.transfer H hp) = edgeProd K p := by
  induction p with
  | nil => simp [Walk.transfer]
  | cons h p ih =>
    change K _ _ * edgeProd K (p.transfer H _) = K _ _ * edgeProd K p
    rw [ih]

/-- Scaling law for `edgeProd` under diagonal congruence along a path between distinct vertices:
multiplying by `d x * d y` produces the square of `d` over every vertex in the path's support. -/
theorem edgeProd_diagonal_mul_mul_diagonal_mul_endpoints
    {R : Type*} [CommSemiring R] [Fintype V] [DecidableEq V]
    (d : V → R) (K : Matrix V V R) {x y : V} (p : G.Walk x y)
    (hp : p.IsPath) (hxy : x ≠ y) :
    d x * d y * edgeProd (Matrix.diagonal d * K * Matrix.diagonal d) p =
      (∏ v ∈ p.support.toFinset, d v ^ 2) * edgeProd K p := by
  induction p with
  | nil => exact (hxy rfl).elim
  | @cons u v w huv q ih =>
    have hnodup : (u :: q.support).Nodup := by simpa [support_cons] using hp.support_nodup
    have hu_not_mem : u ∉ q.support := (List.nodup_cons.mp hnodup).1
    have hq_path : q.IsPath := hp.of_cons
    have hsupp : (Walk.cons huv q).support.toFinset = insert u q.support.toFinset := by
      simp [support_cons]
    have hu_fin : u ∉ q.support.toFinset := by simpa using hu_not_mem
    have hprod_insert :
        ∏ t ∈ (Walk.cons huv q).support.toFinset, d t ^ 2 =
          d u ^ 2 * ∏ t ∈ q.support.toFinset, d t ^ 2 := by
      rw [hsupp, Finset.prod_insert hu_fin]
    have hstep :
        (Matrix.diagonal d * K * Matrix.diagonal d) u v = d u * K u v * d v := by
      simp [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [edgeProd_cons, edgeProd_cons, hstep, hprod_insert]
    by_cases hvw : v = w
    · subst hvw
      cases q with
      | nil =>
        simp only [support_nil, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
          Finset.prod_singleton, edgeProd_nil, mul_one]
        ring
      | cons hv' q' =>
        exfalso
        exact (List.nodup_cons.mp hq_path.support_nodup).1 (by simp)
    · have hih := ih hq_path hvw
      calc
        d u * d w * (d u * K u v * d v * edgeProd (Matrix.diagonal d * K * Matrix.diagonal d) q)
            = d u ^ 2 * K u v *
                (d v * d w * edgeProd (Matrix.diagonal d * K * Matrix.diagonal d) q) := by ring
        _ = d u ^ 2 * K u v * ((∏ t ∈ q.support.toFinset, d t ^ 2) * edgeProd K q) := by
              rw [hih]
        _ = d u ^ 2 * (∏ t ∈ q.support.toFinset, d t ^ 2) * (K u v * edgeProd K q) := by ring

/-- For a symmetric matrix `K` and a path `p`, `edgeProd K p` equals the product of the undirected
edge weights `K u v` over the finite edge set `p.edges.toFinset`. -/
theorem edgeProd_eq_prod_edgeFinset {R : Type*} [CommMonoid R] [DecidableEq V]
    {K : Matrix V V R} (hK : K.IsSymm) {x y : V} (p : G.Walk x y) (hp : p.IsPath) :
    edgeProd K p =
      ∏ e ∈ p.edges.toFinset,
        Sym2.lift ⟨fun u v ↦ K u v, fun u v ↦ (hK.apply v u)⟩ e := by
  have hed : p.edges.Nodup := hp.edges_nodup
  induction p with
  | nil => simp
  | @cons u v w huv q ih =>
    rw [edges_cons, List.nodup_cons] at hed
    rw [edgeProd_cons, edges_cons, List.toFinset_cons,
      Finset.prod_insert (by simpa using hed.1), Sym2.lift_mk, ih hp.of_cons hed.2]

end EdgeProd

section JonesWestWalkHelpers

variable {V : Type*}

private lemma exists_pow_eq_of_apply_eq [Finite V] (σ : Equiv.Perm V) {x y : V} (hσ : σ y = x) :
    ∃ k : ℕ, (σ ^ k) x = y := by
  have hfin : IsOfFinOrder σ := isOfFinOrder_of_finite σ
  have hpos : 0 < orderOf σ := hfin.orderOf_pos
  refine ⟨orderOf σ - 1, ?_⟩
  have hpow : σ ^ orderOf σ = 1 := pow_orderOf_eq_one σ
  have h1 : σ ^ (orderOf σ - 1) * σ = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hpos, hpow]
  have h2 := congrArg (fun f : Equiv.Perm V ↦ f y) h1
  simpa [Equiv.Perm.mul_apply, hσ] using h2

private noncomputable def pathLenOfPerm [Finite V] (σ : Equiv.Perm V) {x y : V}
    (hσ : σ y = x) : ℕ := by
  classical
  exact Nat.find (exists_pow_eq_of_apply_eq σ hσ)

private lemma pow_pathLenOfPerm [Finite V] (σ : Equiv.Perm V) {x y : V} (hσ : σ y = x) :
    (σ ^ pathLenOfPerm σ hσ) x = y := by
  classical
  simpa only [pathLenOfPerm] using Nat.find_spec (exists_pow_eq_of_apply_eq σ hσ)

private lemma pow_ne_of_lt_pathLenOfPerm [Finite V] (σ : Equiv.Perm V) {x y : V} (hσ : σ y = x)
    {k : ℕ} (hk : k < pathLenOfPerm σ hσ) :
    (σ ^ k) x ≠ y := by
  classical
  simpa only [pathLenOfPerm] using Nat.find_min (exists_pow_eq_of_apply_eq σ hσ) hk

private lemma pathLenOfPerm_le [Finite V] (σ : Equiv.Perm V) {x y : V} (hσ : σ y = x)
    {k : ℕ} (hk : (σ ^ k) x = y) :
    pathLenOfPerm σ hσ ≤ k := by
  classical
  simpa only [pathLenOfPerm] using Nat.find_min' (exists_pow_eq_of_apply_eq σ hσ) hk

private lemma pow_injOn_pathLenOfPerm [Finite V] (σ : Equiv.Perm V) {x y : V} (hσ : σ y = x)
    {i j : ℕ} (hi : i ≤ pathLenOfPerm σ hσ) (hj : j ≤ pathLenOfPerm σ hσ)
    (hij : (σ ^ i) x = (σ ^ j) x) : i = j := by
  wlog hle : i ≤ j generalizing i j
  · exact (this hj hi hij.symm (Nat.le_of_not_ge hle)).symm
  by_contra hne
  have hlt : i < j := lt_of_le_of_ne hle hne
  let d := j - i
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hlt
  have hfix : (σ ^ d) x = x := by
    have h1 : (σ ^ i) ((σ ^ d) x) = (σ ^ i) x := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hle, hij]
    exact (σ ^ i).injective h1
  have hle' : d ≤ pathLenOfPerm σ hσ := (Nat.sub_le j i).trans hj
  have hsub_lt : pathLenOfPerm σ hσ - d < pathLenOfPerm σ hσ := by omega
  have hreach : (σ ^ (pathLenOfPerm σ hσ - d)) x = y := by
    calc
      (σ ^ (pathLenOfPerm σ hσ - d)) x
          = (σ ^ (pathLenOfPerm σ hσ - d)) ((σ ^ d) x) := by rw [hfix]
      _ = (σ ^ (pathLenOfPerm σ hσ - d + d)) x := by
            rw [← Equiv.Perm.mul_apply, ← pow_add]
      _ = (σ ^ pathLenOfPerm σ hσ) x := by rw [Nat.sub_add_cancel hle']
      _ = y := pow_pathLenOfPerm σ hσ
  exact pow_ne_of_lt_pathLenOfPerm σ hσ hsub_lt hreach

private def topWalkFromPow (σ : Equiv.Perm V) :
    ∀ (n : ℕ) (u : V), (∀ i < n, (σ ^ i) u ≠ (σ ^ (i + 1)) u) →
      (⊤ : SimpleGraph V).Walk u ((σ ^ n) u)
  | 0, u, _ => .nil
  | n + 1, u, hne =>
    have huv : (⊤ : SimpleGraph V).Adj u (σ u) :=
      (SimpleGraph.top_adj u (σ u)).mpr (by simpa using hne 0 (Nat.zero_lt_succ n))
    have htail : ∀ i < n, (σ ^ i) (σ u) ≠ (σ ^ (i + 1)) (σ u) := by
      intro i hi
      have := hne (i + 1) (Nat.succ_lt_succ hi)
      simpa [pow_succ, Equiv.Perm.mul_apply] using this
    have heq : (σ ^ n) (σ u) = (σ ^ (n + 1)) u := by
      rw [pow_succ, Equiv.Perm.mul_apply]
    (SimpleGraph.Walk.cons huv (topWalkFromPow σ n (σ u) htail)).copy rfl heq

private lemma support_topWalkFromPow (σ : Equiv.Perm V) (n : ℕ) (u : V)
    (hne : ∀ i < n, (σ ^ i) u ≠ (σ ^ (i + 1)) u) :
    (topWalkFromPow σ n u hne).support = List.ofFn (fun i : Fin (n + 1) ↦ (σ ^ (i : ℕ)) u) := by
  induction n generalizing u with
  | zero =>
    simp [topWalkFromPow]
    rfl
  | succ n ih =>
    have htail : ∀ i < n, (σ ^ i) (σ u) ≠ (σ ^ (i + 1)) (σ u) := by
      intro i hi
      have := hne (i + 1) (Nat.succ_lt_succ hi)
      simpa [pow_succ, Equiv.Perm.mul_apply] using this
    rw [topWalkFromPow, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_cons,
      ih (σ u) htail, List.ofFn_succ]
    simp [pow_succ, Equiv.Perm.mul_apply]

private noncomputable def pathOfPerm [Finite V] (σ : Equiv.Perm V) {x y : V} (hσ : σ y = x) :
    (⊤ : SimpleGraph V).Path x y := by
  let k := pathLenOfPerm σ hσ
  have hne : ∀ i < k, (σ ^ i) x ≠ (σ ^ (i + 1)) x := by
    intro i hi heq
    have := pow_injOn_pathLenOfPerm σ hσ (Nat.le_of_lt hi) (Nat.succ_le_of_lt hi) heq
    omega
  let w : (⊤ : SimpleGraph V).Walk x y :=
    (topWalkFromPow σ k x hne).copy rfl (pow_pathLenOfPerm σ hσ)
  refine ⟨w, SimpleGraph.Walk.IsPath.mk' ?_⟩
  have hsupp : w.support = List.ofFn (fun i : Fin (k + 1) ↦ (σ ^ (i : ℕ)) x) := by
    rw [SimpleGraph.Walk.support_copy, support_topWalkFromPow]
  rw [hsupp, List.nodup_ofFn]
  intro i j hij
  exact Fin.ext (pow_injOn_pathLenOfPerm σ hσ (Nat.lt_succ_iff.mp i.2)
    (Nat.lt_succ_iff.mp j.2) hij)

private lemma support_pathOfPerm [Finite V] (σ : Equiv.Perm V) {x y : V} (hσ : σ y = x) :
    (pathOfPerm σ hσ).1.support =
      List.ofFn (fun i : Fin (pathLenOfPerm σ hσ + 1) ↦ (σ ^ (i : ℕ)) x) := by
  dsimp [pathOfPerm]
  rw [SimpleGraph.Walk.support_copy, support_topWalkFromPow]

private lemma mem_support_pathOfPerm_iff [Finite V] (σ : Equiv.Perm V) {x y : V}
    (hσ : σ y = x) (v : V) :
    v ∈ (pathOfPerm σ hσ).1.support ↔ ∃ i ≤ pathLenOfPerm σ hσ, (σ ^ i) x = v := by
  rw [support_pathOfPerm, List.mem_ofFn]
  constructor
  · rintro ⟨⟨i, hi⟩, rfl⟩
    exact ⟨i, Nat.lt_succ_iff.mp hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩

private lemma apply_mem_support_pathOfPerm_iff [Finite V] (σ : Equiv.Perm V) {x y : V}
    (hσ : σ y = x) (v : V) :
    σ v ∈ (pathOfPerm σ hσ).1.support ↔ v ∈ (pathOfPerm σ hσ).1.support := by
  classical
  have hfwd : ∀ u, u ∈ (pathOfPerm σ hσ).1.support → σ u ∈ (pathOfPerm σ hσ).1.support := by
    intro u hu
    rw [mem_support_pathOfPerm_iff] at hu ⊢
    rcases hu with ⟨i, hi, rfl⟩
    rcases lt_or_eq_of_le hi with hlt | rfl
    · refine ⟨i + 1, Nat.succ_le_of_lt hlt, ?_⟩
      rw [pow_succ', Equiv.Perm.mul_apply]
    · refine ⟨0, Nat.zero_le _, ?_⟩
      rw [pow_pathLenOfPerm, hσ, pow_zero, Equiv.Perm.one_apply]
  have hfin : (pathOfPerm σ hσ).1.support.toFinset.image σ =
      (pathOfPerm σ hσ).1.support.toFinset := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro w hw
      rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
      exact List.mem_toFinset.mpr (hfwd u (List.mem_toFinset.mp hu))
    · rw [Finset.card_image_of_injective _ σ.injective]
  constructor
  · intro hv
    have hv' : σ v ∈ (pathOfPerm σ hσ).1.support.toFinset.image σ := by
      rw [hfin]
      exact List.mem_toFinset.mpr hv
    rcases Finset.mem_image.mp hv' with ⟨u, hu, huv⟩
    have : u = v := σ.injective huv
    subst this
    exact List.mem_toFinset.mp hu
  · exact hfwd v

private lemma edgeProd_eq_zero_of_not_adj {R : Type*} [CommRing R]
    {K : Matrix V V R} {G : SimpleGraph V}
    (hKG : ∀ ⦃u v : V⦄, u ≠ v → K u v ≠ 0 → G.Adj u v)
    {x y : V} (p : (⊤ : SimpleGraph V).Walk x y)
    (hnot : ¬ ∀ e ∈ p.edges, e ∈ G.edgeSet) :
    edgeProd K p = 0 := by
  induction p with
  | nil => exact (hnot (by simp)).elim
  | @cons u v w huv q ih =>
    rw [edgeProd_cons]
    by_cases hadj : G.Adj u v
    · have hnotq : ¬ ∀ e ∈ q.edges, e ∈ G.edgeSet := by
        intro hq
        apply hnot
        intro e he
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
        rcases he with rfl | he
        · exact hadj
        · exact hq e he
      rw [ih hnotq, mul_zero]
    · have hne : u ≠ v := (SimpleGraph.top_adj u v).mp huv
      have hzero : K u v = 0 := by
        by_contra hnz
        exact hadj (hKG hne hnz)
      rw [hzero, zero_mul]

private lemma formPerm_support_apply_end [DecidableEq V] {x y : V}
    (w : (⊤ : SimpleGraph V).Walk x y) :
    w.support.formPerm y = x := by
  have hcons : x :: w.support.tail = w.support := w.cons_tail_support
  have hlast : (x :: w.support.tail).getLast (List.cons_ne_nil x _) = y := by
    have h1 := w.getLast_support
    exact (List.getLast_congr (List.cons_ne_nil x _) w.support_ne_nil hcons).trans h1
  rw [← hcons]
  simpa only [hlast] using List.formPerm_apply_getLast x w.support.tail

private lemma prod_support_erase_end {R : Type*} [CommRing R] [DecidableEq V]
    (K : Matrix V V R) {x y : V} (w : (⊤ : SimpleGraph V).Walk x y) (hw : w.IsPath) :
    ∏ a ∈ w.support.toFinset.erase y,
        (K.updateRow y (Pi.single x 1)) a (w.support.formPerm a) =
      edgeProd K w := by
  induction w with
  | nil => simp
  | @cons u v z huv q ih =>
    have hnodup : (u :: q.support).Nodup := by
      simpa [SimpleGraph.Walk.support_cons] using hw.support_nodup
    have hu_not_mem : u ∉ q.support := (List.nodup_cons.mp hnodup).1
    have hz_mem : z ∈ q.support := q.end_mem_support
    have huz : u ≠ z := fun h ↦ hu_not_mem (h ▸ hz_mem)
    have hsupp_eq : (SimpleGraph.Walk.cons huv q).support.toFinset.erase z =
        insert u (q.support.toFinset.erase z) := by
      ext a
      simp only [SimpleGraph.Walk.support_cons, List.toFinset_cons, Finset.mem_erase,
        Finset.mem_insert]
      constructor
      · rintro ⟨haz, rfl | ha⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨haz, ha⟩
      · rintro (rfl | ⟨haz, ha⟩)
        · exact ⟨huz, Or.inl rfl⟩
        · exact ⟨haz, Or.inr ha⟩
    have hu_not_er : u ∉ q.support.toFinset.erase z := by simp [hu_not_mem]
    rw [hsupp_eq, Finset.prod_insert hu_not_er, edgeProd_cons]
    have hcons_q : v :: q.support.tail = q.support := q.cons_tail_support
    have hform_u : (SimpleGraph.Walk.cons huv q).support.formPerm u = v := by
      rw [SimpleGraph.Walk.support_cons, ← hcons_q]
      exact List.formPerm_apply_head u v q.support.tail (hcons_q.symm ▸ hnodup)
    have hK_u :
        (K.updateRow z (Pi.single u 1)) u ((SimpleGraph.Walk.cons huv q).support.formPerm u) =
          K u v := by
      rw [hform_u, Matrix.updateRow_ne huz]
    rw [hK_u]
    congr 1
    have hq_path : q.IsPath := hw.of_cons
    have hcongr :
        ∏ a ∈ q.support.toFinset.erase z,
          (K.updateRow z (Pi.single u 1)) a ((SimpleGraph.Walk.cons huv q).support.formPerm a) =
        ∏ a ∈ q.support.toFinset.erase z,
          (K.updateRow z (Pi.single v 1)) a (q.support.formPerm a) := by
      refine Finset.prod_congr rfl fun a ha ↦ ?_
      have haz : a ≠ z := (Finset.mem_erase.mp ha).1
      have ha_q : a ∈ q.support := List.mem_toFinset.mp (Finset.mem_erase.mp ha).2
      rw [Matrix.updateRow_ne haz, Matrix.updateRow_ne haz]
      congr 1
      have hqa_ne_u : q.support.formPerm a ≠ u := by
        intro heq
        exact hu_not_mem (heq ▸ List.formPerm_apply_mem_of_mem ha_q)
      have hqa_ne_v : q.support.formPerm a ≠ v := by
        intro heq
        rw [← hcons_q, List.formPerm_eq_head_iff_eq_getLast] at heq
        have hlast_q : (v :: q.support.tail).getLast (List.cons_ne_nil v _) = z :=
          (List.getLast_congr (List.cons_ne_nil v _) q.support_ne_nil hcons_q).trans
            q.getLast_support
        exact haz (heq.trans hlast_q)
      rw [SimpleGraph.Walk.support_cons, ← hcons_q, List.formPerm_cons_cons,
        Equiv.Perm.mul_apply, hcons_q]
      exact Equiv.swap_apply_of_ne_of_ne hqa_ne_u hqa_ne_v
    rw [hcongr]
    exact ih hq_path

private lemma prod_support_eq_edgeProd_mul_end {R : Type*} [CommRing R] [DecidableEq V]
    (K : Matrix V V R) {x y : V} (p : (⊤ : SimpleGraph V).Path x y) :
    ∏ v ∈ p.1.support.toFinset, (K.updateRow y (Pi.single x 1)) v (p.1.support.formPerm v) =
      edgeProd K p.1 := by
  have hy_mem : y ∈ p.1.support.toFinset := List.mem_toFinset.mpr p.1.end_mem_support
  rw [← Finset.mul_prod_erase _ _ hy_mem]
  have hy_val : (K.updateRow y (Pi.single x 1)) y (p.1.support.formPerm y) = 1 := by
    rw [formPerm_support_apply_end p.1, Matrix.updateRow_self, Pi.single_eq_same]
  rw [hy_val, one_mul]
  exact prod_support_erase_end K p.1 p.2

private lemma formPerm_support_eq_on_pathOfPerm [Finite V] [DecidableEq V]
    (σ : Equiv.Perm V) {x y : V} (hσ : σ y = x)
    {v : V} (hv : v ∈ (pathOfPerm σ hσ).1.support) :
    (pathOfPerm σ hσ).1.support.formPerm v = σ v := by
  set p := pathOfPerm σ hσ
  have hnodup : p.1.support.Nodup := p.2.support_nodup
  have hsupp : p.1.support = List.ofFn (fun i : Fin (pathLenOfPerm σ hσ + 1) ↦ (σ ^ (i : ℕ)) x) :=
    support_pathOfPerm σ hσ
  have hv_mem : v ∈ p.1.support := hv
  rw [mem_support_pathOfPerm_iff] at hv_mem
  rcases hv_mem with ⟨i, hi, rfl⟩
  have hlen : p.1.support.length = pathLenOfPerm σ hσ + 1 := by
    rw [hsupp, List.length_ofFn]
  have hi_lt : i < p.1.support.length := by omega
  have hget : p.1.support[i]'hi_lt = (σ ^ i) x := by
    simp only [hsupp, List.getElem_ofFn]
  have hstep : p.1.support.formPerm ((σ ^ i) x) =
      p.1.support[(i + 1) % p.1.support.length]'(Nat.mod_lt _ (by omega)) := by
    calc
      p.1.support.formPerm ((σ ^ i) x) = p.1.support.formPerm (p.1.support[i]'hi_lt) := by
        rw [hget]
      _ = p.1.support[(i + 1) % p.1.support.length]'(Nat.mod_lt _ (by omega)) :=
        List.formPerm_apply_getElem _ hnodup i hi_lt
  rw [hstep]
  have hget' :
      p.1.support[(i + 1) % p.1.support.length]'(Nat.mod_lt _ (by omega)) =
        (σ ^ ((i + 1) % p.1.support.length)) x := by
    simp only [hsupp, List.getElem_ofFn]
  rw [hget']
  rcases lt_or_eq_of_le hi with hlt | rfl
  · have hmod : (i + 1) % p.1.support.length = i + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod, pow_succ', Equiv.Perm.mul_apply]
  · have hmod : (pathLenOfPerm σ hσ + 1) % p.1.support.length = 0 := by
      rw [hlen, Nat.mod_self]
    rw [hmod, pow_zero, Equiv.Perm.one_apply, pow_pathLenOfPerm, hσ]

end JonesWestWalkHelpers

section JonesWestPermHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma apply_compl_mem_compl (σ : Equiv.Perm V) {x y : V} (hσ : σ y = x) (v : V) :
    σ v ∈ (pathOfPerm σ hσ).1.support.toFinsetᶜ ↔ v ∈ (pathOfPerm σ hσ).1.support.toFinsetᶜ := by
  simp [Finset.mem_compl, List.mem_toFinset, apply_mem_support_pathOfPerm_iff]

private noncomputable def permComplOfPerm (σ : Equiv.Perm V) {x y : V} (hσ : σ y = x) :
    Equiv.Perm ((pathOfPerm σ hσ).1.support.toFinsetᶜ : Finset V) :=
  σ.subtypePerm (apply_compl_mem_compl σ hσ)

private def permOfPathCompl {x y : V} (p : (⊤ : SimpleGraph V).Path x y)
    (τ : Equiv.Perm (p.1.support.toFinsetᶜ : Finset V)) : Equiv.Perm V :=
  p.1.support.formPerm * Equiv.Perm.ofSubtype τ

private lemma permOfPathCompl_apply_mem {x y : V} (p : (⊤ : SimpleGraph V).Path x y)
    (τ : Equiv.Perm (p.1.support.toFinsetᶜ : Finset V)) {v : V} (hv : v ∈ p.1.support) :
    permOfPathCompl p τ v = p.1.support.formPerm v := by
  have hv_not : v ∉ (p.1.support.toFinsetᶜ : Finset V) := by
    simp [Finset.mem_compl, List.mem_toFinset, hv]
  rw [permOfPathCompl, Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_not_mem τ hv_not]

private lemma not_mem_support_of_mem_compl {x y : V} (p : (⊤ : SimpleGraph V).Path x y)
    {v : V} (hv : v ∈ (p.1.support.toFinsetᶜ : Finset V)) : v ∉ p.1.support := by
  rw [Finset.mem_compl, List.mem_toFinset] at hv
  exact hv

private lemma permOfPathCompl_apply_not_mem {x y : V} (p : (⊤ : SimpleGraph V).Path x y)
    (τ : Equiv.Perm (p.1.support.toFinsetᶜ : Finset V)) {v : V} (hv : v ∉ p.1.support) :
    permOfPathCompl p τ v = (τ ⟨v, by simp [Finset.mem_compl, List.mem_toFinset, hv]⟩).1 := by
  have hv_in : v ∈ (p.1.support.toFinsetᶜ : Finset V) := by
    simp [Finset.mem_compl, List.mem_toFinset, hv]
  have hτ_not : (τ ⟨v, hv_in⟩).1 ∉ p.1.support :=
    not_mem_support_of_mem_compl p (τ ⟨v, hv_in⟩).2
  rw [permOfPathCompl, Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_mem τ hv_in,
    List.formPerm_apply_of_notMem hτ_not]

private lemma permOfPathCompl_apply_end {x y : V} (p : (⊤ : SimpleGraph V).Path x y)
    (τ : Equiv.Perm (p.1.support.toFinsetᶜ : Finset V)) :
    permOfPathCompl p τ y = x := by
  rw [permOfPathCompl_apply_mem p τ p.1.end_mem_support, formPerm_support_apply_end p.1]

private lemma permOfPathCompl_pow_apply_start {x y : V} (p : (⊤ : SimpleGraph V).Path x y)
    (τ : Equiv.Perm (p.1.support.toFinsetᶜ : Finset V)) :
    ∀ n : ℕ, (permOfPathCompl p τ ^ n) x = (p.1.support.formPerm ^ n) x
  | 0 => rfl
  | n + 1 => by
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      permOfPathCompl_pow_apply_start p τ n]
    have hmem : (p.1.support.formPerm ^ n) x ∈ p.1.support := by
      have := List.form_perm_zpow_apply_mem_imp_mem p.1.support x p.1.start_mem_support (n : ℤ)
      simpa using this
    exact permOfPathCompl_apply_mem p τ hmem

private lemma pathOfPerm_permOfPathCompl {x y : V} (p : (⊤ : SimpleGraph V).Path x y)
    (τ : Equiv.Perm (p.1.support.toFinsetᶜ : Finset V)) :
    pathOfPerm (permOfPathCompl p τ) (permOfPathCompl_apply_end p τ) = p := by
  set σ := permOfPathCompl p τ
  have hσ : σ y = x := permOfPathCompl_apply_end p τ
  have hnodup : p.1.support.Nodup := p.2.support_nodup
  have hcons : x :: p.1.support.tail = p.1.support := p.1.cons_tail_support
  have hlen_p : p.1.support.length = p.1.length + 1 := p.1.length_support
  have hpow_form : ∀ i (hi : i ≤ p.1.length),
      (σ ^ i) x = p.1.support[i]'(by omega) := by
    intro i hi
    rw [permOfPathCompl_pow_apply_start p τ i]
    have hpow := List.formPerm_pow_apply_head x p.1.support.tail (hcons.symm ▸ hnodup) i
    have hmod : i % p.1.support.length = i := by
      rw [hlen_p]
      exact Nat.mod_eq_of_lt (by omega)
    have hpow' : (p.1.support.formPerm ^ i) x =
        p.1.support[i % p.1.support.length]'(Nat.mod_lt _ (by omega)) := by
      simpa only [hcons] using hpow
    rw [hpow']
    simp only [hmod]
  have hlast_elem : p.1.support[p.1.length]'(by omega) = y := by
    have hl := p.1.getLast_support
    rw [List.getLast_eq_getElem] at hl
    simpa only [hlen_p, Nat.add_sub_cancel] using hl
  have hlen_eq : pathLenOfPerm σ hσ = p.1.length := by
    refine le_antisymm ?_ ?_
    · exact pathLenOfPerm_le σ hσ (by rw [hpow_form p.1.length le_rfl, hlast_elem])
    · by_contra hlt
      push Not at hlt
      have hreach := pow_pathLenOfPerm σ hσ
      rw [hpow_form (pathLenOfPerm σ hσ) (Nat.le_of_lt hlt)] at hreach
      have hinj := List.nodup_iff_injective_getElem.mp hnodup
      have hfin : (⟨pathLenOfPerm σ hσ, by omega⟩ : Fin p.1.support.length) =
          ⟨p.1.length, by omega⟩ := hinj (hreach.trans hlast_elem.symm)
      have hval : pathLenOfPerm σ hσ = p.1.length := congrArg Fin.val hfin
      omega
  apply Subtype.ext
  apply SimpleGraph.Walk.support_injective
  rw [support_pathOfPerm]
  apply List.ext_getElem
  · rw [List.length_ofFn, hlen_eq, hlen_p]
  · intro i hi1 hi2
    rw [List.getElem_ofFn]
    exact hpow_form i (by rw [List.length_ofFn, hlen_eq] at hi1; omega)

private lemma permOfPathCompl_pathOfPerm_permComplOfPerm (σ : Equiv.Perm V) {x y : V}
    (hσ : σ y = x) :
    permOfPathCompl (pathOfPerm σ hσ) (permComplOfPerm σ hσ) = σ := by
  ext v
  by_cases hv : v ∈ (pathOfPerm σ hσ).1.support
  · rw [permOfPathCompl_apply_mem _ _ hv, formPerm_support_eq_on_pathOfPerm σ hσ hv]
  · rw [permOfPathCompl_apply_not_mem _ _ hv, permComplOfPerm, Equiv.Perm.subtypePerm_apply]

private lemma perm_heq_of_val_eq {x y : V} {p₁ p₂ : (⊤ : SimpleGraph V).Path x y}
    (hp : p₁ = p₂) (τ₁ : Equiv.Perm (p₁.1.support.toFinsetᶜ : Finset V))
    (τ₂ : Equiv.Perm (p₂.1.support.toFinsetᶜ : Finset V))
    (hval : ∀ (v : V) (h₁ : v ∈ (p₁.1.support.toFinsetᶜ : Finset V))
      (h₂ : v ∈ (p₂.1.support.toFinsetᶜ : Finset V)),
      (τ₁ ⟨v, h₁⟩).1 = (τ₂ ⟨v, h₂⟩).1) :
    HEq τ₁ τ₂ := by
  subst hp
  refine heq_of_eq ?_
  ext ⟨v, hv⟩
  exact hval v hv hv

private lemma permComplOfPerm_permOfPathCompl_heq {x y : V} (p : (⊤ : SimpleGraph V).Path x y)
    (τ : Equiv.Perm (p.1.support.toFinsetᶜ : Finset V)) :
    HEq (permComplOfPerm (permOfPathCompl p τ) (permOfPathCompl_apply_end p τ)) τ := by
  refine perm_heq_of_val_eq (pathOfPerm_permOfPathCompl p τ) _ τ fun v h₁ h₂ ↦ ?_
  have hv_not : v ∉ p.1.support := not_mem_support_of_mem_compl p h₂
  change permOfPathCompl p τ v = (τ ⟨v, h₂⟩).1
  exact permOfPathCompl_apply_not_mem p τ hv_not

private noncomputable def permFixEquivPathProdCompl (x y : V) :
    {σ : Equiv.Perm V // σ y = x} ≃
      (p : (⊤ : SimpleGraph V).Path x y) × Equiv.Perm (p.1.support.toFinsetᶜ : Finset V) where
  toFun s := ⟨pathOfPerm s.1 s.2, permComplOfPerm s.1 s.2⟩
  invFun q := ⟨permOfPathCompl q.1 q.2, permOfPathCompl_apply_end q.1 q.2⟩
  left_inv s := by
    apply Subtype.ext
    exact permOfPathCompl_pathOfPerm_permComplOfPerm s.1 s.2
  right_inv q := by
    rcases q with ⟨p, τ⟩
    exact Sigma.ext (pathOfPerm_permOfPathCompl p τ) (permComplOfPerm_permOfPathCompl_heq p τ)

private lemma sign_formPerm_support {x y : V} (p : (⊤ : SimpleGraph V).Path x y) :
    Equiv.Perm.sign p.1.support.formPerm = (-1 : ℤˣ) ^ (p.1.support.toFinset.card + 1) := by
  have hnodup : p.1.support.Nodup := p.2.support_nodup
  have hcard : p.1.support.toFinset.card = p.1.support.length := by
    rw [List.toFinset_card_of_nodup hnodup]
  by_cases hlen : p.1.support.length ≤ 1
  · have hlen1 : p.1.support.length = 1 := by
      have hpos : 0 < p.1.support.length := List.length_pos_of_ne_nil p.1.support_ne_nil
      omega
    rw [(List.formPerm_eq_one_iff _ hnodup).mpr hlen, map_one, hcard, hlen1]
    rfl
  · have hge2 : 2 ≤ p.1.support.length := by omega
    have hcyc : p.1.support.formPerm.IsCycle := List.isCycle_formPerm hnodup hge2
    have hnot_sing : ∀ a : V, p.1.support ≠ [a] := by
      intro a ha
      have : p.1.support.length = 1 := by simp [ha]
      omega
    have hsupp : p.1.support.formPerm.support = p.1.support.toFinset :=
      List.support_formPerm_of_nodup _ hnodup hnot_sing
    rw [hcyc.sign, hsupp, pow_succ']
    simp

private lemma sign_permOfPathCompl {x y : V} (p : (⊤ : SimpleGraph V).Path x y)
    (τ : Equiv.Perm (p.1.support.toFinsetᶜ : Finset V)) :
    Equiv.Perm.sign (permOfPathCompl p τ) =
      (-1 : ℤˣ) ^ (p.1.support.toFinset.card + 1) * Equiv.Perm.sign τ := by
  rw [permOfPathCompl, map_mul, sign_formPerm_support p, Equiv.Perm.sign_ofSubtype]

private lemma prod_updateRow_permOfPathCompl {R : Type*} [CommRing R]
    (K : Matrix V V R) {x y : V} (p : (⊤ : SimpleGraph V).Path x y)
    (τ : Equiv.Perm (p.1.support.toFinsetᶜ : Finset V)) :
    ∏ v : V, (K.updateRow y (Pi.single x 1)) v (permOfPathCompl p τ v) =
      edgeProd K p.1 *
        ∏ v : (p.1.support.toFinsetᶜ : Finset V), K v.1 (τ v).1 := by
  have hsplit := (Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
    (p := fun v : V ↦ v ∈ p.1.support.toFinset)
    (f := fun v : V ↦ (K.updateRow y (Pi.single x 1)) v (permOfPathCompl p τ v))).symm
  rw [hsplit]
  have hfilter1 : Finset.univ.filter (fun v : V ↦ v ∈ p.1.support.toFinset) =
      p.1.support.toFinset := by
    ext v; simp
  have hfilter2 : Finset.univ.filter (fun v : V ↦ v ∉ p.1.support.toFinset) =
      p.1.support.toFinsetᶜ := by
    ext v; simp
  rw [hfilter1, hfilter2]
  congr 1
  · calc
      ∏ v ∈ p.1.support.toFinset,
          (K.updateRow y (Pi.single x 1)) v (permOfPathCompl p τ v)
          = ∏ v ∈ p.1.support.toFinset,
              (K.updateRow y (Pi.single x 1)) v (p.1.support.formPerm v) := by
            refine Finset.prod_congr rfl fun v hv ↦ ?_
            rw [permOfPathCompl_apply_mem p τ (List.mem_toFinset.mp hv)]
      _ = edgeProd K p.1 := prod_support_eq_edgeProd_mul_end K p
  · rw [← Finset.prod_attach (s := p.1.support.toFinsetᶜ)]
    change ∏ v : (p.1.support.toFinsetᶜ : Finset V),
        (K.updateRow y (Pi.single x 1)) v.1 (permOfPathCompl p τ v.1) = _
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hv_not : v.1 ∉ p.1.support := not_mem_support_of_mem_compl p v.2
    have hvy : v.1 ≠ y := fun h ↦ hv_not (h.symm ▸ p.1.end_mem_support)
    rw [Matrix.updateRow_ne hvy, permOfPathCompl_apply_not_mem p τ hv_not]

private lemma det_eq_sum_perm_row_apply {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M : Matrix n n R) :
    M.det = ∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : R) * ∏ i : n, M i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  simp

private lemma det_submatrix_finset_congr {W R : Type*} [DecidableEq W] [CommRing R]
    (K : Matrix W W R) {s t : Finset W} (h : s = t) :
    (K.submatrix (Subtype.val : s → W) (Subtype.val : s → W)).det =
      (K.submatrix (Subtype.val : t → W) (Subtype.val : t → W)).det := by
  subst h
  rfl

end JonesWestPermHelpers

section JonesWest

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The Jones–West path decomposition of the adjugate matrix over the complete graph: for any
matrix `K : Matrix V V R` over a commutative ring `R` and any `x, y : V`, the `(x, y)`-entry of
`K.adjugate` equals the signed sum over all simple paths `p` from `x` to `y` in
`(⊤ : SimpleGraph V)` of the principal minor complementary to `p` times the product of entries
of `K` along `p`. -/
theorem adjugate_eq_sum_path_top {R : Type*} [CommRing R] (K : Matrix V V R) (x y : V) :
    K.adjugate x y =
      ∑ p : (⊤ : SimpleGraph V).Path x y,
        (-1 : R) ^ (p.1.support.toFinset.card + 1) *
          (K.submatrix (Subtype.val : (p.1.support.toFinsetᶜ : Finset V) → V)
            (Subtype.val : (p.1.support.toFinsetᶜ : Finset V) → V)).det *
          edgeProd K p.1 := by
  rw [Matrix.adjugate_apply, det_eq_sum_perm_row_apply]
  let g : Equiv.Perm V → R := fun σ ↦
    (Equiv.Perm.sign σ : R) * ∏ v : V, (K.updateRow y (Pi.single x 1)) v (σ v)
  change ∑ σ : Equiv.Perm V, g σ = _
  have hzero : ∀ σ : Equiv.Perm V, σ y ≠ x → g σ = 0 := by
    intro σ hσ
    have hprod : ∏ v : V, (K.updateRow y (Pi.single x 1)) v (σ v) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ y) ?_
      rw [Matrix.updateRow_self, Pi.single_eq_of_ne hσ]
    simp only [g, hprod, mul_zero]
  have hfilt : ∑ σ : Equiv.Perm V, g σ =
      ∑ σ : {σ : Equiv.Perm V // σ y = x}, g σ.1 := by
    rw [← Finset.sum_filter_of_ne (p := fun σ : Equiv.Perm V ↦ σ y = x)]
    · exact Finset.sum_subtype (p := fun σ : Equiv.Perm V ↦ σ y = x)
        (s := Finset.univ.filter (fun σ : Equiv.Perm V ↦ σ y = x)) (by simp) g
    · intro σ _ hne
      by_contra h
      exact hne (hzero σ h)
  rw [hfilt, ← (permFixEquivPathProdCompl x y).symm.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hterm : ∀ τ : Equiv.Perm (p.1.support.toFinsetᶜ : Finset V),
      g ((permFixEquivPathProdCompl x y).symm ⟨p, τ⟩).1 =
      ((-1 : R) ^ (p.1.support.toFinset.card + 1) * edgeProd K p.1) *
        ((Equiv.Perm.sign τ : R) *
          ∏ v : (p.1.support.toFinsetᶜ : Finset V), K v.1 (τ v).1) := by
    intro τ
    change (Equiv.Perm.sign (permOfPathCompl p τ) : R) *
        ∏ v : V, (K.updateRow y (Pi.single x 1)) v (permOfPathCompl p τ v) = _
    rw [sign_permOfPathCompl p τ, prod_updateRow_permOfPathCompl K p τ]
    push_cast
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hdet :
      ∑ τ : Equiv.Perm (p.1.support.toFinsetᶜ : Finset V),
        (Equiv.Perm.sign τ : R) * ∏ v : (p.1.support.toFinsetᶜ : Finset V), K v.1 (τ v).1 =
      (K.submatrix (Subtype.val : (p.1.support.toFinsetᶜ : Finset V) → V)
        (Subtype.val : (p.1.support.toFinsetᶜ : Finset V) → V)).det := by
    rw [det_eq_sum_perm_row_apply]
    rfl
  rw [hdet]
  ring

/-- The Jones–West path decomposition of the adjugate matrix over a simple graph `G`: whenever
every nonzero off-diagonal entry of `K : Matrix V V R` corresponds to an edge of `G`, the
`(x, y)`-entry of `K.adjugate` decomposes as a sum over all paths in `G` from `x` to `y`. -/
theorem adjugate_eq_sum_path {R : Type*} [CommRing R] (K : Matrix V V R)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hKG : ∀ ⦃u v : V⦄, u ≠ v → K u v ≠ 0 → G.Adj u v) (x y : V) :
    K.adjugate x y =
      ∑ p : G.Path x y,
        (-1 : R) ^ (p.1.support.toFinset.card + 1) *
          (K.submatrix (Subtype.val : (p.1.support.toFinsetᶜ : Finset V) → V)
            (Subtype.val : (p.1.support.toFinsetᶜ : Finset V) → V)).det *
          edgeProd K p.1 := by
  rw [adjugate_eq_sum_path_top K x y]
  let f : G.Path x y → (⊤ : SimpleGraph V).Path x y :=
    fun p ↦ ⟨p.1.mapLe le_top, by
      refine SimpleGraph.Walk.IsPath.mk' ?_
      rw [SimpleGraph.Walk.support_mapLe_eq_support]
      exact p.2.support_nodup⟩
  have hf_inj : Function.Injective f := by
    intro p₁ p₂ h
    have hsupp : p₁.1.support = p₂.1.support := by
      have := congrArg (fun q : (⊤ : SimpleGraph V).Path x y ↦ q.1.support) h
      simpa [f, SimpleGraph.Walk.support_mapLe_eq_support] using this
    exact Subtype.ext (SimpleGraph.Walk.support_injective hsupp)
  symm
  refine Finset.sum_of_injOn f (fun _ _ _ _ h ↦ hf_inj h)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · intro q _ hq_not_range
    have hnot : ¬ ∀ e ∈ q.1.edges, e ∈ G.edgeSet := by
      intro hall
      apply hq_not_range
      let p : G.Path x y := ⟨q.1.transfer G hall, SimpleGraph.Walk.IsPath.mk' <| by
        rw [SimpleGraph.Walk.support_transfer]
        exact q.2.support_nodup⟩
      refine ⟨p, Finset.mem_univ _, ?_⟩
      apply Subtype.ext
      apply SimpleGraph.Walk.support_injective
      simp [f, p, SimpleGraph.Walk.support_transfer]
    rw [edgeProd_eq_zero_of_not_adj hKG q.1 hnot, mul_zero]
  · intro p _
    have hsupp : (f p).1.support = p.1.support :=
      SimpleGraph.Walk.support_mapLe_eq_support le_top p.1
    have hprod : edgeProd K (f p).1 = edgeProd K p.1 :=
      edgeProd_mapLe le_top K p.1
    have hfin : p.1.support.toFinsetᶜ = (f p).1.support.toFinsetᶜ := by rw [hsupp]
    rw [hprod, hsupp, det_submatrix_finset_congr K hfin]

/-- The Jones–West path decomposition of the inverse matrix over a field: for any matrix
`K : Matrix V V 𝕜` whose off-diagonal nonzero entries lie in `G`, every entry `K⁻¹ x y` equals the
sum over all paths `p : G.Path x y` of the signed ratio of complementary principal minor to `K.det`
multiplied by `edgeProd K p.1` (when `K.det = 0`, both sides vanish identically). -/
theorem inv_eq_sum_path {𝕜 : Type*} [Field 𝕜] (K : Matrix V V 𝕜)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hKG : ∀ ⦃u v : V⦄, u ≠ v → K u v ≠ 0 → G.Adj u v) (x y : V) :
    K⁻¹ x y =
      ∑ p : G.Path x y,
        (-1 : 𝕜) ^ (p.1.support.toFinset.card + 1) *
          ((K.submatrix (Subtype.val : (p.1.support.toFinsetᶜ : Finset V) → V)
            (Subtype.val : (p.1.support.toFinsetᶜ : Finset V) → V)).det / K.det) *
          edgeProd K p.1 := by
  have hinv : K⁻¹ x y = K.det⁻¹ * K.adjugate x y := by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [hinv, adjugate_eq_sum_path K G hKG x y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

end JonesWest

end Papers.arxiv_1907_05781
