module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tai Do Duc, Bernhard Schmidt, "Unique
   Differences in Symmetric Subsets of $\mathbb{F}_p$", arXiv:1902.05195 (v1),
   https://arxiv.org/abs/1902.05195. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_1902_05195.Defs

import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic
import Papers.arxiv_1902_05195.GramVolume

/-!
# Equations of Type 1: Directed Path Decomposition and Gram Determinant Bounds

This module formalizes Section 5 of `arXiv:1902.05195v1`, establishing the directed-path structure
of equations of type 1 ($3x_i \pm x_{\sigma(i)} = 0$), the exact Gram determinant along a directed
path via tridiagonal Laplace expansion, and the resulting upper bound on $\det(BB^T)$.

## Main declarations

- `Papers.arxiv_1902_05195.typeOneDigraph`: canonical `Digraph (Fin m)` with arcs `(i, σ i)`
  for `i ∈ I`.
- `Papers.arxiv_1902_05195.typeOneDigraph_outDegree_le_one`,
  `Papers.arxiv_1902_05195.typeOne_injOn`,
  `Papers.arxiv_1902_05195.typeOneDigraph_inDegree_le_one`,
  `Papers.arxiv_1902_05195.typeOneDigraph_isAcyclic`,
  `Papers.arxiv_1902_05195.IsTypeOnePathDecomp`,
  `Papers.arxiv_1902_05195.exists_typeOneDigraph_pathDecomp`:
  Lemma 5.1 (proved under the sharper parity-refined hypothesis `3 ^ m + 1 < 2 * p`,
  together with the exact `3 ^ m ≤ p` specialization).
- `Papers.arxiv_1902_05195.typeOneDigraph_toSimpleGraphInclusive_isAcyclic`:
  Remark 5.2, establishing that the underlying undirected graph contains no cycle.
- `Papers.arxiv_1902_05195.typeOneRowVec`, `Papers.arxiv_1902_05195.typeOneTridiag`,
  `Papers.arxiv_1902_05195.det_typeOneTridiag`,
  `Papers.arxiv_1902_05195.det_typeOnePath_mul_transpose`,
  `Papers.arxiv_1902_05195.det_typeOnePathFinset_mul_transpose`:
  Lemma 5.3, computing $\det(BB^T) = (9^{|J|+1} - 1) / 8$ for any directed path.
- `Papers.arxiv_1902_05195.typeOne_pathDet_lt`,
  `Papers.arxiv_1902_05195.det_typeOne_mul_transpose_le_of_pathDecomp`,
  `Papers.arxiv_1902_05195.det_typeOne_mul_transpose_lt_of_pathDecomp`,
  `Papers.arxiv_1902_05195.det_typeOne_mul_transpose_le`,
  `Papers.arxiv_1902_05195.det_typeOne_mul_transpose_lt`:
  Corollary 5.4, bounding $\det(BB^T) < 11^t 9^{|I|-t}$ for nonempty $I$ (and its unconditional
  non-strict counterpart valid when $I = \emptyset$).

## Source correspondence

Corresponds to Section 5 (Equations of Type 1: Lemma 5.1, Remark 5.2, Lemma 5.3, and
Corollary 5.4) of `arXiv:1902.05195v1`. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1902_05195

open scoped Matrix

/-! ### The type-1 digraph and degree/acyclicity properties (Lemma `graph`) -/

/-- The directed graph on `Fin m` with directed arcs `(i, σ i)` for `i ∈ I`. -/
def typeOneDigraph {m : ℕ} (I : Finset (Fin m)) (σ : Fin m → Fin m) : Digraph (Fin m) where
  Adj u v := u ∈ I ∧ σ u = v

theorem typeOneDigraph_def {m : ℕ} (I : Finset (Fin m)) (σ : Fin m → Fin m) :
    typeOneDigraph I σ = ⟨fun u v ↦ u ∈ I ∧ σ u = v⟩ := by
  rfl

@[simp]
theorem typeOneDigraph_adj {m : ℕ} {I : Finset (Fin m)} {σ : Fin m → Fin m} {u v : Fin m} :
    (typeOneDigraph I σ).Adj u v ↔ u ∈ I ∧ σ u = v := by
  rfl

/-- When `σ i ≠ i` on `I`, `typeOneDigraph I σ` has no self-loops. -/
theorem typeOneDigraph_isLoopless {m : ℕ} {I : Finset (Fin m)} {σ : Fin m → Fin m}
    (hσ_ne : ∀ i ∈ I, σ i ≠ i) : (typeOneDigraph I σ).IsLoopless := by
  rw [Digraph.isLoopless_iff]
  intro v hv
  rw [typeOneDigraph_adj] at hv
  exact hσ_ne v hv.1 hv.2

/-- Every vertex `u ∈ I` has outdegree `1` in `typeOneDigraph I σ`. -/
theorem typeOneDigraph_outDegree_eq_one {m : ℕ} {I : Finset (Fin m)} {σ : Fin m → Fin m}
    {u : Fin m} (hu : u ∈ I) : (typeOneDigraph I σ).outDegree u = 1 := by
  rw [Digraph.outDegree_def]
  have hset : (typeOneDigraph I σ).outNeighborSet u = {σ u} := by
    ext w
    simp [hu, eq_comm]
  rw [hset, Set.ncard_singleton]

/-- Every vertex `u ∉ I` has outdegree `0` in `typeOneDigraph I σ`. -/
theorem typeOneDigraph_outDegree_eq_zero {m : ℕ} {I : Finset (Fin m)} {σ : Fin m → Fin m}
    {u : Fin m} (hu : u ∉ I) : (typeOneDigraph I σ).outDegree u = 0 := by
  rw [Digraph.outDegree_eq_zero_iff]
  intro w hw
  exact hu hw.1

/-- Every vertex of `typeOneDigraph I σ` has outdegree at most `1`. -/
theorem typeOneDigraph_outDegree_le_one {m : ℕ} (I : Finset (Fin m)) (σ : Fin m → Fin m)
    (u : Fin m) : (typeOneDigraph I σ).outDegree u ≤ 1 := by
  by_cases hu : u ∈ I
  · rw [typeOneDigraph_outDegree_eq_one hu]
  · rw [typeOneDigraph_outDegree_eq_zero hu]
    exact Nat.zero_le 1

/-- Under the type-1 equations on pairwise non-opposite elements, `σ` is injective on `I`. -/
theorem typeOne_injOn {p m : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a : Fin m → ZMod p} (hadist : ∀ i j : Fin m, i ≠ j → a i ≠ a j ∧ a i ≠ -a j)
    {I : Finset (Fin m)} {σ : Fin m → Fin m} {s : Fin m → ℤ}
    (hs : ∀ i ∈ I, s i = 1 ∨ s i = -1)
    (heq : ∀ i ∈ I, (3 : ZMod p) * a i + (s i : ZMod p) * a (σ i) = 0) :
    Set.InjOn σ (I : Set (Fin m)) := by
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h
    have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    omega
  intro j hj k hk hσ
  by_contra hjk
  have hj' := heq j hj
  have hk' := heq k hk
  rw [hσ] at hj'
  rcases hs j hj with hsj | hsj <;> rcases hs k hk with hsk | hsk
  · rw [hsj, Int.cast_one, one_mul] at hj'
    rw [hsk, Int.cast_one, one_mul] at hk'
    have hmul : (3 : ZMod p) * (a j - a k) = 0 := by linear_combination hj' - hk'
    have hsub : a j - a k = 0 := (mul_eq_zero.mp hmul).resolve_left h3
    exact (hadist j k hjk).1 (sub_eq_zero.mp hsub)
  · rw [hsj, Int.cast_one, one_mul] at hj'
    rw [hsk, Int.cast_neg, Int.cast_one] at hk'
    have hmul : (3 : ZMod p) * (a j + a k) = 0 := by linear_combination hj' + hk'
    have hadd : a j + a k = 0 := (mul_eq_zero.mp hmul).resolve_left h3
    exact (hadist j k hjk).2 (eq_neg_of_add_eq_zero_left hadd)
  · rw [hsj, Int.cast_neg, Int.cast_one] at hj'
    rw [hsk, Int.cast_one, one_mul] at hk'
    have hmul : (3 : ZMod p) * (a j + a k) = 0 := by linear_combination hj' + hk'
    have hadd : a j + a k = 0 := (mul_eq_zero.mp hmul).resolve_left h3
    exact (hadist j k hjk).2 (eq_neg_of_add_eq_zero_left hadd)
  · rw [hsj, Int.cast_neg, Int.cast_one] at hj'
    rw [hsk, Int.cast_neg, Int.cast_one] at hk'
    have hmul : (3 : ZMod p) * (a j - a k) = 0 := by linear_combination hj' - hk'
    have hsub : a j - a k = 0 := (mul_eq_zero.mp hmul).resolve_left h3
    exact (hadist j k hjk).1 (sub_eq_zero.mp hsub)

/-- When `σ` is injective on `I`, every vertex `v ∈ I.image σ` has indegree `1`. -/
theorem typeOneDigraph_inDegree_eq_one_of_injOn {m : ℕ} {I : Finset (Fin m)} {σ : Fin m → Fin m}
    (hinj : Set.InjOn σ (I : Set (Fin m))) {v : Fin m} (hv : v ∈ I.image σ) :
    (typeOneDigraph I σ).inDegree v = 1 := by
  rw [Digraph.inDegree_def]
  obtain ⟨u, huI, rfl⟩ := Finset.mem_image.mp hv
  have hset : (typeOneDigraph I σ).inNeighborSet (σ u) = {u} := by
    ext w
    simp only [Digraph.mem_inNeighborSet_iff, typeOneDigraph_adj, Set.mem_singleton_iff]
    exact ⟨fun hw ↦ hinj hw.1 huI hw.2, fun hw ↦ by subst hw; exact ⟨huI, rfl⟩⟩
  rw [hset, Set.ncard_singleton]

/-- Every vertex `v ∉ I.image σ` has indegree `0` in `typeOneDigraph I σ`. -/
theorem typeOneDigraph_inDegree_eq_zero {m : ℕ} {I : Finset (Fin m)} {σ : Fin m → Fin m}
    {v : Fin m} (hv : v ∉ I.image σ) : (typeOneDigraph I σ).inDegree v = 0 := by
  rw [Digraph.inDegree_eq_zero_iff]
  intro u hu
  exact hv (Finset.mem_image.mpr ⟨u, hu.1, hu.2⟩)

/-- Every vertex of `typeOneDigraph I σ` has indegree at most `1`. -/
theorem typeOneDigraph_inDegree_le_one {p m : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a : Fin m → ZMod p} (hadist : ∀ i j : Fin m, i ≠ j → a i ≠ a j ∧ a i ≠ -a j)
    {I : Finset (Fin m)} {σ : Fin m → Fin m} {s : Fin m → ℤ}
    (hs : ∀ i ∈ I, s i = 1 ∨ s i = -1)
    (heq : ∀ i ∈ I, (3 : ZMod p) * a i + (s i : ZMod p) * a (σ i) = 0) (v : Fin m) :
    (typeOneDigraph I σ).inDegree v ≤ 1 := by
  have hinj := typeOne_injOn hp5 hadist hs heq
  by_cases hv : v ∈ I.image σ
  · rw [typeOneDigraph_inDegree_eq_one_of_injOn hinj hv]
  · rw [typeOneDigraph_inDegree_eq_zero hv]
    exact Nat.zero_le 1

private lemma exists_iterate_of_transGen_typeOneDigraph {m : ℕ} {I : Finset (Fin m)}
    {σ : Fin m → Fin m} {u w : Fin m}
    (h : Relation.TransGen (typeOneDigraph I σ).Adj u w) :
    ∃ L : ℕ, 1 ≤ L ∧ (∀ k < L, σ^[k] u ∈ I) ∧ σ^[L] u = w := by
  induction h with
  | single huv =>
    rw [typeOneDigraph_adj] at huv
    refine ⟨1, le_rfl, fun k hk ↦ ?_, ?_⟩
    · have hk0 : k = 0 := by omega
      subst hk0
      exact huv.1
    · simpa using huv.2
  | @tail b c _ hbc ih =>
    rw [typeOneDigraph_adj] at hbc
    rcases ih with ⟨L, hL1, hI, hiter⟩
    refine ⟨L + 1, by omega, fun k hk ↦ ?_, ?_⟩
    · by_cases hlt : k < L
      · exact hI k hlt
      · have hkL : k = L := by omega
        subst hkL
        rw [hiter]
        exact hbc.1
    · rw [Function.iterate_succ_apply', hiter]
      exact hbc.2

private lemma transGen_typeOneDigraph_of_iterate {m : ℕ} {I : Finset (Fin m)}
    {σ : Fin m → Fin m} {u : Fin m} :
    ∀ {L : ℕ}, 1 ≤ L → (∀ k < L, σ^[k] u ∈ I) →
      Relation.TransGen (typeOneDigraph I σ).Adj u (σ^[L] u) := by
  intro L
  induction L with
  | zero =>
    intro h0 _
    omega
  | succ L ih =>
    intro _ hI
    cases L with
    | zero =>
      exact Relation.TransGen.single ⟨hI 0 (by omega), rfl⟩
    | succ L' =>
      have hprev := ih (by omega) (fun k hk ↦ hI k (by omega))
      have hstep : (typeOneDigraph I σ).Adj (σ^[L' + 1] u) (σ^[L' + 2] u) := by
        rw [typeOneDigraph_adj]
        exact ⟨hI (L' + 1) (by omega), (Function.iterate_succ_apply' σ (L' + 1) u).symm⟩
      exact hprev.tail hstep

private lemma a_iterate_eq_sign_pow_three {p m : ℕ} {a : Fin m → ZMod p}
    {I : Finset (Fin m)} {σ : Fin m → Fin m} {s : Fin m → ℤ}
    (hs : ∀ i ∈ I, s i = 1 ∨ s i = -1)
    (heq : ∀ i ∈ I, (3 : ZMod p) * a i + (s i : ZMod p) * a (σ i) = 0) (u : Fin m) :
    ∀ k : ℕ, (∀ j < k, σ^[j] u ∈ I) →
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ a (σ^[k] u) = (ε : ZMod p) * (3 : ZMod p) ^ k * a u := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨1, Or.inl rfl, by simp⟩
  | succ k ih =>
    intro hI
    obtain ⟨ε, hε, ha⟩ := ih (fun j hj ↦ hI j (by omega))
    have hkI : σ^[k] u ∈ I := hI k (by omega)
    have hstep := heq (σ^[k] u) hkI
    rw [Function.iterate_succ_apply']
    rcases hs (σ^[k] u) hkI with hsk | hsk
    · refine ⟨-ε, ?_, ?_⟩
      · rcases hε with rfl | rfl <;> simp
      · rw [hsk, Int.cast_one, one_mul] at hstep
        have ha' : a (σ (σ^[k] u)) = -(3 : ZMod p) * a (σ^[k] u) := by
          linear_combination hstep
        rw [ha', ha]
        push_cast
        ring
    · refine ⟨ε, hε, ?_⟩
      rw [hsk, Int.cast_neg, Int.cast_one] at hstep
      have ha' : a (σ (σ^[k] u)) = (3 : ZMod p) * a (σ^[k] u) := by
        linear_combination -hstep
      rw [ha', ha]
      ring

private lemma not_sign_pow_three_sub_one_eq_zero {p L m : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hL1 : 1 ≤ L) (hLm : L ≤ m) (hbound : 3 ^ m + 1 < 2 * p) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    (ε : ZMod p) * (3 : ZMod p) ^ L - 1 ≠ 0 := by
  have hp_prime : p.Prime := Fact.out
  have hnotdvd2 : ¬ p ∣ 2 := fun hdvd ↦ by
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have h3pow_ge : 3 ≤ 3 ^ L := by
    calc 3 = 3 ^ 1 := (pow_one 3).symm
      _ ≤ 3 ^ L := Nat.pow_le_pow_right (by omega) hL1
  have h3pow_le : 3 ^ L ≤ 3 ^ m := Nat.pow_le_pow_right (by omega) hLm
  have hodd : Odd (3 ^ L) := Odd.pow (by decide)
  rcases hodd with ⟨r, hr⟩
  rcases hε with rfl | rfl
  · intro h0
    have hcast : ((2 * r : ℕ) : ZMod p) = 0 := by
      have hsub : ((2 * r + 1 : ℕ) : ZMod p) - 1 = 0 := by
        rw [← hr]
        simpa using h0
      push_cast at hsub ⊢
      linear_combination hsub
    have hdvd : p ∣ 2 * r := (ZMod.natCast_eq_zero_iff (2 * r) p).mp hcast
    have hpr : p ∣ r := (hp_prime.dvd_mul.mp hdvd).resolve_left hnotdvd2
    have hle : p ≤ r := Nat.le_of_dvd (by omega) hpr
    omega
  · intro h0
    have hcast : ((2 * (r + 1) : ℕ) : ZMod p) = 0 := by
      have hadd : ((2 * r + 1 : ℕ) : ZMod p) + 1 = 0 := by
        rw [← hr]
        have h0' : -(3 : ZMod p) ^ L - 1 = 0 := by simpa using h0
        push_cast
        linear_combination -h0'
      push_cast at hadd ⊢
      linear_combination hadd
    have hdvd : p ∣ 2 * (r + 1) := (ZMod.natCast_eq_zero_iff (2 * (r + 1)) p).mp hcast
    have hpr : p ∣ r + 1 := (hp_prime.dvd_mul.mp hdvd).resolve_left hnotdvd2
    have hle : p ≤ r + 1 := Nat.le_of_dvd (by omega) hpr
    omega

/-- Under the parity-refined bound `3 ^ m + 1 < 2 * p`, `typeOneDigraph I σ` is acyclic. -/
theorem typeOneDigraph_isAcyclic {p m : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a : Fin m → ZMod p} (ha0 : ∀ i : Fin m, a i ≠ 0)
    (hbound : 3 ^ m + 1 < 2 * p)
    {I : Finset (Fin m)} {σ : Fin m → Fin m} {s : Fin m → ℤ}
    (hσ_ne : ∀ i ∈ I, σ i ≠ i) (hs : ∀ i ∈ I, s i = 1 ∨ s i = -1)
    (heq : ∀ i ∈ I, (3 : ZMod p) * a i + (s i : ZMod p) * a (σ i) = 0) :
    (typeOneDigraph I σ).IsAcyclic := by
  classical
  rw [Digraph.isAcyclic_iff]
  intro v hvv
  have hex : ∃ L : ℕ, 1 ≤ L ∧ ∃ u : Fin m, (∀ k < L, σ^[k] u ∈ I) ∧ σ^[L] u = u := by
    obtain ⟨L, hL1, hI, hiter⟩ := exists_iterate_of_transGen_typeOneDigraph hvv
    exact ⟨L, hL1, v, hI, hiter⟩
  set L := Nat.find hex
  have hspec := Nat.find_spec hex
  change 1 ≤ L ∧ ∃ u : Fin m, (∀ k < L, σ^[k] u ∈ I) ∧ σ^[L] u = u at hspec
  obtain ⟨hL1, u, hI, hiter⟩ := hspec
  have hmin : ∀ L' < L, ¬ (1 ≤ L' ∧ ∃ w : Fin m, (∀ k < L', σ^[k] w ∈ I) ∧ σ^[L'] w = w) :=
    fun L' hlt ↦ Nat.find_min hex hlt
  by_cases hL_eq_one : L = 1
  · have huI : u ∈ I := hI 0 (by omega)
    have hfix : σ u = u := by
      rw [hL_eq_one, Function.iterate_one] at hiter
      exact hiter
    exact hσ_ne u huI hfix
  · have hinj_fin : Function.Injective (fun k : Fin L ↦ σ^[k.1] u) := by
      intro k₁ k₂ hk
      by_contra hne
      wlog hlt : k₁.1 < k₂.1 generalizing k₁ k₂
      · exact this hk.symm (Ne.symm hne) (by omega)
      have hdiff_lt : k₂.1 - k₁.1 < L := by omega
      apply hmin (k₂.1 - k₁.1) hdiff_lt
      refine ⟨by omega, σ^[k₁.1] u, fun j hj ↦ ?_, ?_⟩
      · rw [← Function.iterate_add_apply]
        exact hI (j + k₁.1) (by omega)
      · rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]
        exact hk.symm
    have hLm : L ≤ m := by
      simpa using Fintype.card_le_of_injective _ hinj_fin
    obtain ⟨ε, hε, ha⟩ := a_iterate_eq_sign_pow_three hs heq u L hI
    rw [hiter] at ha
    have hmul : ((ε : ZMod p) * (3 : ZMod p) ^ L - 1) * a u = 0 := by
      linear_combination -ha
    have hzero : (ε : ZMod p) * (3 : ZMod p) ^ L - 1 = 0 :=
      (mul_eq_zero.mp hmul).resolve_right (ha0 u)
    exact not_sign_pow_three_sub_one_eq_zero hp5 hL1 hLm hbound hε hzero

/-- Under `3 ^ m ≤ p`, `typeOneDigraph I σ` is acyclic. -/
theorem typeOneDigraph_isAcyclic_of_pow_le {p m : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a : Fin m → ZMod p} (ha0 : ∀ i : Fin m, a i ≠ 0)
    (h3p : 3 ^ m ≤ p)
    {I : Finset (Fin m)} {σ : Fin m → Fin m} {s : Fin m → ℤ}
    (hσ_ne : ∀ i ∈ I, σ i ≠ i) (hs : ∀ i ∈ I, s i = 1 ∨ s i = -1)
    (heq : ∀ i ∈ I, (3 : ZMod p) * a i + (s i : ZMod p) * a (σ i) = 0) :
    (typeOneDigraph I σ).IsAcyclic :=
  typeOneDigraph_isAcyclic hp5 ha0 (by omega) hσ_ne hs heq

private lemma reflTransGen_head_getLast_of_isChain {V : Type*} {D : Digraph V} :
    ∀ {P : List V} (hne : P ≠ []), P.IsChain D.Adj →
      Relation.ReflTransGen D.Adj (P.head hne) (P.getLast hne) := by
  intro P
  induction P with
  | nil =>
    intro hne _
    exact absurd rfl hne
  | cons x xs ih =>
    intro _ hchain
    cases xs with
    | nil => exact Relation.ReflTransGen.refl
    | cons y ys =>
      rw [List.isChain_cons_cons] at hchain
      have htail := ih (List.cons_ne_nil y ys) hchain.2
      exact Relation.ReflTransGen.head hchain.1 htail

/-- An acyclic digraph contains no directed cycle (`Digraph.IsDirectedCycle`). -/
theorem not_exists_isDirectedCycle_of_isAcyclic {V : Type*} {D : Digraph V} (hD : D.IsAcyclic) :
    ¬ ∃ C : List V, D.IsDirectedCycle C := by
  rintro ⟨C, hC⟩
  have hrt := reflTransGen_head_getLast_of_isChain hC.ne_nil hC.isChain
  have hloop : Relation.TransGen D.Adj (C.head hC.ne_nil) (C.head hC.ne_nil) :=
    Relation.TransGen.tail' hrt hC.adj_getLast_head
  exact hD.not_transGen_self (C.head hC.ne_nil) hloop

/-- `typeOneDigraph I σ` contains no directed cycle (`Digraph.IsDirectedCycle`). -/
theorem typeOneDigraph_not_exists_isDirectedCycle {p m : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a : Fin m → ZMod p} (ha0 : ∀ i : Fin m, a i ≠ 0)
    (hbound : 3 ^ m + 1 < 2 * p)
    {I : Finset (Fin m)} {σ : Fin m → Fin m} {s : Fin m → ℤ}
    (hσ_ne : ∀ i ∈ I, σ i ≠ i) (hs : ∀ i ∈ I, s i = 1 ∨ s i = -1)
    (heq : ∀ i ∈ I, (3 : ZMod p) * a i + (s i : ZMod p) * a (σ i) = 0) :
    ¬ ∃ C : List (Fin m), (typeOneDigraph I σ).IsDirectedCycle C :=
  not_exists_isDirectedCycle_of_isAcyclic
    (typeOneDigraph_isAcyclic hp5 ha0 hbound hσ_ne hs heq)

/-! ### Disjoint directed-path decomposition (Lemma `graph`) -/

/-- Predicate stating that `Ps : Fin t → List (Fin m)` decomposes the edge set of
`typeOneDigraph I σ` into `t` pairwise vertex-disjoint directed paths of length at least `2`
inside the active vertex set `I ∪ I.image σ`, with total edge count `I.card`. -/
def IsTypeOnePathDecomp {m t : ℕ} (I : Finset (Fin m)) (σ : Fin m → Fin m)
    (Ps : Fin t → List (Fin m)) : Prop :=
  (∀ j : Fin t, (typeOneDigraph I σ).IsDirectedPath (Ps j)) ∧
  (∀ j : Fin t, 2 ≤ (Ps j).length) ∧
  (∀ j : Fin t, ∀ v ∈ Ps j, v ∈ I ∪ I.image σ) ∧
  (∀ j₁ j₂ : Fin t, j₁ ≠ j₂ → List.Disjoint (Ps j₁) (Ps j₂)) ∧
  (∀ i ∈ I, ∃! j : Fin t, i ∈ (Ps j).dropLast) ∧
  (∑ j : Fin t, ((Ps j).length - 1) = I.card)

theorem isTypeOnePathDecomp_def {m t : ℕ} (I : Finset (Fin m)) (σ : Fin m → Fin m)
    (Ps : Fin t → List (Fin m)) :
    IsTypeOnePathDecomp I σ Ps =
      ((∀ j : Fin t, (typeOneDigraph I σ).IsDirectedPath (Ps j)) ∧
       (∀ j : Fin t, 2 ≤ (Ps j).length) ∧
       (∀ j : Fin t, ∀ v ∈ Ps j, v ∈ I ∪ I.image σ) ∧
       (∀ j₁ j₂ : Fin t, j₁ ≠ j₂ → List.Disjoint (Ps j₁) (Ps j₂)) ∧
       (∀ i ∈ I, ∃! j : Fin t, i ∈ (Ps j).dropLast) ∧
       (∑ j : Fin t, ((Ps j).length - 1) = I.card)) := by
  rfl

@[simp]
theorem isTypeOnePathDecomp_iff {m t : ℕ} {I : Finset (Fin m)} {σ : Fin m → Fin m}
    {Ps : Fin t → List (Fin m)} :
    IsTypeOnePathDecomp I σ Ps ↔
      (∀ j : Fin t, (typeOneDigraph I σ).IsDirectedPath (Ps j)) ∧
      (∀ j : Fin t, 2 ≤ (Ps j).length) ∧
      (∀ j : Fin t, ∀ v ∈ Ps j, v ∈ I ∪ I.image σ) ∧
      (∀ j₁ j₂ : Fin t, j₁ ≠ j₂ → List.Disjoint (Ps j₁) (Ps j₂)) ∧
      (∀ i ∈ I, ∃! j : Fin t, i ∈ (Ps j).dropLast) ∧
      (∑ j : Fin t, ((Ps j).length - 1) = I.card) := by
  rfl

private lemma exists_iterate_notMem {m : ℕ} (I : Finset (Fin m)) (σ : Fin m → Fin m)
    (hacyc : (typeOneDigraph I σ).IsAcyclic) (u : Fin m) :
    ∃ k : ℕ, σ^[k] u ∉ I := by
  by_contra hall
  push Not at hall
  have hlt : Fintype.card (Fin m) < Fintype.card (Fin (m + 1)) := by simp
  obtain ⟨k₁, k₂, hne, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (m + 1) ↦ σ^[k.1] u) hlt
  wlog hlt_k : k₁.1 < k₂.1 generalizing k₁ k₂
  · exact this k₂ k₁ hne.symm heq.symm (by omega)
  have htg :
      Relation.TransGen (typeOneDigraph I σ).Adj (σ^[k₁.1] u)
        (σ^[k₂.1 - k₁.1] (σ^[k₁.1] u)) :=
    transGen_typeOneDigraph_of_iterate (by omega) fun j _ ↦ by
      rw [← Function.iterate_add_apply]
      exact hall _
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt_k), ← heq] at htg
  exact hacyc.not_transGen_self (σ^[k₁.1] u) htg

private noncomputable def typeOnePathLen {m : ℕ} (I : Finset (Fin m)) (σ : Fin m → Fin m)
    (hacyc : (typeOneDigraph I σ).IsAcyclic) (u : Fin m) : ℕ := by
  classical exact Nat.find (exists_iterate_notMem I σ hacyc u)

private lemma typeOnePathLen_spec {m : ℕ} (I : Finset (Fin m)) (σ : Fin m → Fin m)
    (hacyc : (typeOneDigraph I σ).IsAcyclic) (u : Fin m) :
    σ^[typeOnePathLen I σ hacyc u] u ∉ I := by
  classical exact Nat.find_spec (exists_iterate_notMem I σ hacyc u)

private lemma typeOnePathLen_mem {m : ℕ} (I : Finset (Fin m)) (σ : Fin m → Fin m)
    (hacyc : (typeOneDigraph I σ).IsAcyclic) (u : Fin m) {k : ℕ}
    (hk : k < typeOnePathLen I σ hacyc u) : σ^[k] u ∈ I := by
  classical
  by_contra hnot
  exact Nat.find_min (exists_iterate_notMem I σ hacyc u) hk hnot

private lemma typeOnePathLen_pos_of_mem {m : ℕ} {I : Finset (Fin m)} {σ : Fin m → Fin m}
    (hacyc : (typeOneDigraph I σ).IsAcyclic) {u : Fin m} (hu : u ∈ I) :
    1 ≤ typeOnePathLen I σ hacyc u := by
  by_contra hlt
  have h0 : typeOnePathLen I σ hacyc u = 0 := by omega
  have hnot := typeOnePathLen_spec I σ hacyc u
  rw [h0, Function.iterate_zero_apply] at hnot
  exact hnot hu

private noncomputable def typeOnePathFrom {m : ℕ} (I : Finset (Fin m)) (σ : Fin m → Fin m)
    (hacyc : (typeOneDigraph I σ).IsAcyclic) (u : Fin m) : List (Fin m) :=
  (List.range (typeOnePathLen I σ hacyc u + 1)).map (fun k ↦ σ^[k] u)

private lemma typeOnePathFrom_length {m : ℕ} (I : Finset (Fin m)) (σ : Fin m → Fin m)
    (hacyc : (typeOneDigraph I σ).IsAcyclic) (u : Fin m) :
    (typeOnePathFrom I σ hacyc u).length = typeOnePathLen I σ hacyc u + 1 := by
  simp [typeOnePathFrom]

private lemma typeOnePathFrom_dropLast {m : ℕ} (I : Finset (Fin m)) (σ : Fin m → Fin m)
    (hacyc : (typeOneDigraph I σ).IsAcyclic) (u : Fin m) :
    (typeOnePathFrom I σ hacyc u).dropLast =
      (List.range (typeOnePathLen I σ hacyc u)).map (fun k ↦ σ^[k] u) := by
  simp [typeOnePathFrom, List.range_succ]

private lemma typeOnePathFrom_isDirectedPath {m : ℕ} (I : Finset (Fin m)) (σ : Fin m → Fin m)
    (hacyc : (typeOneDigraph I σ).IsAcyclic) (u : Fin m) :
    (typeOneDigraph I σ).IsDirectedPath (typeOnePathFrom I σ hacyc u) := by
  rw [Digraph.isDirectedPath_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp [typeOnePathFrom]
  · rw [typeOnePathFrom, List.nodup_map_iff_inj_on List.nodup_range]
    intro k₁ hk₁ k₂ hk₂ heq
    rw [List.mem_range] at hk₁ hk₂
    by_contra hne
    wlog hlt : k₁ < k₂ generalizing k₁ k₂
    · exact this k₂ hk₂ k₁ hk₁ heq.symm (Ne.symm hne) (by omega)
    have htg := transGen_typeOneDigraph_of_iterate (I := I) (σ := σ) (u := σ^[k₁] u)
      (L := k₂ - k₁) (by omega) fun j hj ↦ by
        rw [← Function.iterate_add_apply]
        exact typeOnePathLen_mem I σ hacyc u (by omega)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt), ← heq] at htg
    exact hacyc.not_transGen_self (σ^[k₁] u) htg
  · rw [List.isChain_iff_getElem]
    intro i hi
    simp only [typeOnePathFrom, List.length_map, List.length_range] at hi
    simp only [typeOnePathFrom, List.getElem_map, List.getElem_range, typeOneDigraph_adj]
    refine ⟨typeOnePathLen_mem I σ hacyc u (by omega), ?_⟩
    rw [Function.iterate_succ_apply']

private lemma typeOne_source_iterate_unique {m : ℕ} {I : Finset (Fin m)} {σ : Fin m → Fin m}
    (hinj : Set.InjOn σ (I : Set (Fin m))) (hacyc : (typeOneDigraph I σ).IsAcyclic)
    {u₁ u₂ : Fin m} (hu₁ : u₁ ∈ I \ I.image σ) (hu₂ : u₂ ∈ I \ I.image σ) :
    ∀ {k₁ k₂ : ℕ}, k₁ ≤ typeOnePathLen I σ hacyc u₁ → k₂ ≤ typeOnePathLen I σ hacyc u₂ →
      σ^[k₁] u₁ = σ^[k₂] u₂ → u₁ = u₂ ∧ k₁ = k₂ := by
  intro k₁
  induction k₁ with
  | zero =>
    intro k₂ _ hk₂ heq
    cases k₂ with
    | zero => exact ⟨by simpa using heq, rfl⟩
    | succ j₂ =>
      exfalso
      have hu₁_not : u₁ ∉ I.image σ := (Finset.mem_sdiff.mp hu₁).2
      have hj₂I : σ^[j₂] u₂ ∈ I := typeOnePathLen_mem I σ hacyc u₂ (by omega)
      rw [Function.iterate_zero_apply, Function.iterate_succ_apply'] at heq
      exact hu₁_not (Finset.mem_image.mpr ⟨σ^[j₂] u₂, hj₂I, heq.symm⟩)
  | succ j₁ ih =>
    intro k₂ hk₁ hk₂ heq
    cases k₂ with
    | zero =>
      exfalso
      have hu₂_not : u₂ ∉ I.image σ := (Finset.mem_sdiff.mp hu₂).2
      have hj₁I : σ^[j₁] u₁ ∈ I := typeOnePathLen_mem I σ hacyc u₁ (by omega)
      rw [Function.iterate_zero_apply, Function.iterate_succ_apply'] at heq
      exact hu₂_not (Finset.mem_image.mpr ⟨σ^[j₁] u₁, hj₁I, heq⟩)
    | succ j₂ =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at heq
      have hj₁I : σ^[j₁] u₁ ∈ I := typeOnePathLen_mem I σ hacyc u₁ (by omega)
      have hj₂I : σ^[j₂] u₂ ∈ I := typeOnePathLen_mem I σ hacyc u₂ (by omega)
      have hprev : σ^[j₁] u₁ = σ^[j₂] u₂ := hinj hj₁I hj₂I heq
      obtain ⟨hu, hj⟩ := ih (by omega) (by omega) hprev
      exact ⟨hu, by omega⟩

private lemma exists_source_iterate_eq_of_mem {m : ℕ} {I : Finset (Fin m)} {σ : Fin m → Fin m}
    (hacyc : (typeOneDigraph I σ).IsAcyclic) :
    ∀ x ∈ I, ∃ u ∈ I \ I.image σ, ∃ k < typeOnePathLen I σ hacyc u, σ^[k] u = x := by
  obtain ⟨φ, hφ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hacyc
  suffices h : ∀ n : ℕ, ∀ x ∈ I, (φ x).1 = n →
      ∃ u ∈ I \ I.image σ, ∃ k < typeOnePathLen I σ hacyc u, σ^[k] u = x by
    intro x hx
    exact h (φ x).1 x hx rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x hx hφx
    by_cases himg : x ∈ I.image σ
    · obtain ⟨y, hyI, hσy⟩ := Finset.mem_image.mp himg
      have hadj : (typeOneDigraph I σ).Adj y x := ⟨hyI, hσy⟩
      have hlt : (φ y).1 < n := by
        rw [← hφx]
        exact hφ hadj
      obtain ⟨u, huS, k, hk_lt, hku⟩ := ih (φ y).1 hlt y hyI rfl
      have hsucc : σ^[k + 1] u = x := by
        rw [Function.iterate_succ_apply', hku, hσy]
      have hk1_ne : k + 1 ≠ typeOnePathLen I σ hacyc u := by
        intro heq
        have hnot := typeOnePathLen_spec I σ hacyc u
        rw [← heq, hsucc] at hnot
        exact hnot hx
      exact ⟨u, huS, k + 1, by omega, hsucc⟩
    · refine ⟨x, Finset.mem_sdiff.mpr ⟨hx, himg⟩, 0, ?_, rfl⟩
      exact typeOnePathLen_pos_of_mem hacyc hx

private lemma card_sdiff_image_eq {m : ℕ} {I : Finset (Fin m)} {σ : Fin m → Fin m}
    (hinj : Set.InjOn σ (I : Set (Fin m))) :
    (I \ I.image σ).card = (I ∪ I.image σ).card - I.card := by
  have himg_card : (I.image σ).card = I.card := Finset.card_image_of_injOn hinj
  have hsdiff_eq : (I ∪ I.image σ) \ I.image σ = I \ I.image σ := by
    ext x
    simp
  have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_union_right (s₁ := I)
    (s₂ := I.image σ))
  rw [hsdiff_eq, himg_card] at hsum
  omega

/-- General vertex-disjoint directed-path decomposition for an injective, acyclic type-1 digraph,
with exact path count `t = (I ∪ I.image σ).card - I.card`. -/
theorem exists_typeOneDigraph_pathDecomp_of_injOn_isAcyclic {m : ℕ} {I : Finset (Fin m)}
    {σ : Fin m → Fin m} (hinj : Set.InjOn σ (I : Set (Fin m)))
    (hacyc : (typeOneDigraph I σ).IsAcyclic) :
    let t := (I ∪ I.image σ).card - I.card
    (∃ Ps : Fin t → List (Fin m), IsTypeOnePathDecomp I σ Ps) ∧
      t ≤ I.card ∧ (I.Nonempty → 1 ≤ t) := by
  classical
  dsimp only
  set S : Finset (Fin m) := I \ I.image σ
  have hScard : S.card = (I ∪ I.image σ).card - I.card := card_sdiff_image_eq hinj
  let eS : Fin ((I ∪ I.image σ).card - I.card) ≃ S :=
    (finCongr hScard.symm).trans S.equivFin.symm
  let Ps : Fin ((I ∪ I.image σ).card - I.card) → List (Fin m) :=
    fun j ↦ typeOnePathFrom I σ hacyc (eS j).1
  have hPs_len_eq : ∀ j, (Ps j).length = typeOnePathLen I σ hacyc (eS j).1 + 1 :=
    fun j ↦ typeOnePathFrom_length I σ hacyc (eS j).1
  have hPs_path : ∀ j, (typeOneDigraph I σ).IsDirectedPath (Ps j) :=
    fun j ↦ typeOnePathFrom_isDirectedPath I σ hacyc (eS j).1
  have hPs_len : ∀ j, 2 ≤ (Ps j).length := by
    intro j
    have huI : (eS j).1 ∈ I := (Finset.mem_sdiff.mp (eS j).2).1
    have hpos := typeOnePathLen_pos_of_mem hacyc huI
    rw [hPs_len_eq j]
    omega
  have hPs_mem : ∀ j, ∀ v ∈ Ps j, v ∈ I ∪ I.image σ := by
    intro j v hv
    simp only [Ps, typeOnePathFrom, List.mem_map, List.mem_range] at hv
    rcases hv with ⟨k, hk, rfl⟩
    cases k with
    | zero =>
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mp (eS j).2).1
    | succ k' =>
      rw [Function.iterate_succ_apply']
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨σ^[k'] (eS j).1, ?_, rfl⟩)
      exact typeOnePathLen_mem I σ hacyc (eS j).1 (by omega)
  have hPs_disj : ∀ j₁ j₂, j₁ ≠ j₂ → List.Disjoint (Ps j₁) (Ps j₂) := by
    intro j₁ j₂ hne v hv₁ hv₂
    simp only [Ps, typeOnePathFrom, List.mem_map, List.mem_range] at hv₁ hv₂
    rcases hv₁ with ⟨k₁, hk₁, rfl⟩
    rcases hv₂ with ⟨k₂, hk₂, heq⟩
    obtain ⟨hu, -⟩ := typeOne_source_iterate_unique hinj hacyc (eS j₁).2 (eS j₂).2
      (by omega) (by omega) heq.symm
    exact hne (eS.injective (Subtype.ext hu))
  have hPs_cover : ∀ i ∈ I, ∃! j, i ∈ (Ps j).dropLast := by
    intro i hi
    obtain ⟨u, huS, k, hk_lt, rfl⟩ := exists_source_iterate_eq_of_mem hacyc i hi
    refine ⟨eS.symm ⟨u, huS⟩, ?_, ?_⟩
    · simp only [Ps, typeOnePathFrom_dropLast, Equiv.apply_symm_apply, List.mem_map,
        List.mem_range]
      exact ⟨k, hk_lt, rfl⟩
    · intro j hj
      by_contra hne
      have hv₁ : σ^[k] u ∈ Ps j := List.dropLast_subset _ hj
      have hv₂ : σ^[k] u ∈ Ps (eS.symm ⟨u, huS⟩) := by
        simp only [Ps, typeOnePathFrom, Equiv.apply_symm_apply, List.mem_map, List.mem_range]
        exact ⟨k, by omega, rfl⟩
      exact hPs_disj j (eS.symm ⟨u, huS⟩) hne hv₁ hv₂
  have hPs_sum : ∑ j, ((Ps j).length - 1) = I.card := by
    let f : ((j : Fin ((I ∪ I.image σ).card - I.card)) × Fin ((Ps j).length - 1)) → I :=
      fun p ↦
        ⟨σ^[p.2.1] (eS p.1).1, by
          have hlen := hPs_len_eq p.1
          exact typeOnePathLen_mem I σ hacyc (eS p.1).1 (by have := p.2.2; omega)⟩
    have hf_inj : Function.Injective f := by
      intro ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ h
      have heq : σ^[r₁.1] (eS j₁).1 = σ^[r₂.1] (eS j₂).1 := congrArg Subtype.val h
      have hlen₁ := hPs_len_eq j₁
      have hlen₂ := hPs_len_eq j₂
      obtain ⟨hu, hr⟩ := typeOne_source_iterate_unique hinj hacyc (eS j₁).2 (eS j₂).2
        (by have := r₁.2; omega) (by have := r₂.2; omega) heq
      have hj : j₁ = j₂ := eS.injective (Subtype.ext hu)
      subst hj
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hr))
    have hf_surj : Function.Surjective f := by
      intro ⟨i, hi⟩
      obtain ⟨u, huS, k, hk_lt, hku⟩ := exists_source_iterate_eq_of_mem hacyc i hi
      let j := eS.symm ⟨u, huS⟩
      have hlen : (Ps j).length - 1 = typeOnePathLen I σ hacyc u := by
        simp [Ps, j, typeOnePathFrom_length]
      refine ⟨⟨j, ⟨k, by omega⟩⟩, Subtype.ext ?_⟩
      simpa [f, j] using hku
    have hcard := Fintype.card_of_bijective ⟨hf_inj, hf_surj⟩
    simpa [Fintype.card_sigma] using hcard
  have htle : (I ∪ I.image σ).card - I.card ≤ I.card := by
    rw [← hScard]
    exact Finset.card_le_card Finset.sdiff_subset
  have htpos : I.Nonempty → 1 ≤ (I ∪ I.image σ).card - I.card := by
    intro ⟨i, hi⟩
    obtain ⟨u, huS, -, -, -⟩ := exists_source_iterate_eq_of_mem hacyc i hi
    rw [← hScard]
    exact Finset.card_pos.mpr ⟨u, huS⟩
  exact ⟨⟨Ps, hPs_path, hPs_len, hPs_mem, hPs_disj, hPs_cover, hPs_sum⟩, htle, htpos⟩

/-- Under `3 ^ m + 1 < 2 * p`, the edge set of `typeOneDigraph I σ` decomposes into
`t = (I ∪ I.image σ).card - I.card` pairwise vertex-disjoint directed paths. -/
theorem exists_typeOneDigraph_pathDecomp {p m : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a : Fin m → ZMod p} (ha0 : ∀ i : Fin m, a i ≠ 0)
    (hadist : ∀ i j : Fin m, i ≠ j → a i ≠ a j ∧ a i ≠ -a j)
    (hbound : 3 ^ m + 1 < 2 * p)
    {I : Finset (Fin m)} {σ : Fin m → Fin m} {s : Fin m → ℤ}
    (hσ_ne : ∀ i ∈ I, σ i ≠ i) (hs : ∀ i ∈ I, s i = 1 ∨ s i = -1)
    (heq : ∀ i ∈ I, (3 : ZMod p) * a i + (s i : ZMod p) * a (σ i) = 0) :
    let t := (I ∪ I.image σ).card - I.card
    (∃ Ps : Fin t → List (Fin m), IsTypeOnePathDecomp I σ Ps) ∧
      t ≤ I.card ∧ (I.Nonempty → 1 ≤ t) :=
  exists_typeOneDigraph_pathDecomp_of_injOn_isAcyclic
    (typeOne_injOn hp5 hadist hs heq)
    (typeOneDigraph_isAcyclic hp5 ha0 hbound hσ_ne hs heq)

/-- Under `3 ^ m ≤ p`, the edge set of `typeOneDigraph I σ` decomposes into
`t = (I ∪ I.image σ).card - I.card` pairwise vertex-disjoint directed paths. -/
theorem exists_typeOneDigraph_pathDecomp_of_pow_le {p m : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a : Fin m → ZMod p} (ha0 : ∀ i : Fin m, a i ≠ 0)
    (hadist : ∀ i j : Fin m, i ≠ j → a i ≠ a j ∧ a i ≠ -a j)
    (h3p : 3 ^ m ≤ p)
    {I : Finset (Fin m)} {σ : Fin m → Fin m} {s : Fin m → ℤ}
    (hσ_ne : ∀ i ∈ I, σ i ≠ i) (hs : ∀ i ∈ I, s i = 1 ∨ s i = -1)
    (heq : ∀ i ∈ I, (3 : ZMod p) * a i + (s i : ZMod p) * a (σ i) = 0) :
    let t := (I ∪ I.image σ).card - I.card
    (∃ Ps : Fin t → List (Fin m), IsTypeOnePathDecomp I σ Ps) ∧
      t ≤ I.card ∧ (I.Nonempty → 1 ≤ t) :=
  exists_typeOneDigraph_pathDecomp hp5 ha0 hadist (by omega) hσ_ne hs heq

/-! ### Undirected acyclicity -/

/-- Any acyclic digraph in which every vertex has at most one out-neighbor and at most one
in-neighbor has an acyclic underlying simple graph (`D.toSimpleGraphInclusive.IsAcyclic`). -/
theorem toSimpleGraphInclusive_isAcyclic_of_deg_le_one {V : Type*} {D : Digraph V}
    (hout : ∀ u v w : V, D.Adj u v → D.Adj u w → v = w)
    (hin : ∀ u v w : V, D.Adj u w → D.Adj v w → u = v)
    (hacyc : D.IsAcyclic) : D.toSimpleGraphInclusive.IsAcyclic := by
  intro v c hc
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  have hnodup : c.support.tail.Nodup := hc.support_nodup
  have htail_len : c.support.tail.length = c.length := by
    rw [List.length_tail, c.length_support]
    omega
  have htail_get : ∀ k (hk : k < c.length),
      c.support.tail[k]'(by omega) = c.getVert (k + 1) := by
    intro k hk
    rw [List.getElem_tail]
    exact c.getVert_eq_support_getElem (by omega) |>.symm
  have hne2 : ∀ i : ℕ, i + 2 ≤ c.length → c.getVert i ≠ c.getVert (i + 2) := by
    intro i hi heq
    cases i with
    | zero =>
      have h0 : c.getVert 0 = c.getVert c.length := by
        rw [c.getVert_zero, c.getVert_length]
      have h1 : c.support.tail[1]'(by omega) = c.support.tail[c.length - 1]'(by omega) := by
        rw [htail_get 1 (by omega), htail_get (c.length - 1) (by omega),
          Nat.sub_add_cancel (by omega), ← h0]
        exact heq.symm
      have hidx := (List.Nodup.getElem_inj_iff hnodup).mp h1
      omega
    | succ i' =>
      have h1 : c.support.tail[i']'(by omega) = c.support.tail[i' + 2]'(by omega) := by
        rw [htail_get i' (by omega), htail_get (i' + 2) (by omega)]
        exact heq
      have hidx := (List.Nodup.getElem_inj_iff hnodup).mp h1
      omega
  have hadj_or : ∀ i < c.length,
      D.Adj (c.getVert i) (c.getVert (i + 1)) ∨ D.Adj (c.getVert (i + 1)) (c.getVert i) := by
    intro i hi
    have hG := c.adj_getVert_succ hi
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hG
    exact hG.2
  rcases hadj_or 0 (by omega) with hfwd0 | hbwd0
  · have hfwd : ∀ i < c.length, D.Adj (c.getVert i) (c.getVert (i + 1)) := by
      intro i
      induction i with
      | zero => intro _; exact hfwd0
      | succ i ih =>
        intro hi
        have hprev := ih (by omega)
        rcases hadj_or (i + 1) hi with hok | hbad
        · exact hok
        · exact absurd (hin _ _ _ hprev hbad) (hne2 i (by omega))
    have hreach : ∀ k ≤ c.length, 1 ≤ k →
        Relation.TransGen D.Adj (c.getVert 0) (c.getVert k) := by
      intro k
      induction k with
      | zero => intro _ h1; omega
      | succ k ih =>
        intro hk _
        cases k with
        | zero => exact Relation.TransGen.single (hfwd 0 (by omega))
        | succ k' => exact (ih (by omega) (by omega)).tail (hfwd (k' + 1) (by omega))
    have hloop := hreach c.length le_rfl (by omega)
    rw [c.getVert_zero, c.getVert_length] at hloop
    exact hacyc.not_transGen_self v hloop
  · have hbwd : ∀ i < c.length, D.Adj (c.getVert (i + 1)) (c.getVert i) := by
      intro i
      induction i with
      | zero => intro _; exact hbwd0
      | succ i ih =>
        intro hi
        have hprev := ih (by omega)
        rcases hadj_or (i + 1) hi with hbad | hok
        · exact absurd (hout _ _ _ hprev hbad) (hne2 i (by omega))
        · exact hok
    have hreach : ∀ k ≤ c.length, 1 ≤ k →
        Relation.TransGen D.Adj (c.getVert k) (c.getVert 0) := by
      intro k
      induction k with
      | zero => intro _ h1; omega
      | succ k ih =>
        intro hk _
        cases k with
        | zero => exact Relation.TransGen.single (hbwd 0 (by omega))
        | succ k' =>
          exact Relation.TransGen.head (hbwd (k' + 1) (by omega)) (ih (by omega) (by omega))
    have hloop := hreach c.length le_rfl (by omega)
    rw [c.getVert_zero, c.getVert_length] at hloop
    exact hacyc.not_transGen_self v hloop

/-- Under `3 ^ m + 1 < 2 * p`, the underlying undirected simple graph of `typeOneDigraph I σ`
contains no cycle. -/
theorem typeOneDigraph_toSimpleGraphInclusive_isAcyclic {p m : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a : Fin m → ZMod p} (ha0 : ∀ i : Fin m, a i ≠ 0)
    (hadist : ∀ i j : Fin m, i ≠ j → a i ≠ a j ∧ a i ≠ -a j)
    (hbound : 3 ^ m + 1 < 2 * p)
    {I : Finset (Fin m)} {σ : Fin m → Fin m} {s : Fin m → ℤ}
    (hσ_ne : ∀ i ∈ I, σ i ≠ i) (hs : ∀ i ∈ I, s i = 1 ∨ s i = -1)
    (heq : ∀ i ∈ I, (3 : ZMod p) * a i + (s i : ZMod p) * a (σ i) = 0) :
    (typeOneDigraph I σ).toSimpleGraphInclusive.IsAcyclic := by
  have hinj := typeOne_injOn hp5 hadist hs heq
  have hacyc := typeOneDigraph_isAcyclic hp5 ha0 hbound hσ_ne hs heq
  refine toSimpleGraphInclusive_isAcyclic_of_deg_le_one ?_ ?_ hacyc
  · intro u v w huv huw
    rw [typeOneDigraph_adj] at huv huw
    exact huv.2.symm.trans huw.2
  · intro u v w huw hvw
    rw [typeOneDigraph_adj] at huw hvw
    exact hinj huw.1 hvw.1 (huw.2.trans hvw.2.symm)

/-- Under `3 ^ m ≤ p`, the underlying undirected simple graph of `typeOneDigraph I σ` contains no
cycle. -/
theorem typeOneDigraph_toSimpleGraphInclusive_isAcyclic_of_pow_le {p m : ℕ} [Fact p.Prime]
    (hp5 : 5 ≤ p) {a : Fin m → ZMod p} (ha0 : ∀ i : Fin m, a i ≠ 0)
    (hadist : ∀ i j : Fin m, i ≠ j → a i ≠ a j ∧ a i ≠ -a j)
    (h3p : 3 ^ m ≤ p)
    {I : Finset (Fin m)} {σ : Fin m → Fin m} {s : Fin m → ℤ}
    (hσ_ne : ∀ i ∈ I, σ i ≠ i) (hs : ∀ i ∈ I, s i = 1 ∨ s i = -1)
    (heq : ∀ i ∈ I, (3 : ZMod p) * a i + (s i : ZMod p) * a (σ i) = 0) :
    (typeOneDigraph I σ).toSimpleGraphInclusive.IsAcyclic :=
  typeOneDigraph_toSimpleGraphInclusive_isAcyclic hp5 ha0 hadist (by omega) hσ_ne hs heq

/-! ### Tridiagonal determinant and Lemma 5.3 -/

/-- The real coefficient row vector of a type-1 equation `3 x_i + s x_j = 0`. -/
def typeOneRowVec {m : ℕ} (i j : Fin m) (s : ℤ) : Fin m → ℝ :=
  fun k ↦ if k = i then (3 : ℝ) else if k = j then (s : ℝ) else 0

theorem typeOneRowVec_def {m : ℕ} (i j : Fin m) (s : ℤ) :
    typeOneRowVec i j s = fun k ↦ if k = i then (3 : ℝ) else if k = j then (s : ℝ) else 0 := by
  rfl

@[simp]
theorem typeOneRowVec_apply {m : ℕ} (i j : Fin m) (s : ℤ) (k : Fin m) :
    typeOneRowVec i j s k = if k = i then (3 : ℝ) else if k = j then (s : ℝ) else 0 := by
  rfl

/-- Every integer row vector of type 1 at index `i` casts to a `typeOneRowVec` over `ℝ`. -/
theorem IsTypeOneRowAt.exists_typeOneRowVec {m : ℕ} {i : Fin m} {v : Fin m → ℤ}
    (hv : IsTypeOneRowAt i v) :
    ∃ (j : Fin m) (s : ℤ), j ≠ i ∧ (s = 1 ∨ s = -1) ∧
      (fun k ↦ (v k : ℝ)) = typeOneRowVec i j s := by
  rw [isTypeOneRowAt_iff] at hv
  rcases hv with ⟨j, s, hji, hs, rfl⟩
  refine ⟨j, s, hji, hs, ?_⟩
  ext k
  by_cases hki : k = i
  · simp [hki]
  · by_cases hkj : k = j <;> simp [hki, hkj]

/-- The `v × v` symmetric tridiagonal matrix with `10` on the main diagonal and `3 * δ i` on the
super- and sub-diagonals. -/
def typeOneTridiag (v : ℕ) (δ : ℕ → ℝ) : Matrix (Fin v) (Fin v) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then (10 : ℝ)
    else if i.1 + 1 = j.1 then 3 * δ i.1
    else if j.1 + 1 = i.1 then 3 * δ j.1
    else 0

theorem typeOneTridiag_def (v : ℕ) (δ : ℕ → ℝ) :
    typeOneTridiag v δ = Matrix.of fun i j ↦
      if i.1 = j.1 then (10 : ℝ)
      else if i.1 + 1 = j.1 then 3 * δ i.1
      else if j.1 + 1 = i.1 then 3 * δ j.1
      else 0 := by
  rfl

@[simp]
theorem typeOneTridiag_apply (v : ℕ) (δ : ℕ → ℝ) (i j : Fin v) :
    typeOneTridiag v δ i j =
      if i.1 = j.1 then (10 : ℝ)
      else if i.1 + 1 = j.1 then 3 * δ i.1
      else if j.1 + 1 = i.1 then 3 * δ j.1
      else 0 := by
  rfl

/-- Exact determinant of the `v × v` type-1 tridiagonal matrix when every `δ k` satisfies
`δ k ^ 2 = 1`: `det (typeOneTridiag v δ) = (9 ^ (v + 1) - 1) / 8`. -/
theorem det_typeOneTridiag (v : ℕ) (δ : ℕ → ℝ) (hδ : ∀ k : ℕ, δ k ^ 2 = 1) :
    (typeOneTridiag v δ).det = ((9 : ℝ) ^ (v + 1) - 1) / 8 := by
  induction v using Nat.strongRecOn generalizing δ with
  | ind v ih =>
    match v with
    | 0 =>
      rw [Matrix.det_fin_zero]
      norm_num
    | 1 =>
      rw [Matrix.det_fin_one]
      simp [typeOneTridiag_apply]
      norm_num
    | n + 2 =>
      set M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := typeOneTridiag (n + 2) δ
      rw [Matrix.det_succ_column_zero M, Fin.sum_univ_succ, Fin.sum_univ_succ]
      have hrest :
          ∑ i : Fin n,
            (-1 : ℝ) ^ (i.succ.succ : ℕ) * M i.succ.succ 0 *
              (M.submatrix i.succ.succ.succAbove Fin.succ).det = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hzero : M i.succ.succ 0 = 0 := by
          simp [M, typeOneTridiag_apply]
        rw [hzero, mul_zero, zero_mul]
      rw [hrest, add_zero]
      have hM00 : M 0 0 = 10 := by simp [M, typeOneTridiag_apply]
      have hM10 : M (Fin.succ 0) 0 = 3 * δ 0 := by simp [M, typeOneTridiag_apply]
      have hsub0 : M.submatrix (0 : Fin (n + 2)).succAbove Fin.succ =
          typeOneTridiag (n + 1) (fun k ↦ δ (k + 1)) := by
        ext a b
        simp [M, typeOneTridiag_apply]
      have hsub1 :
          (M.submatrix (Fin.succ (0 : Fin (n + 1))).succAbove Fin.succ).det =
            (3 * δ 0) * (typeOneTridiag n (fun k ↦ δ (k + 2))).det := by
        set N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
          M.submatrix (Fin.succ (0 : Fin (n + 1))).succAbove Fin.succ
        rw [Matrix.det_succ_row_zero N, Fin.sum_univ_succ]
        have hrow0_rest :
            ∑ j : Fin n,
              (-1 : ℝ) ^ (j.succ : ℕ) * N 0 j.succ *
                (N.submatrix Fin.succ j.succ.succAbove).det = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hzero : N 0 j.succ = 0 := by
            simp [N, M, typeOneTridiag_apply]
          rw [hzero, mul_zero, zero_mul]
        rw [hrow0_rest, add_zero]
        have hN00 : N 0 0 = 3 * δ 0 := by
          simp [N, M, typeOneTridiag_apply]
        have hNsub : N.submatrix Fin.succ (0 : Fin (n + 1)).succAbove =
            typeOneTridiag n (fun k ↦ δ (k + 2)) := by
          ext a b
          simp [N, M, typeOneTridiag_apply]
        rw [hN00, hNsub]
        simp
      have ih1 : (typeOneTridiag (n + 1) (fun k ↦ δ (k + 1))).det =
          ((9 : ℝ) ^ (n + 2) - 1) / 8 :=
        ih (n + 1) (by omega) (fun k ↦ δ (k + 1)) (fun k ↦ hδ (k + 1))
      have ih2 : (typeOneTridiag n (fun k ↦ δ (k + 2))).det =
          ((9 : ℝ) ^ (n + 1) - 1) / 8 :=
        ih n (by omega) (fun k ↦ δ (k + 2)) (fun k ↦ hδ (k + 2))
      rw [hM00, hM10, hsub0, hsub1, ih1, ih2]
      have hsq : δ 0 ^ 2 = 1 := hδ 0
      simp only [Fin.val_zero, Fin.val_succ, pow_zero, one_mul]
      linear_combination -((9 : ℝ) * (((9 : ℝ) ^ (n + 1) - 1) / 8)) * hsq

private lemma sum_typeOneRowVec_mul {m : ℕ} {a b : Fin m} (hab : a ≠ b) (s : ℤ)
    (f : Fin m → ℝ) :
    ∑ k : Fin m, typeOneRowVec a b s k * f k = 3 * f a + (s : ℝ) * f b := by
  have h1 := Finset.add_sum_erase Finset.univ
    (fun k : Fin m ↦ typeOneRowVec a b s k * f k) (Finset.mem_univ a)
  have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have h2 : ∑ k ∈ Finset.univ.erase a, typeOneRowVec a b s k * f k = (s : ℝ) * f b := by
    rw [Finset.sum_eq_single b]
    · simp [hab.symm]
    · intro k hk hkb
      have hka : k ≠ a := (Finset.mem_erase.mp hk).1
      simp [hka, hkb]
    · intro h
      exact absurd hb_mem h
  rw [← h1, h2]
  simp [typeOneRowVec_apply]

/-- For any nodup vertex list `P` of length `v + 1` and signs `s : Fin v → ℤ` in `{±1}`, the Gram
determinant of the `v × m` type-1 path matrix equals `(9 ^ (v + 1) - 1) / 8`. -/
theorem det_typeOnePath_mul_transpose {m : ℕ} {P : List (Fin m)} (hP_nd : P.Nodup)
    (s : Fin (P.length - 1) → ℤ) (hs : ∀ k, s k = 1 ∨ s k = -1) :
    let v := P.length - 1
    let B : Matrix (Fin v) (Fin m) ℝ :=
      Matrix.of fun k j ↦
        typeOneRowVec (P[k.1]'(by omega)) (P[k.1 + 1]'(by omega)) (s k) j
    (B * Bᵀ).det = ((9 : ℝ) ^ (v + 1) - 1) / 8 := by
  dsimp only
  let B : Matrix (Fin (P.length - 1)) (Fin m) ℝ :=
    Matrix.of fun k j ↦
      typeOneRowVec (P[k.1]'(by omega)) (P[k.1 + 1]'(by omega)) (s k) j
  let δ : ℕ → ℝ := fun k ↦ if hk : k < P.length - 1 then (s ⟨k, hk⟩ : ℝ) else 1
  have hδ : ∀ k : ℕ, δ k ^ 2 = 1 := by
    intro k
    by_cases hk : k < P.length - 1
    · simp only [δ, hk, ↓reduceDIte]
      rcases hs ⟨k, hk⟩ with h | h <;> simp [h]
    · simp [δ, hk]
  have hBB : B * Bᵀ = typeOneTridiag (P.length - 1) δ := by
    ext i j
    rw [Matrix.mul_apply, typeOneTridiag_apply]
    have hne_i : P[i.1]'(by omega) ≠ P[i.1 + 1]'(by omega) := by
      intro heq
      have := (List.Nodup.getElem_inj_iff hP_nd).mp heq
      omega
    have hsum : ∑ k : Fin m, B i k * Bᵀ k j =
        3 * typeOneRowVec (P[j.1]'(by omega)) (P[j.1 + 1]'(by omega)) (s j) (P[i.1]'(by omega)) +
          (s i : ℝ) *
            typeOneRowVec (P[j.1]'(by omega)) (P[j.1 + 1]'(by omega)) (s j)
              (P[i.1 + 1]'(by omega)) := by
      simpa [B, Matrix.transpose_apply] using
        sum_typeOneRowVec_mul hne_i (s i)
          (typeOneRowVec (P[j.1]'(by omega)) (P[j.1 + 1]'(by omega)) (s j))
    rw [hsum]
    have hne : ∀ {a b : ℕ} (ha : a < P.length) (hb : b < P.length), a ≠ b → P[a]'ha ≠ P[b]'hb :=
      fun _ _ hab h ↦ hab ((List.Nodup.getElem_inj_iff hP_nd).mp h)
    by_cases hij : i.1 = j.1
    · have hij' : i = j := Fin.ext hij
      subst hij'
      have hsi : (s i : ℝ) ^ 2 = 1 := by
        rcases hs i with h | h <;> simp [h]
      simp only [typeOneRowVec_apply, ↓reduceIte, hne_i.symm]
      nlinarith
    · by_cases hi1 : i.1 + 1 = j.1
      · have h1 := hne (a := i.1) (b := j.1) (by omega) (by omega) hij
        have h2 := hne (a := i.1) (b := j.1 + 1) (by omega) (by omega) (by omega)
        simp only [hij, hi1, ↓reduceIte, typeOneRowVec_apply, h1, h2, δ, i.2, ↓reduceDIte,
          Fin.eta]
        ring
      · by_cases hj1 : j.1 + 1 = i.1
        · have h1 := hne (a := j.1 + 1) (b := j.1) (by omega) (by omega) (by omega)
          have h2 : P[i.1]'(by omega) = P[j.1 + 1]'(by omega) := by congr 1; exact hj1.symm
          have h3 := hne (a := i.1 + 1) (b := j.1) (by omega) (by omega) (by omega)
          have h4 := hne (a := i.1 + 1) (b := j.1 + 1) (by omega) (by omega) (by omega)
          simp only [hij, hi1, hj1, ↓reduceIte, typeOneRowVec_apply, h2, h1, h3, h4, δ, j.2,
            ↓reduceDIte, Fin.eta]
          ring
        · have h1 := hne (a := i.1) (b := j.1) (by omega) (by omega) hij
          have h2 := hne (a := i.1) (b := j.1 + 1) (by omega) (by omega) (by omega)
          have h3 := hne (a := i.1 + 1) (b := j.1) (by omega) (by omega) (by omega)
          have h4 := hne (a := i.1 + 1) (b := j.1 + 1) (by omega) (by omega) (by omega)
          simp [hij, hi1, hj1, typeOneRowVec_apply, h1, h2, h3, h4]
  change (B * Bᵀ).det = ((9 : ℝ) ^ (P.length - 1 + 1) - 1) / 8
  rw [hBB, det_typeOneTridiag (P.length - 1) δ hδ]

/-- If `P` is a directed path in `typeOneDigraph I σ` and `J = P.dropLast.toFinset`, then the
`J × Fin m` type-1 coefficient matrix `B` satisfies `det (B * Bᵀ) = (9 ^ (J.card + 1) - 1) / 8`.
-/
theorem det_typeOnePathFinset_mul_transpose {m : ℕ} {I : Finset (Fin m)} {σ : Fin m → Fin m}
    {s : Fin m → ℤ} {P : List (Fin m)} (hP : (typeOneDigraph I σ).IsDirectedPath P)
    (hs : ∀ i ∈ P.dropLast.toFinset, s i = 1 ∨ s i = -1) :
    let J : Finset (Fin m) := P.dropLast.toFinset
    let B : Matrix J (Fin m) ℝ := Matrix.of fun i j ↦ typeOneRowVec i.1 (σ i.1) (s i.1) j
    (B * Bᵀ).det = ((9 : ℝ) ^ (J.card + 1) - 1) / 8 := by
  classical
  dsimp only
  set J : Finset (Fin m) := P.dropLast.toFinset
  set B : Matrix J (Fin m) ℝ := Matrix.of fun i j ↦ typeOneRowVec i.1 (σ i.1) (s i.1) j
  have hdl_nd : P.dropLast.Nodup := hP.nodup.sublist (List.dropLast_sublist P)
  have hdl_len : P.dropLast.length = P.length - 1 := List.length_dropLast
  have hJ_card : J.card = P.length - 1 := by
    rw [List.toFinset_card_of_nodup hdl_nd, hdl_len]
  let f : Fin (P.length - 1) → J := fun k ↦
    ⟨P[k.1]'(by omega), by
      rw [List.mem_toFinset]
      have hk : k.1 < P.dropLast.length := by omega
      have hget : P.dropLast[k.1]'hk = P[k.1]'(by omega) := List.getElem_dropLast hk
      rw [← hget]
      exact List.getElem_mem hk⟩
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ h
    have heq : P[k₁.1]'(by omega) = P[k₂.1]'(by omega) := congrArg Subtype.val h
    exact Fin.ext ((List.Nodup.getElem_inj_iff hP.nodup).mp heq)
  have hf_surj : Function.Surjective f := by
    intro ⟨x, hx⟩
    rw [List.mem_toFinset] at hx
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hx
    refine ⟨⟨k, by omega⟩, Subtype.ext ?_⟩
    simpa [f, List.getElem_dropLast hk] using hget
  let e : Fin (P.length - 1) ≃ J := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hsub : B.submatrix e id =
      Matrix.of fun (k : Fin (P.length - 1)) (j : Fin m) ↦
        typeOneRowVec (P[k.1]'(by omega)) (P[k.1 + 1]'(by omega)) (s (P[k.1]'(by omega))) j := by
    ext k j
    have hadj : (typeOneDigraph I σ).Adj (P[k.1]'(by omega)) (P[k.1 + 1]'(by omega)) :=
      (List.isChain_iff_getElem.mp hP.isChain) k.1 (by omega)
    rw [typeOneDigraph_adj] at hadj
    have hek : (e k).1 = P[k.1]'(by omega) :=
      congrArg Subtype.val (Equiv.ofBijective_apply f ⟨hf_inj, hf_surj⟩ k)
    simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq, B]
    rw [hek, hadj.2]
  rw [← det_mul_transpose_reindex_left e B, hsub, hJ_card]
  exact det_typeOnePath_mul_transpose hP.nodup
    (fun k ↦ s (P[k.1]'(by omega)))
    (fun k ↦ hs (P[k.1]'(by omega)) (f k).2)

/-! ### Corollary 5.4 -/

/-- The elementary inequality `(9 ^ (x + 1) - 1) / 8 < 11 * 9 ^ (x - 1)` for all `x ≥ 1`. -/
theorem typeOne_pathDet_lt (x : ℕ) (hx : 1 ≤ x) :
    ((9 : ℝ) ^ (x + 1) - 1) / 8 < 11 * (9 : ℝ) ^ (x - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hx
  have hpos : (0 : ℝ) < (9 : ℝ) ^ k := by positivity
  have hsub : k + 1 - 1 = k := by omega
  rw [hsub]
  have hpow : (9 : ℝ) ^ (k + 1 + 1) = 81 * (9 : ℝ) ^ k := by ring
  rw [hpow]
  linarith

private lemma typeOne_pathDet_pos (x : ℕ) :
    0 < ((9 : ℝ) ^ (x + 1) - 1) / 8 := by
  have h9 : (9 : ℝ) ≤ (9 : ℝ) ^ (x + 1) := by
    calc (9 : ℝ) = (9 : ℝ) ^ 1 := (pow_one (9 : ℝ)).symm
      _ ≤ (9 : ℝ) ^ (x + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

private lemma det_typeOne_mul_transpose_le_prod_pathDet {m t : ℕ} {I : Finset (Fin m)}
    {σ : Fin m → Fin m} {s : Fin m → ℤ} (hs : ∀ i ∈ I, s i = 1 ∨ s i = -1)
    (Ps : Fin t → List (Fin m))
    (hPs_path : ∀ j : Fin t, (typeOneDigraph I σ).IsDirectedPath (Ps j))
    (hPs_len : ∀ j : Fin t, 2 ≤ (Ps j).length)
    (hPs_disj : ∀ j₁ j₂ : Fin t, j₁ ≠ j₂ → List.Disjoint (Ps j₁) (Ps j₂))
    (hPs_cover : ∀ i ∈ I, ∃ j : Fin t, i ∈ (Ps j).dropLast) :
    let B : Matrix I (Fin m) ℝ := Matrix.of fun i j ↦ typeOneRowVec i.1 (σ i.1) (s i.1) j
    t ≤ I.card ∧
    (∑ j : Fin t, ((Ps j).length - 1 - 1) = I.card - t) ∧
    (B * Bᵀ).det ≤ ∏ j : Fin t, (((9 : ℝ) ^ ((Ps j).length - 1 + 1) - 1) / 8) := by
  classical
  dsimp only
  set B : Matrix I (Fin m) ℝ := Matrix.of fun i j ↦ typeOneRowVec i.1 (σ i.1) (s i.1) j
  have hu_ge : ∀ j : Fin t, 1 ≤ (Ps j).length - 1 := fun j ↦ by
    have := hPs_len j
    omega
  have hedge : ∀ (j : Fin t) (r : Fin ((Ps j).length - 1)),
      ((Ps j)[r.1]'(by omega)) ∈ I ∧
        σ ((Ps j)[r.1]'(by omega)) = (Ps j)[r.1 + 1]'(by omega) := by
    intro j r
    have hadj := (List.isChain_iff_getElem.mp (hPs_path j).isChain) r.1 (by omega)
    exact typeOneDigraph_adj.mp hadj
  let g : ((j : Fin t) × Fin ((Ps j).length - 1)) → I :=
    fun p ↦ ⟨(Ps p.1)[p.2.1]'(by omega), (hedge p.1 p.2).1⟩
  have hg_inj : Function.Injective g := by
    intro ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ h
    have heq : (Ps j₁)[r₁.1]'(by omega) = (Ps j₂)[r₂.1]'(by omega) := congrArg Subtype.val h
    have hj : j₁ = j₂ := by
      by_contra hne
      have hm₁ : (Ps j₁)[r₁.1]'(by omega) ∈ Ps j₁ := List.getElem_mem _
      have hm₂ : (Ps j₁)[r₁.1]'(by omega) ∈ Ps j₂ := heq ▸ List.getElem_mem _
      exact hPs_disj j₁ j₂ hne hm₁ hm₂
    subst hj
    have hr : r₁.1 = r₂.1 := (List.Nodup.getElem_inj_iff (hPs_path j₁).nodup).mp heq
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hr))
  have hg_surj : Function.Surjective g := by
    intro ⟨i, hi⟩
    obtain ⟨j, hj⟩ := hPs_cover i hi
    obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hj
    have hdl : (Ps j).dropLast.length = (Ps j).length - 1 := List.length_dropLast
    refine ⟨⟨j, ⟨r, by omega⟩⟩, Subtype.ext ?_⟩
    simpa [g, List.getElem_dropLast hr] using hget
  let e : I ≃ (j : Fin t) × Fin ((Ps j).length - 1) :=
    (Equiv.ofBijective g ⟨hg_inj, hg_surj⟩).symm
  have hsum_u : ∑ j : Fin t, ((Ps j).length - 1) = I.card := by
    have hcard := Fintype.card_congr e
    simpa [Fintype.card_sigma] using hcard.symm
  have htle : t ≤ I.card := by
    calc t = ∑ _j : Fin t, 1 := by simp
      _ ≤ ∑ j : Fin t, ((Ps j).length - 1) := Finset.sum_le_sum fun j _ ↦ hu_ge j
      _ = I.card := hsum_u
  have hsum_sub : ∑ j : Fin t, ((Ps j).length - 1 - 1) = I.card - t := by
    have hadd : ∑ j : Fin t, ((Ps j).length - 1 - 1) + t = I.card := by
      calc ∑ j : Fin t, ((Ps j).length - 1 - 1) + t
          = ∑ j : Fin t, ((Ps j).length - 1 - 1) + ∑ _j : Fin t, 1 := by simp
        _ = ∑ j : Fin t, ((Ps j).length - 1 - 1 + 1) := (Finset.sum_add_distrib).symm
        _ = ∑ j : Fin t, ((Ps j).length - 1) :=
            Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hu_ge j)
        _ = I.card := hsum_u
    omega
  have hblock_det : ∀ j : Fin t,
      (B.submatrix (fun r : Fin ((Ps j).length - 1) ↦ e.symm ⟨j, r⟩) id *
        (B.submatrix (fun r : Fin ((Ps j).length - 1) ↦ e.symm ⟨j, r⟩) id)ᵀ).det =
        ((9 : ℝ) ^ ((Ps j).length - 1 + 1) - 1) / 8 := by
    intro j
    have hmat : B.submatrix (fun r : Fin ((Ps j).length - 1) ↦ e.symm ⟨j, r⟩) id =
        Matrix.of fun (r : Fin ((Ps j).length - 1)) (c : Fin m) ↦
          typeOneRowVec ((Ps j)[r.1]'(by omega))
            ((Ps j)[r.1 + 1]'(by omega))
            (s ((Ps j)[r.1]'(by omega))) c := by
      ext r c
      have hsymm : e.symm ⟨j, r⟩ = g ⟨j, r⟩ := rfl
      simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq, B, hsymm, g]
      rw [(hedge j r).2]
    rw [hmat]
    exact det_typeOnePath_mul_transpose (hPs_path j).nodup
      (fun r ↦ s ((Ps j)[r.1]'(by omega)))
      (fun r ↦ hs _ (hedge j r).1)
  refine ⟨htle, hsum_sub, ?_⟩
  calc (B * Bᵀ).det
      ≤ ∏ j : Fin t,
          (B.submatrix (fun r : Fin ((Ps j).length - 1) ↦ e.symm ⟨j, r⟩) id *
            (B.submatrix (fun r : Fin ((Ps j).length - 1) ↦ e.symm ⟨j, r⟩) id)ᵀ).det :=
        det_mul_transpose_le_prod_blocks e B
    _ = ∏ j : Fin t, (((9 : ℝ) ^ ((Ps j).length - 1 + 1) - 1) / 8) :=
        Finset.prod_congr rfl fun j _ ↦ hblock_det j

/-- Given any decomposition `Ps` of the edges of `typeOneDigraph I σ` into `t` vertex-disjoint
directed paths of length at least `2`, `t ≤ I.card` and
`det (B * Bᵀ) ≤ 11 ^ t * 9 ^ (I.card - t)` (valid even for `t = 0`). -/
theorem det_typeOne_mul_transpose_le_of_pathDecomp {m t : ℕ} {I : Finset (Fin m)}
    {σ : Fin m → Fin m} {s : Fin m → ℤ} (hs : ∀ i ∈ I, s i = 1 ∨ s i = -1)
    (Ps : Fin t → List (Fin m))
    (hPs_path : ∀ j : Fin t, (typeOneDigraph I σ).IsDirectedPath (Ps j))
    (hPs_len : ∀ j : Fin t, 2 ≤ (Ps j).length)
    (hPs_disj : ∀ j₁ j₂ : Fin t, j₁ ≠ j₂ → List.Disjoint (Ps j₁) (Ps j₂))
    (hPs_cover : ∀ i ∈ I, ∃ j : Fin t, i ∈ (Ps j).dropLast) :
    let B : Matrix I (Fin m) ℝ := Matrix.of fun i j ↦ typeOneRowVec i.1 (σ i.1) (s i.1) j
    t ≤ I.card ∧ (B * Bᵀ).det ≤ (11 : ℝ) ^ t * (9 : ℝ) ^ (I.card - t) := by
  dsimp only
  obtain ⟨htle, hsum_sub, hdet⟩ :=
    det_typeOne_mul_transpose_le_prod_pathDet hs Ps hPs_path hPs_len hPs_disj hPs_cover
  refine ⟨htle, ?_⟩
  calc _ ≤ ∏ j : Fin t, (((9 : ℝ) ^ ((Ps j).length - 1 + 1) - 1) / 8) := hdet
    _ ≤ ∏ j : Fin t, ((11 : ℝ) * (9 : ℝ) ^ ((Ps j).length - 1 - 1)) :=
        Finset.prod_le_prod₀ (fun j _ ↦ le_of_lt (typeOne_pathDet_pos _))
          (fun j _ ↦ le_of_lt (typeOne_pathDet_lt _ (by have := hPs_len j; omega)))
    _ = (11 : ℝ) ^ t * (9 : ℝ) ^ (I.card - t) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.prod_pow_eq_pow_sum, hsum_sub]

/-- Given any decomposition `Ps` of the edges of `typeOneDigraph I σ` into `t ≥ 1` vertex-disjoint
directed paths of length at least `2`, `det (B * Bᵀ) < 11 ^ t * 9 ^ (I.card - t)`. -/
theorem det_typeOne_mul_transpose_lt_of_pathDecomp {m t : ℕ} (ht : 1 ≤ t) {I : Finset (Fin m)}
    {σ : Fin m → Fin m} {s : Fin m → ℤ} (hs : ∀ i ∈ I, s i = 1 ∨ s i = -1)
    (Ps : Fin t → List (Fin m))
    (hPs_path : ∀ j : Fin t, (typeOneDigraph I σ).IsDirectedPath (Ps j))
    (hPs_len : ∀ j : Fin t, 2 ≤ (Ps j).length)
    (hPs_disj : ∀ j₁ j₂ : Fin t, j₁ ≠ j₂ → List.Disjoint (Ps j₁) (Ps j₂))
    (hPs_cover : ∀ i ∈ I, ∃ j : Fin t, i ∈ (Ps j).dropLast) :
    let B : Matrix I (Fin m) ℝ := Matrix.of fun i j ↦ typeOneRowVec i.1 (σ i.1) (s i.1) j
    (B * Bᵀ).det < (11 : ℝ) ^ t * (9 : ℝ) ^ (I.card - t) := by
  dsimp only
  obtain ⟨-, hsum_sub, hdet⟩ :=
    det_typeOne_mul_transpose_le_prod_pathDet hs Ps hPs_path hPs_len hPs_disj hPs_cover
  have huniv_ne : (Finset.univ : Finset (Fin t)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  calc _ ≤ ∏ j : Fin t, (((9 : ℝ) ^ ((Ps j).length - 1 + 1) - 1) / 8) := hdet
    _ < ∏ j : Fin t, ((11 : ℝ) * (9 : ℝ) ^ ((Ps j).length - 1 - 1)) :=
        Finset.prod_lt_prod_of_nonempty₀ (fun j _ ↦ typeOne_pathDet_pos _)
          (fun j _ ↦ typeOne_pathDet_lt _ (by have := hPs_len j; omega)) huniv_ne
    _ = (11 : ℝ) ^ t * (9 : ℝ) ^ (I.card - t) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.prod_pow_eq_pow_sum, hsum_sub]

/-- Unconditional non-strict Gram determinant bound under `3 ^ m + 1 < 2 * p`, valid even when
`I = ∅`. -/
theorem det_typeOne_mul_transpose_le {p m : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a : Fin m → ZMod p} (ha0 : ∀ i : Fin m, a i ≠ 0)
    (hadist : ∀ i j : Fin m, i ≠ j → a i ≠ a j ∧ a i ≠ -a j)
    (hbound : 3 ^ m + 1 < 2 * p)
    {I : Finset (Fin m)} {σ : Fin m → Fin m} {s : Fin m → ℤ}
    (hσ_ne : ∀ i ∈ I, σ i ≠ i) (hs : ∀ i ∈ I, s i = 1 ∨ s i = -1)
    (heq : ∀ i ∈ I, (3 : ZMod p) * a i + (s i : ZMod p) * a (σ i) = 0) :
    let t := (I ∪ I.image σ).card - I.card
    let B : Matrix I (Fin m) ℝ := Matrix.of fun i j ↦ typeOneRowVec i.1 (σ i.1) (s i.1) j
    t ≤ I.card ∧ (B * Bᵀ).det ≤ (11 : ℝ) ^ t * (9 : ℝ) ^ (I.card - t) := by
  obtain ⟨⟨Ps, hdec⟩, -, -⟩ :=
    exists_typeOneDigraph_pathDecomp hp5 ha0 hadist hbound hσ_ne hs heq
  rw [isTypeOnePathDecomp_iff] at hdec
  exact det_typeOne_mul_transpose_le_of_pathDecomp hs Ps hdec.1 hdec.2.1 hdec.2.2.2.1
    fun i hi ↦ (hdec.2.2.2.2.1 i hi).exists

/-- Strict Gram determinant bound `det (B * Bᵀ) < 11 ^ t * 9 ^ (I.card - t)` under
`3 ^ m + 1 < 2 * p` and `I.Nonempty`. -/
theorem det_typeOne_mul_transpose_lt {p m : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a : Fin m → ZMod p} (ha0 : ∀ i : Fin m, a i ≠ 0)
    (hadist : ∀ i j : Fin m, i ≠ j → a i ≠ a j ∧ a i ≠ -a j)
    (hbound : 3 ^ m + 1 < 2 * p)
    {I : Finset (Fin m)} (hIne : I.Nonempty) {σ : Fin m → Fin m} {s : Fin m → ℤ}
    (hσ_ne : ∀ i ∈ I, σ i ≠ i) (hs : ∀ i ∈ I, s i = 1 ∨ s i = -1)
    (heq : ∀ i ∈ I, (3 : ZMod p) * a i + (s i : ZMod p) * a (σ i) = 0) :
    let t := (I ∪ I.image σ).card - I.card
    let B : Matrix I (Fin m) ℝ := Matrix.of fun i j ↦ typeOneRowVec i.1 (σ i.1) (s i.1) j
    1 ≤ t ∧ t ≤ I.card ∧ (B * Bᵀ).det < (11 : ℝ) ^ t * (9 : ℝ) ^ (I.card - t) := by
  obtain ⟨⟨Ps, hdec⟩, htle, htpos⟩ :=
    exists_typeOneDigraph_pathDecomp hp5 ha0 hadist hbound hσ_ne hs heq
  rw [isTypeOnePathDecomp_iff] at hdec
  have ht1 : 1 ≤ (I ∪ I.image σ).card - I.card := htpos hIne
  refine ⟨ht1, htle, ?_⟩
  exact det_typeOne_mul_transpose_lt_of_pathDecomp ht1 hs Ps hdec.1 hdec.2.1 hdec.2.2.2.1
    fun i hi ↦ (hdec.2.2.2.2.1 i hi).exists

/-- Unconditional non-strict Gram determinant bound under `3 ^ m ≤ p`. -/
theorem det_typeOne_mul_transpose_le_of_pow_le {p m : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a : Fin m → ZMod p} (ha0 : ∀ i : Fin m, a i ≠ 0)
    (hadist : ∀ i j : Fin m, i ≠ j → a i ≠ a j ∧ a i ≠ -a j)
    (h3p : 3 ^ m ≤ p)
    {I : Finset (Fin m)} {σ : Fin m → Fin m} {s : Fin m → ℤ}
    (hσ_ne : ∀ i ∈ I, σ i ≠ i) (hs : ∀ i ∈ I, s i = 1 ∨ s i = -1)
    (heq : ∀ i ∈ I, (3 : ZMod p) * a i + (s i : ZMod p) * a (σ i) = 0) :
    let t := (I ∪ I.image σ).card - I.card
    let B : Matrix I (Fin m) ℝ := Matrix.of fun i j ↦ typeOneRowVec i.1 (σ i.1) (s i.1) j
    t ≤ I.card ∧ (B * Bᵀ).det ≤ (11 : ℝ) ^ t * (9 : ℝ) ^ (I.card - t) :=
  det_typeOne_mul_transpose_le hp5 ha0 hadist (by omega) hσ_ne hs heq

/-- Strict Gram determinant bound `det (B * Bᵀ) < 11 ^ t * 9 ^ (I.card - t)` under `3 ^ m ≤ p`
and `I.Nonempty`. -/
theorem det_typeOne_mul_transpose_lt_of_pow_le {p m : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a : Fin m → ZMod p} (ha0 : ∀ i : Fin m, a i ≠ 0)
    (hadist : ∀ i j : Fin m, i ≠ j → a i ≠ a j ∧ a i ≠ -a j)
    (h3p : 3 ^ m ≤ p)
    {I : Finset (Fin m)} (hIne : I.Nonempty) {σ : Fin m → Fin m} {s : Fin m → ℤ}
    (hσ_ne : ∀ i ∈ I, σ i ≠ i) (hs : ∀ i ∈ I, s i = 1 ∨ s i = -1)
    (heq : ∀ i ∈ I, (3 : ZMod p) * a i + (s i : ZMod p) * a (σ i) = 0) :
    let t := (I ∪ I.image σ).card - I.card
    let B : Matrix I (Fin m) ℝ := Matrix.of fun i j ↦ typeOneRowVec i.1 (σ i.1) (s i.1) j
    1 ≤ t ∧ t ≤ I.card ∧ (B * Bᵀ).det < (11 : ℝ) ^ t * (9 : ℝ) ^ (I.card - t) :=
  det_typeOne_mul_transpose_lt hp5 ha0 hadist (by omega) hIne hσ_ne hs heq

end Papers.arxiv_1902_05195
