module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoran Zhu, "The k-aggregation Closure for Covering Sets", arXiv:1911.12943v4,
https://arxiv.org/abs/1911.12943. Original paper copyright (c) 2019 the author, licensed under CC
BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import PaperLib.Optimization.IntegerProgramming.Basic

import PaperLib.Optimization.IntegerProgramming.IntegerHull.MinkowskiWeyl
import PaperLib.Order.WellQuasiOrder.OmegaIdeal
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Well-Quasi-Ordering of Packing Sets, Covering Polyhedra, and Integer-Hull Limits

This module formalizes the order-theoretic and polyhedral foundations for the cutting-plane and
$k$-aggregation closures of covering sets in $\mathbb{R}^n_+$: Dickson's lemma, well-quasi-ordering
of integer packing sets (lower sets in $\mathbb{N}^n$) under inclusion, covering and packing sets
and polyhedra, polyhedrality of integer hulls of upper sets and covering sets, and the universal
descending-chain Carathéodory limit yielding polyhedrality of arbitrary intersections of integer
covering hulls.

## Main declarations

- `dickson_exists_finite_min_basis`, `dickson_finite_of_isAntichain`: Dickson's lemma.
- `IsIntegerPackingSet`, `downwardClosureNat`, `wellQuasiOrderedLE_integerPackingSet`,
  `exists_downwardClosureNat_subset_of_infinite`, `exists_lt_downwardClosureNat_subset`: integer
  packing sets, well-quasi-ordering under inclusion, and downward-closure comparison.
- `natVecCast`, `IsCoveringPolyhedron`, `IsPackingPolyhedron`, `IsCoveringSet`, `IsPackingSet`:
  covering/packing sets and polyhedra API.
- `convexHull_natVecCast_add_nonneg_eq`, `exists_finset_convexHull_add_nonneg_of_isUpperSet`,
  `isCoveringPolyhedron_convexHull_natVecCast_of_isUpperSet`,
  `isCoveringPolyhedron_integerHull_of_isCoveringPolyhedron`,
  `isCoveringPolyhedron_integerHull_of_isCoveringSet`: polyhedrality of covering integer hulls.
- `iInter_convexHull_natVecCast_of_antitone_isUpperSet`,
  `isCoveringPolyhedron_sInter_convexHull_of_isUpperSet`: descending-chain Carathéodory limit and
  polyhedrality of arbitrary intersections of integer covering hulls.

## Source correspondence

- `elsarticle_closure.tex` (`arXiv:1911.12943v4`):
  - Section 3 definitions (lines 642–644, 657, 670): `natVecCast`, `IsCoveringPolyhedron`,
    `IsPackingPolyhedron`, `IsCoveringSet`, `IsPackingSet`, `isCoveringSet_iff_nonpos`,
    `isCoveringPolyhedron_iff_nonpos`, `isCoveringSet_iff_exists_indexed`.
  - `\label{lem: Dickson_lemma}` (Lem. 6, lines 647–654): `dickson_exists_finite_min_basis`,
    `dickson_finite_of_isAntichain`.
  - `\label{prop: integerl_hull_covering}` (Prop. 2, lines 659–662):
    `convexHull_natVecCast_add_nonneg_eq`, `exists_finset_convexHull_add_nonneg_of_isUpperSet`,
    `isCoveringPolyhedron_convexHull_natVecCast_of_isUpperSet`,
    `isCoveringPolyhedron_integerHull_of_isCoveringPolyhedron`,
    `isCoveringPolyhedron_integerHull_of_isCoveringSet`.
  - `\label{lem: wqo_easy}` (Lem. 8, lines 807–815) and Del Pia–Gijswijt–Linderoth–Zhu
    (2021) Theorem 1: `IsIntegerPackingSet`, `downwardClosureNat`,
    `wellQuasiOrderedLE_integerPackingSet`, `exists_downwardClosureNat_subset_of_infinite`
    (applies WQO directly to an injective sequence $k \mapsto S_k \in \mathcal{S}$, avoiding
    assuming distinct sets have distinct downward closures), `exists_lt_downwardClosureNat_subset`.
  - Structural strengthening: `iInter_convexHull_natVecCast_of_antitone_isUpperSet`,
    `isCoveringPolyhedron_sInter_convexHull_of_isUpperSet`.
-/

public section

open scoped Matrix Pointwise Topology

namespace Papers.arxiv_1911_12943

/-! ### Dickson's lemma -/

section Dickson

/-- **Dickson's lemma (finite minimal basis form)**: every subset $X \subseteq \mathbb{N}^n$ has a
finite subset $X' \subseteq X$ such that every $x \in X$ dominates some $x' \in X'$. -/
theorem dickson_exists_finite_min_basis {n : ℕ} (X : Set (Fin n → ℕ)) :
    ∃ X' ⊆ X, X'.Finite ∧ ∀ x ∈ X, ∃ x' ∈ X', x' ≤ x := by
  let X' : Set (Fin n → ℕ) := {x ∈ X | Minimal (· ∈ X) x}
  have hanti : IsAntichain (· ≤ ·) X' := fun _ hx _ hy hne hle ↦
    hne (le_antisymm hle (hy.2.2 hx.1 hle))
  refine ⟨X', fun _ hx ↦ hx.1, WellQuasiOrderedLE.finite_of_isAntichain hanti, fun x hx ↦ ?_⟩
  let S : Set (Fin n → ℕ) := {y ∈ X | y ≤ x}
  obtain ⟨x', hx'S, hx'min⟩ := (wellFounded_lt (α := Fin n → ℕ)).has_min S ⟨x, hx, le_rfl⟩
  refine ⟨x', ⟨hx'S.1, hx'S.1, fun y hy hyx' ↦ ?_⟩, hx'S.2⟩
  by_contra hnot
  exact hx'min y ⟨hy, hyx'.trans hx'S.2⟩ (lt_of_le_not_ge hyx' hnot)

/-- **Dickson's lemma (antichain form)**: every antichain $A$ in the poset $(X, \le)$ for
$X \subseteq \mathbb{N}^n$ is finite. -/
theorem dickson_finite_of_isAntichain {n : ℕ} {X A : Set (Fin n → ℕ)}
    (hA : A ⊆ X) (hanti : IsAntichain (· ≤ ·) A) : A.Finite := by
  let B : Set X := Subtype.val ⁻¹' A
  have hBanti : IsAntichain (· ≤ ·) B := fun _ ha _ hb hne hle ↦
    hanti ha hb (fun hval ↦ hne (Subtype.ext hval)) hle
  have himg : Subtype.val '' B = A :=
    Set.ext fun x ↦ ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨⟨x, hA hx⟩, hx, rfl⟩⟩
  let _ : WellQuasiOrderedLE X := ⟨fun f ↦ wellQuasiOrdered_le (fun k ↦ (f k : Fin n → ℕ))⟩
  rw [← himg]
  exact (WellQuasiOrderedLE.finite_of_isAntichain hBanti).image Subtype.val

end Dickson

/-! ### Integer packing sets and well-quasi-ordering -/

/-- An *integer packing set* in $\mathbb{N}^n$ is a downward-closed subset (lower set) of
$\mathbb{N}^n$. -/
@[expose] def IsIntegerPackingSet {n : ℕ} (X : Set (Fin n → ℕ)) : Prop := IsLowerSet X

/-- Definitional unfolding of `IsIntegerPackingSet`. -/
lemma isIntegerPackingSet_def {n : ℕ} (X : Set (Fin n → ℕ)) :
    IsIntegerPackingSet X = IsLowerSet X := rfl

/-- Characterization of `IsIntegerPackingSet` as `IsLowerSet`. -/
@[simp, grind =]
lemma isIntegerPackingSet_iff {n : ℕ} {X : Set (Fin n → ℕ)} :
    IsIntegerPackingSet X ↔ IsLowerSet X := Iff.rfl

/-- The downward closure $\{x \in \mathbb{N}^n \mid \exists s \in S,\, x \le s\}$ of a subset
$S \subseteq \mathbb{N}^n$. -/
@[expose] def downwardClosureNat {n : ℕ} (S : Set (Fin n → ℕ)) : Set (Fin n → ℕ) :=
  {x | ∃ s ∈ S, x ≤ s}

/-- Definitional unfolding of `downwardClosureNat`. -/
lemma downwardClosureNat_def {n : ℕ} (S : Set (Fin n → ℕ)) :
    downwardClosureNat S = {x | ∃ s ∈ S, x ≤ s} := rfl

/-- Membership in `downwardClosureNat S` holds iff $x \le s$ for some $s \in S$. -/
@[simp, grind =]
lemma mem_downwardClosureNat_iff {n : ℕ} {S : Set (Fin n → ℕ)} {x : Fin n → ℕ} :
    x ∈ downwardClosureNat S ↔ ∃ s ∈ S, x ≤ s := Iff.rfl

/-- The downward closure of any subset of $\mathbb{N}^n$ is a lower set. -/
theorem isLowerSet_downwardClosureNat {n : ℕ} (S : Set (Fin n → ℕ)) :
    IsLowerSet (downwardClosureNat S) :=
  fun _ _ hle ⟨s, hs, hxs⟩ ↦ ⟨s, hs, hle.trans hxs⟩

/-- Every subset of $\mathbb{N}^n$ is contained in its downward closure. -/
lemma subset_downwardClosureNat {n : ℕ} (S : Set (Fin n → ℕ)) :
    S ⊆ downwardClosureNat S := fun x hx ↦ ⟨x, hx, le_rfl⟩

/-- `downwardClosureNat` is monotone with respect to set inclusion. -/
lemma downwardClosureNat_mono {n : ℕ} {S₁ S₂ : Set (Fin n → ℕ)} (h : S₁ ⊆ S₂) :
    downwardClosureNat S₁ ⊆ downwardClosureNat S₂ :=
  fun _ ⟨s, hs, hxs⟩ ↦ ⟨s, h hs, hxs⟩

private lemma exists_mem_right_of_sublistForall₂ {α : Type*} {r : α → α → Prop}
    {u v : List α} (h : List.SublistForall₂ r u v) :
    ∀ a ∈ u, ∃ b ∈ v, r a b := by
  induction h with
  | nil => intro _ ha; simp at ha
  | @cons a₁ a₂ l₁ l₂ hab _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨a₂, by simp, hab⟩
    · obtain ⟨b, hb, hrb⟩ := ih x hx'
      exact ⟨b, List.mem_cons_of_mem _ hb, hrb⟩
  | @cons_right a l₁ l₂ _ ih =>
    intro x hx
    obtain ⟨b, hb, hrb⟩ := ih x hx
    exact ⟨b, List.mem_cons_of_mem _ hb, hrb⟩

private lemma sublistForall₂_wqo {α : Type*} [Preorder α] [WellQuasiOrderedLE α] :
    WellQuasiOrdered (List.SublistForall₂ (· ≤ ·) : List α → List α → Prop) := by
  classical
  let R : List α → List α → Prop := List.SublistForall₂ (· ≤ ·)
  let BadSeq (f : ℕ → List α) : Prop := ∀ i j : ℕ, i < j → ¬ R (f i) (f j)
  let CanExtend (p : List (List α)) : Prop :=
    ∃ g : ℕ → List α, (∀ i : ℕ, ∀ hi : i < p.length, g i = p[i]) ∧ BadSeq g
  by_contra hnot
  have hcan₀ : CanExtend ([] : List (List α)) := by
    have hbad : ∃ f : ℕ → List α, BadSeq f := by
      simpa only [WellQuasiOrdered, not_forall, not_exists, not_and] using hnot
    obtain ⟨f, hf⟩ := hbad
    exact ⟨f, fun i hi ↦ absurd hi (Nat.not_lt_zero i), hf⟩
  have hnextEx (p : List (List α)) (hp : CanExtend p) :
      ∃ len : ℕ, ∃ L : List α, L.length = len ∧ CanExtend (p ++ [L]) := by
    obtain ⟨g, hgp, hgbad⟩ := hp
    refine ⟨(g p.length).length, g p.length, rfl, g, fun i hi ↦ ?_, hgbad⟩
    have hi' : i < p.length + 1 := by simpa using hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | rfl
    · simpa [List.getElem_append_left hlt] using hgp i hlt
    · simp
  let nextLen (p : List (List α)) (hp : CanExtend p) : ℕ := Nat.find (hnextEx p hp)
  have hnextSpec (p : List (List α)) (hp : CanExtend p) :
      ∃ L : List α, L.length = nextLen p hp ∧ CanExtend (p ++ [L]) :=
    Nat.find_spec (hnextEx p hp)
  have hnextMin (p : List (List α)) (hp : CanExtend p) (L : List α)
      (hL : CanExtend (p ++ [L])) : nextLen p hp ≤ L.length :=
    Nat.find_min' (hnextEx p hp) ⟨L, rfl, hL⟩
  let step : {p : List (List α) // CanExtend p} → {p : List (List α) // CanExtend p} :=
    fun p ↦ ⟨p.1 ++ [(hnextSpec p.1 p.2).choose], (hnextSpec p.1 p.2).choose_spec.2⟩
  let pref : ℕ → {p : List (List α) // CanExtend p} :=
    Nat.rec ⟨[], hcan₀⟩ fun _ p ↦ step p
  have hpref_len (k : ℕ) : (pref k).1.length = k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [pref, step, ih]
  let b : ℕ → List α := fun k ↦ (hnextSpec (pref k).1 (pref k).2).choose
  have hpref_get (k i : ℕ) (hi : i < (pref k).1.length) : (pref k).1[i] = b i := by
    induction k generalizing i with
    | zero => simp [pref] at hi
    | succ k ih =>
      have hk : (pref k).1.length = k := hpref_len k
      have hi' : i < k + 1 := by simpa [pref, step, hk] using hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | heq
      · have hlt' : i < (pref k).1.length := by rw [hk]; exact hlt
        change ((pref k).1 ++ [b k])[i] = b i
        rw [List.getElem_append_left hlt', ih i hlt']
      · change ((pref k).1 ++ [b k])[i] = b i
        simp [heq, hk]
  have hbad_b : BadSeq b := by
    intro i j hij hR
    obtain ⟨g, hg_ext, hg_bad⟩ := (pref (j + 1)).2
    have hlen : (pref (j + 1)).1.length = j + 1 := hpref_len (j + 1)
    have hi : i < (pref (j + 1)).1.length := by omega
    have hj : j < (pref (j + 1)).1.length := by omega
    have hgi : g i = b i := by rw [hg_ext i hi, hpref_get (j + 1) i hi]
    have hgj : g j = b j := by rw [hg_ext j hj, hpref_get (j + 1) j hj]
    exact hg_bad i j hij (hgi ▸ hgj ▸ hR)
  have hb_ne (k : ℕ) : b k ≠ [] := fun hk0 ↦
    hbad_b k (k + 1) (Nat.lt_succ_self k) (hk0 ▸ List.SublistForall₂.nil)
  let head : ℕ → α := fun k ↦ (b k).head (hb_ne k)
  let tail : ℕ → List α := fun k ↦ (b k).tail
  obtain ⟨φ, hφ⟩ := (wellQuasiOrdered_le (α := α)).exists_monotone_subseq head
  let c : ℕ → List α := fun k ↦ if k < φ 0 then b k else tail (φ (k - φ 0))
  have hc_not_bad : ¬ BadSeq c := by
    intro hc_bad
    have hc_ext : CanExtend ((pref (φ 0)).1 ++ [tail (φ 0)]) := by
      refine ⟨c, fun i hi ↦ ?_, hc_bad⟩
      have hlen0 : (pref (φ 0)).1.length = φ 0 := hpref_len (φ 0)
      have hi' : i < φ 0 + 1 := by simpa [hlen0] using hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | heq
      · have hlt' : i < (pref (φ 0)).1.length := by rw [hlen0]; exact hlt
        rw [List.getElem_append_left hlt', hpref_get (φ 0) i hlt']
        simp [c, hlt]
      · have hle' : (pref (φ 0)).1.length ≤ i := by rw [hlen0, heq]
        rw [List.getElem_append_right hle']
        simp [c, heq, hlen0]
    have hmin := hnextMin (pref (φ 0)).1 (pref (φ 0)).2 (tail (φ 0)) hc_ext
    have hlen_eq : (b (φ 0)).length = nextLen (pref (φ 0)).1 (pref (φ 0)).2 :=
      (hnextSpec (pref (φ 0)).1 (pref (φ 0)).2).choose_spec.1
    have hlt_len : (tail (φ 0)).length < (b (φ 0)).length := by
      cases hb : b (φ 0) with
      | nil => exact absurd hb (hb_ne (φ 0))
      | cons _ t => simp [tail, hb]
    omega
  simp only [BadSeq, not_forall, not_not] at hc_not_bad
  obtain ⟨i, j, hij, hR⟩ := hc_not_bad
  by_cases hj : j < φ 0
  · have hi : i < φ 0 := hij.trans hj
    simp only [c, hi, ↓reduceIte, hj] at hR
    exact hbad_b i j hij hR
  · have hjge : φ 0 ≤ j := Nat.le_of_not_lt hj
    by_cases hi : i < φ 0
    · simp only [c, hi, ↓reduceIte, hj] at hR
      have hsub_tail : R (tail (φ (j - φ 0))) (b (φ (j - φ 0))) :=
        List.tail_sublistForall₂_self (b (φ (j - φ 0)))
      have hij_lt : i < φ (j - φ 0) := lt_of_lt_of_le hi (φ.monotone (Nat.zero_le _))
      exact hbad_b i (φ (j - φ 0)) hij_lt (_root_.trans hR hsub_tail)
    · have hige : φ 0 ≤ i := Nat.le_of_not_lt hi
      simp only [c, hi, ↓reduceIte, hj] at hR
      have hsub_idx : i - φ 0 < j - φ 0 := by omega
      have hφ_lt : φ (i - φ 0) < φ (j - φ 0) := φ.strictMono hsub_idx
      have hhead : head (φ (i - φ 0)) ≤ head (φ (j - φ 0)) := hφ _ _ hsub_idx.le
      have hcons : R (head (φ (i - φ 0)) :: tail (φ (i - φ 0)))
          (head (φ (j - φ 0)) :: tail (φ (j - φ 0))) :=
        List.SublistForall₂.cons hhead hR
      rw [List.cons_head_tail (hb_ne _), List.cons_head_tail (hb_ne _)] at hcons
      exact hbad_b (φ (i - φ 0)) (φ (j - φ 0)) hφ_lt hcons

/-- The poset of integer packing sets (lower sets in $\mathbb{N}^n$) ordered by inclusion is
well-quasi-ordered. -/
theorem wellQuasiOrderedLE_integerPackingSet (n : ℕ) :
    WellQuasiOrderedLE {X : Set (Fin n → ℕ) // IsLowerSet X} where
  wqo f := by
    choose B hB using fun k : ℕ ↦ Order.isLowerSet_iff_exists_finset_omegaIdeal.mp (f k).2
    let L : ℕ → List (Fin n → WithTop ℕ) := fun k ↦ (B k).toList
    obtain ⟨i, j, hij, hsub⟩ := sublistForall₂_wqo (α := Fin n → WithTop ℕ) L
    refine ⟨i, j, hij, fun w hw ↦ ?_⟩
    rw [hB i] at hw
    rcases Set.mem_iUnion₂.mp hw with ⟨v, hvB, hwv⟩
    obtain ⟨v', hv'L, hvv'⟩ := exists_mem_right_of_sublistForall₂ hsub v (Finset.mem_toList.mpr hvB)
    rw [hB j]
    exact Set.mem_biUnion (Finset.mem_toList.mp hv'L)
      (Order.omegaIdeal_subset_omegaIdeal_iff.mpr hvv' hwv)

local instance instWellQuasiOrderedLELowerSet (n : ℕ) :
    WellQuasiOrderedLE {X : Set (Fin n → ℕ) // IsLowerSet X} :=
  wellQuasiOrderedLE_integerPackingSet n

/-- For any infinite collection $\mathcal{S}$ of subsets of $\mathbb{N}^n$, there exist distinct
sets $S_1, S_2 \in \mathcal{S}$ whose downward closures satisfy
$\mathrm{down}(S_1) \subseteq \mathrm{down}(S_2)$. -/
theorem exists_downwardClosureNat_subset_of_infinite {n : ℕ} {𝒮 : Set (Set (Fin n → ℕ))}
    (hinf : 𝒮.Infinite) :
    ∃ S₁ ∈ 𝒮, ∃ S₂ ∈ 𝒮, S₁ ≠ S₂ ∧ downwardClosureNat S₁ ⊆ downwardClosureNat S₂ := by
  let e : ℕ ↪ 𝒮 := hinf.natEmbedding 𝒮
  let f : ℕ → {X : Set (Fin n → ℕ) // IsLowerSet X} :=
    fun k ↦ ⟨downwardClosureNat (e k).1, isLowerSet_downwardClosureNat (e k).1⟩
  obtain ⟨i, j, hij, hle⟩ := wellQuasiOrdered_le f
  exact ⟨(e i).1, (e i).2, (e j).1, (e j).2,
    fun heq ↦ hij.ne (e.injective (Subtype.ext heq)), hle⟩

/-- For any sequence $E : \mathbb{N} \to \mathcal{P}(\mathbb{N}^n)$, there exist indices $i < j$
such that $\mathrm{down}(E_i) \subseteq \mathrm{down}(E_j)$. -/
theorem exists_lt_downwardClosureNat_subset {n : ℕ} (E : ℕ → Set (Fin n → ℕ)) :
    ∃ i j : ℕ, i < j ∧ downwardClosureNat (E i) ⊆ downwardClosureNat (E j) :=
  wellQuasiOrdered_le
    (fun k ↦ (⟨downwardClosureNat (E k), isLowerSet_downwardClosureNat (E k)⟩ :
      {X : Set (Fin n → ℕ) // IsLowerSet X}))

/-! ### Natural vector casts, covering sets, and packing sets -/

section CoveringAndPacking

/-- Coordinatewise cast from natural-number vectors $\mathbb{N}^n$ to real vectors
$\mathbb{R}^n$. -/
@[expose] def natVecCast {n : ℕ} (z : Fin n → ℕ) : Fin n → ℝ := fun j ↦ (z j : ℝ)

/-- Definitional unfolding of `natVecCast`. -/
lemma natVecCast_def {n : ℕ} (z : Fin n → ℕ) : natVecCast z = fun j ↦ (z j : ℝ) := rfl

/-- Coordinatewise evaluation of `natVecCast`. -/
@[simp, grind =]
lemma natVecCast_apply {n : ℕ} (z : Fin n → ℕ) (j : Fin n) : natVecCast z j = (z j : ℝ) := rfl

/-- Every vector in the range of `natVecCast` is coordinatewise nonnegative. -/
lemma natVecCast_nonneg {n : ℕ} (z : Fin n → ℕ) : 0 ≤ natVecCast z :=
  fun j ↦ Nat.cast_nonneg (z j)

/-- Every vector in the range of `natVecCast` is an integer point in $\mathbb{R}^n$. -/
lemma natVecCast_mem_intPoints {n : ℕ} (z : Fin n → ℕ) : natVecCast z ∈ intPoints (Fin n) :=
  mem_intPoints_iff.mpr fun j ↦ ⟨(z j : ℤ), by simp⟩

/-- `natVecCast` is monotone with respect to the coordinatewise order. -/
lemma natVecCast_mono {n : ℕ} : Monotone (natVecCast (n := n)) :=
  fun _ _ h j ↦ Nat.cast_le.mpr (h j)

/-- `natVecCast` is injective. -/
lemma natVecCast_injective {n : ℕ} : Function.Injective (natVecCast (n := n)) :=
  fun _ _ h ↦ funext fun j ↦ Nat.cast_injective (congr_fun h j)

/-- A vector $x \in \mathbb{R}^n$ is a nonnegative integer point iff it lies in the range of
`natVecCast`. -/
theorem mem_intPoints_and_nonneg_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ intPoints (Fin n) ∧ 0 ≤ x ↔ ∃ z : Fin n → ℕ, natVecCast z = x := by
  constructor
  · rintro ⟨hint, hnn⟩
    choose w hw using mem_intPoints_iff.mp hint
    refine ⟨fun j ↦ (w j).toNat, funext fun j ↦ ?_⟩
    have hwj : 0 ≤ w j := by
      have : (0 : ℝ) ≤ (w j : ℝ) := (hw j).symm ▸ hnn j
      exact_mod_cast this
    simp only [natVecCast_apply]
    rw [← hw j]
    exact_mod_cast Int.toNat_of_nonneg hwj
  · rintro ⟨z, rfl⟩
    exact ⟨natVecCast_mem_intPoints z, natVecCast_nonneg z⟩

/-- A *covering polyhedron* in $\mathbb{R}^n$ is a set of the form
$\{x \in \mathbb{R}^n_+ \mid M x \ge d\}$ with $M \in \mathbb{R}^{m \times n}_+$ and
$d \in \mathbb{R}^m_+$. -/
@[expose] def IsCoveringPolyhedron {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  ∃ (m : ℕ) (M : Matrix (Fin m) (Fin n) ℝ) (d : Fin m → ℝ),
    (∀ i j, 0 ≤ M i j) ∧ (∀ i, 0 ≤ d i) ∧ S = {x | 0 ≤ x ∧ d ≤ M *ᵥ x}

/-- Definitional unfolding of `IsCoveringPolyhedron`. -/
lemma isCoveringPolyhedron_def {n : ℕ} (S : Set (Fin n → ℝ)) :
    IsCoveringPolyhedron S =
      ∃ (m : ℕ) (M : Matrix (Fin m) (Fin n) ℝ) (d : Fin m → ℝ),
        (∀ i j, 0 ≤ M i j) ∧ (∀ i, 0 ≤ d i) ∧ S = {x | 0 ≤ x ∧ d ≤ M *ᵥ x} := rfl

/-- Existential characterization of `IsCoveringPolyhedron`. -/
@[simp, grind =]
lemma isCoveringPolyhedron_iff {n : ℕ} {S : Set (Fin n → ℝ)} :
    IsCoveringPolyhedron S ↔
      ∃ (m : ℕ) (M : Matrix (Fin m) (Fin n) ℝ) (d : Fin m → ℝ),
        (∀ i j, 0 ≤ M i j) ∧ (∀ i, 0 ≤ d i) ∧ S = {x | 0 ≤ x ∧ d ≤ M *ᵥ x} := Iff.rfl

/-- A *packing polyhedron* in $\mathbb{R}^n$ is a set of the form
$\{x \in \mathbb{R}^n_+ \mid M x \le d\}$ with $M \in \mathbb{R}^{m \times n}_+$ and
$d \in \mathbb{R}^m_+$. -/
@[expose] def IsPackingPolyhedron {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  ∃ (m : ℕ) (M : Matrix (Fin m) (Fin n) ℝ) (d : Fin m → ℝ),
    (∀ i j, 0 ≤ M i j) ∧ (∀ i, 0 ≤ d i) ∧ S = {x | 0 ≤ x ∧ M *ᵥ x ≤ d}

/-- Definitional unfolding of `IsPackingPolyhedron`. -/
lemma isPackingPolyhedron_def {n : ℕ} (S : Set (Fin n → ℝ)) :
    IsPackingPolyhedron S =
      ∃ (m : ℕ) (M : Matrix (Fin m) (Fin n) ℝ) (d : Fin m → ℝ),
        (∀ i j, 0 ≤ M i j) ∧ (∀ i, 0 ≤ d i) ∧ S = {x | 0 ≤ x ∧ M *ᵥ x ≤ d} := rfl

/-- Existential characterization of `IsPackingPolyhedron`. -/
@[simp, grind =]
lemma isPackingPolyhedron_iff {n : ℕ} {S : Set (Fin n → ℝ)} :
    IsPackingPolyhedron S ↔
      ∃ (m : ℕ) (M : Matrix (Fin m) (Fin n) ℝ) (d : Fin m → ℝ),
        (∀ i j, 0 ≤ M i j) ∧ (∀ i, 0 ≤ d i) ∧ S = {x | 0 ≤ x ∧ M *ᵥ x ≤ d} := Iff.rfl

/-- A *covering set* in $\mathbb{R}^n$ is a (possibly non-polyhedral) set of the form
$\{x \in \mathbb{R}^n_+ \mid a \cdot x \ge b \text{ for all } (a, b) \in \Omega\}$ with
$\Omega \subseteq \mathbb{R}^n_+ \times \mathbb{R}_+$. -/
@[expose] def IsCoveringSet {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  ∃ Ω : Set ((Fin n → ℝ) × ℝ),
    (∀ p ∈ Ω, 0 ≤ p.1 ∧ 0 ≤ p.2) ∧ S = {x | 0 ≤ x ∧ ∀ p ∈ Ω, p.2 ≤ p.1 ⬝ᵥ x}

/-- Definitional unfolding of `IsCoveringSet`. -/
lemma isCoveringSet_def {n : ℕ} (S : Set (Fin n → ℝ)) :
    IsCoveringSet S =
      ∃ Ω : Set ((Fin n → ℝ) × ℝ),
        (∀ p ∈ Ω, 0 ≤ p.1 ∧ 0 ≤ p.2) ∧ S = {x | 0 ≤ x ∧ ∀ p ∈ Ω, p.2 ≤ p.1 ⬝ᵥ x} := rfl

/-- Existential characterization of `IsCoveringSet`. -/
@[simp, grind =]
lemma isCoveringSet_iff {n : ℕ} {S : Set (Fin n → ℝ)} :
    IsCoveringSet S ↔
      ∃ Ω : Set ((Fin n → ℝ) × ℝ),
        (∀ p ∈ Ω, 0 ≤ p.1 ∧ 0 ≤ p.2) ∧ S = {x | 0 ≤ x ∧ ∀ p ∈ Ω, p.2 ≤ p.1 ⬝ᵥ x} := Iff.rfl

/-- A *packing set* in $\mathbb{R}^n$ is a (possibly non-polyhedral) set of the form
$\{x \in \mathbb{R}^n_+ \mid a \cdot x \le b \text{ for all } (a, b) \in \Omega\}$ with
$\Omega \subseteq \mathbb{R}^n_+ \times \mathbb{R}_+$. -/
@[expose] def IsPackingSet {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  ∃ Ω : Set ((Fin n → ℝ) × ℝ),
    (∀ p ∈ Ω, 0 ≤ p.1 ∧ 0 ≤ p.2) ∧ S = {x | 0 ≤ x ∧ ∀ p ∈ Ω, p.1 ⬝ᵥ x ≤ p.2}

/-- Definitional unfolding of `IsPackingSet`. -/
lemma isPackingSet_def {n : ℕ} (S : Set (Fin n → ℝ)) :
    IsPackingSet S =
      ∃ Ω : Set ((Fin n → ℝ) × ℝ),
        (∀ p ∈ Ω, 0 ≤ p.1 ∧ 0 ≤ p.2) ∧ S = {x | 0 ≤ x ∧ ∀ p ∈ Ω, p.1 ⬝ᵥ x ≤ p.2} := rfl

/-- Existential characterization of `IsPackingSet`. -/
@[simp, grind =]
lemma isPackingSet_iff {n : ℕ} {S : Set (Fin n → ℝ)} :
    IsPackingSet S ↔
      ∃ Ω : Set ((Fin n → ℝ) × ℝ),
        (∀ p ∈ Ω, 0 ≤ p.1 ∧ 0 ≤ p.2) ∧ S = {x | 0 ≤ x ∧ ∀ p ∈ Ω, p.1 ⬝ᵥ x ≤ p.2} := Iff.rfl

/-- Sign-flipped presentation of a covering set using nonpositive linear inequalities
$a \cdot x \le b$ with $(a, b) \in \mathbb{R}^n_- \times \mathbb{R}_-$. -/
theorem isCoveringSet_iff_nonpos {n : ℕ} {S : Set (Fin n → ℝ)} :
    IsCoveringSet S ↔
      ∃ Ω : Set ((Fin n → ℝ) × ℝ),
        (∀ p ∈ Ω, p.1 ≤ 0 ∧ p.2 ≤ 0) ∧ S = {x | 0 ≤ x ∧ ∀ p ∈ Ω, p.1 ⬝ᵥ x ≤ p.2} := by
  constructor
  · rintro ⟨Ω, hΩ, rfl⟩
    refine ⟨(fun p : (Fin n → ℝ) × ℝ ↦ (-p.1, -p.2)) '' Ω,
      fun _ ⟨p, hp, h⟩ ↦ h ▸ ⟨neg_nonpos.mpr (hΩ p hp).1, neg_nonpos.mpr (hΩ p hp).2⟩, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, neg_dotProduct, neg_le_neg_iff]
  · rintro ⟨Ω, hΩ, rfl⟩
    refine ⟨(fun p : (Fin n → ℝ) × ℝ ↦ (-p.1, -p.2)) '' Ω,
      fun _ ⟨p, hp, h⟩ ↦ h ▸ ⟨neg_nonneg.mpr (hΩ p hp).1, neg_nonneg.mpr (hΩ p hp).2⟩, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, neg_dotProduct, neg_le_neg_iff]

/-- Sign-flipped presentation of a covering polyhedron using nonpositive matrix inequalities
$M x \le d$ with $M \in \mathbb{R}^{m \times n}_-$ and $d \in \mathbb{R}^m_-$. -/
theorem isCoveringPolyhedron_iff_nonpos {n : ℕ} {S : Set (Fin n → ℝ)} :
    IsCoveringPolyhedron S ↔
      ∃ (m : ℕ) (M : Matrix (Fin m) (Fin n) ℝ) (d : Fin m → ℝ),
        (∀ i j, M i j ≤ 0) ∧ (∀ i, d i ≤ 0) ∧ S = {x | 0 ≤ x ∧ M *ᵥ x ≤ d} := by
  constructor
  · rintro ⟨m, M, d, hM, hd, rfl⟩
    refine ⟨m, -M, -d, fun i j ↦ neg_nonpos.mpr (hM i j), fun i ↦ neg_nonpos.mpr (hd i), ?_⟩
    ext x; simp only [Set.mem_ofPred_eq, Matrix.neg_mulVec, neg_le_neg_iff]
  · rintro ⟨m, M, d, hM, hd, rfl⟩
    refine ⟨m, -M, -d, fun i j ↦ neg_nonneg.mpr (hM i j), fun i ↦ neg_nonneg.mpr (hd i), ?_⟩
    ext x; simp only [Set.mem_ofPred_eq, Matrix.neg_mulVec, neg_le_neg_iff]

/-- Equivalence between `IsCoveringSet` and an indexed family of nonnegative covering inequalities
over an arbitrary index type $I$ in universe $u$. -/
theorem isCoveringSet_iff_exists_indexed.{u} {n : ℕ} {S : Set (Fin n → ℝ)} :
    IsCoveringSet S ↔
      ∃ (I : Type u) (M : I → Fin n → ℝ) (d : I → ℝ),
        (∀ i, 0 ≤ M i ∧ 0 ≤ d i) ∧ S = {x | 0 ≤ x ∧ ∀ i, d i ≤ M i ⬝ᵥ x} := by
  constructor
  · rintro ⟨Ω, hΩ, rfl⟩
    refine ⟨ULift.{u} Ω, fun i ↦ i.down.1.1, fun i ↦ i.down.1.2,
      fun i ↦ hΩ i.down.1 i.down.2, ?_⟩
    ext x
    exact and_congr_right fun _ ↦ ⟨fun h i ↦ h i.down.1 i.down.2, fun h p hp ↦ h ⟨⟨p, hp⟩⟩⟩
  · rintro ⟨I, M, d, hMd, rfl⟩
    refine ⟨Set.range fun i ↦ (M i, d i), fun _ ⟨i, h⟩ ↦ h ▸ hMd i, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]

/-- Every covering polyhedron is a covering set. -/
theorem IsCoveringPolyhedron.isCoveringSet {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsCoveringPolyhedron S) : IsCoveringSet S := by
  rcases hS with ⟨m, M, d, hM, hd, rfl⟩
  refine ⟨Set.range fun i : Fin m ↦ (M i, d i),
    fun _ ⟨i, h⟩ ↦ h ▸ ⟨fun j ↦ hM i j, hd i⟩, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
    Pi.le_def, Matrix.mulVec]

/-- Every covering polyhedron is a `TauCeti.IsConvexPolyhedron`. -/
theorem IsCoveringPolyhedron.isConvexPolyhedron {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsCoveringPolyhedron S) : TauCeti.IsConvexPolyhedron S := by
  rcases hS with ⟨m, M, d, _, _, rfl⟩
  let g : Fin n ⊕ Fin m → ((Fin n → ℝ) →ᴬ[ℝ] ℝ) :=
    Sum.elim
      (fun j ↦ -(ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ).toContinuousAffineMap)
      (fun i ↦ ContinuousAffineMap.const ℝ (Fin n → ℝ) (d i) -
        (∑ j : Fin n,
          M i j • (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ)).toContinuousAffineMap)
  convert TauCeti.isConvexPolyhedron_setOf_forall g using 1
  ext x
  simp only [Set.mem_ofPred_eq, Sum.forall, g, Sum.elim_inl, Sum.elim_inr,
    ContinuousAffineMap.neg_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
    ContinuousLinearMap.proj_apply, neg_nonpos, ContinuousAffineMap.sub_apply,
    ContinuousAffineMap.coe_const, Function.const_apply, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_nonpos, Pi.le_def, Pi.zero_apply,
    Matrix.mulVec, dotProduct]

/-- The intersection of two covering polyhedra is a covering polyhedron. -/
theorem IsCoveringPolyhedron.inter {n : ℕ} {S₁ S₂ : Set (Fin n → ℝ)}
    (h₁ : IsCoveringPolyhedron S₁) (h₂ : IsCoveringPolyhedron S₂) :
    IsCoveringPolyhedron (S₁ ∩ S₂) := by
  rcases h₁ with ⟨m₁, M₁, d₁, hM₁, hd₁, rfl⟩
  rcases h₂ with ⟨m₂, M₂, d₂, hM₂, hd₂, rfl⟩
  let M : Matrix (Fin (m₁ + m₂)) (Fin n) ℝ :=
    Matrix.of fun i j ↦ Fin.addCases (fun i₁ ↦ M₁ i₁ j) (fun i₂ ↦ M₂ i₂ j) i
  let d : Fin (m₁ + m₂) → ℝ := Fin.addCases d₁ d₂
  refine ⟨m₁ + m₂, M, d, fun i j ↦ ?_, fun i ↦ ?_, ?_⟩
  · refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · simpa only [M, Matrix.of_apply, Fin.addCases_left] using hM₁ i₁ j
    · simpa only [M, Matrix.of_apply, Fin.addCases_right] using hM₂ i₂ j
  · refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · simpa only [d, Fin.addCases_left] using hd₁ i₁
    · simpa only [d, Fin.addCases_right] using hd₂ i₂
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Pi.le_def, Matrix.mulVec, M, d,
      Matrix.of_apply]
    constructor
    · rintro ⟨⟨hx, h1⟩, ⟨_, h2⟩⟩
      refine ⟨hx, fun i ↦ Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i⟩
      · simpa only [Fin.addCases_left] using h1 i₁
      · simpa only [Fin.addCases_right] using h2 i₂
    · rintro ⟨hx, h⟩
      refine ⟨⟨hx, fun i₁ ↦ ?_⟩, ⟨hx, fun i₂ ↦ ?_⟩⟩
      · simpa only [Fin.addCases_left] using h (Fin.castAdd m₂ i₁)
      · simpa only [Fin.addCases_right] using h (Fin.natAdd m₁ i₂)

/-- The nonnegative orthant $\mathbb{R}^n_+$ is a covering polyhedron. -/
theorem isCoveringPolyhedron_nonnegOrthant {n : ℕ} :
    IsCoveringPolyhedron {x : Fin n → ℝ | 0 ≤ x} :=
  ⟨0, Matrix.of Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by
    ext x
    simp only [Set.mem_ofPred_eq, Pi.le_def, IsEmpty.forall_iff, and_true]⟩

/-- The empty set in $\mathbb{R}^n$ is a covering polyhedron. -/
theorem isCoveringPolyhedron_empty {n : ℕ} :
    IsCoveringPolyhedron (∅ : Set (Fin n → ℝ)) := by
  refine ⟨1, 0, fun _ ↦ 1, fun _ _ ↦ le_rfl, fun _ ↦ zero_le_one, ?_⟩
  ext x
  simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, Matrix.zero_mulVec, Pi.le_def,
    Pi.zero_apply, false_iff, not_and, not_forall]
  exact fun _ ↦ ⟨0, by norm_num⟩

/-- Any nonempty finite intersection of covering polyhedra is a covering polyhedron. -/
theorem isCoveringPolyhedron_iInter_finite {n : ℕ} {ι : Type*} [Finite ι] (hne : Nonempty ι)
    {S : ι → Set (Fin n → ℝ)} (hS : ∀ i, IsCoveringPolyhedron (S i)) :
    IsCoveringPolyhedron (⋂ i, S i) := by
  classical
  cases nonempty_fintype ι
  have heq : (⋂ i, S i) = ⋂ i ∈ (Finset.univ : Finset ι), S i := by simp
  rw [heq]
  refine Finset.Nonempty.cons_induction (fun a ↦ by simpa using hS a)
    (fun a t hat _ ih ↦ by
      simpa only [Finset.mem_cons, Set.iInter_iInter_eq_or_left] using (hS a).inter ih)
    (Finset.univ_nonempty_iff.mpr hne)

/-- Every covering set is convex. -/
theorem IsCoveringSet.convex {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsCoveringSet S) :
    Convex ℝ S := by
  rcases hS with ⟨Ω, _, rfl⟩
  intro x hx y hy a b ha hb hab
  refine ⟨fun j ↦ add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j)), fun p hp ↦ ?_⟩
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  calc
    p.2 = (a + b) * p.2 := by rw [hab, one_mul]
    _ = a * p.2 + b * p.2 := add_mul a b p.2
    _ ≤ a * (p.1 ⬝ᵥ x) + b * (p.1 ⬝ᵥ y) :=
      add_le_add (mul_le_mul_of_nonneg_left (hx.2 p hp) ha)
        (mul_le_mul_of_nonneg_left (hy.2 p hp) hb)

/-- Every covering set is closed in $\mathbb{R}^n$. -/
theorem IsCoveringSet.isClosed {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsCoveringSet S) :
    IsClosed S := by
  rcases hS with ⟨Ω, _, rfl⟩
  have heq : {x : Fin n → ℝ | 0 ≤ x ∧ ∀ p ∈ Ω, p.2 ≤ p.1 ⬝ᵥ x} =
      (⋂ j : Fin n, {x : Fin n → ℝ | 0 ≤ x j}) ∩
        ⋂ p ∈ Ω, {x : Fin n → ℝ | p.2 ≤ p.1 ⬝ᵥ x} := by ext x; simp [Pi.le_def]
  rw [heq]
  refine (isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)).inter
    (isClosed_biInter fun p _ ↦ ?_)
  let ℓ : (Fin n → ℝ) →L[ℝ] ℝ := ∑ j : Fin n, p.1 j • ContinuousLinearMap.proj j
  have hℓ : (fun x : Fin n → ℝ ↦ p.1 ⬝ᵥ x) = ℓ := by ext x; simp [ℓ, dotProduct]
  exact isClosed_le continuous_const (show Continuous (fun x : Fin n → ℝ ↦ p.1 ⬝ᵥ x) by
    rw [hℓ]; exact ℓ.continuous)

/-- Every covering set is contained in the nonnegative orthant $\mathbb{R}^n_+$. -/
theorem IsCoveringSet.subset_nonneg {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsCoveringSet S) :
    S ⊆ {x : Fin n → ℝ | 0 ≤ x} := by
  rcases hS with ⟨Ω, _, rfl⟩
  exact fun _ hx ↦ hx.1

/-- Every covering set is upward-closed under the coordinatewise order on $\mathbb{R}^n$. -/
theorem IsCoveringSet.upward_closed {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsCoveringSet S)
    {x y : Fin n → ℝ} (hx : x ∈ S) (hxy : x ≤ y) : y ∈ S := by
  rcases hS with ⟨Ω, hΩ, rfl⟩
  refine ⟨hx.1.trans hxy, fun p hp ↦ (hx.2 p hp).trans ?_⟩
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hxy j) ((hΩ p hp).1 j)

/-- Every nonempty covering set has nonempty interior in $\mathbb{R}^n$. -/
theorem IsCoveringSet.interior_nonempty {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsCoveringSet S) (hne : S.Nonempty) : (interior S).Nonempty := by
  rcases hne with ⟨x₀, hx₀⟩
  let U : Set (Fin n → ℝ) := ⋂ j : Fin n, (fun y : Fin n → ℝ ↦ y j) ⁻¹' Set.Ioi (x₀ j)
  have hUopen : IsOpen U :=
    isOpen_iInter_of_finite fun j ↦ isOpen_Ioi.preimage (continuous_apply j)
  have hUS : U ⊆ S := fun y hy ↦ hS.upward_closed hx₀ fun j ↦
    (show x₀ j < y j by simpa [U] using Set.mem_iInter.mp hy j).le
  exact ⟨fun j ↦ x₀ j + 1, mem_interior.mpr ⟨U, hUS, hUopen, by simp [U]⟩⟩

/-- Every nonempty covering set contains an integer point. -/
theorem IsCoveringSet.integerPoints_nonempty {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsCoveringSet S) (hne : S.Nonempty) : (S ∩ intPoints (Fin n)).Nonempty := by
  rcases hne with ⟨x₀, hx₀⟩
  let z : Fin n → ℕ := fun j ↦ ⌈x₀ j⌉₊
  exact ⟨natVecCast z, hS.upward_closed hx₀ fun j ↦ Nat.le_ceil (x₀ j), natVecCast_mem_intPoints z⟩

end CoveringAndPacking

/-! ### Integer hulls of upper sets and covering sets -/

section IntegerHullCovering

private lemma convex_nonnegOrthant {n : ℕ} : Convex ℝ {r : Fin n → ℝ | 0 ≤ r} :=
  fun _ hx _ hy _ _ ha hb _ j ↦ add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j))

private lemma natVecCast_add_nonneg_mem_convexHull {n : ℕ} {X : Set (Fin n → ℕ)}
    (hX : IsUpperSet X) {z : Fin n → ℕ} (hz : z ∈ X) {r : Fin n → ℝ} (hr : 0 ≤ r) :
    natVecCast z + r ∈ convexHull ℝ (natVecCast '' X) := by
  classical
  let M : ℕ := ⌈∑ j : Fin n, r j⌉₊ + 1
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hsum_le : ∑ j : Fin n, r j ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by simp only [M, Nat.cast_add, Nat.cast_one]; linarith)
  let w : Option (Fin n) → ℝ
    | none => 1 - (∑ j : Fin n, r j) / (M : ℝ)
    | some j => r j / (M : ℝ)
  let p : Option (Fin n) → Fin n → ℝ
    | none => natVecCast z
    | some j => natVecCast (z + M • Pi.single j 1)
  have hw_nonneg : ∀ o ∈ (Finset.univ : Finset (Option (Fin n))), 0 ≤ w o := by
    rintro (_ | j) _
    · exact sub_nonneg.mpr ((div_le_one hMpos).mpr hsum_le)
    · exact div_nonneg (hr j) hMpos.le
  have hw_sum : ∑ o ∈ (Finset.univ : Finset (Option (Fin n))), w o = 1 := by
    rw [Fintype.sum_option]; simp only [w, ← Finset.sum_div]; ring
  have hp_mem : ∀ o ∈ (Finset.univ : Finset (Option (Fin n))),
      p o ∈ convexHull ℝ (natVecCast '' X) := by
    rintro (_ | j) _
    · exact subset_convexHull ℝ _ ⟨z, hz, rfl⟩
    · exact subset_convexHull ℝ _
        ⟨z + M • Pi.single j 1, hX (fun c ↦ Nat.le_add_right (z c) _) hz, rfl⟩
  have hcomb : ∑ o ∈ (Finset.univ : Finset (Option (Fin n))), w o • p o = natVecCast z + r := by
    ext c
    rw [Finset.sum_apply, Fintype.sum_option]
    have hsome : (∑ j : Fin n, (w (some j) • p (some j)) c) =
        ((∑ j : Fin n, r j) / (M : ℝ)) * (z c : ℝ) + r c := by
      have hterm (j : Fin n) : (w (some j) • p (some j)) c =
          (r j / (M : ℝ)) * (z c : ℝ) + if c = j then r j else 0 := by
        simp only [w, p, Pi.smul_apply, smul_eq_mul, natVecCast_apply, Pi.add_apply,
          Pi.single_apply, Nat.cast_add, Nat.cast_mul, mul_add]
        congr 1; split_ifs <;> simp [div_mul_cancel₀ _ hMpos.ne']
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
      simp
    simp only [w, p, Pi.smul_apply, smul_eq_mul, natVecCast_apply, Pi.add_apply] at hsome ⊢
    rw [hsome]; ring
  rw [← hcomb]
  exact (convex_convexHull ℝ (natVecCast '' X)).sum_mem hw_nonneg hw_sum hp_mem

/-- For any upper set $X \subseteq \mathbb{N}^n$, the convex hull $\mathrm{conv}(X)$ is closed
under addition of the nonnegative orthant $\mathbb{R}^n_+$. -/
theorem convexHull_natVecCast_add_nonneg_eq {n : ℕ} {X : Set (Fin n → ℕ)} (hX : IsUpperSet X) :
    convexHull ℝ (natVecCast '' X) + {r : Fin n → ℝ | 0 ≤ r} = convexHull ℝ (natVecCast '' X) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, r, hr, rfl⟩
    let T : Set (Fin n → ℝ) := {y | y + r ∈ convexHull ℝ (natVecCast '' X)}
    have hTconv : Convex ℝ T := by
      intro y₁ hy₁ y₂ hy₂ a b ha hb hab
      change (a • y₁ + b • y₂) + r ∈ convexHull ℝ (natVecCast '' X)
      have heq : (a • y₁ + b • y₂) + r = a • (y₁ + r) + b • (y₂ + r) := by
        rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
      rw [heq]
      exact (convex_convexHull ℝ (natVecCast '' X)) hy₁ hy₂ ha hb hab
    refine convexHull_min ?_ hTconv hx
    rintro _ ⟨z, hz, rfl⟩
    exact natVecCast_add_nonneg_mem_convexHull hX hz hr
  · exact fun x hx ↦ ⟨x, hx, 0, Set.mem_ofPred_eq.mpr le_rfl, add_zero x⟩

/-- Every upper set $X \subseteq \mathbb{N}^n$ has a finite subset $F \subseteq X$ such that
$\mathrm{conv}(X) = \mathrm{conv}(F) + \mathbb{R}^n_+$. -/
theorem exists_finset_convexHull_add_nonneg_of_isUpperSet {n : ℕ} {X : Set (Fin n → ℕ)}
    (hX : IsUpperSet X) :
    ∃ F : Finset (Fin n → ℕ), (F : Set (Fin n → ℕ)) ⊆ X ∧
      convexHull ℝ (natVecCast '' X) =
        convexHull ℝ (natVecCast '' (F : Set (Fin n → ℕ))) + {r : Fin n → ℝ | 0 ≤ r} := by
  classical
  obtain ⟨X', hX'sub, hX'fin, hX'min⟩ := dickson_exists_finite_min_basis X
  let F : Finset (Fin n → ℕ) := hX'fin.toFinset
  have hFcoe : (F : Set (Fin n → ℕ)) = X' := hX'fin.coe_toFinset
  refine ⟨F, hFcoe ▸ hX'sub, Set.Subset.antisymm ?_ ?_⟩
  · refine convexHull_min ?_ ((convex_convexHull ℝ _).add convex_nonnegOrthant)
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨z', hz', hz'z⟩ := hX'min z hz
    exact ⟨natVecCast z', subset_convexHull ℝ _ ⟨z', hFcoe ▸ hz', rfl⟩,
      natVecCast z - natVecCast z', sub_nonneg.mpr (natVecCast_mono hz'z), add_sub_cancel _ _⟩
  · exact (Set.add_subset_add_right (convexHull_mono (Set.image_mono (hFcoe ▸ hX'sub)))).trans_eq
      (convexHull_natVecCast_add_nonneg_eq hX)

private lemma pointedCone_hull_stdBasis_eq_nonnegOrthant (n : ℕ) :
    (PointedCone.hull ℝ
      (((Finset.univ : Finset (Fin n)).image fun j : Fin n ↦ Pi.single j (1 : ℝ)) :
        Set (Fin n → ℝ)) : Set (Fin n → ℝ)) = {r : Fin n → ℝ | 0 ≤ r} := by
  classical
  let R : Finset (Fin n → ℝ) := Finset.univ.image fun j : Fin n ↦ Pi.single j (1 : ℝ)
  apply Set.Subset.antisymm
  · intro r hr
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
    · intro x hx k
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨j, _, rfl⟩
      simp [Pi.single_apply, apply_ite]
    · exact Set.mem_ofPred_eq.mpr le_rfl
    · exact fun _ _ _ _ hx hy k ↦ add_nonneg (hx k) (hy k)
    · exact fun c _ _ hx k ↦ mul_nonneg c.2 (hx k)
  · intro r hr
    rw [pi_eq_sum_univ' r]
    refine Submodule.sum_mem _ fun j _ ↦ PointedCone.smul_mem _ (hr j) ?_
    exact PointedCone.subset_hull
      (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))

/-- For any upper set $X \subseteq \mathbb{N}^n$, the convex hull $\mathrm{conv}(X)$ is a covering
polyhedron in $\mathbb{R}^n$. -/
theorem isCoveringPolyhedron_convexHull_natVecCast_of_isUpperSet {n : ℕ} {X : Set (Fin n → ℕ)}
    (hX : IsUpperSet X) :
    IsCoveringPolyhedron (convexHull ℝ (natVecCast '' X)) := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · simpa using (isCoveringPolyhedron_empty (n := n))
  · obtain ⟨F, _, hFeq⟩ := exists_finset_convexHull_add_nonneg_of_isUpperSet hX
    let V : Finset (Fin n → ℝ) := F.image natVecCast
    let R : Finset (Fin n → ℝ) := Finset.univ.image fun j : Fin n ↦ Pi.single j (1 : ℝ)
    have hVcoe : (V : Set (Fin n → ℝ)) = natVecCast '' (F : Set (Fin n → ℕ)) := by simp [V]
    have hVrat : (V : Set (Fin n → ℝ)) ⊆ ratPoints (Fin n) := by
      rw [hVcoe]
      rintro _ ⟨z, _, rfl⟩
      exact intPoints_subset_ratPoints (Fin n) (natVecCast_mem_intPoints z)
    have hRrat : (R : Set (Fin n → ℝ)) ⊆ ratPoints (Fin n) := by
      intro v hv
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨j, _, rfl⟩
      have hsingle : Pi.single j (1 : ℝ) = natVecCast (Pi.single j 1) := by
        ext k; simp [Pi.single_apply, apply_ite]
      rw [hsingle]
      exact intPoints_subset_ratPoints (Fin n) (natVecCast_mem_intPoints _)
    have hratPoly :
        TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (Fin n))
          (convexHull ℝ (natVecCast '' X)) := by
      rw [hFeq, ← hVcoe, ← pointedCone_hull_stdBasis_eq_nonnegOrthant n]
      exact isRationalPolyhedron_convexHull_add_cone hVrat hRrat
    obtain ⟨k, A, b, hAb⟩ := isRationalPolyhedron_iff_exists_rat_matrix.mp hratPoly
    let Aℝ : Matrix (Fin k) (Fin n) ℝ := A.map (Rat.cast : ℚ → ℝ)
    let bℝ : Fin k → ℝ := fun i ↦ (b i : ℝ)
    have hP_half : convexHull ℝ (natVecCast '' X) = Aℝ.halfspacePolyhedron bℝ := hAb
    have hPne : (Aℝ.halfspacePolyhedron bℝ).Nonempty := by
      rw [← hP_half]
      obtain ⟨z₀, hz₀⟩ := hXne
      exact ⟨natVecCast z₀, subset_convexHull ℝ _ ⟨z₀, hz₀, rfl⟩⟩
    have hrec_nonneg :
        ∀ r : Fin n → ℝ, 0 ≤ r → r ∈ Set.recessionCone ℝ (Aℝ.halfspacePolyhedron bℝ) := by
      intro r hr; rw [Set.mem_recessionCone]; intro x hx t ht
      rw [← hP_half] at hx ⊢
      rw [← convexHull_natVecCast_add_nonneg_eq hX]
      exact ⟨x, hx, t • r, fun j ↦ mul_nonneg ht (hr j), rfl⟩
    have hA_nonpos : ∀ i j, Aℝ i j ≤ 0 := fun i j ↦ by
      have hej : Pi.single j (1 : ℝ) ∈ Aℝ.halfspacePolyhedron 0 := by
        rw [← Matrix.recessionCone_halfspacePolyhedron hPne]
        exact hrec_nonneg (Pi.single j (1 : ℝ)) fun k ↦ by simp [Pi.single_apply, apply_ite]
      simpa [Matrix.mulVec_single] using (hej i : (Aℝ *ᵥ Pi.single j (1 : ℝ)) i ≤ 0)
    have hP_nonneg : convexHull ℝ (natVecCast '' X) ⊆ {x : Fin n → ℝ | 0 ≤ x} :=
      convexHull_min (fun _ ⟨z, _, h⟩ ↦ h ▸ natVecCast_nonneg z) convex_nonnegOrthant
    let M : Matrix (Fin k) (Fin n) ℝ := -Aℝ
    let d : Fin k → ℝ := fun i ↦ max (-bℝ i) 0
    refine ⟨k, M, d, fun i j ↦ neg_nonneg.mpr (hA_nonpos i j), fun i ↦ le_max_right _ _, ?_⟩
    ext x
    constructor
    · intro hx
      have hxnn : 0 ≤ x := hP_nonneg hx
      have hxA : Aℝ *ᵥ x ≤ bℝ := by rwa [hP_half, Matrix.mem_halfspacePolyhedron_iff] at hx
      refine ⟨hxnn, fun i ↦ max_le ?_ ?_⟩
      · rw [Matrix.neg_mulVec, Pi.neg_apply]; exact neg_le_neg (hxA i)
      · simp only [M, Matrix.mulVec, dotProduct, Matrix.neg_apply]
        exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (neg_nonneg.mpr (hA_nonpos i j)) (hxnn j)
    · rintro ⟨_, hdx⟩
      rw [hP_half, Matrix.mem_halfspacePolyhedron_iff]
      intro i
      have hi : -bℝ i ≤ (M *ᵥ x) i := (le_max_left (-bℝ i) 0).trans (hdx i)
      simp only [M, Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff] at hi
      exact hi

/-- **Integer hull of a covering set**: for any covering set $C \subseteq \mathbb{R}^n_+$, its
integer hull $\mathrm{conv}(C \cap \mathbb{Z}^n)$ is a covering polyhedron. -/
theorem isCoveringPolyhedron_integerHull_of_isCoveringSet {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC : IsCoveringSet C) : IsCoveringPolyhedron (integerHull C) := by
  let X : Set (Fin n → ℕ) := {z | natVecCast z ∈ C}
  have hX : IsUpperSet X := fun _ _ hle hz₁ ↦ hC.upward_closed hz₁ (natVecCast_mono hle)
  have hpts : C ∩ intPoints (Fin n) = natVecCast '' X := by
    ext x
    constructor
    · rintro ⟨hxC, hxint⟩
      obtain ⟨z, rfl⟩ := mem_intPoints_and_nonneg_iff.mp ⟨hxint, hC.subset_nonneg hxC⟩
      exact ⟨z, hxC, rfl⟩
    · rintro ⟨z, hzC, rfl⟩
      exact ⟨hzC, natVecCast_mem_intPoints z⟩
  rw [integerHull_def, hpts]
  exact isCoveringPolyhedron_convexHull_natVecCast_of_isUpperSet hX

/-- **Integer hull of a covering polyhedron**: for any covering polyhedron
$C \subseteq \mathbb{R}^n_+$, its integer hull $\mathrm{conv}(C \cap \mathbb{Z}^n)$ is also a
covering polyhedron. -/
theorem isCoveringPolyhedron_integerHull_of_isCoveringPolyhedron {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC : IsCoveringPolyhedron C) : IsCoveringPolyhedron (integerHull C) :=
  isCoveringPolyhedron_integerHull_of_isCoveringSet hC.isCoveringSet

end IntegerHullCovering

/-! ### Descending-chain Carathéodory limits and arbitrary intersections -/

section ChainLimitAndIntersections

private lemma exists_fin_convex_comb_natVecCast {n : ℕ} {X : Set (Fin n → ℕ)} {x : Fin n → ℝ}
    (hx : x ∈ convexHull ℝ (natVecCast '' X)) :
    ∃ (w : Fin (n + 1) → ℝ) (y : Fin (n + 1) → (Fin n → ℕ)),
      (∀ j, w j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∑ j, w j = 1) ∧
      (∀ j, y j ∈ X) ∧
      (∑ j, w j • natVecCast (y j) = x) := by
  classical
  obtain ⟨ι, hfin, z, w₀, hrange, hind, hw₀pos, hw₀sum, hcomb⟩ :=
    eq_pos_convex_span_of_mem_convexHull hx
  let _ := hfin
  have hcard_le : Fintype.card ι ≤ n + 1 :=
    (AffineIndependent.card_le_finrank_succ hind).trans
      (Nat.add_le_add_right ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)) 1)
  have hne : Nonempty ι := by
    by_contra h; rw [not_nonempty_iff] at h; simp [Finset.sum_eq_zero] at hw₀sum
  let i₀ : ι := Classical.arbitrary ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  choose u huX huz using fun i : ι ↦ hrange (Set.mem_range_self i)
  let w : Fin (n + 1) → ℝ := fun j ↦
    if h : j.1 < Fintype.card ι then w₀ (e.symm ⟨j.1, h⟩) else 0
  let y : Fin (n + 1) → (Fin n → ℕ) := fun j ↦
    if h : j.1 < Fintype.card ι then u (e.symm ⟨j.1, h⟩) else u i₀
  have hw₀_le_one (i : ι) : w₀ i ≤ 1 :=
    hw₀sum ▸ Finset.single_le_sum (fun i' _ ↦ (hw₀pos i').le) (Finset.mem_univ i)
  have hsum_cast {α : Type} [AddCommMonoid α] (g : ι → α) :
      (∑ j : Fin (n + 1), if h : j.1 < Fintype.card ι then g (e.symm ⟨j.1, h⟩) else 0) =
        ∑ i : ι, g i := by
    rw [← Equiv.sum_comp e.symm g]
    let emb : Fin (Fintype.card ι) ↪ Fin (n + 1) := Fin.castLEEmb hcard_le
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
    · rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [emb, k.2]
    · intro j _ hj
      have hnot : ¬ j.1 < Fintype.card ι := fun hlt ↦
        hj (Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [hnot]
  refine ⟨w, y, fun j ↦ ?_, by simpa [w] using (hsum_cast w₀).trans hw₀sum, fun j ↦ ?_, ?_⟩
  · dsimp only [w]; split_ifs
    · exact ⟨(hw₀pos _).le, hw₀_le_one _⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · dsimp only [y]; split_ifs
    · exact huX _
    · exact huX i₀
  · have hterm (j : Fin (n + 1)) : w j • natVecCast (y j) =
        if h : j.1 < Fintype.card ι then w₀ (e.symm ⟨j.1, h⟩) • z (e.symm ⟨j.1, h⟩) else 0 := by
      dsimp only [w, y]; split_ifs
      · rw [huz _]
      · simp
    simp_rw [hterm]
    exact (hsum_cast fun i ↦ w₀ i • z i).trans hcomb

private lemma exists_strictMono_const_of_infinite_fiber {α : Type*} [Finite α]
    (code : ℕ → α) : ∃ (g₀ : α) (ψ : ℕ → ℕ), StrictMono ψ ∧ ∀ t, code (ψ t) = g₀ := by
  classical
  obtain ⟨g₀, hg₀inf⟩ := Finite.exists_infinite_fiber code
  have hstep (k : ℕ) : ∃ r > k, code r = g₀ := by
    obtain ⟨r, hr, hgt⟩ := (Set.infinite_coe_iff.mp hg₀inf).exists_gt k
    exact ⟨r, hgt, hr⟩
  let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0)) fun _ prev ↦ Classical.choose (hstep prev)
  have hψgt (t : ℕ) : ψ t < ψ (t + 1) := (Classical.choose_spec (hstep (ψ t))).1
  have hψeq (t : ℕ) : code (ψ t) = g₀ := by
    cases t with
    | zero => exact (Classical.choose_spec (hstep 0)).2
    | succ t => exact (Classical.choose_spec (hstep (ψ t))).2
  exact ⟨g₀, ψ, strictMono_nat_of_lt_succ hψgt, hψeq⟩

/-- **Descending-chain Carathéodory limit**: for any antitone sequence of upper sets
$X_0 \supseteq X_1 \supseteq \cdots$ in $\mathbb{N}^n$, the intersection of their convex hulls
equals the convex hull of their intersection. -/
theorem iInter_convexHull_natVecCast_of_antitone_isUpperSet {n : ℕ}
    {X : ℕ → Set (Fin n → ℕ)} (hanti : Antitone X) (hupper : ∀ m, IsUpperSet (X m)) :
    (⋂ m, convexHull ℝ (natVecCast '' X m)) = convexHull ℝ (natVecCast '' (⋂ m, X m)) := by
  classical
  apply Set.Subset.antisymm
  · intro x hx
    choose w y hwIcc hwsum hyX hcomb using fun m : ℕ ↦
      exists_fin_convex_comb_natVecCast (Set.mem_iInter.mp hx m)
    obtain ⟨w₀, hw₀K, φ, hφmono, hφtend⟩ :=
      (isCompact_univ_pi fun _ : Fin (n + 1) ↦ isCompact_Icc).tendsto_subseq
        (fun m j _ ↦ hwIcc m j)
    have hw₀nn : ∀ j, 0 ≤ w₀ j := fun j ↦ (hw₀K j (Set.mem_univ j)).1
    have hw₀sum : ∑ j : Fin (n + 1), w₀ j = 1 := by
      let ℓ : (Fin (n + 1) → ℝ) →L[ℝ] ℝ := ∑ j : Fin (n + 1), ContinuousLinearMap.proj j
      have hℓ : (fun v : Fin (n + 1) → ℝ ↦ ∑ j, v j) = ℓ := by ext v; simp [ℓ]
      have h1 : Filter.Tendsto (fun r ↦ ∑ j, w (φ r) j) Filter.atTop (𝓝 (∑ j, w₀ j)) :=
        ((hℓ ▸ ℓ.continuous).tendsto w₀).comp hφtend
      rw [show (fun r ↦ ∑ j, w (φ r) j) = fun _ ↦ (1 : ℝ) from funext fun r ↦ hwsum (φ r)] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    let J : Finset (Fin (n + 1)) := Finset.univ.filter fun j ↦ 0 < w₀ j
    have hJsum : ∑ j ∈ J, w₀ j = 1 := by
      rw [← hw₀sum]
      refine Finset.sum_subset (Finset.subset_univ J) fun j _ hj ↦
        le_antisymm (by simpa [J] using hj) (hw₀nn j)
    have hev : ∀ j : J, ∃ Rj : ℕ, ∀ r ≥ Rj, w₀ j.1 / 2 ≤ w (φ r) j.1 := fun j ↦ by
      have hpos : 0 < w₀ j.1 := (Finset.mem_filter.mp j.2).2
      have hcoord : Filter.Tendsto (fun r ↦ w (φ r) j.1) Filter.atTop (𝓝 (w₀ j.1)) :=
        ((continuous_apply j.1).tendsto w₀).comp hφtend
      exact Filter.eventually_atTop.mp (hcoord.eventually (eventually_ge_nhds (by linarith)))
    choose Rj hRj using hev
    let R : ℕ := J.attach.sup Rj
    have hR (r : ℕ) (hr : R ≤ r) (j : J) : w₀ j.1 / 2 ≤ w (φ r) j.1 :=
      hRj j r ((Finset.le_sup (f := Rj) (Finset.mem_attach J j)).trans hr)
    let B : ℕ := Finset.univ.sup fun j : Fin (n + 1) ↦
      Finset.univ.sup fun c : Fin n ↦ if 0 < w₀ j then ⌈2 * x c / w₀ j⌉₊ else 0
    have hbound (r : ℕ) (j : J) (c : Fin n) : y (φ (r + R)) j.1 c ≤ B := by
      have hjpos : 0 < w₀ j.1 := (Finset.mem_filter.mp j.2).2
      have hwr : w₀ j.1 / 2 ≤ w (φ (r + R)) j.1 := hR (r + R) (Nat.le_add_left R r) j
      have hterm_le : w (φ (r + R)) j.1 * (y (φ (r + R)) j.1 c : ℝ) ≤ x c := by
        have hcx := congr_fun (hcomb (φ (r + R))) c
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, natVecCast_apply] at hcx
        rw [← hcx]
        exact Finset.single_le_sum (f := fun j' ↦ w (φ (r + R)) j' * (y (φ (r + R)) j' c : ℝ))
          (fun j' _ ↦ mul_nonneg (hwIcc (φ (r + R)) j').1 (Nat.cast_nonneg _)) (Finset.mem_univ j.1)
      have hhalf_le : (w₀ j.1 / 2) * (y (φ (r + R)) j.1 c : ℝ) ≤ x c :=
        (mul_le_mul_of_nonneg_right hwr (Nat.cast_nonneg _)).trans hterm_le
      have hy_le_real : (y (φ (r + R)) j.1 c : ℝ) ≤ 2 * x c / w₀ j.1 := by
        rw [le_div_iff₀ hjpos]; linarith
      have hy_le_ceil : y (φ (r + R)) j.1 c ≤ ⌈2 * x c / w₀ j.1⌉₊ :=
        Nat.le_of_lt_succ (by
          have := hy_le_real.trans (Nat.le_ceil (2 * x c / w₀ j.1))
          exact_mod_cast lt_of_le_of_lt this (lt_add_one _))
      refine hy_le_ceil.trans (le_trans ?_ (Finset.le_sup (f := fun j' : Fin (n + 1) ↦
        Finset.univ.sup fun c' : Fin n ↦ if 0 < w₀ j' then ⌈2 * x c' / w₀ j'⌉₊ else 0)
        (Finset.mem_univ j.1)))
      simpa [hjpos] using Finset.le_sup (f := fun c' : Fin n ↦
        if 0 < w₀ j.1 then ⌈2 * x c' / w₀ j.1⌉₊ else 0) (Finset.mem_univ c)
    let code : ℕ → (J → Fin n → Fin (B + 1)) :=
      fun r j c ↦ ⟨y (φ (r + R)) j.1 c, Nat.lt_succ_of_le (hbound r j c)⟩
    obtain ⟨g₀, ψ, hψmono, hψeq⟩ := exists_strictMono_const_of_infinite_fiber code
    let σ : ℕ → ℕ := fun t ↦ φ (ψ t + R)
    have hσmono : StrictMono σ := fun _ _ hab ↦ hφmono (Nat.add_lt_add_right (hψmono hab) R)
    let y₀ : Fin (n + 1) → (Fin n → ℕ) := fun j ↦
      if h : j ∈ J then fun c ↦ (g₀ ⟨j, h⟩ c).1 else 0
    have hy₀_eq (t : ℕ) {j : Fin (n + 1)} (hj : j ∈ J) : y (σ t) j = y₀ j := by
      ext c
      have htc := congr_arg (fun f : J → Fin n → Fin (B + 1) ↦ (f ⟨j, hj⟩ c).1) (hψeq t)
      simpa [code, σ, y₀, hj] using htc
    have hy₀_mem {j : Fin (n + 1)} (hj : j ∈ J) : y₀ j ∈ ⋂ m, X m :=
      Set.mem_iInter.mpr fun m ↦ hy₀_eq m hj ▸ hanti (hσmono.id_le m) (hyX (σ m) j)
    let x₀ : Fin n → ℝ := ∑ j ∈ J, w₀ j • natVecCast (y₀ j)
    have hx₀_mem : x₀ ∈ convexHull ℝ (natVecCast '' (⋂ m, X m)) :=
      (convex_convexHull ℝ _).sum_mem (fun j _ ↦ hw₀nn j) hJsum fun j hj ↦
        subset_convexHull ℝ _ ⟨y₀ j, hy₀_mem hj, rfl⟩
    have hx₀_le : x₀ ≤ x := by
      intro c
      have hlim : Filter.Tendsto (fun t ↦ ∑ j ∈ J, w (σ t) j * (y₀ j c : ℝ))
          Filter.atTop (𝓝 (x₀ c)) := by
        have hshift : StrictMono (fun t ↦ ψ t + R) :=
          fun _ _ hab ↦ Nat.add_lt_add_right (hψmono hab) R
        have hsub : Filter.Tendsto (fun t ↦ w (σ t)) Filter.atTop (𝓝 w₀) :=
          hφtend.comp hshift.tendsto_atTop
        let ℓ : (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
          ∑ j ∈ J, (y₀ j c : ℝ) • ContinuousLinearMap.proj j
        have hℓ : (fun v : Fin (n + 1) → ℝ ↦ ∑ j ∈ J, v j * (y₀ j c : ℝ)) = ℓ := by
          ext v; simp [ℓ, mul_comm]
        have hcont : Continuous (fun v : Fin (n + 1) → ℝ ↦ ∑ j ∈ J, v j * (y₀ j c : ℝ)) :=
          hℓ ▸ ℓ.continuous
        have hcomp := (hcont.tendsto w₀).comp hsub
        simpa only [Function.comp_def, x₀, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          natVecCast_apply] using hcomp
      refine le_of_tendsto hlim (Filter.Eventually.of_forall fun t ↦ ?_)
      have hcx := congr_fun (hcomb (σ t)) c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, natVecCast_apply] at hcx
      rw [← hcx]
      calc
        ∑ j ∈ J, w (σ t) j * (y₀ j c : ℝ) = ∑ j ∈ J, w (σ t) j * (y (σ t) j c : ℝ) :=
          Finset.sum_congr rfl fun j hj ↦ by rw [hy₀_eq t hj]
        _ ≤ ∑ j : Fin (n + 1), w (σ t) j * (y (σ t) j c : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun j ↦ mul_nonneg (hwIcc (σ t) j).1 (Nat.cast_nonneg _)
    rw [← convexHull_natVecCast_add_nonneg_eq (isUpperSet_iInter hupper)]
    exact ⟨x₀, hx₀_mem, x - x₀, sub_nonneg.mpr hx₀_le, add_sub_cancel x₀ x⟩
  · exact Set.subset_iInter fun m ↦ convexHull_mono (Set.image_mono (Set.iInter_subset X m))

private lemma exists_monotone_seq_iUnion_eq_of_isChain_countable {α : Type*} [Countable α]
    {𝒞 : Set (Set α)} (hchain : IsChain (· ⊆ ·) 𝒞) (hne : 𝒞.Nonempty) :
    ∃ Q : ℕ → Set α, (∀ k, Q k ∈ 𝒞) ∧ Monotone Q ∧ (⋃ k, Q k) = ⋃₀ 𝒞 := by
  classical
  let U : Set α := ⋃₀ 𝒞
  rcases U.eq_empty_or_nonempty with hUempty | hUne
  · obtain ⟨P₀, hP₀⟩ := hne
    have hP₀empty : P₀ = ∅ := Set.eq_empty_of_subset (Set.subset_sUnion_of_mem hP₀) hUempty
    exact ⟨fun _ ↦ P₀, fun _ ↦ hP₀, monotone_const, by simp [U, hUempty, hP₀empty]⟩
  · obtain ⟨u, hu⟩ := (Set.to_countable U).exists_eq_range hUne
    choose P hP𝒞 huP using fun k : ℕ ↦
      Set.mem_sUnion.mp (show u k ∈ U from hu.symm ▸ Set.mem_range_self k)
    let Q : ℕ → Set α := Nat.rec (P 0) fun k q ↦ if q ⊆ P (k + 1) then P (k + 1) else q
    have hQ𝒞 : ∀ k, Q k ∈ 𝒞 := fun k ↦ by
      induction k with
      | zero => exact hP𝒞 0
      | succ k ih => dsimp only [Q]; split_ifs <;> [exact hP𝒞 (k + 1); exact ih]
    have hQstep : ∀ k, Q k ⊆ Q (k + 1) := fun k ↦ by
      dsimp only [Q]; split_ifs with h <;> [exact h; exact Set.Subset.rfl]
    have hPQ : ∀ k, P k ⊆ Q k := fun k ↦ by
      cases k with
      | zero => exact Set.Subset.rfl
      | succ k =>
        dsimp only [Q]; split_ifs with h
        · exact Set.Subset.rfl
        · exact (hchain.total (hQ𝒞 k) (hP𝒞 (k + 1))).resolve_left h
    refine ⟨Q, hQ𝒞, monotone_nat_of_le_succ hQstep, Set.Subset.antisymm
      (Set.iUnion_subset fun k ↦ Set.subset_sUnion_of_mem (hQ𝒞 k)) fun a ha ↦ ?_⟩
    rcases (show a ∈ Set.range u from hu ▸ ha) with ⟨k, rfl⟩
    exact Set.mem_iUnion.mpr ⟨k, hPQ k (huP k)⟩

/-- **Arbitrary intersection of integer covering hulls**: for any nonempty family $\mathcal{F}$ of
upper sets in $\mathbb{N}^n$, the intersection $\bigcap_{X \in \mathcal{F}} \mathrm{conv}(X)$ is
a covering polyhedron in $\mathbb{R}^n$. -/
theorem isCoveringPolyhedron_sInter_convexHull_of_isUpperSet {n : ℕ}
    {ℱ : Set (Set (Fin n → ℕ))} (hne : ℱ.Nonempty) (hupper : ∀ X ∈ ℱ, IsUpperSet X) :
    IsCoveringPolyhedron (⋂ X ∈ ℱ, convexHull ℝ (natVecCast '' X)) := by
  let S : Set (Fin n → ℝ) := ⋂ X ∈ ℱ, convexHull ℝ (natVecCast '' X)
  let ℒ : Set (Set (Fin n → ℕ)) := {P | IsLowerSet P ∧ S ⊆ convexHull ℝ (natVecCast '' Pᶜ)}
  have hchain_ub : ∀ 𝒞 ⊆ ℒ, IsChain (· ⊆ ·) 𝒞 → 𝒞.Nonempty →
      ∃ ub ∈ ℒ, ∀ P ∈ 𝒞, P ⊆ ub := by
    intro 𝒞 h𝒞sub hchain h𝒞ne
    obtain ⟨Q, hQ𝒞, hQmono, hQeq⟩ :=
      exists_monotone_seq_iUnion_eq_of_isChain_countable hchain h𝒞ne
    refine ⟨⋃₀ 𝒞, ⟨isLowerSet_sUnion fun P hP ↦ (h𝒞sub hP).1, ?_⟩,
      fun P hP ↦ Set.subset_sUnion_of_mem hP⟩
    rw [show (⋃₀ 𝒞)ᶜ = ⋂ k, (Q k)ᶜ by rw [← hQeq, Set.compl_iUnion],
      ← iInter_convexHull_natVecCast_of_antitone_isUpperSet
        (fun _ _ hab ↦ Set.compl_subset_compl.mpr (hQmono hab))
        (fun k ↦ (h𝒞sub (hQ𝒞 k)).1.compl)]
    exact Set.subset_iInter fun k ↦ (h𝒞sub (hQ𝒞 k)).2
  let ℳ : Set (Set (Fin n → ℕ)) := {M | Maximal (· ∈ ℒ) M}
  have hex_max : ∀ X ∈ ℱ, ∃ M ∈ ℳ, Xᶜ ⊆ M := fun X hX ↦ by
    have hXc : Xᶜ ∈ ℒ :=
      ⟨(hupper X hX).compl, by rw [compl_compl]; exact Set.biInter_subset_of_mem hX⟩
    obtain ⟨M, hsub, hmax⟩ := zorn_subset_nonempty ℒ hchain_ub Xᶜ hXc
    exact ⟨M, hmax, hsub⟩
  have hℳne : ℳ.Nonempty := by
    obtain ⟨X₀, hX₀⟩ := hne
    obtain ⟨M₀, hM₀, _⟩ := hex_max X₀ hX₀
    exact ⟨M₀, hM₀⟩
  have hℳanti : IsAntichain (· ⊆ ·) ℳ := fun _ hM₁ _ hM₂ hneM hsub ↦
    hneM (Set.Subset.antisymm hsub (hM₁.2 hM₂.1 hsub))
  have hℳfin : ℳ.Finite := by
    let B : Set {P : Set (Fin n → ℕ) // IsLowerSet P} := Subtype.val ⁻¹' ℳ
    have hBanti : IsAntichain (· ≤ ·) B := fun _ ha _ hb hneB hle ↦
      hℳanti ha hb (fun hval ↦ hneB (Subtype.ext hval)) hle
    have himg : Subtype.val '' B = ℳ :=
      Set.ext fun M ↦ ⟨fun ⟨_, hp, h⟩ ↦ h ▸ hp, fun hM ↦ ⟨⟨M, hM.1.1⟩, hM, rfl⟩⟩
    rw [← himg]
    exact (WellQuasiOrderedLE.finite_of_isAntichain hBanti).image Subtype.val
  have hSeq : S = ⋂ M : ℳ, convexHull ℝ (natVecCast '' M.1ᶜ) := by
    apply Set.Subset.antisymm (Set.subset_iInter fun M ↦ M.2.1.2)
    intro x hx
    refine Set.mem_iInter₂.mpr fun X hX ↦ ?_
    obtain ⟨M, hM, hsub⟩ := hex_max X hX
    have hMsub : Mᶜ ⊆ X := compl_compl X ▸ Set.compl_subset_compl.mpr hsub
    exact convexHull_mono (Set.image_mono hMsub) (Set.mem_iInter.mp hx ⟨M, hM⟩)
  let _ : Finite ℳ := hℳfin.to_subtype
  rw [show (⋂ X ∈ ℱ, convexHull ℝ (natVecCast '' X)) = S from rfl, hSeq]
  exact isCoveringPolyhedron_iInter_finite hℳne.to_subtype fun M ↦
    isCoveringPolyhedron_convexHull_natVecCast_of_isUpperSet M.2.1.1.compl

end ChainLimitAndIntersections

end Papers.arxiv_1911_12943
