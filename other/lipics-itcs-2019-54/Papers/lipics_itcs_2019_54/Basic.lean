module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nati Linial, Toniann Pitassi, and Adi
   Shraibman, "On the Communication Complexity of High-Dimensional Permutations",
   lipics-itcs-2019-54, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2019.54. Original paper
   copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.NOF.Discrepancy
public import CslibFrontier.Computability.Communication.NOF.Protocol
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Log

import CslibFrontier.Computability.Communication.NOF.Leaf
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Basics of High-Dimensional Permutations and NOF Communication Complexity

This module formalizes Section 2 of Linial, Pitassi, and Shraibman,
*On the Communication Complexity of High-Dimensional Permutations* (ITCS 2019),
building directly on `Cslib.Communication.NOF` from `CslibFrontier`.

## Main definitions

* `Papers.lipics_itcs_2019_54.Line`: an axis-aligned line in a product space (Definition 2).
* `Papers.lipics_itcs_2019_54.IsGraphFunction`, `Papers.lipics_itcs_2019_54.graphMap`:
  graph functions and their associated maps (Definition 3).
* `Papers.lipics_itcs_2019_54.alpha`, `Papers.lipics_itcs_2019_54.chi`: maximum size
  `α_k(f)` of a 1-monochromatic cylinder intersection and minimum cover number `χ_k(f)`
  (Definition 4).
* `Papers.lipics_itcs_2019_54.OneWayProtocol`,
  `Papers.lipics_itcs_2019_54.oneWayEcomplexityFun`: one-way NOF protocols and complexity
  `D_k^1(f)`.
* `Papers.lipics_itcs_2019_54.HasStar`, `Papers.lipics_itcs_2019_54.IsStarFree`:
  stars and star-free sets (Definition 7).
* `Papers.lipics_itcs_2019_54.IsPermutation`, `Papers.lipics_itcs_2019_54.IsLinjection`,
  `Papers.lipics_itcs_2019_54.NOFDomain`: high-dimensional permutations and linjections
  (Definitions 9 and 12).
* `Papers.lipics_itcs_2019_54.groupProdFunc`, `Papers.lipics_itcs_2019_54.groupSumFunc`:
  the group-product / group-sum permutation functions `f_{k,T}^G` (Example 11).
* `Papers.lipics_itcs_2019_54.alphaMax`, `Papers.lipics_itcs_2019_54.chiMin`:
  extremal parameters `α_k(n, N)` and `χ_k(n, N)` over all linjections (Definition 13).

## Main results

* `Papers.lipics_itcs_2019_54.isCylinderIntersection_iff_isStarFree`: Lemma 8
  (1-monochromatic cylinder intersections for graph functions are precisely star-free sets).
* `Papers.lipics_itcs_2019_54.theorem5_lower`, `Papers.lipics_itcs_2019_54.theorem5_upper`,
  `Papers.lipics_itcs_2019_54.theorem5_real`: Theorem 5
  (`log₂ χ_k(f) ≤ D_k(f) ≤ ⌈log₂ χ_k(f)⌉ + k - 1`).
* `Papers.lipics_itcs_2019_54.corollary6`: Corollary 6
  (`D_k(f) ≤ D_k^1(f) ≤ D_k(f) + k`).
* `Papers.lipics_itcs_2019_54.isPermutation_groupProdFunc`,
  `Papers.lipics_itcs_2019_54.isPermutation_groupSumFunc`: Example 11.
* `Papers.lipics_itcs_2019_54.chiMin_mul_alphaMax_ge`: `χ_k(n, N) * α_k(n, N) ≥ n ^ (k - 1)`.
-/

public section

namespace Papers.lipics_itcs_2019_54

open Cslib.Communication

/-! ### Auxiliary bitstring encoding of `Fin m` -/

/-- Binary encoding of `j : Fin m` into `Nat.clog 2 m` bits. -/
def finToBitString (m : ℕ) (j : Fin m) : Cslib.BitString (Nat.clog 2 m) :=
  fun i => j.val.testBit i.val

/-- Decoding a bitstring of length `d` to a natural number in binary (LSB first). -/
def bitStringToNat {d : ℕ} (b : Cslib.BitString d) : ℕ :=
  ∑ i : Fin d, if b i then 2 ^ i.val else 0

lemma bitStringToNat_finToBitString {m : ℕ} (j : Fin m) :
    bitStringToNat (finToBitString m j) = j.val := by
  have hlt : j.val < 2 ^ Nat.clog 2 m :=
    lt_of_lt_of_le j.isLt (Nat.le_pow_clog (by decide) m)
  suffices ∀ (d n : ℕ), n < 2 ^ d →
      (∑ i : Fin d, if n.testBit i.val then 2 ^ i.val else 0) = n by
    exact this (Nat.clog 2 m) j.val hlt
  intro d
  induction d with
  | zero =>
    intro n hn
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    omega
  | succ d ih =>
    intro n hn
    rw [Fin.sum_univ_succ]
    have hdiv : n / 2 < 2 ^ d := by
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
    have htail :
        (∑ i : Fin d, if n.testBit i.succ.val then 2 ^ i.succ.val else 0) =
          2 * (∑ i : Fin d, if (n / 2).testBit i.val then 2 ^ i.val else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.val_succ, Nat.testBit_succ, pow_succ']
      split_ifs <;> ring
    rw [htail, ih (n / 2) hdiv, Fin.val_zero, Nat.testBit_zero, pow_zero]
    by_cases hmod : n % 2 = 1
    · simp [hmod]; omega
    · have h0 : n % 2 = 0 := by omega
      simp [h0]; omega

/-- Decoding a bitstring of length `Nat.clog 2 m` back to `Fin m` when `0 < m`. -/
def bitStringToFin {m : ℕ} (hm : 0 < m) (b : Cslib.BitString (Nat.clog 2 m)) : Fin m :=
  if h : bitStringToNat b < m then ⟨bitStringToNat b, h⟩ else ⟨0, hm⟩

lemma bitStringToFin_finToBitString {m : ℕ} (hm : 0 < m) (j : Fin m) :
    bitStringToFin hm (finToBitString m j) = j := by
  ext
  simp [bitStringToFin, bitStringToNat_finToBitString, j.isLt]

/-! ### Definitions 1–4: Lines, Graph Functions, `α`, and `χ` -/

section GeneralSpace

variable {ι : Type*} {X : ι → Type*}

/-- Insert coordinate `b : X i` into a view `a : NOF.View X i` to form a full input vector. -/
@[expose] def insertCoord [DecidableEq ι] (i : ι) (a : NOF.View X i) (b : X i) : ∀ j, X j :=
  fun j => if h : j = i then h ▸ b else a ⟨j, h⟩

@[simp] lemma insertCoord_self [DecidableEq ι] (i : ι) (a : NOF.View X i) (b : X i) :
    insertCoord i a b i = b := by
  simp [insertCoord]

@[simp] lemma view_insertCoord [DecidableEq ι] (i : ι) (a : NOF.View X i) (b : X i) :
    NOF.view i (insertCoord i a b) = a := by
  funext ⟨j, hj⟩
  simp [NOF.view, insertCoord, hj]

@[simp] lemma insertCoord_view_self [DecidableEq ι] (i : ι) (x : ∀ j, X j) :
    insertCoord i (NOF.view i x) (x i) = x := by
  funext j
  by_cases h : j = i
  · subst h; simp [insertCoord]
  · simp [insertCoord, NOF.view, h]

@[simp] lemma update_insertCoord [DecidableEq ι] (i : ι) (a : NOF.View X i) (b c : X i) :
    Function.update (insertCoord i a b) i c = insertCoord i a c := by
  funext j
  by_cases h : j = i
  · subst h; simp [insertCoord]
  · simp [insertCoord, h]

/-- Definition 2: The line `L = (a, i)` in `∀ j, X j` consisting of all vectors `v` whose
coordinates outside `i` agree with `a`. -/
@[expose] def Line (i : ι) (a : NOF.View X i) : Set (∀ j, X j) :=
  {v | NOF.view i v = a}

lemma mem_line_iff (i : ι) (a : NOF.View X i) (v : ∀ j, X j) :
    v ∈ Line i a ↔ NOF.view i v = a :=
  Iff.rfl

lemma update_mem_line [DecidableEq ι] (i : ι) (x : ∀ j, X j) (b : X i) :
    Function.update x i b ∈ Line i (NOF.view i x) :=
  NOF.view_update_self i x b

/-- Definition 3: A Boolean function `f` is a *graph function* with respect to coordinate `i₀`
if every line in direction `i₀` meets `f⁻¹(true)` in a unique point. -/
@[expose] def IsGraphFunction (i₀ : ι) (f : (∀ j, X j) → Bool) : Prop :=
  ∀ a : NOF.View X i₀, ∃! v : ∀ j, X j, v ∈ Line i₀ a ∧ f v = true

/-- The unique `1`-point on the line `(a, i₀)` for a graph function `f`. -/
noncomputable def graphPoint {i₀ : ι} {f : (∀ j, X j) → Bool} (hf : IsGraphFunction i₀ f)
    (a : NOF.View X i₀) : ∀ j, X j :=
  (hf a).choose

lemma graphPoint_mem_line {i₀ : ι} {f : (∀ j, X j) → Bool} (hf : IsGraphFunction i₀ f)
    (a : NOF.View X i₀) : graphPoint hf a ∈ Line i₀ a :=
  (hf a).choose_spec.1.1

lemma graphPoint_eval {i₀ : ι} {f : (∀ j, X j) → Bool} (hf : IsGraphFunction i₀ f)
    (a : NOF.View X i₀) : f (graphPoint hf a) = true :=
  (hf a).choose_spec.1.2

lemma eq_graphPoint {i₀ : ι} {f : (∀ j, X j) → Bool} (hf : IsGraphFunction i₀ f)
    {a : NOF.View X i₀} {v : ∀ j, X j} (hL : v ∈ Line i₀ a) (hv : f v = true) :
    v = graphPoint hf a :=
  (hf a).choose_spec.2 v ⟨hL, hv⟩

/-- The associated map `A(f) : View X i₀ → X i₀` of a graph function `f`. -/
noncomputable def graphMap {i₀ : ι} {f : (∀ j, X j) → Bool} (hf : IsGraphFunction i₀ f)
    (a : NOF.View X i₀) : X i₀ :=
  graphPoint hf a i₀

lemma graphMap_iff [DecidableEq ι] {i₀ : ι} {f : (∀ j, X j) → Bool} (hf : IsGraphFunction i₀ f)
    (a : NOF.View X i₀) (b : X i₀) :
    graphMap hf a = b ↔ f (insertCoord i₀ a b) = true := by
  constructor
  · intro h
    have hv : NOF.view i₀ (graphPoint hf a) = a := graphPoint_mem_line hf a
    have hpt : insertCoord i₀ a b = graphPoint hf a := by
      funext j
      by_cases hj : j = i₀
      · subst hj; simpa [insertCoord, graphMap] using h.symm
      · have := congrFun hv ⟨j, hj⟩
        simpa [insertCoord, hj, NOF.view] using this.symm
    rw [hpt]
    exact graphPoint_eval hf a
  · intro h
    have heq := eq_graphPoint hf (view_insertCoord i₀ a b) h
    have := congrFun heq i₀
    simpa [graphMap] using this.symm

lemma eval_eq_true_iff_graphMap {i₀ : ι} {f : (∀ j, X j) → Bool} (hf : IsGraphFunction i₀ f)
    (x : ∀ j, X j) :
    f x = true ↔ x i₀ = graphMap hf (NOF.view i₀ x) := by
  constructor
  · intro hx
    exact congrFun (eq_graphPoint hf rfl hx) i₀
  · intro hx
    have hpt : x = graphPoint hf (NOF.view i₀ x) := by
      funext j
      by_cases h : j = i₀
      · subst h; exact hx
      · exact (congrFun (graphPoint_mem_line hf (NOF.view i₀ x)) ⟨j, h⟩).symm
    rw [hpt]
    exact graphPoint_eval hf _

/-- A `1`-monochromatic cylinder intersection for `f` is a cylinder intersection contained in
`f⁻¹(true)`. -/
@[expose] def IsOneMonoCylInter [DecidableEq ι] (f : (∀ j, X j) → Bool)
    (C : Set (∀ j, X j)) : Prop :=
  NOF.IsCylinderIntersection C ∧ C ⊆ {x | f x = true}

lemma isCylinderIntersection_empty [DecidableEq ι] [Nonempty ι] :
    NOF.IsCylinderIntersection (∅ : Set (∀ j, X j)) := by
  refine ⟨fun _ => ∅, fun _ _ _ => Iff.rfl, ?_⟩
  ext x
  simp

lemma isCylinderIntersection_singleton [DecidableEq ι] [Nontrivial ι] (x : ∀ j, X j) :
    NOF.IsCylinderIntersection ({x} : Set (∀ j, X j)) := by
  refine ⟨fun i => {y | NOF.view i y = NOF.view i x},
    fun i y a => by simp only [Set.mem_ofPred_eq, NOF.view_update_self], ?_⟩
  ext y
  simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · rintro rfl _; rfl
  · intro hy
    funext j
    obtain ⟨i, hij⟩ := exists_ne j
    exact congrFun (hy i) ⟨j, hij.symm⟩

/-- Definition 4 (`α_k(f)`): the maximum cardinality of a `1`-monochromatic cylinder
intersection contained in `f⁻¹(true)`. -/
noncomputable def alpha [DecidableEq ι] (f : (∀ j, X j) → Bool) : ℕ :=
  sSup {m : ℕ | ∃ C : Finset (∀ j, X j), IsOneMonoCylInter f (C : Set (∀ j, X j)) ∧ C.card = m}

/-- Definition 4 (`χ_k(f)`): the minimum number of `1`-monochromatic cylinder intersections
whose union equals `f⁻¹(true)`. -/
noncomputable def chi [DecidableEq ι] (f : (∀ j, X j) → Bool) : ℕ :=
  sInf {m : ℕ | ∃ C : Fin m → Set (∀ j, X j),
    (∀ j, IsOneMonoCylInter f (C j)) ∧ {x | f x = true} = ⋃ j, C j}

lemma alpha_bddAbove [DecidableEq ι] [Finite ι] [∀ i, Finite (X i)] (f : (∀ j, X j) → Bool) :
    BddAbove {m : ℕ | ∃ C : Finset (∀ j, X j),
      IsOneMonoCylInter f (C : Set (∀ j, X j)) ∧ C.card = m} := by
  have : Fintype (∀ j, X j) := Fintype.ofFinite _
  refine ⟨Fintype.card (∀ j, X j), ?_⟩
  rintro m ⟨C, -, rfl⟩
  exact C.card_le_univ

lemma card_le_alpha [DecidableEq ι] [Finite ι] [∀ i, Finite (X i)]
    {f : (∀ j, X j) → Bool} {C : Finset (∀ j, X j)}
    (hC : IsOneMonoCylInter f (C : Set (∀ j, X j))) :
    C.card ≤ alpha f :=
  le_csSup (alpha_bddAbove f) ⟨C, hC, rfl⟩

lemma exists_card_eq_alpha [DecidableEq ι] [Finite ι] [Nonempty ι] [∀ i, Finite (X i)]
    (f : (∀ j, X j) → Bool) :
    ∃ C : Finset (∀ j, X j), IsOneMonoCylInter f (C : Set (∀ j, X j)) ∧ C.card = alpha f := by
  have hne : {m : ℕ | ∃ C : Finset (∀ j, X j),
      IsOneMonoCylInter f (C : Set (∀ j, X j)) ∧ C.card = m}.Nonempty :=
    ⟨0, ∅, ⟨by simpa using (isCylinderIntersection_empty (X := X)), by simp⟩, rfl⟩
  exact Nat.sSup_mem hne (alpha_bddAbove f)

lemma exists_cover_chi_nonempty [DecidableEq ι] [Finite ι] [Nontrivial ι] [∀ i, Finite (X i)]
    (f : (∀ j, X j) → Bool) :
    {m : ℕ | ∃ C : Fin m → Set (∀ j, X j),
      (∀ j, IsOneMonoCylInter f (C j)) ∧ {x | f x = true} = ⋃ j, C j}.Nonempty := by
  classical
  have : Fintype (∀ j, X j) := Fintype.ofFinite _
  let ones : Finset (∀ j, X j) := Finset.univ.filter (fun x => f x = true)
  let e : Fin ones.card ≃ ones := (Fintype.equivFinOfCardEq (Fintype.card_coe ones)).symm
  refine ⟨ones.card, fun j => {(e j).1}, fun j => ⟨isCylinderIntersection_singleton _, ?_⟩, ?_⟩
  · intro y hy
    simp only [Set.mem_singleton_iff] at hy
    subst hy
    exact (Finset.mem_filter.mp (e j).2).2
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_singleton_iff]
    constructor
    · intro hx
      have hx' : x ∈ ones := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
      exact ⟨e.symm ⟨x, hx'⟩, by simp⟩
    · rintro ⟨j, rfl⟩
      exact (Finset.mem_filter.mp (e j).2).2

lemma chi_le_of_cover [DecidableEq ι] {f : (∀ j, X j) → Bool} {m : ℕ}
    (C : Fin m → Set (∀ j, X j)) (hC : ∀ j, IsOneMonoCylInter f (C j))
    (hcov : {x | f x = true} = ⋃ j, C j) :
    chi f ≤ m :=
  Nat.sInf_le ⟨C, hC, hcov⟩

lemma exists_cover_eq_chi [DecidableEq ι] [Finite ι] [Nontrivial ι] [∀ i, Finite (X i)]
    (f : (∀ j, X j) → Bool) :
    ∃ C : Fin (chi f) → Set (∀ j, X j),
      (∀ j, IsOneMonoCylInter f (C j)) ∧ {x | f x = true} = ⋃ j, C j :=
  Nat.sInf_mem (exists_cover_chi_nonempty f)

lemma chi_pos_of_exists_true [DecidableEq ι] [Finite ι] [Nontrivial ι] [∀ i, Finite (X i)]
    {f : (∀ j, X j) → Bool} (h : ∃ x, f x = true) :
    0 < chi f := by
  obtain ⟨C, -, hcov⟩ := exists_cover_eq_chi f
  obtain ⟨x, hx⟩ := h
  have hx' : x ∈ ⋃ j, C j := hcov ▸ hx
  rw [Set.mem_iUnion] at hx'
  obtain ⟨j, -⟩ := hx'
  exact Nat.pos_of_ne_zero (Fin.pos j).ne'

lemma card_ones_le_chi_mul_alpha [DecidableEq ι] [Fintype ι] [Nontrivial ι] [∀ i, Fintype (X i)]
    (f : (∀ j, X j) → Bool) :
    (Finset.univ.filter (fun x => f x = true)).card ≤ chi f * alpha f := by
  classical
  obtain ⟨C, hC, hcov⟩ := exists_cover_eq_chi f
  let F : Fin (chi f) → Finset (∀ j, X j) := fun j => Finset.univ.filter (fun x => x ∈ C j)
  have hsub : Finset.univ.filter (fun x => f x = true) ⊆ Finset.univ.biUnion F := by
    intro x hx
    have hx1 : x ∈ {y | f y = true} := (Finset.mem_filter.mp hx).2
    rw [hcov, Set.mem_iUnion] at hx1
    obtain ⟨j, hj⟩ := hx1
    exact Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hj⟩⟩
  calc (Finset.univ.filter (fun x => f x = true)).card
      ≤ (Finset.univ.biUnion F).card := Finset.card_le_card hsub
    _ ≤ ∑ j : Fin (chi f), (F j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin (chi f), alpha f := by
        refine Finset.sum_le_sum fun j _ => card_le_alpha ?_
        have hEq : ((F j : Finset (∀ k, X k)) : Set (∀ k, X k)) = C j := by
          ext x; simp [F]
        simpa [hEq] using hC j
    _ = chi f * alpha f := by simp

/-! ### Definition 7 and Lemma 8: Stars and Star-Free Sets -/

/-- Definition 7: A set `S` contains a *star* if there exist `x, x'` differing in every coordinate
such that every single-coordinate replacement `Function.update x i (x' i)` lies in `S`. -/
@[expose] def HasStar [DecidableEq ι] (S : Set (∀ j, X j)) : Prop :=
  ∃ x x' : ∀ j, X j, (∀ i, x i ≠ x' i) ∧ ∀ i, Function.update x i (x' i) ∈ S

/-- A set `S` is *star-free* if it contains no star. -/
@[expose] def IsStarFree [DecidableEq ι] (S : Set (∀ j, X j)) : Prop :=
  ¬ HasStar S

lemma IsStarFree.mono [DecidableEq ι] {S T : Set (∀ j, X j)} (hST : S ⊆ T) (hT : IsStarFree T) :
    IsStarFree S := by
  rintro ⟨x, x', hne, hmem⟩
  exact hT ⟨x, x', hne, fun i => hST (hmem i)⟩

/-- Lemma 8: For any graph function `f` and any subset `S ⊆ f⁻¹(true)`, `S` is a cylinder
intersection if and only if `S` does not contain a star. -/
theorem isCylinderIntersection_iff_isStarFree [DecidableEq ι] {i₀ : ι} {f : (∀ j, X j) → Bool}
    (hf : IsGraphFunction i₀ f) {S : Set (∀ j, X j)} (hS : S ⊆ {x | f x = true}) :
    NOF.IsCylinderIntersection S ↔ IsStarFree S := by
  constructor
  · rintro ⟨D, hD, rfl⟩ ⟨x, x', hne, hmem⟩
    have hx : x ∈ ⋂ i, D i := by
      rw [Set.mem_iInter]
      intro i
      have hi : Function.update x i (x' i) ∈ D i := Set.mem_iInter.mp (hmem i) i
      exact (hD i x (x' i)).mp hi
    have hfx : f x = true := hS hx
    have hfx' : f (Function.update x i₀ (x' i₀)) = true := hS (hmem i₀)
    have heq₁ : x = graphPoint hf (NOF.view i₀ x) := eq_graphPoint hf rfl hfx
    have heq₂ : Function.update x i₀ (x' i₀) = graphPoint hf (NOF.view i₀ x) :=
      eq_graphPoint hf (update_mem_line i₀ x (x' i₀)) hfx'
    have hcoord := congrFun (heq₁.trans heq₂.symm) i₀
    simp only [Function.update_self] at hcoord
    exact hne i₀ hcoord
  · intro hfree
    refine ⟨fun i => {x | ∃ a : X i, Function.update x i a ∈ S}, ?_, ?_⟩
    · intro i x b
      simp only [Set.mem_ofPred_eq, Function.update_idem]
    · ext x
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro hx i
        exact ⟨x i, by simpa using hx⟩
      · intro hx
        by_contra hxS
        choose x' hx' using hx
        have hne : ∀ i, x i ≠ x' i := by
          intro i heq
          apply hxS
          simpa [← heq] using hx' i
        exact hfree ⟨x, x', hne, hx'⟩

/-! ### One-Way NOF Protocols, Theorem 5, and Corollary 6 -/

/-- A deterministic one-way NOF protocol: distinct players speak in turn, each writing a single
bitstring message on the shared blackboard, and the final output is determined by the transcript. -/
structure OneWayProtocol (X : ι → Type*) (Z : Type*) where
  /-- Number of speaking players. -/
  numSpeakers : ℕ
  /-- Order in which players speak. -/
  speaker : Fin numSpeakers → ι
  /-- Each player speaks at most once. -/
  speaker_injective : Function.Injective speaker
  /-- Length (in bits) of each player's message. -/
  msgLen : Fin numSpeakers → ℕ
  /-- Message written by player `speaker t` as a function of previous messages and their view. -/
  send : (t : Fin numSpeakers) →
    (∀ s : Fin numSpeakers, s.val < t.val → Cslib.BitString (msgLen s)) →
    NOF.View X (speaker t) → Cslib.BitString (msgLen t)
  /-- Final output as a function of the full transcript. -/
  finish : (∀ t : Fin numSpeakers, Cslib.BitString (msgLen t)) → Z

namespace OneWayProtocol

/-- Total number of bits written by a one-way protocol. -/
def cost {Z : Type*} (p : OneWayProtocol X Z) : ℕ :=
  ∑ t : Fin p.numSpeakers, p.msgLen t

/-- Transcript produced by a one-way protocol on input `x`, computed by recursion on rounds. -/
def transcriptAux {Z : Type*} (p : OneWayProtocol X Z) (x : ∀ j, X j) :
    (k : ℕ) → (hk : k ≤ p.numSpeakers) →
    (∀ s : Fin p.numSpeakers, s.val < k → Cslib.BitString (p.msgLen s))
  | 0, _, s, hs => absurd hs (Nat.not_lt_zero s.val)
  | k + 1, hk, s, hs =>
    let prev := transcriptAux p x k (Nat.le_of_succ_le hk)
    if hlt : s.val < k then
      prev s hlt
    else
      have hEq : s = ⟨k, hk⟩ := Fin.ext (show s.val = k by omega)
      hEq ▸ p.send ⟨k, hk⟩ (fun r hr => prev r hr) (NOF.view (p.speaker ⟨k, hk⟩) x)

/-- Full transcript of a one-way protocol on input `x`. -/
def transcript {Z : Type*} (p : OneWayProtocol X Z) (x : ∀ j, X j) :
    ∀ t : Fin p.numSpeakers, Cslib.BitString (p.msgLen t) :=
  fun t => p.transcriptAux x p.numSpeakers le_rfl t t.isLt

/-- Output of a one-way protocol on input `x`. -/
def run {Z : Type*} (p : OneWayProtocol X Z) (x : ∀ j, X j) : Z :=
  p.finish (p.transcript x)

private lemma transcriptAux_eq {Z : Type*} (p : OneWayProtocol X Z) (x : ∀ j, X j) :
    ∀ (d k : ℕ) (hsum : k + d = p.numSpeakers) (s : Fin p.numSpeakers) (hs : s.val < k),
      p.transcriptAux x k (by omega) s hs = p.transcript x s := by
  intro d
  induction d with
  | zero =>
    intro k hsum s hs
    have hk : k = p.numSpeakers := by omega
    subst hk
    rfl
  | succ d ih =>
    intro k hsum s hs
    have hstep : p.transcriptAux x (k + 1) (by omega) s (Nat.lt_succ_of_lt hs) =
        p.transcriptAux x k (by omega) s hs := by
      simp [transcriptAux, hs]
    rw [← hstep]
    exact ih (k + 1) (by omega) s (Nat.lt_succ_of_lt hs)

/-- Compile a one-way protocol from round `k` onward into a standard `NOF.Protocol`. -/
private def toProtocolAux {Z : Type*} (p : OneWayProtocol X Z) :
    (rem : ℕ) → (k : ℕ) → (hsum : k + rem = p.numSpeakers) →
    (∀ s : Fin p.numSpeakers, s.val < k → Cslib.BitString (p.msgLen s)) →
    NOF.Protocol X Z
  | 0, k, hsum, hist =>
    NOF.Protocol.output (p.finish fun s => hist s (by omega))
  | rem + 1, k, hsum, hist =>
    let idx : Fin p.numSpeakers := ⟨k, by omega⟩
    NOF.Protocol.sendBits (p.speaker idx) (p.msgLen idx)
      (fun v => p.send idx (fun r hr => hist r hr) v)
      fun m =>
        toProtocolAux p rem (k + 1) (by omega) fun s hs =>
          if hlt : s.val < k then hist s hlt
          else
            have hEq : s = idx := Fin.ext (show s.val = k by omega)
            hEq ▸ m

private lemma run_toProtocolAux {Z : Type*} (p : OneWayProtocol X Z) (x : ∀ j, X j) :
    ∀ (rem k : ℕ) (hsum : k + rem = p.numSpeakers),
      (p.toProtocolAux rem k hsum (p.transcriptAux x k (by omega))).run x = p.run x := by
  intro rem
  induction rem with
  | zero =>
    intro k hsum
    have hk : k = p.numSpeakers := by omega
    subst hk
    rfl
  | succ rem ih =>
    intro k hsum
    simp only [toProtocolAux, NOF.Protocol.run_sendBits]
    have hstep : (fun (s : Fin p.numSpeakers) (hs : s.val < k + 1) =>
        if hlt : s.val < k then p.transcriptAux x k (by omega) s hlt
        else
          (show s = ⟨k, by omega⟩ from Fin.ext (show s.val = k by omega)) ▸
            p.send ⟨k, by omega⟩ (fun r hr => p.transcriptAux x k (by omega) r hr)
              (NOF.view (p.speaker ⟨k, by omega⟩) x)) =
        p.transcriptAux x (k + 1) (by omega) := by
      funext s hs
      rfl
    rw [hstep]
    exact ih (k + 1) (by omega)

private lemma depth_toProtocolAux_le {Z : Type*} (p : OneWayProtocol X Z) :
    ∀ (rem k : ℕ) (hsum : k + rem = p.numSpeakers)
      (hist : ∀ s : Fin p.numSpeakers, s.val < k → Cslib.BitString (p.msgLen s)),
      (p.toProtocolAux rem k hsum hist).depth ≤
        ∑ t ∈ Finset.univ.filter (fun t : Fin p.numSpeakers => k ≤ t.val), p.msgLen t := by
  intro rem
  induction rem with
  | zero =>
    intro k hsum hist
    simp [toProtocolAux]
  | succ rem ih =>
    intro k hsum hist
    simp only [toProtocolAux]
    refine (NOF.Protocol.depth_sendBits_le fun m => ih (k + 1) (by omega) _).trans ?_
    let idx : Fin p.numSpeakers := ⟨k, by omega⟩
    have hsplit : Finset.univ.filter (fun t : Fin p.numSpeakers => k ≤ t.val) =
        insert idx (Finset.univ.filter (fun t : Fin p.numSpeakers => k + 1 ≤ t.val)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, idx]
      omega
    have hnotmem : idx ∉ Finset.univ.filter (fun t : Fin p.numSpeakers => k + 1 ≤ t.val) := by
      simp [idx]
    rw [hsplit, Finset.sum_insert hnotmem]

/-- Every one-way NOF protocol compiles to a standard deterministic `NOF.Protocol`. -/
def toProtocol {Z : Type*} (p : OneWayProtocol X Z) : NOF.Protocol X Z :=
  p.toProtocolAux p.numSpeakers 0 (zero_add _) (fun s hs => absurd hs (Nat.not_lt_zero s.val))

lemma run_toProtocol {Z : Type*} (p : OneWayProtocol X Z) :
    p.toProtocol.run = p.run :=
  funext fun x => p.run_toProtocolAux x p.numSpeakers 0 (zero_add _)

lemma depth_toProtocol_le {Z : Type*} (p : OneWayProtocol X Z) :
    p.toProtocol.depth ≤ p.cost := by
  refine (p.depth_toProtocolAux_le p.numSpeakers 0 (zero_add _) _).trans ?_
  have hfilter : Finset.univ.filter (fun t : Fin p.numSpeakers => 0 ≤ t.val) = Finset.univ := by
    ext t; simp
  rw [hfilter, cost]

end OneWayProtocol

/-- One-way deterministic NOF communication complexity `D_k^1(f)`. -/
noncomputable def oneWayEcomplexityFun {Z : Type*} (f : (∀ j, X j) → Z) : ℕ∞ :=
  ⨅ p : {p : OneWayProtocol X Z // p.run = f}, (p.1.cost : ℕ∞)

lemma oneWayEcomplexityFun_le_cost {Z : Type*} {f : (∀ j, X j) → Z}
    (p : OneWayProtocol X Z) (hp : p.run = f) :
    oneWayEcomplexityFun f ≤ p.cost :=
  iInf_le_of_le ⟨p, hp⟩ le_rfl

lemma ecomplexityFun_le_oneWayEcomplexityFun {Z : Type*} (f : (∀ j, X j) → Z) :
    NOF.Protocol.ecomplexityFun f ≤ oneWayEcomplexityFun f := by
  refine le_iInf fun ⟨p, hp⟩ => ?_
  calc NOF.Protocol.ecomplexityFun f
      ≤ p.toProtocol.depth := NOF.Protocol.ecomplexityFun_le_depth (p.run_toProtocol.trans hp)
    _ ≤ p.cost := by exact_mod_cast p.depth_toProtocol_le

/-- Theorem 5 (lower bound): for any Boolean function `f` and any protocol `p` computing `f`,
`χ_k(f) ≤ 2 ^ p.depth`. -/
theorem chi_le_two_pow_depth [DecidableEq ι] {f : (∀ j, X j) → Bool}
    (p : NOF.Protocol X Bool) (hp : p.run = f) :
    chi f ≤ 2 ^ p.depth := by
  classical
  let yesLeaves : Finset (Fin p.leafCount) :=
    Finset.univ.filter fun l => ∃ x, p.leaf x = l ∧ f x = true
  let e : Fin yesLeaves.card ≃ yesLeaves :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe yesLeaves)).symm
  have hchi_le : chi f ≤ yesLeaves.card := by
    refine chi_le_of_cover (fun j => {x | p.leaf x = (e j).1}) (fun j => ?_) ?_
    · refine ⟨p.isCylinderIntersection_leaf (e j).1, ?_⟩
      intro x hx
      obtain ⟨y, hy, hfy⟩ := (Finset.mem_filter.mp (e j).2).2
      have hrun : p.run x = p.run y := p.run_eq_of_leaf_eq (hx.trans hy.symm)
      rw [hp] at hrun
      exact hrun.trans hfy
    · ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hx
        have hl : p.leaf x ∈ yesLeaves :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, rfl, hx⟩
        exact ⟨e.symm ⟨p.leaf x, hl⟩, by simp⟩
      · rintro ⟨j, hj⟩
        obtain ⟨y, hy, hfy⟩ := (Finset.mem_filter.mp (e j).2).2
        have hrun : p.run x = p.run y := p.run_eq_of_leaf_eq (hj.trans hy.symm)
        rw [hp] at hrun
        exact hrun.trans hfy
  calc chi f ≤ yesLeaves.card := hchi_le
    _ ≤ Fintype.card (Fin p.leafCount) := Finset.card_le_univ _
    _ = p.leafCount := Fintype.card_fin _
    _ ≤ 2 ^ p.depth := p.leafCount_le_two_pow_depth

/-- Theorem 5 (lower bound in `ℕ∞`): `⌈log₂ χ_k(f)⌉ ≤ D_k(f)`. -/
theorem theorem5_lower [DecidableEq ι] (f : (∀ j, X j) → Bool) :
    (Nat.clog 2 (chi f) : ℕ∞) ≤ NOF.Protocol.ecomplexityFun f := by
  rw [NOF.Protocol.le_ecomplexityFun_iff]
  intro p hp
  exact_mod_cast Nat.clog_le_of_le_pow (chi_le_two_pow_depth p hp)

/-- Theorem 5 (one-way upper bound): for every graph function `f` on `k` players, there is a
one-way NOF protocol computing `f` of cost `⌈log₂ χ_k(f)⌉ + k - 1`. -/
theorem theorem5_oneWay_upper [DecidableEq ι] [Fintype ι] [Nontrivial ι]
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {i₀ : ι} {f : (∀ j, X j) → Bool}
    (hf : IsGraphFunction i₀ f) :
    oneWayEcomplexityFun f ≤ Nat.clog 2 (chi f) + (Fintype.card ι - 1) := by
  classical
  have h1 : ∃ x, f x = true := by
    have a₀ : NOF.View X i₀ := fun j => Classical.arbitrary (X j.1)
    exact ⟨graphPoint hf a₀, graphPoint_eval hf a₀⟩
  have hchipos : 0 < chi f := chi_pos_of_exists_true h1
  obtain ⟨C, hC, hcov⟩ := exists_cover_eq_chi f
  have hφ_ex : ∀ j : Fin (chi f), ∃ φ : ∀ i, NOF.View X i → Bool,
      C j = NOF.cylinderIntersection φ :=
    fun j => NOF.isCylinderIntersection_iff.mp (hC j).1
  choose φ hφ using hφ_ex
  have hidx_ex : ∀ a : NOF.View X i₀, ∃ j : Fin (chi f), graphPoint hf a ∈ C j := fun a => by
    have hmem : graphPoint hf a ∈ {x | f x = true} := graphPoint_eval hf a
    rw [hcov, Set.mem_iUnion] at hmem
    exact hmem
  choose idx hidx using hidx_ex
  let k := Fintype.card ι
  have hkpos : 0 < k := Fintype.card_pos
  let t0 : Fin k := ⟨0, hkpos⟩
  let e0 : Fin k ≃ ι := (Fintype.equivFin ι).symm
  let e : Fin k ≃ ι := e0.trans (Equiv.swap (e0 t0) i₀)
  have he0 : e t0 = i₀ := by simp [e]
  let len : Fin k → ℕ := fun t => if t = t0 then Nat.clog 2 (chi f) else 1
  have hlen_t0 : len t0 = Nat.clog 2 (chi f) := by simp [len]
  have hlen_ne : ∀ {t : Fin k}, t ≠ t0 → len t = 1 := fun ht => by simp [len, ht]
  let sendFn : (t : Fin k) → (∀ s : Fin k, s.val < t.val → Cslib.BitString (len s)) →
      NOF.View X (e t) → Cslib.BitString (len t) := fun t hist v =>
    if ht : t = t0 then
      have het : e t = i₀ := ht ▸ he0
      (ht ▸ hlen_t0).symm ▸ finToBitString (chi f) (idx (het ▸ v))
    else
      have h0lt : t0.val < t.val := Nat.pos_of_ne_zero fun h => ht (Fin.ext h)
      let b0 : Cslib.BitString (Nat.clog 2 (chi f)) := hlen_t0 ▸ hist t0 h0lt
      let j : Fin (chi f) := bitStringToFin hchipos b0
      (hlen_ne ht).symm ▸ (fun _ : Fin 1 => φ j (e t) v)
  let finishFn : (∀ t : Fin k, Cslib.BitString (len t)) → Bool := fun tr =>
    decide (∀ t : Fin k, (ht : t ≠ t0) → tr t ⟨0, by rw [hlen_ne ht]; omega⟩ = true)
  let proto : OneWayProtocol X Bool :=
    { numSpeakers := k
      speaker := e
      speaker_injective := e.injective
      msgLen := len
      send := sendFn
      finish := finishFn }
  have hcost : proto.cost = Nat.clog 2 (chi f) + (k - 1) := by
    simp only [OneWayProtocol.cost, proto]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t0), hlen_t0]
    congr 1
    have hcongr : ∑ t ∈ Finset.univ.erase t0, len t =
        ∑ _t ∈ Finset.univ.erase t0, 1 :=
      Finset.sum_congr rfl fun t ht => hlen_ne (Finset.mem_erase.mp ht).1
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ t0),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have htr0 : ∀ x : ∀ j, X j,
      hlen_t0 ▸ proto.transcript x t0 = finToBitString (chi f) (idx (NOF.view i₀ x)) := by
    intro x
    have hsum0 : 1 + (k - 1) = proto.numSpeakers := by dsimp [proto]; omega
    have hEq := proto.transcriptAux_eq x (k - 1) 1 hsum0 t0 (Nat.zero_lt_one)
    rw [← hEq]
    have haux : proto.transcriptAux x 1 (by omega) t0 Nat.zero_lt_one =
        sendFn t0 (fun r hr => proto.transcriptAux x 0 (Nat.zero_le _) r hr)
          (NOF.view (e t0) x) := rfl
    rw [haux]
    simp only [sendFn, ↓reduceDIte]
    have hcast : ∀ (n m : ℕ) (h : n = m) (v : Cslib.BitString m),
        h ▸ (h.symm ▸ v : Cslib.BitString n) = v := by
      intro n m h v; subst h; rfl
    rw [hcast _ _ hlen_t0]
    have hview : ∀ (j₁ j₂ : ι) (hj : j₁ = j₂), hj ▸ NOF.view j₁ x = NOF.view j₂ x := by
      intro j₁ j₂ hj; subst hj; rfl
    rw [hview (e t0) i₀ he0]
  have htr_pos : ∀ (x : ∀ j, X j) (t : Fin k) (ht : t ≠ t0),
      proto.transcript x t ⟨0, by change 0 < len t; rw [hlen_ne ht]; omega⟩ =
        φ (idx (NOF.view i₀ x)) (e t) (NOF.view (e t) x) := by
    intro x t ht
    have hsum1 : (t.val + 1) + (k - (t.val + 1)) = proto.numSpeakers := by
      dsimp [proto]; have := t.isLt; omega
    have hEq := proto.transcriptAux_eq x (k - (t.val + 1)) (t.val + 1) hsum1 t
      (Nat.lt_succ_self _)
    rw [← hEq]
    have haux : proto.transcriptAux x (t.val + 1) (by omega) t (Nat.lt_succ_self _) =
        sendFn t (fun r hr => proto.transcriptAux x t.val (Nat.le_of_lt t.isLt) r hr)
          (NOF.view (e t) x) := by
      simp only [OneWayProtocol.transcriptAux, lt_irrefl, ↓reduceDIte]
      have hfin : t = ⟨t.val, t.isLt⟩ := rfl
      cases hfin; rfl
    rw [haux]
    simp only [sendFn, ht, ↓reduceDIte]
    have h0lt : t0.val < t.val := Nat.pos_of_ne_zero fun h => ht (Fin.ext h)
    have hsum2 : t.val + (k - t.val) = proto.numSpeakers := by
      dsimp [proto]; have := t.isLt; omega
    have h0eq : proto.transcriptAux x t.val (Nat.le_of_lt t.isLt) t0 h0lt =
        proto.transcript x t0 :=
      proto.transcriptAux_eq x (k - t.val) t.val hsum2 t0 h0lt
    rw [h0eq, htr0 x, bitStringToFin_finToBitString]
    have hcast : ∀ (n : ℕ) (hn : n = 1) (b : Bool),
        ((hn.symm ▸ (fun _ : Fin 1 => b) : Cslib.BitString n) ⟨0, by omega⟩) = b := by
      intro n hn b; subst hn; rfl
    exact hcast (len t) (hlen_ne ht) _
  have hrun : proto.run = f := by
    funext x
    simp only [OneWayProtocol.run, proto, finishFn]
    have hdec : (∀ t : Fin k, (ht : t ≠ t0) →
        proto.transcript x t ⟨0, by change 0 < len t; rw [hlen_ne ht]; omega⟩ = true) ↔
        f x = true := by
      let j := idx (NOF.view i₀ x)
      have hgi : graphPoint hf (NOF.view i₀ x) ∈ NOF.cylinderIntersection (φ j) := by
        rw [← hφ j]; exact hidx (NOF.view i₀ x)
      have hphi0 : φ j i₀ (NOF.view i₀ x) = true := by
        have hmem := NOF.mem_cylinderIntersection.mp hgi i₀
        have hv : NOF.view i₀ (graphPoint hf (NOF.view i₀ x)) = NOF.view i₀ x :=
          graphPoint_mem_line hf (NOF.view i₀ x)
        rwa [hv] at hmem
      constructor
      · intro hall
        have hxC : x ∈ NOF.cylinderIntersection (φ j) := by
          rw [NOF.mem_cylinderIntersection]
          intro i
          by_cases hi : i = i₀
          · subst hi; exact hphi0
          · let t := e.symm i
            have ht : t ≠ t0 := by
              intro h0
              have : i = i₀ := by
                rw [← e.apply_symm_apply i, show e.symm i = t from rfl, h0, he0]
              exact hi this
            have hval := hall t ht
            rw [htr_pos x t ht] at hval
            have het : e t = i := e.apply_symm_apply i
            have htrans : ∀ (j₁ j₂ : ι) (hj : j₁ = j₂),
                φ j j₁ (NOF.view j₁ x) = true → φ j j₂ (NOF.view j₂ x) = true := by
              intro j₁ j₂ hj h; subst hj; exact h
            exact htrans (e t) i het hval
        rw [← hφ j] at hxC
        exact (hC j).2 hxC
      · intro hfx t ht
        rw [htr_pos x t ht]
        have hxEq : x = graphPoint hf (NOF.view i₀ x) := eq_graphPoint hf rfl hfx
        have hmem := NOF.mem_cylinderIntersection.mp hgi (e t)
        simpa [← hxEq, j] using hmem
    cases hfx : f x
    · simp only [decide_eq_false_iff_not]
      intro h
      exact absurd (hdec.mp h) (by simp [hfx])
    · simp only [decide_eq_true_eq]
      exact hdec.mpr hfx
  calc oneWayEcomplexityFun f
      ≤ proto.cost := oneWayEcomplexityFun_le_cost proto hrun
    _ = Nat.clog 2 (chi f) + (Fintype.card ι - 1) := by exact_mod_cast hcost

/-- Theorem 5 (upper bound): for every graph function `f` on `k` players,
`D_k(f) ≤ ⌈log₂ χ_k(f)⌉ + k - 1`. -/
theorem theorem5_upper [DecidableEq ι] [Fintype ι] [Nontrivial ι]
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {i₀ : ι} {f : (∀ j, X j) → Bool}
    (hf : IsGraphFunction i₀ f) :
    NOF.Protocol.ecomplexityFun f ≤ Nat.clog 2 (chi f) + (Fintype.card ι - 1) :=
  (ecomplexityFun_le_oneWayEcomplexityFun f).trans (theorem5_oneWay_upper hf)

/-- Theorem 5 (combined `ℝ` statement): for every graph function `f` on `k` players,
`log₂ χ_k(f) ≤ D_k(f) ≤ ⌈log₂ χ_k(f)⌉ + k - 1`. -/
theorem theorem5_real [DecidableEq ι] [Fintype ι] [Nontrivial ι]
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {i₀ : ι} {f : (∀ j, X j) → Bool}
    (hf : IsGraphFunction i₀ f) :
    Real.logb 2 (chi f) ≤ (NOF.Protocol.ecomplexityFun f).toNat ∧
      ((NOF.Protocol.ecomplexityFun f).toNat : ℝ) ≤
        (Nat.clog 2 (chi f) : ℝ) + (Fintype.card ι - 1 : ℕ) := by
  have hup := theorem5_upper hf
  have hne : NOF.Protocol.ecomplexityFun f ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) hup
  set d := (NOF.Protocol.ecomplexityFun f).toNat
  have hd : (d : ℕ∞) = NOF.Protocol.ecomplexityFun f := ENat.natCast_toNat hne
  have hlo : Nat.clog 2 (chi f) ≤ d := by
    have := theorem5_lower f
    rw [← hd] at this
    exact_mod_cast this
  have hhi : d ≤ Nat.clog 2 (chi f) + (Fintype.card ι - 1) := by
    rw [← hd] at hup
    exact_mod_cast hup
  have hchipos : 0 < chi f := by
    have a₀ : NOF.View X i₀ := fun j => Classical.arbitrary (X j.1)
    exact chi_pos_of_exists_true ⟨graphPoint hf a₀, graphPoint_eval hf a₀⟩
  constructor
  · have hpow : (chi f : ℝ) ≤ (2 : ℝ) ^ d := by
      have : chi f ≤ 2 ^ d := (Nat.le_pow_clog (by decide) (chi f)).trans
        (Nat.pow_le_pow_right (by decide) hlo)
      exact_mod_cast this
    calc Real.logb 2 (chi f)
        ≤ Real.logb 2 ((2 : ℝ) ^ d) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow
      _ = d := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  · exact_mod_cast hhi

/-- Corollary 6: For every graph function `f` on `k` players,
`D_k(f) ≤ D_k^1(f) ≤ D_k(f) + k`. -/
theorem corollary6 [Fintype ι] [Nontrivial ι]
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {i₀ : ι} {f : (∀ j, X j) → Bool}
    (hf : IsGraphFunction i₀ f) :
    NOF.Protocol.ecomplexityFun f ≤ oneWayEcomplexityFun f ∧
      oneWayEcomplexityFun f ≤ NOF.Protocol.ecomplexityFun f + Fintype.card ι := by
  classical
  refine ⟨ecomplexityFun_le_oneWayEcomplexityFun f, ?_⟩
  calc oneWayEcomplexityFun f
      ≤ (Nat.clog 2 (chi f) : ℕ∞) + (Fintype.card ι - 1 : ℕ) := theorem5_oneWay_upper hf
    _ ≤ NOF.Protocol.ecomplexityFun f + Fintype.card ι := by
        refine add_le_add (theorem5_lower f) ?_
        exact_mod_cast Nat.sub_le (Fintype.card ι) 1

/-! ### Definition 9: High-Dimensional Permutations and Example 11 (`f_{k,T}^G`) -/

/-- Definition 9: A `(k - 1)`-dimensional permutation is a Boolean function on a `k`-fold product
such that every line in every direction meets `f⁻¹(true)` in a unique point. -/
@[expose] def IsPermutation (f : (∀ j, X j) → Bool) : Prop :=
  ∀ i : ι, IsGraphFunction i f

lemma IsPermutation.isGraphFunction {f : (∀ j, X j) → Bool} (hf : IsPermutation f) (i : ι) :
    IsGraphFunction i f :=
  hf i

end GeneralSpace

/-- Example 11 (general multiplicative group): `f_{k, T}^G(x₁, …, x_k) = 1 ↔ x₁ * ⋯ * x_k = T`. -/
@[expose] def groupProdFunc {G : Type*} [Group G] [DecidableEq G] (k : ℕ) (T : G)
    (x : Fin k → G) : Bool :=
  decide ((List.ofFn x).prod = T)

lemma groupProdFunc_eq_true_iff {G : Type*} [Group G] [DecidableEq G] (k : ℕ) (T : G)
    (x : Fin k → G) :
    groupProdFunc k T x = true ↔ (List.ofFn x).prod = T := by
  simp [groupProdFunc]

/-- Example 11 (abelian additive group): `f_{k, T}^G(x₁, …, x_k) = 1 ↔ ∑ i, x_i = T`. -/
@[expose] def groupSumFunc {G : Type*} [AddCommGroup G] [DecidableEq G] (k : ℕ) (T : G)
    (x : Fin k → G) : Bool :=
  decide ((∑ i : Fin k, x i) = T)

lemma groupSumFunc_eq_true_iff {G : Type*} [AddCommGroup G] [DecidableEq G] (k : ℕ) (T : G)
    (x : Fin k → G) :
    groupSumFunc k T x = true ↔ (∑ i : Fin k, x i) = T := by
  simp [groupSumFunc]

/-- Example 11: For every abelian group `G`, target `T ∈ G`, and `k : ℕ`, `f_{k,T}^G` is a
`(k - 1)`-dimensional permutation. -/
theorem isPermutation_groupSumFunc {G : Type*} [AddCommGroup G] [DecidableEq G]
    (k : ℕ) (T : G) :
    IsPermutation (groupSumFunc k T) := by
  intro i a
  let s : G := ∑ j : {j : Fin k // j ≠ i}, a j
  let v₀ : Fin k → G := insertCoord i a (T - s)
  refine ⟨v₀, ⟨view_insertCoord i a _, ?_⟩, ?_⟩
  · rw [groupSumFunc_eq_true_iff]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hsum : ∑ j ∈ Finset.univ.erase i, v₀ j = s := by
      refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun ⟨j, hj⟩ _ => ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩)
        (fun j hj => ?_)
      simp [v₀, insertCoord, (Finset.mem_erase.mp hj).1]
    rw [hsum, show v₀ i = T - s from insertCoord_self i a (T - s), sub_add_cancel]
  · rintro v ⟨hL, hv⟩
    rw [groupSumFunc_eq_true_iff] at hv
    have hsum : ∑ j ∈ Finset.univ.erase i, v j = s := by
      refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun ⟨j, hj⟩ _ => ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩)
        (fun j hj => congrFun hL ⟨j, (Finset.mem_erase.mp hj).1⟩)
    have hvi : v i = T - s := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hsum] at hv
      exact eq_sub_of_add_eq hv
    funext j
    by_cases hj : j = i
    · subst hj; simpa [v₀] using hvi
    · have := congrFun hL ⟨j, hj⟩
      simpa [v₀, insertCoord, hj, NOF.view] using this

lemma list_ofFn_prod_split {G : Type*} [Monoid G] {k : ℕ} (v : Fin k → G) (i : Fin k) :
    (List.ofFn v).prod =
      (List.ofFn (fun j : Fin i.val => v ⟨j.val, lt_trans j.isLt i.isLt⟩)).prod *
        v i *
        (List.ofFn (fun j : Fin (k - 1 - i.val) =>
          v ⟨i.val + 1 + j.val, by omega⟩)).prod := by
  have htake : (List.ofFn v).take i.val =
      List.ofFn (fun j : Fin i.val => v ⟨j.val, lt_trans j.isLt i.isLt⟩) := by
    refine List.ext_getElem ?_ ?_
    · simp
    · intro n h1 h2; simp
  have hdrop : (List.ofFn v).drop (i.val + 1) =
      List.ofFn (fun j : Fin (k - 1 - i.val) => v ⟨i.val + 1 + j.val, by omega⟩) := by
    refine List.ext_getElem ?_ ?_
    · simp; omega
    · intro n h1 h2; simp
  have hsplit : List.ofFn v =
      (List.ofFn v).take i.val ++ [v i] ++ (List.ofFn v).drop (i.val + 1) := by
    have hlt : i.val < (List.ofFn v).length := by simp
    have h2 : (List.ofFn v).drop i.val =
        (List.ofFn v)[i.val]'hlt :: (List.ofFn v).drop (i.val + 1) :=
      List.drop_eq_getElem_cons hlt
    calc List.ofFn v
        = (List.ofFn v).take i.val ++ (List.ofFn v).drop i.val :=
          (List.take_append_drop i.val (List.ofFn v)).symm
      _ = (List.ofFn v).take i.val ++
            ((List.ofFn v)[i.val]'hlt :: (List.ofFn v).drop (i.val + 1)) := by rw [h2]
      _ = (List.ofFn v).take i.val ++ [v i] ++ (List.ofFn v).drop (i.val + 1) := by
          simp [List.append_assoc]
  conv_lhs => rw [hsplit]
  rw [List.prod_append, List.prod_append, List.prod_singleton, htake, hdrop]

/-- Example 11 (non-abelian groups): For every group `G`, target `T ∈ G`, and `k : ℕ`,
the ordered product function `f_{k,T}^G(x₁, …, x_k) = (x₁ * ⋯ * x_k = T)` is a
`(k - 1)`-dimensional permutation. -/
theorem isPermutation_groupProdFunc {G : Type*} [Group G] [DecidableEq G] (k : ℕ) (T : G) :
    IsPermutation (groupProdFunc k T) := by
  intro i a
  let P : G := (List.ofFn (fun j : Fin i.val =>
    a ⟨⟨j.val, lt_trans j.isLt i.isLt⟩, fun h => Nat.ne_of_lt j.isLt (congrArg Fin.val h)⟩)).prod
  let Q : G := (List.ofFn (fun j : Fin (k - 1 - i.val) =>
    a ⟨⟨i.val + 1 + j.val, by omega⟩, fun h => by
      have := congrArg Fin.val h; dsimp at this; omega⟩)).prod
  let v₀ : Fin k → G := insertCoord i a (P⁻¹ * T * Q⁻¹)
  have hPQ : ∀ v : Fin k → G, NOF.view i v = a → (List.ofFn v).prod = P * v i * Q := by
    intro v hv
    rw [list_ofFn_prod_split v i]
    have hP : List.ofFn (fun j : Fin i.val => v ⟨j.val, lt_trans j.isLt i.isLt⟩) =
        List.ofFn (fun j : Fin i.val =>
          a ⟨⟨j.val, lt_trans j.isLt i.isLt⟩,
            fun h => Nat.ne_of_lt j.isLt (congrArg Fin.val h)⟩) := by
      congr 1; funext j
      exact congrFun hv ⟨⟨j.val, lt_trans j.isLt i.isLt⟩,
        fun h => Nat.ne_of_lt j.isLt (congrArg Fin.val h)⟩
    have hQ : List.ofFn (fun j : Fin (k - 1 - i.val) => v ⟨i.val + 1 + j.val, by omega⟩) =
        List.ofFn (fun j : Fin (k - 1 - i.val) =>
          a ⟨⟨i.val + 1 + j.val, by omega⟩, fun h => by
            have := congrArg Fin.val h; dsimp at this; omega⟩) := by
      congr 1; funext j
      exact congrFun hv ⟨⟨i.val + 1 + j.val, by omega⟩, fun h => by
        have := congrArg Fin.val h; dsimp at this; omega⟩
    rw [hP, hQ]
  refine ⟨v₀, ⟨view_insertCoord i a _, ?_⟩, ?_⟩
  · simp only [groupProdFunc, decide_eq_true_eq]
    rw [hPQ v₀ (view_insertCoord i a _)]
    dsimp only [v₀]
    rw [insertCoord_self]
    group
  · rintro v ⟨hL, hv⟩
    simp only [groupProdFunc, decide_eq_true_eq] at hv
    rw [hPQ v hL] at hv
    have hvi : v i = P⁻¹ * T * Q⁻¹ := by
      calc v i = P⁻¹ * (P * v i * Q) * Q⁻¹ := by group
        _ = P⁻¹ * T * Q⁻¹ := by rw [hv]
    funext j
    by_cases hj : j = i
    · subst hj; simpa [v₀] using hvi
    · have := congrFun hL ⟨j, hj⟩
      simpa [v₀, insertCoord, hj, NOF.view] using this

/-! ### Definitions 12–13: Linjections, `α_k(n, N)`, and `χ_k(n, N)` -/

/-- The input domain `[n] ^ m × [N]` for `k = m + 1` players (the first `m` coordinates range
over `Fin n` and the last coordinate ranges over `Fin N`). -/
abbrev NOFDomain (m n N : ℕ) (i : Fin (m + 1)) : Type :=
  Fin (if i.val < m then n else N)

/-- Construct an input in `NOFDomain m n N` from its prefix `x : Fin m → Fin n` and last
coordinate `b : Fin N`. -/
@[expose] def mkNOFInput {m n N : ℕ} (x : Fin m → Fin n) (b : Fin N) :
    ∀ i : Fin (m + 1), NOFDomain m n N i :=
  fun i =>
    if h : i.val < m then
      Fin.cast (by simp [h]) (x ⟨i.val, h⟩)
    else
      Fin.cast (by simp [h]) b

/-- Extract the prefix `Fin m → Fin n` of an input in `NOFDomain m n N`. -/
@[expose] def nofPrefix {m n N : ℕ} (v : ∀ i : Fin (m + 1), NOFDomain m n N i) : Fin m → Fin n :=
  fun i => Fin.cast (by simp [i.isLt]) (v i.castSucc)

/-- Extract the last coordinate `Fin N` of an input in `NOFDomain m n N`. -/
@[expose] def nofLast {m n N : ℕ} (v : ∀ i : Fin (m + 1), NOFDomain m n N i) : Fin N :=
  Fin.cast (by simp) (v (Fin.last m))

@[simp] lemma nofPrefix_mkNOFInput {m n N : ℕ} (x : Fin m → Fin n) (b : Fin N) :
    nofPrefix (mkNOFInput x b) = x := by
  funext i
  ext
  simp [nofPrefix, mkNOFInput, i.isLt]

@[simp] lemma nofLast_mkNOFInput {m n N : ℕ} (x : Fin m → Fin n) (b : Fin N) :
    nofLast (mkNOFInput x b) = b := by
  ext
  simp [nofLast, mkNOFInput]

@[simp] lemma mkNOFInput_nofPrefix_nofLast {m n N : ℕ}
    (v : ∀ i : Fin (m + 1), NOFDomain m n N i) :
    mkNOFInput (nofPrefix v) (nofLast v) = v := by
  funext i
  ext
  by_cases h : i.val < m
  · simp [mkNOFInput, nofPrefix, h]
  · have hi : i = Fin.last m := Fin.ext (by have := i.isLt; simp; omega)
    subst hi
    simp [mkNOFInput, nofLast]

/-- Definition 12: A *linjection* `f : [n]^m × [N] → Bool` is a graph function in the last
coordinate such that every line in every direction contains at most one `1`-entry. -/
@[expose] def IsLinjection {m n N : ℕ} (f : (∀ i : Fin (m + 1), NOFDomain m n N i) → Bool) : Prop :=
  IsGraphFunction (Fin.last m) f ∧
    ∀ (i : Fin (m + 1)) (a : NOF.View (NOFDomain m n N) i) (u v : ∀ j, NOFDomain m n N j),
      u ∈ Line i a → v ∈ Line i a → f u = true → f v = true → u = v

/-- Equivalent map-level characterization of a linjection: `A : (Fin m → Fin n) → Fin N` is
injective along every axis-aligned line in `[n]^m`. -/
@[expose] def IsLineInjective {m n N : ℕ} (A : (Fin m → Fin n) → Fin N) : Prop :=
  ∀ (x : Fin m → Fin n) (i : Fin m) (a b : Fin n),
    A (Function.update x i a) = A (Function.update x i b) → a = b

/-- Graph function associated to a map `A : (Fin m → Fin n) → Fin N`. -/
@[expose] def funcOfMap {m n N : ℕ} (A : (Fin m → Fin n) → Fin N)
    (v : ∀ i : Fin (m + 1), NOFDomain m n N i) : Bool :=
  decide (nofLast v = A (nofPrefix v))

lemma NOFDomain_eq_self {m n : ℕ} (i : Fin (m + 1)) : NOFDomain m n n i = Fin n := by
  simp only [NOFDomain]; split_ifs <;> rfl

lemma nofPrefix_val {m n N : ℕ} (v : ∀ i : Fin (m + 1), NOFDomain m n N i) (j : Fin m) :
    (nofPrefix v j).val = (v j.castSucc).val := by
  simp [nofPrefix]

lemma nofLast_val {m n N : ℕ} (v : ∀ i : Fin (m + 1), NOFDomain m n N i) :
    (nofLast v).val = (v (Fin.last m)).val := by
  simp [nofLast]

lemma mkNOFInput_val_of_lt {m n N : ℕ} (x : Fin m → Fin n) (b : Fin N)
    {j : Fin (m + 1)} (hj : j.val < m) :
    (mkNOFInput x b j).val = (x ⟨j.val, hj⟩).val := by
  simp [mkNOFInput, hj]

lemma mkNOFInput_last_val {m n N : ℕ} (x : Fin m → Fin n) (b : Fin N) :
    (mkNOFInput x b (Fin.last m)).val = b.val := by
  simp [mkNOFInput]

lemma view_last_mkNOFInput_eq {m n N : ℕ} (x : Fin m → Fin n) (b₁ b₂ : Fin N) :
    NOF.view (Fin.last m) (mkNOFInput x b₁) = NOF.view (Fin.last m) (mkNOFInput x b₂) := by
  funext ⟨j, hj⟩
  have hlt : j.val < m := by
    have := j.isLt; have hne : j.val ≠ m := fun h => hj (Fin.ext h); omega
  ext
  simp [NOF.view, mkNOFInput, hlt]

lemma view_last_eq_of_nofPrefix_eq {m n N : ℕ}
    {u v : ∀ i : Fin (m + 1), NOFDomain m n N i} (h : nofPrefix u = nofPrefix v) :
    NOF.view (Fin.last m) u = NOF.view (Fin.last m) v := by
  funext ⟨j, hj⟩
  have hlt : j.val < m := by
    have := j.isLt; have hne : j.val ≠ m := fun h => hj (Fin.ext h); omega
  ext
  simpa [NOF.view, nofPrefix] using congrArg Fin.val (congrFun h ⟨j.val, hlt⟩)

lemma nofPrefix_eq_of_view_last_eq {m n N : ℕ}
    {u v : ∀ i : Fin (m + 1), NOFDomain m n N i}
    (h : NOF.view (Fin.last m) u = NOF.view (Fin.last m) v) :
    nofPrefix u = nofPrefix v := by
  funext j
  have hc := congrFun h ⟨j.castSucc, Fin.castSucc_ne_last j⟩
  ext
  simpa [nofPrefix, NOF.view] using congrArg Fin.val hc

lemma funcOfMap_eq_true_iff {m n N : ℕ} (A : (Fin m → Fin n) → Fin N)
    (v : ∀ i : Fin (m + 1), NOFDomain m n N i) :
    funcOfMap A v = true ↔ nofLast v = A (nofPrefix v) := by
  simp [funcOfMap]

lemma funcOfMap_mkNOFInput_self {m n N : ℕ} (A : (Fin m → Fin n) → Fin N)
    (x : Fin m → Fin n) :
    funcOfMap A (mkNOFInput x (A x)) = true := by
  simp [funcOfMap]

lemma isGraphFunction_funcOfMap {m n N : ℕ} (A : (Fin m → Fin n) → Fin N) :
    IsGraphFunction (Fin.last m) (funcOfMap A) := by
  intro a
  let x : Fin m → Fin n :=
    fun i => Fin.cast (by simp [i.isLt]) (a ⟨i.castSucc, Fin.castSucc_ne_last i⟩)
  let v₀ : ∀ i : Fin (m + 1), NOFDomain m n N i := mkNOFInput x (A x)
  refine ⟨v₀, ⟨?_, ?_⟩, ?_⟩
  · funext ⟨j, hj⟩
    have hlt : j.val < m := by
      have := j.isLt
      have hne : j.val ≠ m := fun h => hj (Fin.ext h)
      omega
    ext
    simp [NOF.view, v₀, mkNOFInput, hlt, x]
  · simp [funcOfMap, v₀]
  · rintro v ⟨hL, hv⟩
    rw [funcOfMap_eq_true_iff] at hv
    have hpref : nofPrefix v = x := by
      funext i
      ext
      have hc := congrFun hL ⟨i.castSucc, Fin.castSucc_ne_last i⟩
      simpa [nofPrefix, x, NOF.view] using congrArg Fin.val hc
    rw [← mkNOFInput_nofPrefix_nofLast v, hv, hpref]

/-- Definition 12 equivalence: `funcOfMap A` is a linjection iff `A` is injective on every line. -/
theorem isLinjection_funcOfMap_iff {m n N : ℕ} (A : (Fin m → Fin n) → Fin N) :
    IsLinjection (funcOfMap A) ↔ IsLineInjective A := by
  constructor
  · rintro ⟨_, huniq⟩ x i a b hab
    let u := mkNOFInput (Function.update x i a) (A (Function.update x i a))
    let v := mkNOFInput (Function.update x i b) (A (Function.update x i b))
    have hvu : NOF.view i.castSucc u = NOF.view i.castSucc v := by
      funext ⟨j, hj⟩
      ext
      by_cases hlt : j.val < m
      · have hne : (⟨j.val, hlt⟩ : Fin m) ≠ i := fun h =>
          hj (Fin.ext (by simpa using congrArg Fin.val h))
        simp [NOF.view, u, v, mkNOFInput, hlt, Function.update_of_ne hne]
      · simp [NOF.view, u, v, mkNOFInput, hlt, hab]
    have hfu : funcOfMap A u = true := by simp [funcOfMap, u]
    have hfv : funcOfMap A v = true := by simp [funcOfMap, v]
    have heq := huniq i.castSucc (NOF.view i.castSucc v) u v hvu rfl hfu hfv
    have hc := congrArg (fun w => nofPrefix w i) heq
    simpa [u, v] using hc
  · intro hinj
    refine ⟨isGraphFunction_funcOfMap A, fun i a u v hu hv hfu hfv => ?_⟩
    rw [funcOfMap_eq_true_iff] at hfu hfv
    by_cases hi : i.val < m
    · let r : Fin m := ⟨i.val, hi⟩
      have hcoord : ∀ j : Fin m, j ≠ r → nofPrefix u j = nofPrefix v j := fun j hj => by
        have hne : j.castSucc ≠ i := fun h => hj (Fin.ext (by
          have := congrArg Fin.val h; simpa [r] using this))
        have hc := (congrFun hu ⟨j.castSucc, hne⟩).trans (congrFun hv ⟨j.castSucc, hne⟩).symm
        ext; simpa [nofPrefix, NOF.view] using congrArg Fin.val hc
      have hlast : nofLast u = nofLast v := by
        have hne : Fin.last m ≠ i := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        have hc := (congrFun hu ⟨Fin.last m, hne⟩).trans (congrFun hv ⟨Fin.last m, hne⟩).symm
        ext; simpa [nofLast, NOF.view] using congrArg Fin.val hc
      have hu_upd : Function.update (nofPrefix u) r (nofPrefix u r) = nofPrefix u :=
        Function.update_eq_self r (nofPrefix u)
      have hv_upd : Function.update (nofPrefix u) r (nofPrefix v r) = nofPrefix v := by
        funext j
        by_cases hj : j = r
        · subst hj; simp
        · simp [hj, hcoord j hj]
      have hAeq : A (Function.update (nofPrefix u) r (nofPrefix u r)) =
          A (Function.update (nofPrefix u) r (nofPrefix v r)) := by
        rw [hu_upd, hv_upd, ← hfu, ← hfv, hlast]
      have hr : nofPrefix u r = nofPrefix v r := hinj (nofPrefix u) r _ _ hAeq
      have hpref : nofPrefix u = nofPrefix v := by
        funext j
        by_cases hj : j = r
        · subst hj; exact hr
        · exact hcoord j hj
      rw [← mkNOFInput_nofPrefix_nofLast u, ← mkNOFInput_nofPrefix_nofLast v, hpref, hlast]
    · have hilast : i = Fin.last m := Fin.ext (by have := i.isLt; simp; omega)
      subst hilast
      have hpref : nofPrefix u = nofPrefix v := by
        funext j
        have hc := (congrFun hu ⟨j.castSucc, Fin.castSucc_ne_last j⟩).trans
          (congrFun hv ⟨j.castSucc, Fin.castSucc_ne_last j⟩).symm
        ext; simpa [nofPrefix, NOF.view] using congrArg Fin.val hc
      rw [← mkNOFInput_nofPrefix_nofLast u, ← mkNOFInput_nofPrefix_nofLast v,
        hfu, hfv, hpref]

/-- Existence of a linjection `[n]^m × [N] → Bool` whenever `1 ≤ m` and `n ≤ N`
(via sum modulo `N`). -/
lemma exists_linjection {m n N : ℕ} (hm : 1 ≤ m) (hnN : n ≤ N) :
    ∃ f : (∀ i : Fin (m + 1), NOFDomain m n N i) → Bool, IsLinjection f := by
  by_cases hN : N = 0
  · subst hN
    have hn : n = 0 := Nat.le_zero.mp hnN
    subst hn
    refine ⟨funcOfMap (fun x => (x ⟨0, hm⟩).elim0), ?_⟩
    rw [isLinjection_funcOfMap_iff]
    intro x i a; exact a.elim0
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    let A : (Fin m → Fin n) → Fin N :=
      fun x => ⟨(∑ i : Fin m, (x i).val) % N, Nat.mod_lt _ hNpos⟩
    refine ⟨funcOfMap A, (isLinjection_funcOfMap_iff A).mpr ?_⟩
    intro x i a b hab
    have hval : (∑ j : Fin m, (Function.update x i a j).val) % N =
        (∑ j : Fin m, (Function.update x i b j).val) % N := congrArg Fin.val hab
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hval
    have hrest : ∑ j ∈ Finset.univ.erase i, (Function.update x i a j).val =
        ∑ j ∈ Finset.univ.erase i, (Function.update x i b j).val := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [(Finset.mem_erase.mp hj).1]
    rw [hrest, Function.update_self, Function.update_self] at hval
    set R := ∑ j ∈ Finset.univ.erase i, (Function.update x i b j).val
    have haN : a.val < N := lt_of_lt_of_le a.isLt hnN
    have hbN : b.val < N := lt_of_lt_of_le b.isLt hnN
    have hdiff : a.val = b.val := by
      rcases le_total a.val b.val with hle | hle
      · have hsub : (b.val + R) - (a.val + R) = b.val - a.val := by omega
        have hdvd : N ∣ (b.val - a.val) := by
          have := (Nat.modEq_iff_dvd' (show a.val + R ≤ b.val + R by omega)).mp hval
          simpa [hsub] using this
        rcases hdvd with ⟨q, hq⟩
        rcases eq_or_ne q 0 with rfl | hq0
        · omega
        · have : N ≤ N * q := Nat.le_mul_of_pos_right N (Nat.pos_of_ne_zero hq0)
          omega
      · have hsub : (a.val + R) - (b.val + R) = a.val - b.val := by omega
        have hdvd : N ∣ (a.val - b.val) := by
          have := (Nat.modEq_iff_dvd' (show b.val + R ≤ a.val + R by omega)).mp hval.symm
          simpa [hsub] using this
        rcases hdvd with ⟨q, hq⟩
        rcases eq_or_ne q 0 with rfl | hq0
        · omega
        · have : N ≤ N * q := Nat.le_mul_of_pos_right N (Nat.pos_of_ne_zero hq0)
          omega
    exact Fin.ext hdiff

/-- Definition 13 (`α_k(n, N)` for `k = m + 1`): maximum of `α(f)` over all linjections
`f : [n]^m × [N] → Bool`. -/
noncomputable def alphaMax (m n N : ℕ) : ℕ :=
  sSup {r : ℕ | ∃ f : (∀ i : Fin (m + 1), NOFDomain m n N i) → Bool,
    IsLinjection f ∧ alpha f = r}

/-- Definition 13 (`χ_k(n, N)` for `k = m + 1`): minimum of `χ(f)` over all linjections
`f : [n]^m × [N] → Bool`. -/
noncomputable def chiMin (m n N : ℕ) : ℕ :=
  sInf {r : ℕ | ∃ f : (∀ i : Fin (m + 1), NOFDomain m n N i) → Bool,
    IsLinjection f ∧ chi f = r}

lemma alphaMax_bddAbove (m n N : ℕ) :
    BddAbove {r : ℕ | ∃ f : (∀ i : Fin (m + 1), NOFDomain m n N i) → Bool,
      IsLinjection f ∧ alpha f = r} := by
  refine ⟨Fintype.card (∀ i : Fin (m + 1), NOFDomain m n N i), ?_⟩
  rintro r ⟨f, -, rfl⟩
  have hne : {c : ℕ | ∃ C : Finset (∀ i : Fin (m + 1), NOFDomain m n N i),
      IsOneMonoCylInter f (C : Set (∀ i : Fin (m + 1), NOFDomain m n N i)) ∧
        C.card = c}.Nonempty :=
    ⟨0, ∅, ⟨by simpa using (isCylinderIntersection_empty (X := NOFDomain m n N)), by simp⟩, rfl⟩
  exact csSup_le hne (fun c ⟨C, _, hc⟩ => hc ▸ C.card_le_univ)

lemma alpha_le_alphaMax {m n N : ℕ}
    {f : (∀ i : Fin (m + 1), NOFDomain m n N i) → Bool} (hf : IsLinjection f) :
    alpha f ≤ alphaMax m n N :=
  le_csSup (alphaMax_bddAbove m n N) ⟨f, hf, rfl⟩

lemma exists_linjection_alpha_eq_alphaMax {m n N : ℕ} (hm : 1 ≤ m) (hnN : n ≤ N) :
    ∃ f : (∀ i : Fin (m + 1), NOFDomain m n N i) → Bool,
      IsLinjection f ∧ alpha f = alphaMax m n N := by
  obtain ⟨f₀, hf₀⟩ := exists_linjection hm hnN
  have hne : {r : ℕ | ∃ f : (∀ i : Fin (m + 1), NOFDomain m n N i) → Bool,
      IsLinjection f ∧ alpha f = r}.Nonempty := ⟨alpha f₀, f₀, hf₀, rfl⟩
  exact Nat.sSup_mem hne (alphaMax_bddAbove m n N)

lemma chiMin_le_chi {m n N : ℕ}
    {f : (∀ i : Fin (m + 1), NOFDomain m n N i) → Bool} (hf : IsLinjection f) :
    chiMin m n N ≤ chi f :=
  Nat.sInf_le ⟨f, hf, rfl⟩

lemma exists_linjection_chi_eq_chiMin {m n N : ℕ} (hm : 1 ≤ m) (hnN : n ≤ N) :
    ∃ f : (∀ i : Fin (m + 1), NOFDomain m n N i) → Bool,
      IsLinjection f ∧ chi f = chiMin m n N := by
  obtain ⟨f₀, hf₀⟩ := exists_linjection hm hnN
  have hne : {r : ℕ | ∃ f : (∀ i : Fin (m + 1), NOFDomain m n N i) → Bool,
      IsLinjection f ∧ chi f = r}.Nonempty := ⟨chi f₀, f₀, hf₀, rfl⟩
  exact Nat.sInf_mem hne

lemma card_ones_of_isGraphFunction {m n N : ℕ}
    {f : (∀ i : Fin (m + 1), NOFDomain m n N i) → Bool}
    (hf : IsGraphFunction (Fin.last m) f) :
    (Finset.univ.filter (fun v => f v = true)).card = n ^ m := by
  classical
  let e : (Fin m → Fin n) → NOF.View (NOFDomain m n N) (Fin.last m) :=
    fun x ⟨j, hj⟩ =>
      have hlt : j.val < m := by
        have := j.isLt
        have hne : j.val ≠ m := fun h => hj (Fin.ext h)
        omega
      Fin.cast (by simp [hlt]) (x ⟨j.val, hlt⟩)
  have hbij : (Finset.univ.filter (fun v => f v = true)).card =
      (Finset.univ : Finset (Fin m → Fin n)).card := by
    refine Finset.card_bij (fun v _ => nofPrefix v)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro u hu v hv heq
      have hfu := (Finset.mem_filter.mp hu).2
      have hfv := (Finset.mem_filter.mp hv).2
      have hv_eq : NOF.view (Fin.last m) u = NOF.view (Fin.last m) v := by
        funext ⟨j, hj⟩
        have hlt : j.val < m := by
          have := j.isLt
          have hne : j.val ≠ m := fun h => hj (Fin.ext h)
          omega
        have hc := congrFun heq ⟨j.val, hlt⟩
        ext
        simpa [NOF.view, nofPrefix] using congrArg Fin.val hc
      exact (eq_graphPoint hf hv_eq hfu).trans (eq_graphPoint hf rfl hfv).symm
    · intro x _
      refine ⟨graphPoint hf (e x),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, graphPoint_eval hf _⟩, ?_⟩
      funext r
      have hmem := congrFun (graphPoint_mem_line hf (e x)) ⟨r.castSucc, Fin.castSucc_ne_last r⟩
      ext
      simpa [nofPrefix, e, NOF.view, r.isLt] using congrArg Fin.val hmem
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Section 2.2 inequality (line 140): `χ_k(n, N) * α_k(n, N) ≥ n ^ (k - 1)` for `k = m + 1 ≥ 2`
and `n ≤ N`. -/
theorem chiMin_mul_alphaMax_ge {m n N : ℕ} (hm : 1 ≤ m) (hnN : n ≤ N) :
    n ^ m ≤ chiMin m n N * alphaMax m n N := by
  have : Nontrivial (Fin (m + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨f, hf, hchi⟩ := exists_linjection_chi_eq_chiMin hm hnN
  calc n ^ m
      = (Finset.univ.filter (fun v => f v = true)).card :=
        (card_ones_of_isGraphFunction hf.1).symm
    _ ≤ chi f * alpha f := card_ones_le_chi_mul_alpha f
    _ = chiMin m n N * alpha f := by rw [hchi]
    _ ≤ chiMin m n N * alphaMax m n N := Nat.mul_le_mul_left _ (alpha_le_alphaMax hf)

end Papers.lipics_itcs_2019_54
