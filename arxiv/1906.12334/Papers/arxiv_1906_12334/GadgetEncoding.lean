module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongxin Zhou, Fan Zhang, Xuemin Lin,
   Wenjie Zhang, Chen Chen, "K-Core Maximization through Edge Additions", arXiv:1906.12334,
   https://arxiv.org/abs/1906.12334. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.SetCover
public import Papers.arxiv_1906_12334.Encoding
public import Papers.arxiv_1906_12334.Gadgets

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Polynomial-Time Graph Encoding of the Maximum Coverage Gadget

This module constructs an explicit `Cslib.Complexity.Graph` representation `buildMcGadgetGraph` of
the unified Maximum Coverage reduction gadget `mcGadgetGraph` from `Gadgets.lean`, establishes a
graph isomorphism `mcGadgetIso` preserving `optFollowers`, and certifies that `buildMcGadgetGraph`
is computable in polynomial time.

## Main definitions

* `Papers.arxiv_1906_12334.memOfLists`: Boolean incidence matrix induced by a list of sets and a
  ground list.
* `Papers.arxiv_1906_12334.buildMcGadgetGraph`: explicit `Cslib.Complexity.Graph` encoding of
  `mcGadgetGraph (memOfLists sets ground) k p`.

## Main results

* `Papers.arxiv_1906_12334.optFollowersGraph_buildMcGadgetGraph`: the encoded gadget has the exact
  same optimal follower count as `mcGadgetGraph (memOfLists sets ground) k p`.
* `Papers.arxiv_1906_12334.computableInPolyTime_buildMcGadgetGraph_comp`: `buildMcGadgetGraph`
  is computable in polynomial time (with loop length `p` given in unary).
-/

public section

namespace Papers.arxiv_1906_12334

open Cslib.Complexity Turing.MultiTapeTM

section GadgetGraphBuilder

private def mId (k d i r : ℕ) : ℕ :=
  (k + 1) + i * (d + 3) + r

private def nId (k c d p j t : ℕ) : ℕ :=
  (k + 1) + c * (d + 3) + j * p + t

/-- Boolean incidence matrix induced by `sets` and `ground`: entry `(i, j)` is `true` iff
`ground[j] ∈ sets[i]`. -/
def memOfLists (sets : List (List ℕ)) (ground : List ℕ) :
    Fin sets.length → Fin ground.length → Bool :=
  fun i j ↦ decide (ground[j] ∈ sets[i])

theorem memOfLists_eq_true_iff {sets : List (List ℕ)} {ground : List ℕ}
    (i : Fin sets.length) (j : Fin ground.length) :
    memOfLists sets ground i j = true ↔ ground[j] ∈ sets[i] := by
  simp [memOfLists]

private def cliqueEdges (k : ℕ) : List (ℕ × ℕ) :=
  (List.range (k + 1)).flatMap fun a ↦
    ((List.range (k + 1)).filter fun b ↦ decide (a ≠ b)).map (a, ·)

private def qmEdges (k : ℕ) (sets : List (List ℕ)) (ground : List ℕ) : List (ℕ × ℕ) :=
  (List.range sets.length).flatMap fun i ↦
    (List.range (ground.length + 3)).flatMap fun r ↦
      let deg :=
        if r < ground.length then
          if decide (ground.getD r 0 ∈ sets.getD i []) then k - 3 else k - 2
        else if r = ground.length + 1 then
          k - 2
        else
          k - 3
      (List.range deg).map fun a ↦ (a, mId k ground.length i r)

private def qnEdges (k c d p : ℕ) : List (ℕ × ℕ) :=
  (List.range d).flatMap fun j ↦
    (List.range p).flatMap fun t ↦
      let deg := if p = 1 then k - 1 else if t = 0 then k - 3 else k - 2
      (List.range deg).map fun a ↦ (a, nId k c d p j t)

private def mCycleEdges (k c d : ℕ) : List (ℕ × ℕ) :=
  (List.range c).flatMap fun i ↦
    (List.range (d + 3)).map fun r ↦
      (mId k d i r, mId k d i (if r + 1 < d + 3 then r + 1 else 0))

private def mnEdges (k : ℕ) (sets : List (List ℕ)) (ground : List ℕ) (p : ℕ) : List (ℕ × ℕ) :=
  if 1 ≤ p then
    (List.range sets.length).flatMap fun i ↦
      ((List.range ground.length).filter fun j ↦
        decide (ground.getD j 0 ∈ sets.getD i [])).map fun j ↦
        (mId k ground.length i j, nId k sets.length ground.length p j 0)
  else
    []

private def nCycleEdges (k c d p : ℕ) : List (ℕ × ℕ) :=
  if 3 ≤ p then
    (List.range d).flatMap fun j ↦
      (List.range p).map fun t ↦
        (nId k c d p j t, nId k c d p j (if t + 1 < p then t + 1 else 0))
  else
    []

/-- Explicit `Cslib.Complexity.Graph` encoding of `mcGadgetGraph (memOfLists sets ground) k p`. -/
def buildMcGadgetGraph (k : ℕ) (sets : List (List ℕ)) (ground : List ℕ) (p : ℕ) :
    Cslib.Complexity.Graph :=
  ⟨List.range ((k + 1) + sets.length * (ground.length + 3) + ground.length * p),
    cliqueEdges k ++ qmEdges k sets ground ++ qnEdges k sets.length ground.length p ++
      mCycleEdges k sets.length ground.length ++ mnEdges k sets ground p ++
      nCycleEdges k sets.length ground.length p⟩

/-! ### Flat-ID bounds, injectivity, and graph isomorphism -/

private lemma mId_bounds {k c d i r : ℕ} (hi : i < c) (hr : r < d + 3) :
    k + 1 ≤ mId k d i r ∧ mId k d i r < (k + 1) + c * (d + 3) := by
  unfold mId
  have h1 : (i + 1) * (d + 3) ≤ c * (d + 3) := Nat.mul_le_mul_right (d + 3) hi
  exact ⟨by omega, by nlinarith⟩

private lemma nId_bounds {k c d p j t : ℕ} (hj : j < d) (ht : t < p) :
    (k + 1) + c * (d + 3) ≤ nId k c d p j t ∧
      nId k c d p j t < (k + 1) + c * (d + 3) + d * p := by
  unfold nId
  have h1 : (j + 1) * p ≤ d * p := Nat.mul_le_mul_right p hj
  exact ⟨by omega, by nlinarith⟩

private lemma mId_inj {k d i₁ i₂ r₁ r₂ : ℕ} (hr₁ : r₁ < d + 3) (hr₂ : r₂ < d + 3)
    (heq : mId k d i₁ r₁ = mId k d i₂ r₂) : i₁ = i₂ ∧ r₁ = r₂ := by
  unfold mId at heq
  have hsub : i₁ * (d + 3) + r₁ = i₂ * (d + 3) + r₂ := by omega
  have h1 : i₁ = i₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (i₁ + 1) * (d + 3) ≤ i₂ * (d + 3) := Nat.mul_le_mul_right (d + 3) hlt
      nlinarith
    · have : (i₂ + 1) * (d + 3) ≤ i₁ * (d + 3) := Nat.mul_le_mul_right (d + 3) hgt
      nlinarith
  exact ⟨h1, by nlinarith⟩

private lemma nId_inj {k c d p j₁ j₂ t₁ t₂ : ℕ} (ht₁ : t₁ < p) (ht₂ : t₂ < p)
    (heq : nId k c d p j₁ t₁ = nId k c d p j₂ t₂) : j₁ = j₂ ∧ t₁ = t₂ := by
  unfold nId at heq
  have hsub : j₁ * p + t₁ = j₂ * p + t₂ := by omega
  have h1 : j₁ = j₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (j₁ + 1) * p ≤ j₂ * p := Nat.mul_le_mul_right p hlt
      nlinarith
    · have : (j₂ + 1) * p ≤ j₁ * p := Nat.mul_le_mul_right p hgt
      nlinarith
  exact ⟨h1, by nlinarith⟩

private lemma succ_ite_eq_mod {L x : ℕ} (hx : x < L) :
    (if x + 1 < L then x + 1 else 0) = (x + 1) % L := by
  split_ifs with h
  · exact (Nat.mod_eq_of_lt h).symm
  · have heq : x + 1 = L := by omega
    rw [heq, Nat.mod_self]

private def gadgetVertToNat {c d k p : ℕ} : GadgetVert c d k p → ℕ
  | .inl a => a.1
  | .inr (.inl (i, r)) => mId k d i.1 r.1
  | .inr (.inr (j, t)) => nId k c d p j.1 t.1

private lemma gadgetVertToNat_lt {c d k p : ℕ} (x : GadgetVert c d k p) :
    gadgetVertToNat x < (k + 1) + c * (d + 3) + d * p := by
  rcases x with a | ⟨i, r⟩ | ⟨j, t⟩
  · simp only [gadgetVertToNat]; have := a.isLt; omega
  · simp only [gadgetVertToNat]
    have h := (mId_bounds i.isLt r.isLt (k := k)).2
    omega
  · simp only [gadgetVertToNat]
    exact (nId_bounds j.isLt t.isLt (k := k) (c := c)).2

private def gadgetVertEquiv {c d k p : ℕ} :
    GadgetVert c d k p ≃ {v // v ∈ List.range ((k + 1) + c * (d + 3) + d * p)} where
  toFun x := ⟨gadgetVertToNat x, List.mem_range.mpr (gadgetVertToNat_lt x)⟩
  invFun v :=
    have hv := List.mem_range.mp v.2
    if h1 : v.1 < k + 1 then
      .inl ⟨v.1, h1⟩
    else if h2 : v.1 < (k + 1) + c * (d + 3) then
      let off := v.1 - (k + 1)
      have hi : off / (d + 3) < c := by
        have hlt : off < (d + 3) * c := by rw [Nat.mul_comm]; omega
        exact Nat.div_lt_of_lt_mul hlt
      .inr (.inl (⟨off / (d + 3), hi⟩, ⟨off % (d + 3), Nat.mod_lt _ (by omega)⟩))
    else
      let off := v.1 - ((k + 1) + c * (d + 3))
      have hp : 0 < p := by
        by_contra h0
        have hmul : d * p = 0 := by rw [show p = 0 by omega, Nat.mul_zero]
        omega
      have hj : off / p < d := by
        have hlt : off < p * d := by rw [Nat.mul_comm]; omega
        exact Nat.div_lt_of_lt_mul hlt
      .inr (.inr (⟨off / p, hj⟩, ⟨off % p, Nat.mod_lt _ hp⟩))
  left_inv x := by
    rcases x with a | ⟨i, r⟩ | ⟨j, t⟩
    · simp only [gadgetVertToNat, a.isLt, ↓reduceDIte]
    · obtain ⟨hlo, hhi⟩ := mId_bounds i.isLt r.isLt (k := k)
      have hn1 : ¬mId k d i.1 r.1 < k + 1 := by omega
      simp only [gadgetVertToNat, hn1, hhi, ↓reduceDIte]
      have hoff : mId k d i.1 r.1 - (k + 1) = r.1 + (d + 3) * i.1 := by
        unfold mId; ring_nf; omega
      have hdiv : (mId k d i.1 r.1 - (k + 1)) / (d + 3) = i.1 := by
        rw [hoff, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt r.isLt, Nat.zero_add]
      have hmod : (mId k d i.1 r.1 - (k + 1)) % (d + 3) = r.1 := by
        rw [hoff, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
      simp only [hdiv, hmod]
    · obtain ⟨hlo, _⟩ := nId_bounds j.isLt t.isLt (k := k) (c := c)
      have hn1 : ¬nId k c d p j.1 t.1 < k + 1 := by omega
      have hn2 : ¬nId k c d p j.1 t.1 < (k + 1) + c * (d + 3) := by omega
      simp only [gadgetVertToNat, hn1, hn2, ↓reduceDIte]
      have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt
      have hoff : nId k c d p j.1 t.1 - ((k + 1) + c * (d + 3)) = t.1 + p * j.1 := by
        unfold nId; ring_nf; omega
      have hdiv : (nId k c d p j.1 t.1 - ((k + 1) + c * (d + 3))) / p = j.1 := by
        rw [hoff, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt t.isLt, Nat.zero_add]
      have hmod : (nId k c d p j.1 t.1 - ((k + 1) + c * (d + 3))) % p = t.1 := by
        rw [hoff, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.isLt]
      simp only [hdiv, hmod]
  right_inv v := by
    apply Subtype.ext
    dsimp only
    split_ifs with h1 h2
    · rfl
    · simp only [gadgetVertToNat, mId]
      have hdm := Nat.div_add_mod (v.1 - (k + 1)) (d + 3)
      rw [Nat.mul_comm] at hdm
      omega
    · simp only [gadgetVertToNat, nId]
      have hdm := Nat.div_add_mod (v.1 - ((k + 1) + c * (d + 3))) p
      rw [Nat.mul_comm] at hdm
      omega

private lemma mem_cliqueEdges_iff {k u v : ℕ} :
    (u, v) ∈ cliqueEdges k ↔ u < k + 1 ∧ v < k + 1 ∧ u ≠ v := by
  simp only [cliqueEdges, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hne⟩, rfl, rfl⟩
    exact ⟨ha, hb, hne⟩
  · rintro ⟨hu, hv, hne⟩
    exact ⟨u, hu, v, ⟨hv, hne⟩, rfl, rfl⟩

private lemma mem_qmEdges_iff {k : ℕ} {sets : List (List ℕ)} {ground : List ℕ} {u v : ℕ} :
    (u, v) ∈ qmEdges k sets ground ↔
      ∃ (i : Fin sets.length) (r : Fin (ground.length + 3)),
        u < mQDeg (memOfLists sets ground) k i r ∧ v = mId k ground.length i.1 r.1 := by
  simp only [qmEdges, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, r, hr, a, ha, rfl, rfl⟩
    refine ⟨⟨i, hi⟩, ⟨r, hr⟩, ?_, rfl⟩
    by_cases hrd : r < ground.length
    · rw [mQDeg_eq_of_lt (memOfLists sets ground) k ⟨i, hi⟩ ⟨r, hr⟩ hrd]
      simp only [hrd, ↓reduceIte, memOfLists] at ha ⊢
      have hgd : ground.getD r 0 = ground[r] := by simp [List.getD_eq_getElem?_getD, hrd]
      have hsd : sets.getD i [] = sets[i] := by simp [List.getD_eq_getElem?_getD, hi]
      rw [hgd, hsd] at ha
      simpa using ha
    · rw [mQDeg_eq_of_ge (memOfLists sets ground) k ⟨i, hi⟩ ⟨r, hr⟩ hrd]
      simp only [hrd, ↓reduceIte] at ha ⊢
      exact ha
  · rintro ⟨i, r, hu, rfl⟩
    refine ⟨i.1, i.isLt, r.1, r.isLt, u, ?_, rfl, rfl⟩
    by_cases hrd : r.1 < ground.length
    · rw [mQDeg_eq_of_lt (memOfLists sets ground) k i r hrd] at hu
      simp only [hrd, ↓reduceIte, memOfLists] at hu ⊢
      have hgd : ground.getD r.1 0 = ground[r.1] := by simp [List.getD_eq_getElem?_getD, hrd]
      have hsd : sets.getD i.1 [] = sets[i.1] := by simp [List.getD_eq_getElem?_getD, i.isLt]
      rw [hgd, hsd]
      simpa using hu
    · rw [mQDeg_eq_of_ge (memOfLists sets ground) k i r hrd] at hu
      simp only [hrd, ↓reduceIte] at hu ⊢
      exact hu

private lemma mem_qnEdges_iff {k c d p u v : ℕ} :
    (u, v) ∈ qnEdges k c d p ↔
      ∃ (j : Fin d) (t : Fin p), u < nQDeg k p t ∧ v = nId k c d p j.1 t.1 := by
  simp only [qnEdges, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, t, ht, a, ha, rfl, rfl⟩
    exact ⟨⟨j, hj⟩, ⟨t, ht⟩, ha, rfl⟩
  · rintro ⟨j, t, hu, rfl⟩
    exact ⟨j.1, j.isLt, t.1, t.isLt, u, hu, rfl, rfl⟩

private lemma mem_mCycleEdges_iff {k c d u v : ℕ} :
    (u, v) ∈ mCycleEdges k c d ↔
      ∃ (i : Fin c) (r : Fin (d + 3)),
        u = mId k d i.1 r.1 ∧ v = mId k d i.1 ((r.1 + 1) % (d + 3)) := by
  simp only [mCycleEdges, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, r, hr, rfl, rfl⟩
    exact ⟨⟨i, hi⟩, ⟨r, hr⟩, rfl, by rw [succ_ite_eq_mod hr]⟩
  · rintro ⟨i, r, rfl, rfl⟩
    exact ⟨i.1, i.isLt, r.1, r.isLt, rfl, by rw [succ_ite_eq_mod r.isLt]⟩

private lemma mem_mnEdges_iff {k : ℕ} {sets : List (List ℕ)} {ground : List ℕ} {p u v : ℕ} :
    (u, v) ∈ mnEdges k sets ground p ↔
      1 ≤ p ∧ ∃ (i : Fin sets.length) (j : Fin ground.length),
        memOfLists sets ground i j = true ∧
          u = mId k ground.length i.1 j.1 ∧ v = nId k sets.length ground.length p j.1 0 := by
  unfold mnEdges
  split_ifs with hp
  · simp only [hp, true_and, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨i, hi, j, ⟨hj, hmem⟩, rfl, rfl⟩
      have hgd : ground.getD j 0 = ground[j] := by simp [List.getD_eq_getElem?_getD, hj]
      have hsd : sets.getD i [] = sets[i] := by simp [List.getD_eq_getElem?_getD, hi]
      rw [hgd, hsd] at hmem
      exact ⟨⟨i, hi⟩, ⟨j, hj⟩, by simpa [memOfLists] using hmem, rfl, rfl⟩
    · rintro ⟨i, j, hmem, rfl, rfl⟩
      refine ⟨i.1, i.isLt, j.1, ⟨j.isLt, ?_⟩, rfl, rfl⟩
      have hgd : ground.getD j.1 0 = ground[j.1] := by simp [List.getD_eq_getElem?_getD, j.isLt]
      have hsd : sets.getD i.1 [] = sets[i.1] := by simp [List.getD_eq_getElem?_getD, i.isLt]
      rw [hgd, hsd]
      simpa [memOfLists] using hmem
  · simp [hp]

private lemma mem_nCycleEdges_iff {k c d p u v : ℕ} :
    (u, v) ∈ nCycleEdges k c d p ↔
      3 ≤ p ∧ ∃ (j : Fin d) (t : Fin p),
        u = nId k c d p j.1 t.1 ∧ v = nId k c d p j.1 ((t.1 + 1) % p) := by
  unfold nCycleEdges
  split_ifs with hp
  · simp only [hp, true_and, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨j, hj, t, ht, rfl, rfl⟩
      exact ⟨⟨j, hj⟩, ⟨t, ht⟩, rfl, by rw [succ_ite_eq_mod ht]⟩
    · rintro ⟨j, t, rfl, rfl⟩
      exact ⟨j.1, j.isLt, t.1, t.isLt, rfl, by rw [succ_ite_eq_mod t.isLt]⟩
  · simp [hp]

private lemma mcGadgetAdj_of_mem_buildEdges {k : ℕ} {sets : List (List ℕ)} {ground : List ℕ}
    {p : ℕ} {x y : GadgetVert sets.length ground.length k p}
    (hmem : (gadgetVertToNat x, gadgetVertToNat y) ∈ (buildMcGadgetGraph k sets ground p).edges) :
    mcGadgetAdj (memOfLists sets ground) k p x y := by
  simp only [buildMcGadgetGraph, List.mem_append, mem_cliqueEdges_iff, mem_qmEdges_iff,
    mem_qnEdges_iff, mem_mCycleEdges_iff, mem_mnEdges_iff, mem_nCycleEdges_iff] at hmem
  rcases hmem with (((((h | h) | h) | h) | h) | h)
  · rcases h with ⟨hu, hv, hne⟩
    rcases x with a | ⟨i, r⟩ | ⟨j, t⟩
    · rcases y with b | ⟨i, r⟩ | ⟨j, t⟩
      · exact fun heq ↦ hne (congrArg Fin.val heq)
      · have := (mId_bounds i.isLt r.isLt (k := k)).1; simp only [gadgetVertToNat] at hv; omega
      · have := (nId_bounds j.isLt t.isLt (k := k) (c := sets.length)).1
        simp only [gadgetVertToNat] at hv; omega
    · have := (mId_bounds i.isLt r.isLt (k := k)).1; simp only [gadgetVertToNat] at hu; omega
    · have := (nId_bounds j.isLt t.isLt (k := k) (c := sets.length)).1
      simp only [gadgetVertToNat] at hu; omega
  · rcases h with ⟨i, r, hu, hv⟩
    have hlt := mQDeg_lt_succ (memOfLists sets ground) k i r
    have hmb := mId_bounds i.isLt r.isLt (k := k)
    rcases x with a | ⟨i₁, r₁⟩ | ⟨j₁, t₁⟩
    · rcases y with b | ⟨i₂, r₂⟩ | ⟨j₂, t₂⟩
      · have := b.isLt; simp only [gadgetVertToNat] at hv; omega
      · simp only [gadgetVertToNat] at hu hv
        obtain ⟨hi, hr⟩ := mId_inj r₂.isLt r.isLt hv
        have hi' : i = i₂ := Fin.ext hi.symm
        have hr' : r = r₂ := Fin.ext hr.symm
        subst hi' hr'
        exact hu
      · have := (nId_bounds j₂.isLt t₂.isLt (k := k) (c := sets.length)).1
        simp only [gadgetVertToNat] at hv; omega
    · have := (mId_bounds i₁.isLt r₁.isLt (k := k)).1; simp only [gadgetVertToNat] at hu; omega
    · have := (nId_bounds j₁.isLt t₁.isLt (k := k) (c := sets.length)).1
      simp only [gadgetVertToNat] at hu; omega
  · rcases h with ⟨j, t, hu, hv⟩
    have hlt := nQDeg_lt_succ k p t
    have hnb := nId_bounds j.isLt t.isLt (k := k) (c := sets.length)
    rcases x with a | ⟨i₁, r₁⟩ | ⟨j₁, t₁⟩
    · rcases y with b | ⟨i₂, r₂⟩ | ⟨j₂, t₂⟩
      · have := b.isLt; simp only [gadgetVertToNat] at hv; omega
      · have := (mId_bounds i₂.isLt r₂.isLt (k := k)).2; simp only [gadgetVertToNat] at hv; omega
      · simp only [gadgetVertToNat] at hu hv
        obtain ⟨hj, ht⟩ := nId_inj t₂.isLt t.isLt hv
        have hj' : j = j₂ := Fin.ext hj.symm
        have ht' : t = t₂ := Fin.ext ht.symm
        subst hj' ht'
        exact hu
    · have := (mId_bounds i₁.isLt r₁.isLt (k := k)).1; simp only [gadgetVertToNat] at hu; omega
    · have := (nId_bounds j₁.isLt t₁.isLt (k := k) (c := sets.length)).1
      simp only [gadgetVertToNat] at hu; omega
  · rcases h with ⟨i, r, hu, hv⟩
    have hmb1 := mId_bounds i.isLt r.isLt (k := k)
    have hmb2 := mId_bounds (d := ground.length) i.isLt (Nat.mod_lt (r.1 + 1) (by omega)) (k := k)
    rcases x with a | ⟨i₁, r₁⟩ | ⟨j₁, t₁⟩
    · have := a.isLt; simp only [gadgetVertToNat] at hu; omega
    · rcases y with b | ⟨i₂, r₂⟩ | ⟨j₂, t₂⟩
      · have := b.isLt; simp only [gadgetVertToNat] at hv; omega
      · simp only [gadgetVertToNat] at hu hv
        obtain ⟨hi1, hr1⟩ := mId_inj r₁.isLt r.isLt hu
        obtain ⟨hi2, hr2⟩ := mId_inj r₂.isLt (Nat.mod_lt _ (by omega)) hv
        exact ⟨Fin.ext (hi1.trans hi2.symm), Or.inl (by rw [hr1, hr2])⟩
      · have := (nId_bounds j₂.isLt t₂.isLt (k := k) (c := sets.length)).1
        simp only [gadgetVertToNat] at hv; omega
    · have := (nId_bounds j₁.isLt t₁.isLt (k := k) (c := sets.length)).1
      simp only [gadgetVertToNat] at hu; omega
  · rcases h with ⟨hp1, i, j, hmem', hu, hv⟩
    have hmb := mId_bounds i.isLt (by omega : j.1 < ground.length + 3) (k := k)
    have hnb := nId_bounds j.isLt (by omega : 0 < p) (k := k) (c := sets.length)
    rcases x with a | ⟨i₁, r₁⟩ | ⟨j₁, t₁⟩
    · have := a.isLt; simp only [gadgetVertToNat] at hu; omega
    · rcases y with b | ⟨i₂, r₂⟩ | ⟨j₂, t₂⟩
      · have := b.isLt; simp only [gadgetVertToNat] at hv; omega
      · have := (mId_bounds i₂.isLt r₂.isLt (k := k)).2; simp only [gadgetVertToNat] at hv; omega
      · simp only [gadgetVertToNat] at hu hv
        obtain ⟨hi, hr⟩ := mId_inj r₁.isLt (by omega : j.1 < ground.length + 3) hu
        obtain ⟨hj, ht⟩ := nId_inj t₂.isLt (by omega : 0 < p) hv
        have hi' : i = i₁ := Fin.ext hi.symm
        have hj' : j = j₂ := Fin.ext hj.symm
        exact ⟨hr.trans hj.symm, ht, by rwa [← hi', ← hj']⟩
    · have := (nId_bounds j₁.isLt t₁.isLt (k := k) (c := sets.length)).1
      simp only [gadgetVertToNat] at hu; omega
  · rcases h with ⟨hp3, j, t, hu, hv⟩
    have hnb1 := nId_bounds j.isLt t.isLt (k := k) (c := sets.length)
    have hnb2 := nId_bounds j.isLt (Nat.mod_lt (t.1 + 1) (by omega : 0 < p))
      (k := k) (c := sets.length)
    rcases x with a | ⟨i₁, r₁⟩ | ⟨j₁, t₁⟩
    · have := a.isLt; simp only [gadgetVertToNat] at hu; omega
    · have := (mId_bounds i₁.isLt r₁.isLt (k := k)).2; simp only [gadgetVertToNat] at hu; omega
    · rcases y with b | ⟨i₂, r₂⟩ | ⟨j₂, t₂⟩
      · have := b.isLt; simp only [gadgetVertToNat] at hv; omega
      · have := (mId_bounds i₂.isLt r₂.isLt (k := k)).2; simp only [gadgetVertToNat] at hv; omega
      · simp only [gadgetVertToNat] at hu hv
        obtain ⟨hj1, ht1⟩ := nId_inj t₁.isLt t.isLt hu
        obtain ⟨hj2, ht2⟩ := nId_inj t₂.isLt (Nat.mod_lt _ (by omega)) hv
        exact ⟨hp3, Fin.ext (hj1.trans hj2.symm), Or.inl (by rw [ht1, ht2])⟩

private lemma mem_buildEdges_of_mcGadgetAdj {k : ℕ} {sets : List (List ℕ)} {ground : List ℕ}
    {p : ℕ} {x y : GadgetVert sets.length ground.length k p}
    (hadj : mcGadgetAdj (memOfLists sets ground) k p x y) :
    (gadgetVertToNat x, gadgetVertToNat y) ∈ (buildMcGadgetGraph k sets ground p).edges ∨
      (gadgetVertToNat y, gadgetVertToNat x) ∈ (buildMcGadgetGraph k sets ground p).edges := by
  simp only [buildMcGadgetGraph, List.mem_append, mem_cliqueEdges_iff, mem_qmEdges_iff,
    mem_qnEdges_iff, mem_mCycleEdges_iff, mem_mnEdges_iff, mem_nCycleEdges_iff]
  rcases x with a | ⟨i₁, r₁⟩ | ⟨j₁, t₁⟩ <;> rcases y with b | ⟨i₂, r₂⟩ | ⟨j₂, t₂⟩ <;>
    simp only [gadgetVertToNat]
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
      ⟨a.isLt, b.isLt, fun h ↦ hadj (Fin.ext h)⟩)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i₂, r₂, hadj, rfl⟩)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨j₂, t₂, hadj, rfl⟩))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i₁, r₁, hadj, rfl⟩)))))
  · rcases hadj with ⟨rfl, h | h⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i₁, r₁, rfl, by rw [h]⟩)))
    · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨i₁, r₂, rfl, by rw [h]⟩)))
  · rcases hadj with ⟨hrj, ht0, hmem⟩
    have hp1 : 1 ≤ p := Nat.lt_of_le_of_lt (Nat.zero_le _) t₂.isLt
    exact Or.inl (Or.inl (Or.inr ⟨hp1, i₁, j₂, hmem, by rw [hrj], by rw [ht0]⟩))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr ⟨j₁, t₁, hadj, rfl⟩))))
  · rcases hadj with ⟨hrj, ht0, hmem⟩
    have hp1 : 1 ≤ p := Nat.lt_of_le_of_lt (Nat.zero_le _) t₁.isLt
    exact Or.inr (Or.inl (Or.inr ⟨hp1, i₂, j₁, hmem, by rw [hrj], by rw [ht0]⟩))
  · rcases hadj with ⟨hp3, rfl, h | h⟩
    · exact Or.inl (Or.inr ⟨hp3, j₁, t₁, rfl, by rw [h]⟩)
    · exact Or.inr (Or.inr ⟨hp3, j₁, t₂, rfl, by rw [h]⟩)

private def mcGadgetIso (k : ℕ) (sets : List (List ℕ)) (ground : List ℕ) (p : ℕ) :
    mcGadgetGraph (memOfLists sets ground) k p ≃g (buildMcGadgetGraph k sets ground p).induced where
  toEquiv := gadgetVertEquiv
  map_rel_iff' := by
    intro x y
    change (buildMcGadgetGraph k sets ground p).toSimpleGraph.Adj
        (gadgetVertToNat x) (gadgetVertToNat y) ↔
      (mcGadgetGraph (memOfLists sets ground) k p).Adj x y
    rw [Cslib.Complexity.Graph.toSimpleGraph_adj]
    constructor
    · rintro ⟨_, h | h⟩
      · exact mcGadgetAdj_of_mem_buildEdges h
      · exact (mcGadgetGraph (memOfLists sets ground) k p).symm.symm _ _
          (mcGadgetAdj_of_mem_buildEdges h)
    · intro hadj
      refine ⟨?_, mem_buildEdges_of_mcGadgetAdj hadj⟩
      intro heq
      have hxy : x = y := gadgetVertEquiv.injective (Subtype.ext heq)
      exact (mcGadgetGraph (memOfLists sets ground) k p).ne_of_adj hadj hxy

/-- The encoded gadget graph `buildMcGadgetGraph` has the exact same optimal follower count as the
abstract gadget `mcGadgetGraph (memOfLists sets ground) k p`. -/
theorem optFollowersGraph_buildMcGadgetGraph (k : ℕ) (sets : List (List ℕ))
    (ground : List ℕ) (p b : ℕ) :
    optFollowersGraph (buildMcGadgetGraph k sets ground p) k b =
      optFollowers (mcGadgetGraph (memOfLists sets ground) k p) k b := by
  rw [optFollowersGraph_eq_optFollowers, optFollowers_congr (mcGadgetIso k sets ground p) k b]

/-! ### Polynomial-time certificates for `buildMcGadgetGraph` -/

private lemma computableInPolyTime_range_nat {α : Type} {enc : α ↪ List Bool} {n : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun x ↦ List.range (n x)) enc (encList encNat) := by
  have h := (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
    (ComputableInPolyTime.unary_range' hn)
  simpa only [Function.comp_def, List.map_id'] using h

private lemma computableInPolyTime_qmEdges (k : ℕ) :
    ComputableInPolyTime
      (fun p : List (List ℕ) × List ℕ ↦ qmEdges k p.1 p.2)
      (encPair encNatSetList (encList encNat)) (encList (encPair encNat encNat)) := by
  unfold qmEdges
  refine ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.unary_range'
      ((ComputableInPolyTime.length_list (encList encNat)).comp (.fst _ _))) ?_
  refine ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.unary_range'
      (ComputableInPolyTime.unary_add'
        ((ComputableInPolyTime.length_list encNat).comp
          ((ComputableInPolyTime.snd _ _).comp (.fst _ _)))
        (.const 3))) ?_
  let encCtx := encPair (encPair (encPair encNatSetList (encList encNat)) encUnary) encUnary
  have hsets : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List ℕ) × ℕ) × ℕ ↦ q.1.1.1) encCtx encNatSetList :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
  have hground : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List ℕ) × ℕ) × ℕ ↦ q.1.1.2) encCtx (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
  have hi : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List ℕ) × ℕ) × ℕ ↦ q.1.2) encCtx encUnary :=
    (ComputableInPolyTime.snd _ _).comp (.fst _ _)
  have hr : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List ℕ) × ℕ) × ℕ ↦ q.2) encCtx encUnary :=
    .snd _ _
  have hd : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List ℕ) × ℕ) × ℕ ↦ q.1.1.2.length) encCtx encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hground
  have hmem : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List ℕ) × ℕ) × ℕ ↦
        decide (q.1.1.2.getD q.2 0 ∈ q.1.1.1.getD q.1.2 [])) encCtx encBool :=
    ComputableInPolyTime.decide_mem
      (ComputableInPolyTime.listGetDWithInput hsets hi [])
      (ComputableInPolyTime.listGetDWithInput hground hr 0)
  have hdeg : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List ℕ) × ℕ) × ℕ ↦
        if q.2 < q.1.1.2.length then
          if decide (q.1.1.2.getD q.2 0 ∈ q.1.1.1.getD q.1.2 []) then k - 3 else k - 2
        else if q.2 = q.1.1.2.length + 1 then k - 2 else k - 3) encCtx encUnary := by
    have hlt : ComputableInPolyTime
        (fun q : ((List (List ℕ) × List ℕ) × ℕ) × ℕ ↦ decide (q.2 < q.1.1.2.length))
        encCtx encBool := ComputableInPolyTime.unary_lt' hr hd
    have heq : ComputableInPolyTime
        (fun q : ((List (List ℕ) × List ℕ) × ℕ) × ℕ ↦ decide (q.2 = q.1.1.2.length + 1))
        encCtx encBool := by
      have hbeq := ComputableInPolyTime.unary_beq hr
        (ComputableInPolyTime.unary_add' hd (.const 1))
      convert hbeq using 1
    simpa only [decide_eq_true_eq] using
      ComputableInPolyTime.ite' hlt
        (ComputableInPolyTime.ite' hmem (.const (k - 3)) (.const (k - 2)))
        (ComputableInPolyTime.ite' heq (.const (k - 2)) (.const (k - 3)))
  refine ComputableInPolyTime.mapWithInput (computableInPolyTime_range_nat hdeg) ?_
  have hm : ComputableInPolyTime
      (fun q : (((List (List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ ↦
        mId k q.1.1.1.2.length q.1.1.2 q.1.2)
      (encPair encCtx encNat) encUnary := by
    unfold mId
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (.const (k + 1))
        (ComputableInPolyTime.unary_mul' (hi.comp (.fst _ _))
          (ComputableInPolyTime.unary_add' (hd.comp (.fst _ _)) (.const 3))))
      (hr.comp (.fst _ _))
  exact (ComputableInPolyTime.snd _ _).prod (ComputableInPolyTime.unary_to_binary.comp hm)

private lemma computableInPolyTime_qnEdges (k : ℕ) :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ ↦ qnEdges k q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encUnary) encUnary) (encList (encPair encNat encNat)) := by
  unfold qnEdges
  refine ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.unary_range' ((ComputableInPolyTime.snd _ _).comp (.fst _ _))) ?_
  refine ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.unary_range' ((ComputableInPolyTime.snd _ _).comp (.fst _ _))) ?_
  let encCtx := encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary
  have hc : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.1.1.1) encCtx encUnary :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
  have hd : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.1.1.2) encCtx encUnary :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
  have hp : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.1.2) encCtx encUnary :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
  have hj : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.2) encCtx encUnary :=
    (ComputableInPolyTime.snd _ _).comp (.fst _ _)
  have ht : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ q.2) encCtx encUnary := .snd _ _
  have hdeg : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦
        if q.1.1.2 = 1 then k - 1 else if q.2 = 0 then k - 3 else k - 2) encCtx encUnary := by
    have hp1 : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ decide (q.1.1.2 = 1)) encCtx encBool := by
      have hbeq := ComputableInPolyTime.unary_beq hp (.const 1)
      convert hbeq using 1
    have ht0 : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ decide (q.2 = 0)) encCtx encBool := by
      have hbeq := ComputableInPolyTime.unary_beq ht (.const 0)
      convert hbeq using 1
    simpa only [decide_eq_true_eq] using
      ComputableInPolyTime.ite' hp1 (.const (k - 1))
        (ComputableInPolyTime.ite' ht0 (.const (k - 3)) (.const (k - 2)))
  refine ComputableInPolyTime.mapWithInput (computableInPolyTime_range_nat hdeg) ?_
  have hn : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦
        nId k q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2)
      (encPair encCtx encNat) encUnary := by
    unfold nId
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (.const (k + 1))
          (ComputableInPolyTime.unary_mul' (hc.comp (.fst _ _))
            (ComputableInPolyTime.unary_add' (hd.comp (.fst _ _)) (.const 3))))
        (ComputableInPolyTime.unary_mul' (hj.comp (.fst _ _)) (hp.comp (.fst _ _))))
      (ht.comp (.fst _ _))
  exact (ComputableInPolyTime.snd _ _).prod (ComputableInPolyTime.unary_to_binary.comp hn)

private lemma computableInPolyTime_mCycleEdges (k : ℕ) :
    ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ mCycleEdges k p.1 p.2)
      (encPair encUnary encUnary) (encList (encPair encNat encNat)) := by
  unfold mCycleEdges
  refine ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.unary_range' (.fst _ _)) ?_
  refine ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.unary_range'
      (ComputableInPolyTime.unary_add' ((ComputableInPolyTime.snd _ _).comp (.fst _ _))
        (.const 3))) ?_
  let encCtx := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary
  have hd : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.1.2) encCtx encUnary :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
  have hi : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.2) encCtx encUnary :=
    (ComputableInPolyTime.snd _ _).comp (.fst _ _)
  have hr : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.2) encCtx encUnary := .snd _ _
  have hnext : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ if q.2 + 1 < q.1.1.2 + 3 then q.2 + 1 else 0)
      encCtx encUnary := by
    have hlt := ComputableInPolyTime.unary_lt'
      (ComputableInPolyTime.unary_add' hr (.const 1))
      (ComputableInPolyTime.unary_add' hd (.const 3))
    simpa only [decide_eq_true_eq] using
      ComputableInPolyTime.ite' hlt (ComputableInPolyTime.unary_add' hr (.const 1)) (.const 0)
  have hbase : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ (k + 1) + q.1.2 * (q.1.1.2 + 3)) encCtx encUnary :=
    ComputableInPolyTime.unary_add' (.const (k + 1))
      (ComputableInPolyTime.unary_mul' hi (ComputableInPolyTime.unary_add' hd (.const 3)))
  exact (ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' hbase hr)).prod
    (ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' hbase hnext))

private lemma computableInPolyTime_mnEdges (k : ℕ) :
    ComputableInPolyTime
      (fun q : (List (List ℕ) × List ℕ) × ℕ ↦ mnEdges k q.1.1 q.1.2 q.2)
      (encPair (encPair encNatSetList (encList encNat)) encUnary)
      (encList (encPair encNat encNat)) := by
  unfold mnEdges
  let encIn := encPair (encPair encNatSetList (encList encNat)) encUnary
  have hcond : ComputableInPolyTime
      (fun q : (List (List ℕ) × List ℕ) × ℕ ↦ decide (1 ≤ q.2)) encIn encBool :=
    ComputableInPolyTime.unary_le' (.const 1) (.snd _ _)
  have hbody : ComputableInPolyTime
      (fun q : (List (List ℕ) × List ℕ) × ℕ ↦
        (List.range q.1.1.length).flatMap fun i ↦
          ((List.range q.1.2.length).filter fun j ↦
            decide (q.1.2.getD j 0 ∈ q.1.1.getD i [])).map fun j ↦
            (mId k q.1.2.length i j, nId k q.1.1.length q.1.2.length q.2 j 0))
      encIn (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.unary_range'
        ((ComputableInPolyTime.length_list (encList encNat)).comp
          ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))) ?_
    have hfilt : ComputableInPolyTime
        (fun q : ((List (List ℕ) × List ℕ) × ℕ) × ℕ ↦
          (List.range q.1.1.2.length).filter fun j ↦
            decide (q.1.1.2.getD j 0 ∈ q.1.1.1.getD q.2 []))
        (encPair encIn encUnary) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput
        (ComputableInPolyTime.unary_range'
          ((ComputableInPolyTime.length_list encNat).comp
            ((ComputableInPolyTime.snd _ _).comp
              ((ComputableInPolyTime.fst _ _).comp (.fst _ _))))) ?_
      have hsets : ComputableInPolyTime
          (fun r : (((List (List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ ↦ r.1.1.1.1)
          (encPair (encPair encIn encUnary) encUnary) encNatSetList :=
        (ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
      have hground : ComputableInPolyTime
          (fun r : (((List (List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ ↦ r.1.1.1.2)
          (encPair (encPair encIn encUnary) encUnary) (encList encNat) :=
        (ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
      have hi : ComputableInPolyTime
          (fun r : (((List (List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ ↦ r.1.2)
          (encPair (encPair encIn encUnary) encUnary) encUnary :=
        (ComputableInPolyTime.snd _ _).comp (.fst _ _)
      exact ComputableInPolyTime.decide_mem
        (ComputableInPolyTime.listGetDWithInput hsets hi [])
        (ComputableInPolyTime.listGetDWithInput hground (.snd _ _) 0)
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    let encCtx := encPair (encPair encIn encUnary) encUnary
    have hc : ComputableInPolyTime
        (fun r : (((List (List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ ↦ r.1.1.1.1.length)
        encCtx encUnary :=
      (ComputableInPolyTime.length_list (encList encNat)).comp
        ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))))
    have hd : ComputableInPolyTime
        (fun r : (((List (List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ ↦ r.1.1.1.2.length)
        encCtx encUnary :=
      (ComputableInPolyTime.length_list encNat).comp
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))))
    have hp : ComputableInPolyTime
        (fun r : (((List (List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ ↦ r.1.1.2)
        encCtx encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
    have hi : ComputableInPolyTime
        (fun r : (((List (List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ ↦ r.1.2)
        encCtx encUnary :=
      (ComputableInPolyTime.snd _ _).comp (.fst _ _)
    have hj : ComputableInPolyTime
        (fun r : (((List (List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ ↦ r.2)
        encCtx encUnary := .snd _ _
    have hm : ComputableInPolyTime
        (fun r : (((List (List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ ↦ mId k r.1.1.1.2.length r.1.2 r.2)
        encCtx encUnary := by
      unfold mId
      exact ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (.const (k + 1))
          (ComputableInPolyTime.unary_mul' hi (ComputableInPolyTime.unary_add' hd (.const 3))))
        hj
    have hn : ComputableInPolyTime
        (fun r : (((List (List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ ↦
          nId k r.1.1.1.1.length r.1.1.1.2.length r.1.1.2 r.2 0)
        encCtx encUnary := by
      unfold nId
      exact ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' (.const (k + 1))
            (ComputableInPolyTime.unary_mul' hc (ComputableInPolyTime.unary_add' hd (.const 3))))
          (ComputableInPolyTime.unary_mul' hj hp))
        (.const 0)
    exact (ComputableInPolyTime.unary_to_binary.comp hm).prod
      (ComputableInPolyTime.unary_to_binary.comp hn)
  simpa only [decide_eq_true_eq] using ComputableInPolyTime.ite' hcond hbody (.const [])

private lemma computableInPolyTime_nCycleEdges (k : ℕ) :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ ↦ nCycleEdges k q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encUnary) encUnary) (encList (encPair encNat encNat)) := by
  unfold nCycleEdges
  let encIn := encPair (encPair encUnary encUnary) encUnary
  have hcond : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ ↦ decide (3 ≤ q.2)) encIn encBool :=
    ComputableInPolyTime.unary_le' (.const 3) (.snd _ _)
  have hbody : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ ↦
        (List.range q.1.2).flatMap fun j ↦
          (List.range q.2).map fun t ↦
            (nId k q.1.1 q.1.2 q.2 j t,
              nId k q.1.1 q.1.2 q.2 j (if t + 1 < q.2 then t + 1 else 0)))
      encIn (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.unary_range' ((ComputableInPolyTime.snd _ _).comp (.fst _ _))) ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.unary_range' ((ComputableInPolyTime.snd _ _).comp (.fst _ _))) ?_
    let encCtx := encPair (encPair encIn encUnary) encUnary
    have hc : ComputableInPolyTime (fun r : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ r.1.1.1.1) encCtx encUnary :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
    have hd : ComputableInPolyTime (fun r : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ r.1.1.1.2) encCtx encUnary :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
    have hp : ComputableInPolyTime (fun r : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ r.1.1.2) encCtx encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
    have hj : ComputableInPolyTime (fun r : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ r.1.2) encCtx encUnary :=
      (ComputableInPolyTime.snd _ _).comp (.fst _ _)
    have ht : ComputableInPolyTime (fun r : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ r.2) encCtx encUnary :=
      .snd _ _
    have hnext : ComputableInPolyTime
        (fun r : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ if r.2 + 1 < r.1.1.2 then r.2 + 1 else 0)
        encCtx encUnary := by
      have hlt := ComputableInPolyTime.unary_lt' (ComputableInPolyTime.unary_add' ht (.const 1)) hp
      simpa only [decide_eq_true_eq] using
        ComputableInPolyTime.ite' hlt (ComputableInPolyTime.unary_add' ht (.const 1)) (.const 0)
    have hbase : ComputableInPolyTime
        (fun r : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦
          (k + 1) + r.1.1.1.1 * (r.1.1.1.2 + 3) + r.1.2 * r.1.1.2)
        encCtx encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (.const (k + 1))
          (ComputableInPolyTime.unary_mul' hc (ComputableInPolyTime.unary_add' hd (.const 3))))
        (ComputableInPolyTime.unary_mul' hj hp)
    exact (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' hbase ht)).prod
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' hbase hnext))
  simpa only [decide_eq_true_eq] using ComputableInPolyTime.ite' hcond hbody (.const [])

/-- Compositional polynomial-time certificate for `buildMcGadgetGraph k` when the loop length `p`
is encoded in unary. -/
theorem computableInPolyTime_buildMcGadgetGraph_comp {α : Type} {enc : α ↪ List Bool}
    {sets : α → List (List ℕ)} {ground : α → List ℕ} {p : α → ℕ} (k : ℕ)
    (hsets : ComputableInPolyTime sets enc encNatSetList)
    (hground : ComputableInPolyTime ground enc (encList encNat))
    (hp : ComputableInPolyTime p enc encUnary) :
    ComputableInPolyTime (fun x ↦ buildMcGadgetGraph k (sets x) (ground x) (p x)) enc encGraph := by
  unfold buildMcGadgetGraph
  have hc : ComputableInPolyTime (fun x ↦ (sets x).length) enc encUnary :=
    (ComputableInPolyTime.length_list (encList encNat)).comp hsets
  have hd : ComputableInPolyTime (fun x ↦ (ground x).length) enc encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hground
  have hV : ComputableInPolyTime
      (fun x ↦ List.range ((k + 1) + (sets x).length * ((ground x).length + 3) +
        (ground x).length * p x)) enc (encList encNat) :=
    computableInPolyTime_range_nat
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (.const (k + 1))
          (ComputableInPolyTime.unary_mul' hc (ComputableInPolyTime.unary_add' hd (.const 3))))
        (ComputableInPolyTime.unary_mul' hd hp))
  have h1 : ComputableInPolyTime
      (fun _ : α ↦ cliqueEdges k) enc (encList (encPair encNat encNat)) := .const (cliqueEdges k)
  have h2 : ComputableInPolyTime
      (fun x ↦ qmEdges k (sets x) (ground x)) enc (encList (encPair encNat encNat)) := by
    simpa only [Function.comp_def] using (computableInPolyTime_qmEdges k).comp (hsets.prod hground)
  have h3 : ComputableInPolyTime
      (fun x ↦ qnEdges k (sets x).length (ground x).length (p x)) enc
      (encList (encPair encNat encNat)) := by
    simpa only [Function.comp_def] using
      (computableInPolyTime_qnEdges k).comp ((hc.prod hd).prod hp)
  have h4 : ComputableInPolyTime
      (fun x ↦ mCycleEdges k (sets x).length (ground x).length) enc
      (encList (encPair encNat encNat)) := by
    simpa only [Function.comp_def] using (computableInPolyTime_mCycleEdges k).comp (hc.prod hd)
  have h5 : ComputableInPolyTime
      (fun x ↦ mnEdges k (sets x) (ground x) (p x)) enc (encList (encPair encNat encNat)) := by
    simpa only [Function.comp_def] using
      (computableInPolyTime_mnEdges k).comp ((hsets.prod hground).prod hp)
  have h6 : ComputableInPolyTime
      (fun x ↦ nCycleEdges k (sets x).length (ground x).length (p x)) enc
      (encList (encPair encNat encNat)) := by
    simpa only [Function.comp_def] using
      (computableInPolyTime_nCycleEdges k).comp ((hc.prod hd).prod hp)
  exact encGraph_mk_polyTime hV
    (ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend'
          (ComputableInPolyTime.listAppend'
            (ComputableInPolyTime.listAppend' h1 h2) h3) h4) h5) h6)

end GadgetGraphBuilder

end Papers.arxiv_1906_12334
