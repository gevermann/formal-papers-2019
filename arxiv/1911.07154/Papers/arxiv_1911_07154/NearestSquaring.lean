module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasamin Nazari, "Sparse Hopsets in
   Congested Clique", arXiv:1911.07154, https://arxiv.org/abs/1911.07154. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1911_07154.LenzenRouting
public import Papers.arxiv_1911_07154.NearestSquaringMath

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `⌊√n⌋`-Nearest-Neighbor Distance Squaring Protocol in Congested Clique

This module implements Phase 1 of the Congested Clique `(1 + ε)`-approximate multi-source shortest
path (`MSSP`) algorithm (`lem:MSSP`, `main.tex:179-181`, Censor-Hillel et al. 2019) in
Yasamin Nazari, *Sparse Hopsets in Congested Clique* (`arXiv:1911.07154`):

* `nearestSquareStepProto`: one step of `⌊√n⌋`-nearest distance squaring in `1481` deterministic
  Congested Clique rounds via virtual-copy load balancing (`≤ 2` copies per host) and three calls
  to `lenzenRoute` (`K = 4, 2, 2`).
* `nearestSquaringSymmProto`: `Nat.clog 2 n` squaring iterations via `repeatClique` followed by a
  1-round symmetrization (`Nat.clog 2 n * 1481 + 1 = O(log n)` rounds), outputting each node's
  exact adjacency row `adjWeight G₁ w₁ u` in the augmented graph `(G₁, w₁)`.

## Main definitions

* `sqCopies`, `sqCopyOffset`, `sqHostOf`, `topMList`: virtual-copy load-balancing schedule.
* `nearestSquareStepProto`: `1481`-round single-step squaring protocol.
* `nearestSquaringSymmProto`: `O(log n)`-round iterated squaring + symmetrization protocol.

## Main results

* `nearestSquareStepProto_correct`: `nearestSquareStepProto` computes `sqStep ⌊√n⌋ D`.
* `nearest_squaring_two_hop_hit`: `nearestSquaringSymmProto` runs in `Nat.clog 2 n * 1481 + 1`
  rounds and outputs the adjacency matrix of `(G₁, w₁)` with exact 2-hop distances to every vertex
  in `topM (graphDist G w u) ⌊√n⌋`.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_1911_07154

universe u

private theorem multiset_filter_sum {ι α : Type*} (p : α → Prop) [DecidablePred p]
    (s : Finset ι) (f : ι → Multiset α) :
    (∑ i ∈ s, f i).filter p = ∑ i ∈ s, (f i).filter p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Multiset.filter_add, ih]

private theorem length_filter_eq_le_one_of_nodup {α : Type*} [DecidableEq α]
    {L : List α} (hnd : L.Nodup) (w : α) :
    (L.filter fun u ↦ decide (u = w)).length ≤ 1 := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    rw [List.filter_cons]
    by_cases haw : a = w
    · subst haw
      have hnil : (rest.filter fun u ↦ decide (u = a)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro u hu
        simp only [decide_eq_true_eq]
        intro heq
        exact hnd.1 (heq ▸ hu)
      simp [hnil]
    · simp [haw, ih hnd.2]

private theorem foldr_min_eq_iInf {α : Type*} (f : α → ℝ≥0∞) (b : ℝ≥0∞) (L : List α) :
    L.foldr (fun p acc ↦ min (f p) acc) b = min b (⨅ p ∈ L, f p) := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldr_cons, ih, List.mem_cons, iInf_or]
    have hsplit : (⨅ p, (⨅ (_ : p = a), f p) ⊓ (⨅ (_ : p ∈ rest), f p)) =
        f a ⊓ (⨅ p ∈ rest, f p) := by
      rw [iInf_inf_eq, iInf_iInf_eq_left]
    rw [hsplit]
    exact min_left_comm (f a) b _

/-! ### Virtual-Copy Load-Balanced Squaring Protocol (`1481` Rounds/Step) -/

/-- Number of virtual copies `⌈deg(x) / m⌉` allocated to vertex `x` for load-balanced `m`-nearest
squaring (`m = ⌊√n⌋`). -/
def sqCopies {V : Type u} [Fintype V] (degFn : V → ℕ) (x : V) : ℕ :=
  let m := Nat.sqrt (Fintype.card V)
  (degFn x + m - 1) / m

/-- Prefix sum of `sqCopies` for vertices preceding `x` in `Fintype.equivFin V`. -/
noncomputable def sqCopyOffset {V : Type u} [Fintype V] (degFn : V → ℕ) (x : V) : ℕ :=
  let n := Fintype.card V
  let eV := Fintype.equivFin V
  ∑ i ∈ Finset.range (eV x).val,
    if h : i < n then sqCopies degFn (eV.symm ⟨i, h⟩) else 0

/-- Deterministic host vertex assigned to virtual copy `(x, j)` (at most `2` copies per host
whenever `∑ x, degFn x ≤ n * ⌊√n⌋`). -/
noncomputable def sqHostOf {V : Type u} [Fintype V] (hn : 1 ≤ Fintype.card V)
    (degFn : V → ℕ) (x : V) (j : ℕ) : V :=
  let n := Fintype.card V
  let eV := Fintype.equivFin V
  eV.symm ⟨((sqCopyOffset degFn x + j) / 2) % n, Nat.mod_lt _ hn⟩

/-- Deterministic list of vertices in `topM d m` ordered by `Fintype.equivFin V`. -/
noncomputable def topMList {V : Type u} [Fintype V] (d : V → ℝ≥0∞) (m : ℕ) : List V := by
  classical
  let eV := Fintype.equivFin V
  exact (List.finRange (Fintype.card V)).filterMap fun i ↦
    if eV.symm i ∈ topM d m then some (eV.symm i) else none

theorem mem_topMList_iff {V : Type u} [Fintype V] (d : V → ℝ≥0∞) (m : ℕ) (v : V) :
    v ∈ topMList d m ↔ v ∈ topM d m := by
  classical
  unfold topMList
  simp only [List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, hi⟩
    split_ifs at hi with h
    · cases hi; exact h
  · intro hv
    refine ⟨(Fintype.equivFin V) v, ?_⟩
    simp [hv]

theorem topMList_nodup {V : Type u} [Fintype V] (d : V → ℝ≥0∞) (m : ℕ) :
    (topMList d m).Nodup := by
  classical
  unfold topMList
  refine (List.nodup_finRange _).filterMap ?_
  intro i₁ i₂ y h1 h2
  split_ifs at h1 with hm1
  · split_ifs at h2 with hm2
    · exact (Fintype.equivFin V).symm.injective
        ((Option.some.inj h1).trans (Option.some.inj h2).symm)
    · simp at h2
  · simp at h1

theorem topMList_length_le {V : Type u} [Fintype V] (d : V → ℝ≥0∞) (m : ℕ) :
    (topMList d m).length ≤ m := by
  classical
  have hsub : (topMList d m).toFinset ⊆ topM d m := by
    intro v hv
    exact (mem_topMList_iff d m v).mp (List.mem_toFinset.mp hv)
  calc (topMList d m).length = (topMList d m).toFinset.card :=
        (List.toFinset_card_of_nodup (topMList_nodup d m)).symm
    _ ≤ (topM d m).card := Finset.card_le_card hsub
    _ ≤ m := card_topM_le d m

private theorem sum_sqCopies_le {V : Type u} [Fintype V] (hn : 1 ≤ Fintype.card V)
    (degFn : V → ℕ) (hsum : ∑ x : V, degFn x ≤ Fintype.card V * Nat.sqrt (Fintype.card V)) :
    ∑ x : V, sqCopies degFn x ≤ 2 * Fintype.card V := by
  let n := Fintype.card V
  let m := Nat.sqrt n
  have hm : 0 < m := Nat.sqrt_pos.mpr hn
  have h1 : ∀ x : V, sqCopies degFn x ≤ degFn x / m + 1 := by
    intro x
    unfold sqCopies
    have hle : degFn x + m - 1 ≤ degFn x + m := by omega
    calc (degFn x + m - 1) / m ≤ (degFn x + m) / m := Nat.div_le_div_right hle
      _ = degFn x / m + 1 := Nat.add_div_right _ hm
  have hdiv : ∑ x : V, degFn x / m ≤ n := by
    have hmul : m * (∑ x : V, degFn x / m) ≤ m * n := by
      calc m * (∑ x : V, degFn x / m)
          = ∑ x : V, m * (degFn x / m) := Finset.mul_sum _ _ _
        _ ≤ ∑ x : V, degFn x := Finset.sum_le_sum fun x _ ↦ Nat.mul_div_le _ _
        _ ≤ n * m := hsum
        _ = m * n := mul_comm n m
    exact Nat.le_of_mul_le_mul_left hmul hm
  calc ∑ x : V, sqCopies degFn x
      ≤ ∑ x : V, (degFn x / m + 1) := Finset.sum_le_sum fun x _ ↦ h1 x
    _ = (∑ x : V, degFn x / m) + n := by rw [Finset.sum_add_distrib]; simp [n]
    _ ≤ n + n := Nat.add_le_add_right hdiv n
    _ = 2 * n := by ring

private theorem sqCopies_le_four_mul_sqrt {V : Type u} [Fintype V] (hn : 1 ≤ Fintype.card V)
    (degFn : V → ℕ) (hdeg : ∀ x, degFn x ≤ Fintype.card V) (x : V) :
    sqCopies degFn x ≤ 4 * Nat.sqrt (Fintype.card V) := by
  let n := Fintype.card V
  let m := Nat.sqrt n
  have hm : 0 < m := Nat.sqrt_pos.mpr hn
  have hn_lt : n < (m + 1) * (m + 1) := Nat.lt_succ_sqrt n
  have hx := hdeg x
  have hnm : n + m - 1 ≤ 4 * m * m := by
    have h1 : n + m ≤ m * m + 3 * m := by nlinarith
    have h2 : m * m + 3 * m ≤ 4 * m * m := by nlinarith
    omega
  have hbound : degFn x + m - 1 ≤ 4 * m * m := by omega
  unfold sqCopies
  calc (degFn x + m - 1) / m ≤ (4 * m * m) / m := Nat.div_le_div_right hbound
    _ = 4 * m := Nat.mul_div_cancel (4 * m) hm

private theorem sqCopyOffset_add_lt {V : Type u} [Fintype V] (hn : 1 ≤ Fintype.card V)
    (degFn : V → ℕ) (hsum : ∑ x : V, degFn x ≤ Fintype.card V * Nat.sqrt (Fintype.card V))
    {x : V} {j : ℕ} (hj : j < sqCopies degFn x) :
    sqCopyOffset degFn x + j < 2 * Fintype.card V := by
  let n := Fintype.card V
  let eV := Fintype.equivFin V
  have hle : sqCopyOffset degFn x + sqCopies degFn x ≤ ∑ y : V, sqCopies degFn y := by
    have hsum_range : ∑ y : V, sqCopies degFn y =
        ∑ i ∈ Finset.range n, if h : i < n then sqCopies degFn (eV.symm ⟨i, h⟩) else 0 := by
      rw [← Fintype.sum_equiv eV.symm (fun i : Fin n ↦ sqCopies degFn (eV.symm i))
        (fun y : V ↦ sqCopies degFn y) (fun _ ↦ rfl)]
      trans (∑ i : Fin n, if h : i.val < n then sqCopies degFn (eV.symm ⟨i.val, h⟩) else 0)
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp
      · exact Fin.sum_univ_eq_sum_range
          (fun i ↦ if h : i < n then sqCopies degFn (eV.symm ⟨i, h⟩) else 0) n
    rw [hsum_range]
    unfold sqCopyOffset
    have hsucc : (∑ i ∈ Finset.range (eV x).val,
          if h : i < n then sqCopies degFn (eV.symm ⟨i, h⟩) else 0) + sqCopies degFn x =
        ∑ i ∈ Finset.range ((eV x).val + 1),
          if h : i < n then sqCopies degFn (eV.symm ⟨i, h⟩) else 0 := by
      rw [Finset.sum_range_succ]
      have hlt : (eV x).val < n := (eV x).isLt
      simp only [hlt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
    rw [hsucc]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (eV x).isLt)
  have htot := sum_sqCopies_le hn degFn hsum
  omega

private theorem sqCopyGlobalIdx_inj {V : Type u} [Fintype V] (degFn : V → ℕ)
    {x₁ x₂ : V} {j₁ j₂ : ℕ}
    (hj₁ : j₁ < sqCopies degFn x₁) (hj₂ : j₂ < sqCopies degFn x₂)
    (heq : sqCopyOffset degFn x₁ + j₁ = sqCopyOffset degFn x₂ + j₂) :
    x₁ = x₂ ∧ j₁ = j₂ := by
  let n := Fintype.card V
  let eV := Fintype.equivFin V
  have hmono : ∀ a b : V, (eV a).val < (eV b).val →
      sqCopyOffset degFn a + sqCopies degFn a ≤ sqCopyOffset degFn b := by
    intro a b hab
    unfold sqCopyOffset
    have hsucc : (∑ i ∈ Finset.range (eV a).val,
          if h : i < n then sqCopies degFn (eV.symm ⟨i, h⟩) else 0) + sqCopies degFn a =
        ∑ i ∈ Finset.range ((eV a).val + 1),
          if h : i < n then sqCopies degFn (eV.symm ⟨i, h⟩) else 0 := by
      rw [Finset.sum_range_succ]
      have hlt : (eV a).val < n := (eV a).isLt
      simp only [hlt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
    rw [hsucc]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)
  rcases lt_trichotomy (eV x₁).val (eV x₂).val with hlt | hval | hgt
  · have := hmono x₁ x₂ hlt; omega
  · have hx : x₁ = x₂ := eV.injective (Fin.ext hval)
    subst hx; exact ⟨rfl, by omega⟩
  · have := hmono x₂ x₁ hgt; omega

private theorem sqHost_copies_card_le_two {V : Type u} [Fintype V] [DecidableEq V]
    (hn : 1 ≤ Fintype.card V) (degFn : V → ℕ)
    (hsum : ∑ x : V, degFn x ≤ Fintype.card V * Nat.sqrt (Fintype.card V)) (h : V) :
    ∑ x : V, ((List.range (sqCopies degFn x)).filter fun j ↦
      decide (sqHostOf hn degFn x j = h)).length ≤ 2 := by
  classical
  let n := Fintype.card V
  let eV := Fintype.equivFin V
  let S : Finset (V × ℕ) :=
    Finset.univ.biUnion fun x : V ↦
      ((Finset.range (sqCopies degFn x)).filter fun j ↦ sqHostOf hn degFn x j = h).image
        (fun j ↦ (x, j))
  have hsum_eq : ∑ x : V, ((List.range (sqCopies degFn x)).filter fun j ↦
      decide (sqHostOf hn degFn x j = h)).length = S.card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
      have hnd : ((List.range (sqCopies degFn x)).filter fun j ↦
          decide (sqHostOf hn degFn x j = h)).Nodup :=
        List.nodup_range.filter _
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1; ext j; simp
    · intro x₁ _ x₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  rw [hsum_eq]
  let idx : V × ℕ → ℕ := fun p ↦ sqCopyOffset degFn p.1 + p.2
  have hinj : Set.InjOn idx (S : Set (V × ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hp₁) with ⟨x₁, _, hx₁⟩
    rcases Finset.mem_image.mp hx₁ with ⟨j₁, hj₁, rfl⟩
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hp₂) with ⟨x₂, _, hx₂⟩
    rcases Finset.mem_image.mp hx₂ with ⟨j₂, hj₂, rfl⟩
    have hpair := sqCopyGlobalIdx_inj degFn
      (Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1) heq
    exact Prod.ext hpair.1 hpair.2
  have hsub : S.image idx ⊆ {2 * (eV h).val, 2 * (eV h).val + 1} := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
    rcases Finset.mem_biUnion.mp hp with ⟨x, _, hx⟩
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    have hjlt : j < sqCopies degFn x := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hhost : sqHostOf hn degFn x j = h := (Finset.mem_filter.mp hj).2
    have hlt2n : sqCopyOffset degFn x + j < 2 * n := sqCopyOffset_add_lt hn degFn hsum hjlt
    have hdiv_lt : (sqCopyOffset degFn x + j) / 2 < n := by omega
    have hdiv_eq : (sqCopyOffset degFn x + j) / 2 = (eV h).val := by
      have := congrArg (fun v ↦ (eV v).val) hhost
      dsimp only [eV, sqHostOf] at this
      rw [Equiv.apply_symm_apply] at this
      dsimp only at this
      rw [Nat.mod_eq_of_lt hdiv_lt] at this
      exact this
    simp only [Finset.mem_insert, Finset.mem_singleton, idx]
    omega
  calc S.card = (S.image idx).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ({2 * (eV h).val, 2 * (eV h).val + 1} : Finset ℕ).card := Finset.card_le_card hsub
    _ ≤ 2 := by
      refine (Finset.card_insert_le _ _).trans ?_
      simp

/-- Stage 1 of `nearestSquareStepProto` (`1` round): every node `u` sends a 1-bit membership
request to every `x ∈ topM (d u) m`, and each `x` collects its requester list `reqList`. -/
noncomputable def sqStage1Proto (V : Type u) [Fintype V] [DecidableEq V] :
    CongestedCliqueProtocol V (V → ℝ≥0∞)
      ((V → ℝ≥0∞) × Option ((V → ℝ≥0∞) × List V)) Bool ((V → ℝ≥0∞) × List V) :=
  let n := Fintype.card V
  let m := Nat.sqrt n
  let eV := Fintype.equivFin V
  oneRoundClique
    (fun _ d x ↦ by classical exact decide (x ∈ topM d m))
    (fun _ d inbox ↦
      (d, (List.finRange n).filterMap fun i ↦
        if inbox (eV.symm i) then some (eV.symm i) else none))

/-- Stage 2 of `nearestSquareStepProto` (`1` round): every node `x` broadcasts its requester count
`reqList.length` to all vertices. -/
noncomputable def sqStage2Proto (V : Type u) [DecidableEq V] :
    CongestedCliqueProtocol V ((V → ℝ≥0∞) × List V)
      (((V → ℝ≥0∞) × List V) × Option ((V → ℝ≥0∞) × List V × (V → ℕ)))
      ℕ ((V → ℝ≥0∞) × List V × (V → ℕ)) :=
  oneRoundClique
    (fun _ st _ ↦ st.2.length)
    (fun _ st inbox ↦ (st.1, st.2, inbox))

/-- Helper: Stage 3 outgoing messages sending `topMList` to each virtual copy host. -/
noncomputable def sqStage3Msgs {V : Type u} [Fintype V] (hn : 1 ≤ Fintype.card V)
    (x : V) (st : (V → ℝ≥0∞) × List V × (V → ℕ)) :
    List (V × ((V × ℕ) × (V × ℝ≥0∞))) :=
  let m := Nat.sqrt (Fintype.card V)
  (List.range (sqCopies st.2.2 x)).flatMap fun j ↦
    (topMList st.1 m).map fun v ↦ (sqHostOf hn st.2.2 x j, ((x, j), (v, st.1 v)))

/-- Helper: Stage 4 outgoing messages assigning each requester to its virtual copy host. -/
noncomputable def sqStage4Msgs {V : Type u} [Fintype V] (hn : 1 ≤ Fintype.card V)
    (x : V) (st : ((V → ℝ≥0∞) × List V × (V → ℕ)) × List ((V × ℕ) × (V × ℝ≥0∞))) :
    List (V × ((V × ℕ) × V)) :=
  let m := Nat.sqrt (Fintype.card V)
  (List.range st.1.2.1.length).filterMap fun r ↦
    st.1.2.1[r]?.map fun u ↦ (sqHostOf hn st.1.2.2 x (r / m), ((x, r / m), u))

/-- Helper: Stage 5 outgoing messages delivering matched `(x, v, D x v)` triples to requesters. -/
noncomputable def sqStage5Msgs {V : Type u} [DecidableEq V]
    (st : (V → ℝ≥0∞) × List ((V × ℕ) × (V × ℝ≥0∞)) × List ((V × ℕ) × V)) :
    List (V × (V × (V × ℝ≥0∞))) :=
  st.2.2.flatMap fun req ↦
    (st.2.1.filter fun p ↦ decide (p.1 = req.1)).map fun p ↦ (req.2, (req.1.1, p.2))

/-- Helper: Stage 5 local min-plus update from received `(x, v, D x v)` answers. -/
noncomputable def sqStage5Combine {V : Type u} [DecidableEq V]
    (d : V → ℝ≥0∞) (ans : List (V × (V × ℝ≥0∞))) : V → ℝ≥0∞ :=
  fun v ↦ ans.foldr (fun p acc ↦ min (if p.2.1 = v then d p.1 + p.2.2 else ⊤) acc) (d v)

/-- **One-Step `⌊√n⌋`-Nearest Distance Squaring Protocol (`1481` rounds)**:
Composes Stages 1–2 (`2` broadcast rounds) with Stages 3–5 (three `lenzenRoute` calls with load
factors `K = 4, 2, 2`, taking `733 + 373 + 373 = 1479` rounds). -/
noncomputable def nearestSquareStepProto (V : Type u) [Fintype V] [DecidableEq V]
    (hn : 1 ≤ Fintype.card V) :=
  let stage3 := carryClique (sqStage3Msgs hn)
    (lenzenRoute V 4 hn ((V × ℕ) × (V × ℝ≥0∞))) (fun _ st out ↦ (st, out))
  let stage4 := carryClique (sqStage4Msgs hn)
    (lenzenRoute V 2 hn ((V × ℕ) × V)) (fun _ st out ↦ (st.1.1, st.2, out))
  let stage5 := carryClique (fun _ st ↦ sqStage5Msgs st)
    (lenzenRoute V 2 hn (V × (V × ℝ≥0∞))) (fun _ st out ↦ sqStage5Combine st.1 out)
  seqClique (sqStage1Proto V) 1 <|
    seqClique (sqStage2Proto V) 1 <|
      seqClique stage3 733 <|
        seqClique stage4 373 <|
          stage5

/-- Exact correctness of `nearestSquareStepProto`: in `1481` deterministic Congested Clique rounds,
every node `u` computes `sqStep ⌊√n⌋ D u`. -/
theorem nearestSquareStepProto_correct {V : Type u} [Fintype V] [DecidableEq V]
    (hn : 1 ≤ Fintype.card V) (D : V → V → ℝ≥0∞) (u : V) :
    (nearestSquareStepProto V hn).runClique D 1481 u =
      sqStep (Nat.sqrt (Fintype.card V)) D u := by
  classical
  let n := Fintype.card V
  let m := Nat.sqrt n
  have hm : 0 < m := Nat.sqrt_pos.mpr hn
  have hm2 : m * m ≤ n := Nat.sqrt_le n
  let eV := Fintype.equivFin V
  let stage3 := carryClique (sqStage3Msgs hn)
    (lenzenRoute V 4 hn ((V × ℕ) × (V × ℝ≥0∞))) (fun _ st out ↦ (st, out))
  let stage4 := carryClique (sqStage4Msgs hn)
    (lenzenRoute V 2 hn ((V × ℕ) × V)) (fun _ st out ↦ (st.1.1, st.2, out))
  let stage5 := carryClique (fun _ st ↦ sqStage5Msgs st)
    (lenzenRoute V 2 hn (V × (V × ℝ≥0∞))) (fun _ st out ↦ sqStage5Combine st.1 out)
  change (seqClique (sqStage1Proto V) 1 (seqClique (sqStage2Proto V) 1
    (seqClique stage3 733 (seqClique stage4 373 stage5)))).runClique D
      (1 + (1 + (733 + (373 + 373)))) u = _
  rw [seqClique_run, seqClique_run, seqClique_run, seqClique_run]
  -- Stage 1 output:
  let out1 := (sqStage1Proto V).runClique D 1
  have hout1_eq : ∀ x, out1 x = (D x, (List.finRange n).filterMap fun i ↦
      if decide (x ∈ topM (D (eV.symm i)) m) then some (eV.symm i) else none) := by
    intro x
    dsimp only [out1, sqStage1Proto]
    rw [oneRoundClique_run]
  let reqList : V → List V := fun x ↦ (out1 x).2
  have hreq_mem : ∀ x w, w ∈ reqList x ↔ x ∈ topM (D w) m := by
    intro x w
    simp only [reqList, hout1_eq x, List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨i, hi⟩
      split_ifs at hi with h
      · cases hi; exact decide_eq_true_eq.mp h
    · intro h
      refine ⟨eV w, ?_⟩
      simp [h]
  have hreq_nodup : ∀ x, (reqList x).Nodup := by
    intro x
    simp only [reqList, hout1_eq x]
    refine (List.nodup_finRange n).filterMap ?_
    intro i₁ i₂ y h1 h2
    split_ifs at h1
    · split_ifs at h2
      · exact eV.symm.injective ((Option.some.inj h1).trans (Option.some.inj h2).symm)
      · simp at h2
    · simp at h1
  have hreq_len_le : ∀ x, (reqList x).length ≤ n := by
    intro x
    simp only [reqList, hout1_eq x]
    exact (List.length_filterMap_le _ _).trans (by simp [n])
  -- Stage 2 output:
  let out2 := (sqStage2Proto V).runClique out1 1
  let degFn : V → ℕ := fun x ↦ (reqList x).length
  have hout2_eq : ∀ x, out2 x = (D x, reqList x, degFn) := by
    intro x
    dsimp only [out2, sqStage2Proto]
    rw [oneRoundClique_run]
    have h1 : (out1 x).1 = D x := by rw [hout1_eq x]
    rw [h1]
  have hdeg_sum : ∑ x : V, degFn x ≤ n * m := by
    have hcard_eq : ∀ x : V, degFn x = (Finset.univ.filter fun w : V ↦ x ∈ topM (D w) m).card := by
      intro x
      rw [show degFn x = (reqList x).toFinset.card from
        (List.toFinset_card_of_nodup (hreq_nodup x)).symm]
      congr 1; ext w; simp [hreq_mem x w]
    simp_rw [hcard_eq, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    calc ∑ w : V, ∑ x : V, (if x ∈ topM (D w) m then 1 else 0)
        = ∑ w : V, (topM (D w) m).card := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          simp [Finset.sum_ite_mem]
      _ ≤ ∑ _w : V, m := Finset.sum_le_sum fun w _ ↦ card_topM_le (D w) m
      _ = n * m := by simp [n]
  -- Stage 3 (`lenzenRoute` with `K = 4`, `733 = 13 + 180 * 4` rounds):
  let msgs3 : V → List (V × ((V × ℕ) × (V × ℝ≥0∞))) := fun x ↦ sqStage3Msgs hn x (out2 x)
  have hmsgs3_eq : ∀ x, msgs3 x = (List.range (sqCopies degFn x)).flatMap fun j ↦
      (topMList (D x) m).map fun v ↦ (sqHostOf hn degFn x j, ((x, j), (v, D x v))) := by
    intro x; simp [msgs3, sqStage3Msgs, hout2_eq x, m, n]
  have hsend3 : ∀ x, (msgs3 x).length ≤ 4 * n := by
    intro x
    rw [hmsgs3_eq x, List.length_flatMap]
    calc ((List.range (sqCopies degFn x)).map fun _ ↦
            ((topMList (D x) m).map _).length).sum
        ≤ ((List.range (sqCopies degFn x)).map fun _ ↦ m).sum := by
          refine List.sum_le_sum fun _ _ ↦ ?_
          rw [List.length_map]; exact topMList_length_le (D x) m
      _ = sqCopies degFn x * m := by simp
      _ ≤ (4 * m) * m := Nat.mul_le_mul_right m (sqCopies_le_four_mul_sqrt hn degFn hreq_len_le x)
      _ = 4 * (m * m) := by ring
      _ ≤ 4 * n := Nat.mul_le_mul_left 4 hm2
  have hrecv3_le : ∀ h, (routedMultiset msgs3 h).card ≤ 2 * m := by
    intro h
    simp_rw [routedMultiset_eq_sum]
    rw [multiset_card_finset_sum]
    calc ∑ x : V, (Multiset.ofList (((msgs3 x).filter fun p ↦ decide (p.1 = h)).map Prod.snd)).card
        ≤ ∑ x : V, (((List.range (sqCopies degFn x)).filter fun j ↦
            decide (sqHostOf hn degFn x j = h)).length * m) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [Multiset.coe_card, List.length_map, hmsgs3_eq x, List.filter_flatMap,
            List.length_flatMap]
          have hfilt_le : ∀ j ∈ List.range (sqCopies degFn x),
              (((topMList (D x) m).map fun v ↦
                  (sqHostOf hn degFn x j, ((x, j), (v, D x v)))).filter
                fun p ↦ decide (p.1 = h)).length ≤
                if sqHostOf hn degFn x j = h then m else 0 := by
            intro j _
            by_cases hEq : sqHostOf hn degFn x j = h
            · simp only [hEq, ↓reduceIte]
              exact (List.length_filter_le _ _).trans
                (by rw [List.length_map]; exact topMList_length_le _ _)
            · simp only [hEq, ↓reduceIte]
              have hnil : (((topMList (D x) m).map fun v ↦
                  (sqHostOf hn degFn x j, ((x, j), (v, D x v)))).filter
                fun p ↦ decide (p.1 = h)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro p hp
                rcases List.mem_map.mp hp with ⟨v, _, rfl⟩
                simp [hEq]
              simp [hnil]
          calc ((List.range (sqCopies degFn x)).map fun j ↦
                (((topMList (D x) m).map _).filter _).length).sum
              ≤ ((List.range (sqCopies degFn x)).map fun j ↦
                  if sqHostOf hn degFn x j = h then m else 0).sum :=
                List.sum_le_sum hfilt_le
            _ = ((List.range (sqCopies degFn x)).filter fun j ↦
                  decide (sqHostOf hn degFn x j = h)).length * m := by
                have haux : ∀ L : List ℕ,
                    (L.map fun j ↦ if sqHostOf hn degFn x j = h then m else 0).sum =
                      (L.filter fun j ↦ decide (sqHostOf hn degFn x j = h)).length * m := by
                  intro L
                  induction L with
                  | nil => simp
                  | cons a rest ihL =>
                    rw [List.map_cons, List.sum_cons, List.filter_cons, ihL]
                    by_cases ha : sqHostOf hn degFn x a = h
                    · simp [ha, Nat.add_mul]; ring
                    · simp [ha]
                exact haux _
      _ = (∑ x : V, ((List.range (sqCopies degFn x)).filter fun j ↦
            decide (sqHostOf hn degFn x j = h)).length) * m := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * m := Nat.mul_le_mul_right m (sqHost_copies_card_le_two hn degFn hdeg_sum h)
  have hrecv3 : ∀ h, (routedMultiset msgs3 h).card ≤ 4 * n := fun h ↦
    (hrecv3_le h).trans (by have : m ≤ n := Nat.sqrt_le_self n; omega)
  let out3 := stage3.runClique out2 733
  have hout3_fst : ∀ h, (out3 h).1 = (D h, reqList h, degFn) := fun h ↦ by
    have hr : out3 h = (out2 h, (lenzenRoute V 4 hn _).runClique msgs3 733 h) :=
      carryClique_run _ _ _ out2 733 h
    rw [hr, hout2_eq h]
  have hout3_ms : ∀ h, Multiset.ofList (out3 h).2 = routedMultiset msgs3 h := fun h ↦ by
    have hr : out3 h = (out2 h, (lenzenRoute V 4 hn _).runClique msgs3 733 h) :=
      carryClique_run _ _ _ out2 733 h
    rw [hr]
    exact lenzen_routing hn (by omega) msgs3 hsend3 hrecv3 h
  have hout3_mem : ∀ h x j v dval,
      ((x, j), (v, dval)) ∈ (out3 h).2 ↔
        j < sqCopies degFn x ∧ sqHostOf hn degFn x j = h ∧ v ∈ topM (D x) m ∧ dval = D x v := by
    intro h x j v dval
    rw [← Multiset.mem_coe, hout3_ms h]
    simp_rw [routedMultiset_eq_sum]
    rw [Multiset.mem_sum]
    constructor
    · rintro ⟨x', _, hx'⟩
      rw [Multiset.mem_coe, List.mem_map] at hx'
      rcases hx' with ⟨p, hp, hpeq⟩
      rw [List.mem_filter, hmsgs3_eq x', List.mem_flatMap] at hp
      rcases hp.1 with ⟨j', hj', hv'⟩
      rcases List.mem_map.mp hv' with ⟨v', hv'mem, rfl⟩
      have hhost : sqHostOf hn degFn x' j' = h := decide_eq_true_eq.mp hp.2
      simp only [Prod.mk.injEq] at hpeq
      rcases hpeq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact ⟨List.mem_range.mp hj', hhost, (mem_topMList_iff (D x') m v').mp hv'mem, rfl⟩
    · rintro ⟨hj, hhost, hv, rfl⟩
      refine ⟨x, Finset.mem_univ x, ?_⟩
      rw [Multiset.mem_coe, List.mem_map]
      refine ⟨(h, ((x, j), (v, D x v))), ?_, rfl⟩
      rw [List.mem_filter]
      refine ⟨?_, by simp⟩
      rw [hmsgs3_eq x, List.mem_flatMap]
      refine ⟨j, List.mem_range.mpr hj, List.mem_map.mpr ?_⟩
      exact ⟨v, (mem_topMList_iff (D x) m v).mpr hv, by simp [hhost]⟩
  have hout3_tag_len : ∀ h x j,
      ((out3 h).2.filter fun p ↦ decide (p.1 = (x, j))).length ≤ m := by
    intro h x j
    have hcard : ((out3 h).2.filter fun p ↦ decide (p.1 = (x, j))).length =
        ((Multiset.ofList (out3 h).2).filter fun p ↦ p.1 = (x, j)).card := by
      simp [Multiset.filter_coe]
    rw [hcard, hout3_ms h]
    simp_rw [routedMultiset_eq_sum]
    rw [multiset_filter_sum, Finset.sum_eq_single x]
    · rw [Multiset.filter_coe, Multiset.coe_card, List.filter_map, List.length_map, hmsgs3_eq x,
        List.filter_flatMap, List.filter_flatMap, List.length_flatMap]
      have hsum_range : ∀ L : List ℕ, L.Nodup →
          (L.map fun j' ↦
            ((((topMList (D x) m).map fun v ↦
                (sqHostOf hn degFn x j', ((x, j'), (v, D x v)))).filter
              fun p ↦ decide (p.1 = h)).filter
              fun p ↦ decide (p.2.1 = (x, j))).length).sum ≤ m := by
        intro L hnd
        induction L with
        | nil => simp
        | cons a rest ihL =>
          rw [List.nodup_cons] at hnd
          rw [List.map_cons, List.sum_cons]
          by_cases haj : a = j
          · subst haj
            have hrest0 : (rest.map fun j' ↦
                ((((topMList (D x) m).map fun v ↦
                    (sqHostOf hn degFn x j', ((x, j'), (v, D x v)))).filter
                  fun p ↦ decide (p.1 = h)).filter
                  fun p ↦ decide (p.2.1 = (x, a))).length).sum = 0 := by
              rw [List.sum_eq_zero_iff]
              intro k hk
              rcases List.mem_map.mp hk with ⟨j', hj', rfl⟩
              have hne : j' ≠ a := fun heq ↦ hnd.1 (heq ▸ hj')
              have hnil : ((((topMList (D x) m).map fun v ↦
                    (sqHostOf hn degFn x j', ((x, j'), (v, D x v)))).filter
                  fun p ↦ decide (p.1 = h)).filter
                  fun p ↦ decide (p.2.1 = (x, a))) = [] := by
                rw [List.filter_eq_nil_iff]
                intro p hp
                rcases List.mem_map.mp (List.mem_filter.mp hp).1 with ⟨v, _, rfl⟩
                simp [hne]
              simp [hnil]
            rw [hrest0, add_zero]
            exact ((List.length_filter_le _ _).trans (List.length_filter_le _ _)).trans
              (by rw [List.length_map]; exact topMList_length_le _ _)
          · have hnil : ((((topMList (D x) m).map fun v ↦
                  (sqHostOf hn degFn x a, ((x, a), (v, D x v)))).filter
                fun p ↦ decide (p.1 = h)).filter
                fun p ↦ decide (p.2.1 = (x, j))) = [] := by
              rw [List.filter_eq_nil_iff]
              intro p hp
              rcases List.mem_map.mp (List.mem_filter.mp hp).1 with ⟨v, _, rfl⟩
              simp [haj]
            rw [hnil, List.length_nil, zero_add]
            exact ihL hnd.2
      exact hsum_range _ List.nodup_range
    · intro x' _ hne
      rw [Multiset.filter_coe]
      have hnil : (((msgs3 x').filter fun p ↦ decide (p.1 = h)).map Prod.snd).filter
          (fun p ↦ decide (p.1 = (x, j))) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp
        rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
        rw [List.mem_filter, hmsgs3_eq x', List.mem_flatMap] at hq
        rcases hq.1 with ⟨j', _, hv'⟩
        rcases List.mem_map.mp hv' with ⟨v', _, rfl⟩
        simp [hne]
      simp [hnil]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  -- Stage 4 (`lenzenRoute` with `K = 2`, `373 = 13 + 180 * 2` rounds):
  let msgs4 : V → List (V × ((V × ℕ) × V)) := fun x ↦ sqStage4Msgs hn x (out3 x)
  have hmsgs4_eq : ∀ x, msgs4 x = (List.range (reqList x).length).filterMap fun r ↦
      (reqList x)[r]?.map fun w ↦ (sqHostOf hn degFn x (r / m), ((x, r / m), w)) := by
    intro x; simp [msgs4, sqStage4Msgs, hout3_fst x, m, n]
  have hsend4 : ∀ x, (msgs4 x).length ≤ 2 * n := fun x ↦ by
    rw [hmsgs4_eq x]
    exact ((List.length_filterMap_le _ _).trans
      (by simp only [List.length_range]; exact hreq_len_le x)).trans (by omega)
  have hdiv_lt_copies : ∀ x r, r < (reqList x).length → r / m < sqCopies degFn x := by
    intro x r hr
    unfold sqCopies degFn
    change r / m < ((reqList x).length + m - 1) / m
    have h1 : (r / m) * m ≤ r := by rw [mul_comm]; exact Nat.mul_div_le r m
    have h2 : (r / m + 1) * m ≤ (reqList x).length + m - 1 := by
      have : (r / m + 1) * m = (r / m) * m + m := by ring
      omega
    have h3 : r / m + 1 ≤ ((reqList x).length + m - 1) / m := by
      rw [← Nat.mul_div_cancel (r / m + 1) hm]
      exact Nat.div_le_div_right h2
    omega
  have hrecv4_le : ∀ h, (routedMultiset msgs4 h).card ≤ 2 * m := by
    intro h
    simp_rw [routedMultiset_eq_sum]
    rw [multiset_card_finset_sum]
    calc ∑ x : V, (Multiset.ofList (((msgs4 x).filter fun p ↦ decide (p.1 = h)).map Prod.snd)).card
        ≤ ∑ x : V, (((List.range (sqCopies degFn x)).filter fun j ↦
            decide (sqHostOf hn degFn x j = h)).length * m) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [Multiset.coe_card, List.length_map, hmsgs4_eq x]
          have hsub_len : (((List.range (reqList x).length).filterMap fun r ↦
              (reqList x)[r]?.map fun w ↦
                (sqHostOf hn degFn x (r / m), ((x, r / m), w))).filter
              fun p ↦ decide (p.1 = h)).length ≤
              ((List.range (reqList x).length).filter fun r ↦
                decide (sqHostOf hn degFn x (r / m) = h)).length := by
            have haux : ∀ L : List ℕ,
                ((L.filterMap fun r ↦
                    (reqList x)[r]?.map fun w ↦
                      (sqHostOf hn degFn x (r / m), ((x, r / m), w))).filter
                  fun p ↦ decide (p.1 = h)).length ≤
                (L.filter fun r ↦ decide (sqHostOf hn degFn x (r / m) = h)).length := by
              intro L
              induction L with
              | nil => simp
              | cons r rest ihL =>
                rw [List.filterMap_cons, List.filter_cons]
                cases (reqList x)[r]? with
                | none =>
                  simp only [Option.map_none]
                  exact ihL.trans (by split_ifs <;> simp)
                | some w =>
                  simp only [Option.map_some, List.filter_cons]
                  by_cases hr : sqHostOf hn degFn x (r / m) = h
                  · simp [hr]; omega
                  · simp [hr]; omega
            exact haux _
          refine hsub_len.trans ?_
          let Rset := (Finset.range (reqList x).length).filter fun r ↦
            sqHostOf hn degFn x (r / m) = h
          let Jset := (Finset.range (sqCopies degFn x)).filter fun j ↦
            sqHostOf hn degFn x j = h
          have hcardL : ((List.range (reqList x).length).filter fun r ↦
              decide (sqHostOf hn degFn x (r / m) = h)).length = Rset.card := by
            rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
            congr 1; ext r; simp [Rset]
          have hcardJ : ((List.range (sqCopies degFn x)).filter fun j ↦
              decide (sqHostOf hn degFn x j = h)).length = Jset.card := by
            rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
            congr 1; ext j; simp [Jset]
          rw [hcardL, hcardJ]
          have hsub : Rset ⊆ Jset.biUnion fun j ↦
              (Finset.range m).image fun rem ↦ j * m + rem := by
            intro r hr
            rw [Finset.mem_filter, Finset.mem_range] at hr
            rw [Finset.mem_biUnion]
            refine ⟨r / m, ?_,
              Finset.mem_image.mpr ⟨r % m, Finset.mem_range.mpr (Nat.mod_lt _ hm), ?_⟩⟩
            · rw [Finset.mem_filter, Finset.mem_range]
              exact ⟨hdiv_lt_copies x r hr.1, hr.2⟩
            · have := Nat.div_add_mod r m
              rw [mul_comm]; omega
          calc Rset.card
              ≤ (Jset.biUnion fun j ↦ (Finset.range m).image fun rem ↦ j * m + rem).card :=
                Finset.card_le_card hsub
            _ ≤ ∑ j ∈ Jset, ((Finset.range m).image fun rem ↦ j * m + rem).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _j ∈ Jset, m := Finset.sum_le_sum fun j _ ↦
                Finset.card_image_le.trans (by simp)
            _ = Jset.card * m := by simp
      _ = (∑ x : V, ((List.range (sqCopies degFn x)).filter fun j ↦
            decide (sqHostOf hn degFn x j = h)).length) * m := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * m := Nat.mul_le_mul_right m (sqHost_copies_card_le_two hn degFn hdeg_sum h)
  have hrecv4 : ∀ h, (routedMultiset msgs4 h).card ≤ 2 * n := fun h ↦
    (hrecv4_le h).trans (by have : m ≤ n := Nat.sqrt_le_self n; omega)
  let out4 := stage4.runClique out3 373
  have hout4_eq : ∀ h, out4 h =
      (D h, (out3 h).2, (lenzenRoute V 2 hn _).runClique msgs4 373 h) := fun h ↦ by
    dsimp only [out4, stage4]
    rw [carryClique_run, hout3_fst h]
  have hout4_ms : ∀ h, Multiset.ofList (out4 h).2.2 = routedMultiset msgs4 h := fun h ↦ by
    rw [hout4_eq h]
    exact lenzen_routing hn (by omega) msgs4 hsend4 hrecv4 h
  have hout4_mem : ∀ h x j w,
      ((x, j), w) ∈ (out4 h).2.2 ↔
        ∃ r < (reqList x).length, (reqList x)[r]? = some w ∧ r / m = j ∧
          sqHostOf hn degFn x j = h := by
    intro h x j w
    rw [← Multiset.mem_coe, hout4_ms h]
    simp_rw [routedMultiset_eq_sum]
    rw [Multiset.mem_sum]
    constructor
    · rintro ⟨x', _, hx'⟩
      rw [Multiset.mem_coe, List.mem_map] at hx'
      rcases hx' with ⟨p, hp, hpeq⟩
      rw [List.mem_filter, hmsgs4_eq x', List.mem_filterMap] at hp
      rcases hp.1 with ⟨r, hr, hrmap⟩
      cases hget : (reqList x')[r]? with
      | none => simp [hget] at hrmap
      | some w' =>
        simp only [hget, Option.map_some, Option.some.injEq] at hrmap
        subst hrmap
        have hhost : sqHostOf hn degFn x' (r / m) = h := decide_eq_true_eq.mp hp.2
        simp only [Prod.mk.injEq] at hpeq
        rcases hpeq with ⟨⟨rfl, rfl⟩, rfl⟩
        exact ⟨r, List.mem_range.mp hr, hget, rfl, hhost⟩
    · rintro ⟨r, hr, hget, rfl, hhost⟩
      refine ⟨x, Finset.mem_univ x, ?_⟩
      rw [Multiset.mem_coe, List.mem_map]
      refine ⟨(h, ((x, r / m), w)), ?_, rfl⟩
      rw [List.mem_filter]
      refine ⟨?_, by simp⟩
      rw [hmsgs4_eq x, List.mem_filterMap]
      exact ⟨r, List.mem_range.mpr hr, by simp [hget, hhost]⟩
  -- Stage 5 (`lenzenRoute` with `K = 2`, `373` rounds):
  let msgs5 : V → List (V × (V × (V × ℝ≥0∞))) := fun h ↦ sqStage5Msgs (out4 h)
  have hsend5 : ∀ h, (msgs5 h).length ≤ 2 * n := fun h ↦ by
    unfold msgs5 sqStage5Msgs
    rw [List.length_flatMap]
    have hlen_reqs : (out4 h).2.2.length ≤ 2 * m := by
      have : (out4 h).2.2.length = (Multiset.ofList (out4 h).2.2).card := by simp
      rw [this, hout4_ms h]
      exact hrecv4_le h
    calc ((out4 h).2.2.map fun req ↦
            (((out4 h).2.1.filter fun p ↦ decide (p.1 = req.1)).map _).length).sum
        ≤ ((out4 h).2.2.map fun _ ↦ m).sum := by
          refine List.sum_le_sum fun req _ ↦ ?_
          rw [List.length_map, hout4_eq h]
          exact hout3_tag_len h req.1.1 req.1.2
      _ = (out4 h).2.2.length * m := by simp
      _ ≤ (2 * m) * m := Nat.mul_le_mul_right m hlen_reqs
      _ = 2 * (m * m) := by ring
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 hm2
  have hrecv5 : ∀ w, (routedMultiset msgs5 w).card ≤ 2 * n := fun w ↦ by
    simp_rw [routedMultiset_eq_sum]
    rw [multiset_card_finset_sum]
    have hcard_w : ∀ h : V,
        (Multiset.ofList (((msgs5 h).filter fun p ↦ decide (p.1 = w)).map Prod.snd)).card ≤
          ((out4 h).2.2.filter fun req ↦ decide (req.2 = w)).length * m := by
      intro h
      rw [Multiset.coe_card, List.length_map]
      unfold msgs5 sqStage5Msgs
      rw [List.filter_flatMap, List.length_flatMap]
      have haux : ∀ L : List ((V × ℕ) × V),
          (L.map fun req ↦
            ((((out4 h).2.1.filter fun p ↦ decide (p.1 = req.1)).map fun p ↦
                (req.2, (req.1.1, p.2))).filter fun q ↦ decide (q.1 = w)).length).sum ≤
          (L.filter fun req ↦ decide (req.2 = w)).length * m := by
        intro L
        induction L with
        | nil => simp
        | cons req rest ihL =>
          rw [List.map_cons, List.sum_cons, List.filter_cons]
          by_cases hreqw : req.2 = w
          · simp only [hreqw, decide_true, ↓reduceIte, List.length_cons, Nat.add_mul, one_mul]
            have h1 : ((((out4 h).2.1.filter fun p ↦ decide (p.1 = req.1)).map fun p ↦
                (w, (req.1.1, p.2))).filter fun q ↦ decide (q.1 = w)).length ≤ m := by
              refine (List.length_filter_le _ _).trans ?_
              rw [List.length_map, hout4_eq h]
              exact hout3_tag_len h req.1.1 req.1.2
            omega
          · simp only [hreqw, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hnil : ((((out4 h).2.1.filter fun p ↦ decide (p.1 = req.1)).map fun p ↦
                (req.2, (req.1.1, p.2))).filter fun q ↦ decide (q.1 = w)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro q hq
              rcases List.mem_map.mp hq with ⟨_, _, rfl⟩
              simp [hreqw]
            rw [hnil, List.length_nil, zero_add]
            exact ihL
      exact haux _
    have hsum_reqs : ∑ h : V, ((out4 h).2.2.filter fun req ↦ decide (req.2 = w)).length ≤ m := by
      have hms_sum : ∑ h : V, ((out4 h).2.2.filter fun req ↦ decide (req.2 = w)).length =
          ∑ x : V, ((msgs4 x).filter fun p ↦ decide (p.2.2 = w)).length := by
        have hstep : ∀ h : V, ((out4 h).2.2.filter fun req ↦ decide (req.2 = w)).length =
            ((routedMultiset msgs4 h).filter fun req ↦ req.2 = w).card := by
          intro h
          rw [← hout4_ms h, Multiset.filter_coe, Multiset.coe_card]
        simp_rw [hstep]
        simp_rw [routedMultiset_eq_sum]
        simp_rw [multiset_filter_sum, multiset_card_finset_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have haux : ∀ L : List (V × ((V × ℕ) × V)),
            ∑ h : V, ((Multiset.ofList ((L.filter fun p ↦ decide (p.1 = h)).map Prod.snd)).filter
              fun req ↦ req.2 = w).card = (L.filter fun p ↦ decide (p.2.2 = w)).length := by
          intro L
          induction L with
          | nil => simp
          | cons a rest ihL =>
            rw [List.filter_cons]
            have hcons : ∀ h : V,
                ((Multiset.ofList (((a :: rest).filter
                    fun (p : V × ((V × ℕ) × V)) ↦ decide (p.1 = h)).map Prod.snd)).filter
                  fun req ↦ req.2 = w).card =
                (if a.1 = h ∧ a.2.2 = w then 1 else 0) +
                ((Multiset.ofList ((rest.filter
                    fun (p : V × ((V × ℕ) × V)) ↦ decide (p.1 = h)).map Prod.snd)).filter
                  fun req ↦ req.2 = w).card := by
              intro h
              rw [List.filter_cons]
              by_cases ha1 : a.1 = h
              · by_cases ha2 : a.2.2 = w
                · simp [ha1, ha2, Multiset.filter_coe]; omega
                · simp [ha1, ha2, Multiset.filter_coe]
              · simp [ha1]
            simp_rw [hcons]
            rw [Finset.sum_add_distrib, ihL]
            by_cases ha2 : a.2.2 = w
            · have h1 : (∑ h : V, if a.1 = h ∧ a.2.2 = w then 1 else 0) = 1 := by
                rw [Finset.sum_eq_single a.1]
                · simp [ha2]
                · intro h _ hne; simp [Ne.symm hne]
                · intro h; exact absurd (Finset.mem_univ a.1) h
              rw [h1]
              simp only [ha2, decide_true, ↓reduceIte, List.length_cons]
              omega
            · have h0 : (∑ h : V, if a.1 = h ∧ a.2.2 = w then 1 else 0) = 0 :=
                Finset.sum_eq_zero fun h _ ↦ by simp [ha2]
              rw [h0]
              simp only [ha2, decide_false, Bool.false_eq_true, ↓reduceIte]
              omega
        exact haux (msgs4 x)
      rw [hms_sum]
      calc ∑ x : V, ((msgs4 x).filter fun p ↦ decide (p.2.2 = w)).length
          ≤ ∑ x : V, (if x ∈ topM (D w) m then 1 else 0) := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            by_cases hx : x ∈ topM (D w) m
            · simp only [hx, ↓reduceIte]
              rw [hmsgs4_eq x]
              have hmap_eq : ((List.range (reqList x).length).filterMap fun r ↦
                  (reqList x)[r]?.map fun u' ↦
                    (sqHostOf hn degFn x (r / m), ((x, r / m), u'))).map (fun p ↦ p.2.2) =
                  reqList x := by
                have haux : ∀ (L : List ℕ),
                    ((L.filterMap fun r ↦ (reqList x)[r]?.map fun u' ↦
                      (sqHostOf hn degFn x (r / m), ((x, r / m), u'))).map fun p ↦ p.2.2) =
                    L.filterMap fun r ↦ (reqList x)[r]? := by
                  intro L
                  induction L with
                  | nil => simp
                  | cons r rest ihL =>
                    rw [List.filterMap_cons]
                    cases hget : (reqList x)[r]? with
                    | none => simp [hget, ihL]
                    | some u' => simp [hget, ihL]
                rw [haux]
                have hfm : ((List.range (reqList x).length).filterMap fun r ↦
                    (reqList x)[r]?) = reqList x := by
                  have haux2 : ∀ (L : List V),
                      ((List.range L.length).filterMap fun r ↦ L[r]?) = L := by
                    intro L
                    induction L with
                    | nil => simp
                    | cons a rest ihL =>
                      rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons,
                        List.filterMap_map]
                      simpa [Function.comp_def] using ihL
                  exact haux2 (reqList x)
                exact hfm
              have hlen_f := congrArg (fun L : List V ↦ (L.filter fun u' ↦ decide (u' = w)).length)
                hmap_eq
              rw [List.filter_map, List.length_map] at hlen_f
              exact (le_of_eq hlen_f).trans (length_filter_eq_le_one_of_nodup (hreq_nodup x) w)
            · simp only [hx, ↓reduceIte]
              have hnil : ((msgs4 x).filter fun p ↦ decide (p.2.2 = w)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro p hp
                rw [hmsgs4_eq x, List.mem_filterMap] at hp
                rcases hp with ⟨r, _, hrmap⟩
                cases hget : (reqList x)[r]? with
                | none => simp [hget] at hrmap
                | some w' =>
                  simp only [hget, Option.map_some, Option.some.injEq] at hrmap
                  subst hrmap
                  have hmem : w' ∈ reqList x := List.mem_of_getElem? hget
                  have hne : w' ≠ w := fun heq ↦ hx ((hreq_mem x w).mp (heq ▸ hmem))
                  simp [hne]
              simp [hnil]
        _ = (topM (D w) m).card := by simp [Finset.sum_ite_mem]
        _ ≤ m := card_topM_le (D w) m
    calc ∑ h : V, (Multiset.ofList (((msgs5 h).filter fun p ↦ decide (p.1 = w)).map Prod.snd)).card
        ≤ ∑ h : V, (((out4 h).2.2.filter fun req ↦ decide (req.2 = w)).length * m) :=
          Finset.sum_le_sum fun h _ ↦ hcard_w h
      _ = (∑ h : V, ((out4 h).2.2.filter fun req ↦ decide (req.2 = w)).length) * m :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ m * m := Nat.mul_le_mul_right m hsum_reqs
      _ ≤ 2 * n := by omega
  -- Stage 5 output equals `sqStep m D u`:
  let recv5 := (lenzenRoute V 2 hn (V × (V × ℝ≥0∞))).runClique msgs5 373 u
  have hstage5 : stage5.runClique out4 373 u = sqStage5Combine (D u) recv5 := by
    have hr := carryClique_run (fun _ st ↦ sqStage5Msgs st) (lenzenRoute V 2 hn _)
      (fun _ st out ↦ sqStage5Combine st.1 out) out4 373 u
    change stage5.runClique out4 373 u = _
    rw [hr, hout4_eq u]
  have hrecv5_mem : ∀ x v dval,
      (x, (v, dval)) ∈ recv5 ↔ x ∈ topM (D u) m ∧ v ∈ topM (D x) m ∧ dval = D x v := by
    intro x v dval
    have hms : Multiset.ofList recv5 = routedMultiset msgs5 u :=
      lenzen_routing hn (by omega) msgs5 hsend5 hrecv5 u
    rw [← Multiset.mem_coe, hms]
    simp_rw [routedMultiset_eq_sum]
    rw [Multiset.mem_sum]
    constructor
    · rintro ⟨h, _, hh⟩
      rw [Multiset.mem_coe, List.mem_map] at hh
      rcases hh with ⟨p, hp, hpeq⟩
      rw [List.mem_filter] at hp
      have hpu : p.1 = u := decide_eq_true_eq.mp hp.2
      unfold msgs5 sqStage5Msgs at hp
      rcases List.mem_flatMap.mp hp.1 with ⟨req, hreq, hmp⟩
      rcases List.mem_map.mp hmp with ⟨q, hq, rfl⟩
      rw [List.mem_filter] at hq
      have hqtag : q.1 = req.1 := decide_eq_true_eq.mp hq.2
      simp only [Prod.mk.injEq] at hpeq
      rcases hpeq with ⟨rfl, hq2⟩
      have hreq_mem4 := (hout4_mem h req.1.1 req.1.2 req.2).mp hreq
      rcases hreq_mem4 with ⟨r, _, hget, _, _⟩
      have hx_top : req.1.1 ∈ topM (D u) m := by
        have hmem_req : u ∈ reqList req.1.1 := hpu ▸ List.mem_of_getElem? hget
        exact (hreq_mem req.1.1 u).mp hmem_req
      have hq3 : q ∈ (out3 h).2 := by
        have := hq.1; rw [hout4_eq h] at this; exact this
      have hq_eq : q = ((req.1.1, req.1.2), (v, dval)) := Prod.ext hqtag hq2
      rw [hq_eq] at hq3
      have hq_mem3 := (hout3_mem h req.1.1 req.1.2 v dval).mp hq3
      exact ⟨hx_top, hq_mem3.2.2.1, hq_mem3.2.2.2⟩
    · rintro ⟨hx, hv, rfl⟩
      have hu_mem : u ∈ reqList x := (hreq_mem x u).mpr hx
      obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hu_mem
      have hget' : (reqList x)[r]? = some u := by rw [List.getElem?_eq_getElem hr, hget]
      let j := r / m
      let h := sqHostOf hn degFn x j
      have hj_lt : j < sqCopies degFn x := hdiv_lt_copies x r hr
      have hreq4 : ((x, j), u) ∈ (out4 h).2.2 :=
        (hout4_mem h x j u).mpr ⟨r, hr, hget', rfl, rfl⟩
      have hq3 : ((x, j), (v, D x v)) ∈ (out3 h).2 :=
        (hout3_mem h x j v (D x v)).mpr ⟨hj_lt, rfl, hv, rfl⟩
      refine ⟨h, Finset.mem_univ h, ?_⟩
      rw [Multiset.mem_coe, List.mem_map]
      refine ⟨(u, (x, (v, D x v))), ?_, rfl⟩
      rw [List.mem_filter]
      refine ⟨?_, by simp⟩
      unfold msgs5 sqStage5Msgs
      rw [List.mem_flatMap]
      refine ⟨((x, j), u), hreq4, List.mem_map.mpr ?_⟩
      refine ⟨((x, j), (v, D x v)), ?_, rfl⟩
      rw [List.mem_filter, hout4_eq h]
      exact ⟨hq3, by simp⟩
  rw [hstage5]
  funext v
  unfold sqStage5Combine
  rw [foldr_min_eq_iInf]
  refine le_antisymm ?_ ?_
  · refine le_sqStep (min_le_left _ _) fun x hx hv ↦ ?_
    refine (min_le_right _ _).trans ?_
    refine iInf₂_le_of_le (x, (v, D x v)) ((hrecv5_mem x v (D x v)).mpr ⟨hx, hv, rfl⟩) ?_
    simp only [↓reduceIte, le_rfl]
  · refine le_min (sqStep_le_self m D u v) (le_iInf₂ fun p hp ↦ ?_)
    obtain ⟨hx, hv, hd⟩ := (hrecv5_mem p.1 p.2.1 p.2.2).mp hp
    by_cases hpv : p.2.1 = v
    · subst hpv
      simp only [↓reduceIte, hd]
      exact sqStep_le_via m D hx hv
    · simp only [hpv, ↓reduceIte, le_top]

/-- Full `⌊√n⌋`-nearest distance squaring + 1-round symmetrization protocol
(`Nat.clog 2 n * 1481 + 1 = O(log n)` rounds): starts with each node's adjacency row
`adjWeight G w u` and outputs each node's adjacency row in the symmetrized augmented graph
`sqAugGraph G ⌊√n⌋ D_T`. -/
noncomputable def nearestSquaringSymmProto (V : Type u) [Fintype V] [DecidableEq V]
    (hn : 1 ≤ Fintype.card V) := by
  classical
  let m := Nat.sqrt (Fintype.card V)
  let iterP := carryClique (fun _ (row : V → ℝ≥0∞) ↦ row)
    (repeatClique (nearestSquareStepProto V hn) 1481) (fun _ row Drow ↦ (row, Drow))
  let symmP := oneRoundClique
    (fun (_ : V) (st : (V → ℝ≥0∞) × (V → ℝ≥0∞)) (v : V) ↦
      if v ∈ topM st.2 m then st.2 v else ⊤)
    (fun (_ : V) (st : (V → ℝ≥0∞) × (V → ℝ≥0∞)) (inbox : V → ℝ≥0∞) (v : V) ↦
      min (st.1 v) (min (if v ∈ topM st.2 m then st.2 v else ⊤) (inbox v)))
  exact seqClique iterP (Nat.clog 2 (Fintype.card V) * 1481) symmP

/-- **Phase 1 Nearest-Squaring Theorem (`O(log n)` Rounds)**:
On any positively weighted graph `G = (V, E, w)` (`n = |V| ≥ 1`, `m = ⌊√n⌋`),
`nearestSquaringSymmProto V hn` runs in `Nat.clog 2 n * 1481 + 1` deterministic Congested Clique
rounds and outputs at every vertex `u` the exact adjacency row `adjWeight G₁ w₁ u` of the
augmented undirected graph `(G₁, w₁)` satisfying:
1. `G ≤ G₁` with nonnegative weights `w₁` not exceeding `w` on edges of `G`;
2. `graphDist G w a b ≤ hopDist G₁ w₁ ℓ a b` for all `ℓ, a, b`;
3. `hopDist G₁ w₁ 2 u v = graphDist G w u v` for every `v ∈ topM (graphDist G w u) m`. -/
theorem nearest_squaring_two_hop_hit {V : Type u} [Fintype V] [DecidableEq V]
    (hn : 1 ≤ Fintype.card V) (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (hpos : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b)) :
    let m := Nat.sqrt (Fintype.card V)
    let D := (sqStep m)^[Nat.clog 2 (Fintype.card V)] (adjWeight G w)
    let G₁ := sqAugGraph G m D
    let w₁ := sqAugWeight G w m D
    (∀ u, (nearestSquaringSymmProto V hn).runClique (adjWeight G w)
        (Nat.clog 2 (Fintype.card V) * 1481 + 1) u = adjWeight G₁ w₁ u) ∧
    (G ≤ G₁) ∧
    (∀ ⦃a b : V⦄, G₁.Adj a b → 0 ≤ w₁ s(a, b)) ∧
    (∀ ⦃a b : V⦄, G.Adj a b → w₁ s(a, b) ≤ w s(a, b)) ∧
    (∀ ℓ a b, graphDist G w a b ≤ hopDist G₁ w₁ ℓ a b) ∧
    (∀ u v, v ∈ topM (graphDist G w u) m → hopDist G₁ w₁ 2 u v = graphDist G w u v) := by
  classical
  intro m D G₁ w₁
  have hw0 : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b) := fun a b h ↦ (hpos h).le
  have hD_sound : ∀ a b, graphDist G w a b ≤ D a b := fun a b ↦
    graphDist_le_sqStep_iter G w hw0 m (Nat.clog 2 (Fintype.card V)) a b
  refine ⟨fun u ↦ ?_, sqAugGraph_ge G m D, sqAugWeight_nonneg G w m D,
    sqAugWeight_le_orig G w hw0 m D, graphDist_le_sqAug_hopDist G w hw0 m D hD_sound,
    sqAug_two_hop_eq_of_mem_topM G w hpos m⟩
  unfold nearestSquaringSymmProto
  rw [seqClique_run, oneRoundClique_run]
  have hstep_fn : (fun f : V → V → ℝ≥0∞ ↦ (nearestSquareStepProto V hn).runClique f 1481) =
      sqStep m := by
    funext f u'
    exact nearestSquareStepProto_correct hn f u'
  have hiter : ∀ x,
      (carryClique (fun _ (row : V → ℝ≥0∞) ↦ row)
        (repeatClique (nearestSquareStepProto V hn) 1481)
        (fun _ row Drow ↦ (row, Drow))).runClique (adjWeight G w)
          (Nat.clog 2 (Fintype.card V) * 1481) x = (adjWeight G w x, D x) := by
    intro x
    rw [carryClique_run, repeatClique_run _ (by omega), hstep_fn]
  simp_rw [hiter]
  funext v
  exact (sqSymEntry_eq_min m (adjWeight G w) D u v).trans
    (sqAugEntry_eq_adjWeight G w m D u v)

end Papers.arxiv_1911_07154
