module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Capelli and Stefan Mengel, "Tractable
   QBF by Knowledge Compilation", lipics-stacs-2019-18, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2019.18. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.Pathwidth
public import Papers.lipics_stacs_2019_18.OBDD
public import Papers.lipics_stacs_2019_18.Preliminaries

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Sort

/-!
# Pathwidth Compilation into Complete OBDDs (Corollary 2)

This module formalizes **Corollary 2** of `lipics-stacs-2019-18`:
- `compilePathwidthOBDD`: given a CNF `φ` and a primal path decomposition of width at most `k`,
  builds an equivalent `CompleteOBDD` of width at most `2 ^ (k + 1)`.
- `compileQBF_of_pathwidth`: iteratively eliminates `ℓ` quantifier blocks via
  `CompleteOBDD.forget` / `CompleteOBDD.forgetAll`, yielding an equivalent `CompleteOBDD` of width
  at most `iterExp ℓ (2 ^ (k + 1))`.
-/

public section

namespace Papers.lipics_stacs_2019_18

open Cslib.Logic.PL

private noncomputable def pwBagSet {ι : Type*} {m : ℕ}
    (X : Fin m → Set ι) (v : ι) : Finset (Fin m) :=
  @Finset.filter (Fin m) (fun i => v ∈ X i) (Classical.decPred _) Finset.univ

private theorem pwBagSet_nonempty {ι : Type*} {φ : CNF ι} {m : ℕ}
    {X : Fin m → Set ι} (hX : (primalGraph φ).IsPathDecomposition X) (v : ι) :
    (pwBagSet X v).Nonempty := by
  classical
  obtain ⟨i, hi⟩ := hX.exists_mem_of_vertex v
  exact ⟨i, by simp [pwBagSet, hi]⟩

private noncomputable def pwFirstBag {ι : Type*} {φ : CNF ι} {m : ℕ}
    {X : Fin m → Set ι} (hX : (primalGraph φ).IsPathDecomposition X) (v : ι) : Fin m :=
  (pwBagSet X v).min' (pwBagSet_nonempty hX v)

private noncomputable def pwLastBag {ι : Type*} {φ : CNF ι} {m : ℕ}
    {X : Fin m → Set ι} (hX : (primalGraph φ).IsPathDecomposition X) (v : ι) : Fin m :=
  (pwBagSet X v).max' (pwBagSet_nonempty hX v)

private theorem mem_bag_pwFirstBag {ι : Type*} {φ : CNF ι} {m : ℕ}
    {X : Fin m → Set ι} (hX : (primalGraph φ).IsPathDecomposition X) (v : ι) :
    v ∈ X (pwFirstBag hX v) := by
  classical
  exact (Finset.mem_filter.mp (Finset.min'_mem (pwBagSet X v) (pwBagSet_nonempty hX v))).2

private theorem mem_bag_pwLastBag {ι : Type*} {φ : CNF ι} {m : ℕ}
    {X : Fin m → Set ι} (hX : (primalGraph φ).IsPathDecomposition X) (v : ι) :
    v ∈ X (pwLastBag hX v) := by
  classical
  exact (Finset.mem_filter.mp (Finset.max'_mem (pwBagSet X v) (pwBagSet_nonempty hX v))).2

private theorem pwFirstBag_le_of_mem {ι : Type*} {φ : CNF ι} {m : ℕ}
    {X : Fin m → Set ι} (hX : (primalGraph φ).IsPathDecomposition X) {v : ι} {i : Fin m}
    (hv : v ∈ X i) : pwFirstBag hX v ≤ i := by
  classical
  apply Finset.min'_le
  simp [pwBagSet, hv]

private theorem le_pwLastBag_of_mem {ι : Type*} {φ : CNF ι} {m : ℕ}
    {X : Fin m → Set ι} (hX : (primalGraph φ).IsPathDecomposition X) {v : ι} {i : Fin m}
    (hv : v ∈ X i) : i ≤ pwLastBag hX v := by
  classical
  apply Finset.le_max'
  simp [pwBagSet, hv]

private theorem pwFirstBag_le_pwLastBag_of_adj {ι : Type*} {φ : CNF ι} {m : ℕ}
    {X : Fin m → Set ι} (hX : (primalGraph φ).IsPathDecomposition X) {u v : ι}
    (hadj : (primalGraph φ).Adj u v) : pwFirstBag hX v ≤ pwLastBag hX u := by
  obtain ⟨i, hu, hv⟩ := hX.exists_bag_of_adj hadj
  exact le_trans (pwFirstBag_le_of_mem hX hv) (le_pwLastBag_of_mem hX hu)

private noncomputable def pwVarList {ι : Type*} [DecidableEq ι] (φ : CNF ι) {m : ℕ}
    {X : Fin m → Set ι} (hX : (primalGraph φ).IsPathDecomposition X) : List ι :=
  List.insertionSort (fun u v : ι => pwFirstBag hX u ≤ pwFirstBag hX v) (cnfVars φ).toList

private theorem pwVarList_nodup {ι : Type*} [DecidableEq ι] (φ : CNF ι) {m : ℕ}
    {X : Fin m → Set ι} (hX : (primalGraph φ).IsPathDecomposition X) :
    (pwVarList φ hX).Nodup := by
  dsimp [pwVarList]
  exact ((List.perm_insertionSort _ _).nodup_iff).mpr (Finset.nodup_toList _)

private theorem mem_pwVarList {ι : Type*} [DecidableEq ι] (φ : CNF ι) {m : ℕ}
    {X : Fin m → Set ι} (hX : (primalGraph φ).IsPathDecomposition X) {v : ι} :
    v ∈ pwVarList φ hX ↔ v ∈ cnfVars φ := by
  simp [pwVarList]

private theorem pwVarList_mono {ι : Type*} [DecidableEq ι] (φ : CNF ι) {m : ℕ}
    {X : Fin m → Set ι} (hX : (primalGraph φ).IsPathDecomposition X)
    {i j : ℕ} (hi : i < (pwVarList φ hX).length) (hj : j < (pwVarList φ hX).length)
    (hij : i ≤ j) :
    pwFirstBag hX ((pwVarList φ hX)[i]) ≤ pwFirstBag hX ((pwVarList φ hX)[j]) := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · let r : ι → ι → Prop := fun u v => pwFirstBag hX u ≤ pwFirstBag hX v
    have htot : Std.Total r := ⟨fun a b => le_total (pwFirstBag hX a) (pwFirstBag hX b)⟩
    have htr : IsTrans ι r := ⟨fun _ _ _ h1 h2 => le_trans h1 h2⟩
    have hpw : (pwVarList φ hX).Pairwise r := List.pairwise_insertionSort r _
    exact (List.pairwise_iff_getElem.mp hpw) i j hi hj hlt

private noncomputable def pwOrd {ι : Type*} [DecidableEq ι] (φ : CNF ι) {m : ℕ}
    {X : Fin m → Set ι} (hX : (primalGraph φ).IsPathDecomposition X) :
    Fin (pwVarList φ hX).length ↪ ι where
  toFun i := (pwVarList φ hX)[i]
  inj' i j h := by
    ext
    exact ((List.Nodup.getElem_inj_iff (pwVarList_nodup φ hX)).mp h)

private noncomputable def pwBagFin {ι : Type*} [DecidableEq ι] {φ : CNF ι} {m k : ℕ}
    {X : Fin m → Set ι} (hPD : (primalGraph φ).IsPathDecompositionOfWidthLe X k)
    (t : Fin (pwVarList φ hPD.1).length) : Finset ι :=
  let : DecidablePred (fun v : ι => v ∈ X (pwFirstBag hPD.1 (pwOrd φ hPD.1 t))) :=
    Classical.decPred _
  (hPD.2 (pwFirstBag hPD.1 (pwOrd φ hPD.1 t))).1.toFinset

private noncomputable def pwActive {ι : Type*} [DecidableEq ι] {φ : CNF ι} {m k : ℕ}
    {X : Fin m → Set ι} (hPD : (primalGraph φ).IsPathDecompositionOfWidthLe X k)
    (t : Fin (pwVarList φ hPD.1).length) : Finset ι :=
  pwBagFin hPD t ∩
    Finset.image (fun s : Fin t.val => pwOrd φ hPD.1 ⟨s.1, lt_trans s.2 t.isLt⟩) Finset.univ

private theorem mem_pwActive_iff {ι : Type*} [DecidableEq ι] {φ : CNF ι} {m k : ℕ}
    {X : Fin m → Set ι} (hPD : (primalGraph φ).IsPathDecompositionOfWidthLe X k)
    (t : Fin (pwVarList φ hPD.1).length) (v : ι) :
    v ∈ pwActive hPD t ↔
      v ∈ X (pwFirstBag hPD.1 (pwOrd φ hPD.1 t)) ∧
        ∃ s : Fin (pwVarList φ hPD.1).length, s < t ∧ pwOrd φ hPD.1 s = v := by
  classical
  simp only [pwActive, pwBagFin, Finset.mem_inter, Set.Finite.mem_toFinset, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hvX, s, rfl⟩
    exact ⟨hvX, ⟨s.1, lt_trans s.2 t.isLt⟩, s.2, rfl⟩
  · rintro ⟨hvX, s, hst, rfl⟩
    exact ⟨hvX, ⟨s.1, hst⟩, rfl⟩

private theorem card_pwActive_le {ι : Type*} [DecidableEq ι] {φ : CNF ι} {m k : ℕ}
    {X : Fin m → Set ι} (hPD : (primalGraph φ).IsPathDecompositionOfWidthLe X k)
    (t : Fin (pwVarList φ hPD.1).length) : (pwActive hPD t).card ≤ k := by
  have hnot : pwOrd φ hPD.1 t ∉ pwActive hPD t := by
    intro hmem
    obtain ⟨_, s, hst, heq⟩ := (mem_pwActive_iff hPD t _).mp hmem
    have : s = t := (pwOrd φ hPD.1).injective heq
    subst this
    exact (lt_irrefl _ hst)
  have hmemBag : pwOrd φ hPD.1 t ∈ pwBagFin hPD t := by
    classical
    simp only [pwBagFin, Set.Finite.mem_toFinset]
    exact mem_bag_pwFirstBag hPD.1 _
  have hsub : pwActive hPD t ⊆ (pwBagFin hPD t).erase (pwOrd φ hPD.1 t) := by
    intro v hv
    exact Finset.mem_erase.mpr ⟨fun heq => hnot (heq ▸ hv), (Finset.mem_inter.mp hv).1⟩
  have hcard : (pwBagFin hPD t).card ≤ k + 1 := by
    have hncard := (hPD.2 (pwFirstBag hPD.1 (pwOrd φ hPD.1 t))).2
    have hceq : (pwBagFin hPD t).card =
        (X (pwFirstBag hPD.1 (pwOrd φ hPD.1 t))).ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1
      dsimp only [pwBagFin]
      exact Set.Finite.coe_toFinset _
    omega
  have h1 : (pwActive hPD t).card ≤ ((pwBagFin hPD t).erase (pwOrd φ hPD.1 t)).card :=
    Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hmemBag] at h1
  omega

private noncomputable def pwLayerSize {ι : Type*} [DecidableEq ι] {φ : CNF ι} {m k : ℕ}
    {X : Fin m → Set ι} (hPD : (primalGraph φ).IsPathDecompositionOfWidthLe X k)
    (t : Fin ((pwVarList φ hPD.1).length + 1)) : ℕ :=
  if h : t.val < (pwVarList φ hPD.1).length then
    Fintype.card (Option (pwActive hPD ⟨t.val, h⟩ → Bool))
  else 2

private noncomputable def pwMidEquiv {ι : Type*} [DecidableEq ι] {φ : CNF ι} {m k : ℕ}
    {X : Fin m → Set ι} (hPD : (primalGraph φ).IsPathDecompositionOfWidthLe X k)
    (t : Fin (pwVarList φ hPD.1).length) :
    Option (pwActive hPD t → Bool) ≃ Fin (pwLayerSize hPD t.castSucc) :=
  let : DecidableEq (Option (pwActive hPD t → Bool)) := Classical.decEq _
  (Fintype.equivFin _).trans (finCongr (by simp [pwLayerSize]))

private noncomputable def pwToMid {ι : Type*} [DecidableEq ι] {φ : CNF ι} {m k : ℕ}
    {X : Fin m → Set ι} (hPD : (primalGraph φ).IsPathDecompositionOfWidthLe X k)
    (t : Fin (pwVarList φ hPD.1).length) :
    Option (pwActive hPD t → Bool) → Fin (pwLayerSize hPD t.castSucc) :=
  pwMidEquiv hPD t

private noncomputable def pwOfMid {ι : Type*} [DecidableEq ι] {φ : CNF ι} {m k : ℕ}
    {X : Fin m → Set ι} (hPD : (primalGraph φ).IsPathDecompositionOfWidthLe X k)
    (t : Fin (pwVarList φ hPD.1).length) :
    Fin (pwLayerSize hPD t.castSucc) → Option (pwActive hPD t → Bool) :=
  (pwMidEquiv hPD t).symm

@[simp] private theorem pwOfMid_pwToMid {ι : Type*} [DecidableEq ι] {φ : CNF ι} {m k : ℕ}
    {X : Fin m → Set ι} (hPD : (primalGraph φ).IsPathDecompositionOfWidthLe X k)
    (t : Fin (pwVarList φ hPD.1).length) (s : Option (pwActive hPD t → Bool)) :
    pwOfMid hPD t (pwToMid hPD t s) = s :=
  (pwMidEquiv hPD t).symm_apply_apply s

private def pwToLast {ι : Type*} [DecidableEq ι] {φ : CNF ι} {m k : ℕ}
    {X : Fin m → Set ι} (hPD : (primalGraph φ).IsPathDecompositionOfWidthLe X k)
    (b : Bool) : Fin (pwLayerSize hPD (Fin.last (pwVarList φ hPD.1).length)) :=
  ⟨if b then 1 else 0, by
    simp only [pwLayerSize, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
    cases b <;> decide⟩

private def pwOfLast {ι : Type*} [DecidableEq ι] {φ : CNF ι} {m k : ℕ}
    {X : Fin m → Set ι} (hPD : (primalGraph φ).IsPathDecompositionOfWidthLe X k)
    (q : Fin (pwLayerSize hPD (Fin.last (pwVarList φ hPD.1).length))) : Bool :=
  q.val == 1

@[simp] private theorem pwOfLast_pwToLast {ι : Type*} [DecidableEq ι] {φ : CNF ι} {m k : ℕ}
    {X : Fin m → Set ι} (hPD : (primalGraph φ).IsPathDecompositionOfWidthLe X k) (b : Bool) :
    pwOfLast hPD (pwToLast hPD b) = b := by
  cases b <;> rfl

private noncomputable def pwClauseClosedAt {ι : Type*} [DecidableEq ι] (φ : CNF ι) {m : ℕ}
    {X : Fin m → Set ι} (hX : (primalGraph φ).IsPathDecomposition X)
    (t : Fin (pwVarList φ hX).length) (c : Clause ι) : Prop :=
  pwOrd φ hX t ∈ clauseVars c ∧
    ∀ v ∈ clauseVars c, ∃ s : Fin (pwVarList φ hX).length, s ≤ t ∧ pwOrd φ hX s = v

private noncomputable def pwEvalClauseAt {ι : Type*} [DecidableEq ι] {φ : CNF ι} {m k : ℕ}
    {X : Fin m → Set ι} (hPD : (primalGraph φ).IsPathDecompositionOfWidthLe X k)
    (t : Fin (pwVarList φ hPD.1).length) (f : pwActive hPD t → Bool) (b : Bool)
    (c : Clause ι) : Bool :=
  c.any fun l =>
    if l.1 = pwOrd φ hPD.1 t then b == l.2
    else if hact : l.1 ∈ pwActive hPD t then f ⟨l.1, hact⟩ == l.2
    else false

private theorem pwClause_var_active {ι : Type*} [DecidableEq ι] {φ : CNF ι} {m k : ℕ}
    {X : Fin m → Set ι} (hPD : (primalGraph φ).IsPathDecompositionOfWidthLe X k)
    {t : Fin (pwVarList φ hPD.1).length} {c : Clause ι} (hc : c ∈ φ)
    (hclosed : pwClauseClosedAt φ hPD.1 t c) {v : ι} (hv : v ∈ clauseVars c)
    (hne : v ≠ pwOrd φ hPD.1 t) : v ∈ pwActive hPD t := by
  obtain ⟨htc, hle⟩ := hclosed
  obtain ⟨s, hst, rfl⟩ := hle v hv
  have hlt : s < t := lt_of_le_of_ne hst (fun heq => hne (congrArg (pwOrd φ hPD.1) heq))
  have hadj : (primalGraph φ).Adj (pwOrd φ hPD.1 s) (pwOrd φ hPD.1 t) :=
    clauseVars_isClique_primalGraph hc hv htc hne
  have hfirst : pwFirstBag hPD.1 (pwOrd φ hPD.1 s) ≤ pwFirstBag hPD.1 (pwOrd φ hPD.1 t) :=
    pwVarList_mono φ hPD.1 s.isLt t.isLt hst
  have hlast : pwFirstBag hPD.1 (pwOrd φ hPD.1 t) ≤ pwLastBag hPD.1 (pwOrd φ hPD.1 s) :=
    pwFirstBag_le_pwLastBag_of_adj hPD.1 hadj
  have hvX : pwOrd φ hPD.1 s ∈ X (pwFirstBag hPD.1 (pwOrd φ hPD.1 t)) :=
    hPD.1.inter_subset_of_le hfirst hlast
      ⟨mem_bag_pwFirstBag hPD.1 _, mem_bag_pwLastBag hPD.1 _⟩
  exact (mem_pwActive_iff hPD t _).mpr ⟨hvX, s, hlt, rfl⟩

private theorem pwEvalClauseAt_eq {ι : Type*} [DecidableEq ι] {φ : CNF ι} {m k : ℕ}
    {X : Fin m → Set ι} (hPD : (primalGraph φ).IsPathDecompositionOfWidthLe X k)
    {t : Fin (pwVarList φ hPD.1).length} {c : Clause ι} (hc : c ∈ φ)
    (hclosed : pwClauseClosedAt φ hPD.1 t c) {f : pwActive hPD t → Bool} {σ : ι → Bool}
    (hf : ∀ x : pwActive hPD t, f x = σ x.1) :
    pwEvalClauseAt hPD t f (σ (pwOrd φ hPD.1 t)) c = c.eval σ := by
  dsimp only [pwEvalClauseAt, Clause.eval]
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  refine exists_congr fun l => and_congr_right fun hl => ?_
  by_cases heq : l.1 = pwOrd φ hPD.1 t
  · simp [heq, Literal.eval]
  · have hlvar : l.1 ∈ clauseVars c := mem_clauseVars.mpr ⟨l.2, hl⟩
    have hact : l.1 ∈ pwActive hPD t := pwClause_var_active hPD hc hclosed hlvar heq
    simp [heq, hact, hf ⟨l.1, hact⟩, Literal.eval]

private theorem pwActive_pred_mem {ι : Type*} [DecidableEq ι] {φ : CNF ι} {m k : ℕ}
    {X : Fin m → Set ι} (hPD : (primalGraph φ).IsPathDecompositionOfWidthLe X k)
    {t : Fin (pwVarList φ hPD.1).length} (ht : t.val + 1 < (pwVarList φ hPD.1).length)
    {v : ι} (hv : v ∈ pwActive hPD ⟨t.val + 1, ht⟩) (hne : v ≠ pwOrd φ hPD.1 t) :
    v ∈ pwActive hPD t := by
  obtain ⟨hvX, s, hslt, rfl⟩ := (mem_pwActive_iff hPD ⟨t.val + 1, ht⟩ v).mp hv
  have hsle : s ≤ t := by
    have hlt_val : s.val < t.val + 1 := hslt
    have hne_s : s ≠ t := fun h => hne (congrArg (pwOrd φ hPD.1) h)
    exact Fin.mk_le_mk.mpr (by have : s.val ≠ t.val := fun h => hne_s (Fin.ext h); omega)
  have hlt : s < t := lt_of_le_of_ne hsle (fun h => hne (congrArg (pwOrd φ hPD.1) h))
  have h1 : pwFirstBag hPD.1 (pwOrd φ hPD.1 s) ≤ pwFirstBag hPD.1 (pwOrd φ hPD.1 t) :=
    pwVarList_mono φ hPD.1 s.isLt t.isLt hsle
  have h2 : pwFirstBag hPD.1 (pwOrd φ hPD.1 t) ≤
      pwFirstBag hPD.1 (pwOrd φ hPD.1 ⟨t.val + 1, ht⟩) :=
    pwVarList_mono φ hPD.1 t.isLt ht (Nat.le_succ _)
  have hvXt : pwOrd φ hPD.1 s ∈ X (pwFirstBag hPD.1 (pwOrd φ hPD.1 t)) :=
    hPD.1.inter_subset_of_le h1 h2 ⟨mem_bag_pwFirstBag hPD.1 _, hvX⟩
  exact (mem_pwActive_iff hPD t _).mpr ⟨hvXt, s, hlt, rfl⟩

private noncomputable def pwStep {ι : Type*} [DecidableEq ι] (φ : CNF ι) {m k : ℕ}
    {X : Fin m → Set ι} (hPD : (primalGraph φ).IsPathDecompositionOfWidthLe X k)
    (t : Fin (pwVarList φ hPD.1).length) (q : Fin (pwLayerSize hPD t.castSucc)) (b : Bool) :
    Fin (pwLayerSize hPD t.succ) :=
  let alive : Option (pwActive hPD t → Bool) :=
    match pwOfMid hPD t q with
    | none => none
    | some f =>
      let : Decidable (∀ c ∈ φ, pwClauseClosedAt φ hPD.1 t c →
          pwEvalClauseAt hPD t f b c = true) := Classical.propDecidable _
      if ∀ c ∈ φ, pwClauseClosedAt φ hPD.1 t c → pwEvalClauseAt hPD t f b c = true then
        some f
      else none
  if ht : t.val + 1 < (pwVarList φ hPD.1).length then
    let t' : Fin (pwVarList φ hPD.1).length := ⟨t.val + 1, ht⟩
    let nextSt : Option (pwActive hPD t' → Bool) :=
      match alive with
      | none => none
      | some f =>
        some fun x =>
          if hEq : x.1 = pwOrd φ hPD.1 t then b
          else f ⟨x.1, pwActive_pred_mem hPD ht x.2 hEq⟩
    (pwToMid hPD t' nextSt).cast (congrArg (pwLayerSize hPD) (Fin.ext rfl))
  else
    (pwToLast hPD alive.isSome).cast (congrArg (pwLayerSize hPD) (Fin.ext (by
      simp only [Fin.val_succ, Fin.val_last]
      omega)))

/-- **Corollary 2 (Step 1: CNF Compilation under Pathwidth)**. Given a CNF formula `φ` and a
path decomposition `X` of `primalGraph φ` of width at most `k`, construct an equivalent complete
OBDD of width at most `2 ^ (k + 1)`. -/
noncomputable def compilePathwidthOBDD {ι : Type*} [DecidableEq ι] (φ : CNF ι) {m k : ℕ}
    {X : Fin m → Set ι} (hPD : (primalGraph φ).IsPathDecompositionOfWidthLe X k) :
    CompleteOBDD ι :=
  { len := (pwVarList φ hPD.1).length
    ord := pwOrd φ hPD.1
    layerSize := pwLayerSize hPD
    start :=
      if h0 : 0 < (pwVarList φ hPD.1).length then
        pwToMid hPD ⟨0, h0⟩
          (if [] ∈ φ then none
           else some fun x => False.elim (by
             obtain ⟨_, s, hlt, _⟩ := (mem_pwActive_iff hPD ⟨0, h0⟩ x.1).mp x.2
             exact absurd hlt (Nat.not_lt.mpr (Nat.zero_le s.val))))
      else
        ⟨if [] ∈ φ then 0 else 1, by
          have hnot : ¬ (0 : Fin ((pwVarList φ hPD.1).length + 1)).val <
              (pwVarList φ hPD.1).length := by
            simpa using h0
          simp only [pwLayerSize, hnot, ↓reduceDIte]
          split_ifs <;> decide⟩
    step := pwStep φ hPD
    accept := pwOfLast hPD }

/-- The OBDD constructed by `compilePathwidthOBDD` has width at most `2 ^ (k + 1)`. -/
theorem width_compilePathwidthOBDD_le {ι : Type*} [DecidableEq ι] (φ : CNF ι) {m k : ℕ}
    {X : Fin m → Set ι} (hPD : (primalGraph φ).IsPathDecompositionOfWidthLe X k) :
    (compilePathwidthOBDD φ hPD).width ≤ 2 ^ (k + 1) := by
  rw [CompleteOBDD.width_eq]; dsimp only [compilePathwidthOBDD]
  apply Finset.sup_le
  intro t _
  by_cases ht : t.val < (pwVarList φ hPD.1).length
  · simp only [pwLayerSize, ht, ↓reduceDIte, Fintype.card_option, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_coe]
    have hc : (pwActive hPD ⟨t.val, ht⟩).card ≤ k := card_pwActive_le hPD ⟨t.val, ht⟩
    have hpow : 2 ^ (pwActive hPD ⟨t.val, ht⟩).card ≤ 2 ^ k :=
      Nat.pow_le_pow_right (by norm_num) hc
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ']
    omega
  · simp only [pwLayerSize, ht, ↓reduceDIte]
    have h2k1 : 2 ≤ 2 ^ (k + 1) := by
      rw [pow_succ']
      have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
      omega
    exact h2k1

private theorem clause_prefix_iff_closed_before {ι : Type*} [DecidableEq ι] (φ : CNF ι) {m : ℕ}
    {X : Fin m → Set ι} (hX : (primalGraph φ).IsPathDecomposition X)
    {c : Clause ι} (_hc : c ∈ φ) (k : ℕ) (_hk : k ≤ (pwVarList φ hX).length) :
    (c ≠ [] ∧ ∀ v ∈ clauseVars c, ∃ s : Fin (pwVarList φ hX).length,
      s.val < k ∧ pwOrd φ hX s = v) ↔
      ∃ t : Fin (pwVarList φ hX).length, t.val < k ∧ pwClauseClosedAt φ hX t c := by
  constructor
  · rintro ⟨hne, hvars⟩
    have hcne : (clauseVars c).Nonempty := by
      cases c with
      | nil => exact False.elim (hne rfl)
      | cons l _ => exact ⟨l.1, mem_clauseVars.mpr ⟨l.2, by simp⟩⟩
    let S : Finset (Fin (pwVarList φ hX).length) :=
      Finset.univ.filter (fun s => pwOrd φ hX s ∈ clauseVars c)
    have hSne : S.Nonempty := by
      obtain ⟨v, hv⟩ := hcne
      obtain ⟨s, _, rfl⟩ := hvars v hv
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    let t := S.max' hSne
    have htS : t ∈ S := Finset.max'_mem S hSne
    have htmem : pwOrd φ hX t ∈ clauseVars c := (Finset.mem_filter.mp htS).2
    obtain ⟨t', ht'lt, ht'eq⟩ := hvars _ htmem
    have htEq : t' = t := (pwOrd φ hX).injective ht'eq
    refine ⟨t, htEq ▸ ht'lt, htmem, ?_⟩
    intro v hv
    obtain ⟨s, _, rfl⟩ := hvars v hv
    have hsS : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
    exact ⟨s, Finset.le_max' S s hsS, rfl⟩
  · rintro ⟨t, htlt, htc, hle⟩
    refine ⟨?_, ?_⟩
    · intro hnil
      subst hnil
      simp at htc
    · intro v hv
      obtain ⟨s, hst, rfl⟩ := hle v hv
      exact ⟨s, lt_of_le_of_lt hst htlt, rfl⟩

private theorem runTo_compilePathwidthOBDD_spec {ι : Type*} [DecidableEq ι] (φ : CNF ι) {m k : ℕ}
    {X : Fin m → Set ι} (hPD : (primalGraph φ).IsPathDecompositionOfWidthLe X k)
    (σ : ι → Bool) (r : ℕ) (hr : r ≤ (pwVarList φ hPD.1).length) :
    (∀ ht : r < (pwVarList φ hPD.1).length,
      match pwOfMid hPD ⟨r, ht⟩
          (((compilePathwidthOBDD φ hPD).runTo σ r hr).cast
            (congrArg (pwLayerSize hPD) (Fin.ext rfl))) with
      | none =>
        ∃ c ∈ φ, (∀ v ∈ clauseVars c, ∃ s : Fin (pwVarList φ hPD.1).length,
          s.val < r ∧ pwOrd φ hPD.1 s = v) ∧ c.eval σ = false
      | some f =>
        (∀ c ∈ φ, (∀ v ∈ clauseVars c, ∃ s : Fin (pwVarList φ hPD.1).length,
          s.val < r ∧ pwOrd φ hPD.1 s = v) → c.eval σ = true) ∧
          (∀ x : pwActive hPD ⟨r, ht⟩, f x = σ x.1)) ∧
    (∀ hEq : r = (pwVarList φ hPD.1).length,
      pwOfLast hPD (((compilePathwidthOBDD φ hPD).runTo σ r hr).cast
        (congrArg (pwLayerSize hPD) (Fin.ext (by
          change r = (pwVarList φ hPD.1).length; exact hEq)))) = φ.eval σ) := by
  classical
  induction r with
  | zero =>
    constructor
    · intro ht
      have h0 : (compilePathwidthOBDD φ hPD).runTo σ 0 hr = (compilePathwidthOBDD φ hPD).start :=
        rfl
      rw [h0]; dsimp only [compilePathwidthOBDD]
      simp only [ht, ↓reduceDIte, Fin.cast_eq_self, pwOfMid_pwToMid]
      split_ifs with hnil
      · refine ⟨[], hnil, ?_, rfl⟩
        intro v hv
        simp at hv
      · refine ⟨?_, ?_⟩
        · intro c hc hvars
          cases c with
          | nil => exact False.elim (hnil hc)
          | cons l _ =>
            obtain ⟨s, hs, _⟩ := hvars l.1 (mem_clauseVars.mpr ⟨l.2, by simp⟩)
            omega
        · intro x
          obtain ⟨_, s, hlt, _⟩ := (mem_pwActive_iff hPD ⟨0, ht⟩ x.1).mp x.2
          exact absurd hlt (Nat.not_lt.mpr (Nat.zero_le s.val))
    · intro hlen
      have hnot : ¬ 0 < (pwVarList φ hPD.1).length := by omega
      have h0 : (compilePathwidthOBDD φ hPD).runTo σ 0 hr = (compilePathwidthOBDD φ hPD).start :=
        rfl
      rw [h0]; dsimp only [compilePathwidthOBDD]
      simp only [hnot, ↓reduceDIte, pwOfLast]
      have hval : ∀ c ∈ φ, c = [] := by
        intro c hc
        cases c with
        | nil => rfl
        | cons l _ =>
          have hmem : l.1 ∈ pwVarList φ hPD.1 :=
            (mem_pwVarList φ hPD.1).mpr
              (clauseVars_subset_cnfVars hc (mem_clauseVars.mpr ⟨l.2, by simp⟩))
          have hpos : 0 < (pwVarList φ hPD.1).length := List.length_pos_of_mem hmem
          omega
      by_cases hnil : [] ∈ φ
      · simp only [hnil, ↓reduceIte]
        change false = φ.eval σ
        symm
        rw [Bool.eq_false_iff]
        intro htrue
        have := (CNF.eval_eq_true_iff σ φ).mp htrue [] hnil
        simp at this
      · simp only [hnil, ↓reduceIte]
        change true = φ.eval σ
        symm
        rw [CNF.eval_eq_true_iff]
        intro c hc
        exact False.elim (hnil (hval c hc ▸ hc))
  | succ r ih =>
    have hr' : r < (pwVarList φ hPD.1).length := hr
    have ih' := ih hr'.le
    have ihMid := ih'.1 hr'
    let prevQ : Fin (pwLayerSize hPD (Fin.castSucc ⟨r, hr'⟩)) :=
      ((compilePathwidthOBDD φ hPD).runTo σ r hr'.le).cast
        (congrArg (pwLayerSize hPD) (Fin.ext rfl))
    have hrunStep : (compilePathwidthOBDD φ hPD).runTo σ (r + 1) hr =
        pwStep φ hPD ⟨r, hr'⟩ prevQ (σ (pwOrd φ hPD.1 ⟨r, hr'⟩)) := rfl
    cases hst : pwOfMid hPD ⟨r, hr'⟩ prevQ with
    | none =>
      rw [hst] at ihMid
      obtain ⟨c₀, hc₀, hc₀vars, hc₀false⟩ := ihMid
      constructor
      · intro ht
        have ht' : (⟨r, hr'⟩ : Fin (pwVarList φ hPD.1).length).val + 1 <
            (pwVarList φ hPD.1).length := ht
        rw [hrunStep]
        dsimp only [pwStep]
        simp only [ht', ↓reduceDIte]
        rw [hst]
        simp only [Fin.cast_eq_self, pwOfMid_pwToMid]
        refine ⟨c₀, hc₀, ?_, hc₀false⟩
        intro v hv
        obtain ⟨s, hs, rfl⟩ := hc₀vars v hv
        exact ⟨s, Nat.lt_succ_of_lt hs, rfl⟩
      · intro hlen
        have hnot : ¬ (⟨r, hr'⟩ : Fin (pwVarList φ hPD.1).length).val + 1 <
            (pwVarList φ hPD.1).length := by change ¬ r + 1 < _; omega
        rw [hrunStep]
        dsimp only [pwStep]
        simp only [hnot, ↓reduceDIte]
        rw [hst]
        simp only [Option.isSome_none, pwOfLast]
        change false = φ.eval σ
        symm
        rw [Bool.eq_false_iff]
        intro htrue
        have := (CNF.eval_eq_true_iff σ φ).mp htrue c₀ hc₀
        rw [hc₀false] at this
        simp at this
    | some f =>
      rw [hst] at ihMid
      obtain ⟨hprevSat, hfσ⟩ := ihMid
      by_cases hnow : ∀ c ∈ φ, pwClauseClosedAt φ hPD.1 ⟨r, hr'⟩ c → c.eval σ = true
      · have hcond : ∀ c ∈ φ, pwClauseClosedAt φ hPD.1 ⟨r, hr'⟩ c →
            pwEvalClauseAt hPD ⟨r, hr'⟩ f (σ (pwOrd φ hPD.1 ⟨r, hr'⟩)) c = true := by
          intro c hc hclosed
          rw [pwEvalClauseAt_eq hPD hc hclosed hfσ]
          exact hnow c hc hclosed
        have hsuccSat : ∀ c ∈ φ, (∀ v ∈ clauseVars c, ∃ s : Fin (pwVarList φ hPD.1).length,
            s.val < r + 1 ∧ pwOrd φ hPD.1 s = v) → c.eval σ = true := by
          intro c hc hvars
          by_cases hnil : c = []
          · apply hprevSat c hc
            intro v hv
            subst hnil
            simp at hv
          · obtain ⟨t₀, ht₀lt, hclosed⟩ :=
              (clause_prefix_iff_closed_before φ hPD.1 hc (r + 1) hr).mp ⟨hnil, hvars⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht₀lt) with hlt_r | heq_r
            · apply hprevSat c hc
              intro v hv
              obtain ⟨s, hsle, rfl⟩ := hclosed.2 v hv
              exact ⟨s, lt_of_le_of_lt hsle hlt_r, rfl⟩
            · have ht₀eq : t₀ = ⟨r, hr'⟩ := Fin.ext heq_r
              subst ht₀eq
              exact hnow c hc hclosed
        constructor
        · intro ht
          have ht' : (⟨r, hr'⟩ : Fin (pwVarList φ hPD.1).length).val + 1 <
              (pwVarList φ hPD.1).length := ht
          rw [hrunStep]
          dsimp only [pwStep]
          simp only [ht', ↓reduceDIte]
          rw [hst]
          dsimp only
          rw [ite_eq_left hcond]
          simp only [Fin.cast_eq_self, pwOfMid_pwToMid]
          refine ⟨hsuccSat, ?_⟩
          intro x
          split_ifs with hEq
          · rw [hEq]
          · exact hfσ ⟨x.1, _⟩
        · intro hlen
          have hnot : ¬ (⟨r, hr'⟩ : Fin (pwVarList φ hPD.1).length).val + 1 <
              (pwVarList φ hPD.1).length := by change ¬ r + 1 < _; omega
          rw [hrunStep]
          dsimp only [pwStep]
          simp only [hnot, ↓reduceDIte]
          rw [hst]
          dsimp only
          rw [ite_eq_left hcond]
          simp only [Option.isSome_some, pwOfLast]
          change true = φ.eval σ
          symm
          rw [CNF.eval_eq_true_iff]
          intro c hc
          apply hsuccSat c hc
          intro v hv
          have hvMem : v ∈ pwVarList φ hPD.1 :=
            (mem_pwVarList φ hPD.1).mpr (clauseVars_subset_cnfVars hc hv)
          obtain ⟨i, hi, hiv⟩ := List.mem_iff_getElem.mp hvMem
          exact ⟨⟨i, hi⟩, by omega, hiv⟩
      · push Not at hnow
        obtain ⟨c₀, hc₀, hc₀closed, hc₀ne⟩ := hnow
        have hc₀false : c₀.eval σ = false := Bool.eq_false_iff.mpr hc₀ne
        have hnotCond : ¬ ∀ c ∈ φ, pwClauseClosedAt φ hPD.1 ⟨r, hr'⟩ c →
            pwEvalClauseAt hPD ⟨r, hr'⟩ f (σ (pwOrd φ hPD.1 ⟨r, hr'⟩)) c = true := by
          intro hAll
          have := hAll c₀ hc₀ hc₀closed
          rw [pwEvalClauseAt_eq hPD hc₀ hc₀closed hfσ] at this
          exact hc₀ne this
        constructor
        · intro ht
          have ht' : (⟨r, hr'⟩ : Fin (pwVarList φ hPD.1).length).val + 1 <
              (pwVarList φ hPD.1).length := ht
          rw [hrunStep]
          dsimp only [pwStep]
          simp only [ht', ↓reduceDIte]
          rw [hst]
          dsimp only
          rw [ite_eq_right hnotCond]
          simp only [Fin.cast_eq_self, pwOfMid_pwToMid]
          refine ⟨c₀, hc₀, ?_, hc₀false⟩
          intro v hv
          obtain ⟨s, hsle, rfl⟩ := hc₀closed.2 v hv
          exact ⟨s, Nat.lt_succ_of_le hsle, rfl⟩
        · intro hlen
          have hnot : ¬ (⟨r, hr'⟩ : Fin (pwVarList φ hPD.1).length).val + 1 <
              (pwVarList φ hPD.1).length := by change ¬ r + 1 < _; omega
          rw [hrunStep]
          dsimp only [pwStep]
          simp only [hnot, ↓reduceDIte]
          rw [hst]
          dsimp only
          rw [ite_eq_right hnotCond]
          simp only [Option.isSome_none, pwOfLast]
          change false = φ.eval σ
          symm
          rw [Bool.eq_false_iff]
          intro htrue
          have := (CNF.eval_eq_true_iff σ φ).mp htrue c₀ hc₀
          exact hc₀ne this

/-- The OBDD constructed by `compilePathwidthOBDD` computes `φ.eval`. -/
theorem eval_compilePathwidthOBDD {ι : Type*} [DecidableEq ι] (φ : CNF ι) {m k : ℕ}
    {X : Fin m → Set ι} (hPD : (primalGraph φ).IsPathDecompositionOfWidthLe X k)
    (σ : ι → Bool) :
    (compilePathwidthOBDD φ hPD).eval σ = φ.eval σ := by
  have h := (runTo_compilePathwidthOBDD_spec φ hPD σ (pwVarList φ hPD.1).length le_rfl).2 rfl
  rw [CompleteOBDD.eval_eq]; simpa [compilePathwidthOBDD, pwOfLast] using h

private noncomputable def forgetQBFBlock {ι : Type*} (B : CompleteOBDD ι) :
    QuantKind × Finset ι → CompleteOBDD ι
  | (.ex, Z) => B.forget Z
  | (.all, Z) => B.forgetAll Z

private theorem width_forgetQBFBlock_le {ι : Type*} (B : CompleteOBDD ι)
    (b : QuantKind × Finset ι) : (forgetQBFBlock B b).width ≤ 2 ^ B.width := by
  rcases b with ⟨q, Z⟩
  cases q
  · exact B.width_forget_le Z
  · exact B.width_forgetAll_le Z

private theorem eval_forgetQBFBlock {ι : Type*} [DecidableEq ι] (B : CompleteOBDD ι)
    (b : QuantKind × Finset ι) (σ : ι → Bool) :
    (forgetQBFBlock B b).eval σ =
      QuantifiedCNF.evalPrefix [b] B.eval σ := by
  rcases b with ⟨q, Z⟩
  rw [Bool.eq_iff_iff]
  cases q
  · simp only [forgetQBFBlock, CompleteOBDD.eval_forget, QuantifiedCNF.evalPrefix_ex_cons,
      QuantifiedCNF.evalPrefix_nil]
  · simp only [forgetQBFBlock, CompleteOBDD.eval_forgetAll, QuantifiedCNF.evalPrefix_all_cons,
      QuantifiedCNF.evalPrefix_nil]

/-- **Corollary 2**: Compile a `QuantifiedCNF` with `ℓ` quantifier blocks and primal pathwidth `k`
into a complete OBDD of width at most `iterExp ℓ (2 ^ (k + 1))`. -/
noncomputable def compileQBF_of_pathwidth {ι : Type*} [DecidableEq ι] (F : QuantifiedCNF ι)
    {m k : ℕ} {X : Fin m → Set ι}
    (hPD : (primalGraph F.matrix).IsPathDecompositionOfWidthLe X k) :
    CompleteOBDD ι :=
  F.blocks.foldr (fun b acc => forgetQBFBlock acc b) (compilePathwidthOBDD F.matrix hPD)

/-- The OBDD constructed by `compileQBF_of_pathwidth` has width at most
`iterExp F.alternation (2 ^ (k + 1))`. -/
theorem width_compileQBF_of_pathwidth_le {ι : Type*} [DecidableEq ι] (F : QuantifiedCNF ι)
    {m k : ℕ} {X : Fin m → Set ι}
    (hPD : (primalGraph F.matrix).IsPathDecompositionOfWidthLe X k) :
    (compileQBF_of_pathwidth F hPD).width ≤ iterExp F.alternation (2 ^ (k + 1)) := by
  rw [QuantifiedCNF.alternation_eq]; dsimp only [compileQBF_of_pathwidth]
  induction F.blocks with
  | nil => exact width_compilePathwidthOBDD_le F.matrix hPD
  | cons b rest ih =>
    simp only [List.foldr_cons, List.length_cons, iterExp_succ]
    exact le_trans (width_forgetQBFBlock_le _ b) (Nat.pow_le_pow_right (by norm_num) ih)

/-- The OBDD constructed by `compileQBF_of_pathwidth` computes `F.eval`. -/
theorem eval_compileQBF_of_pathwidth {ι : Type*} [DecidableEq ι] (F : QuantifiedCNF ι)
    {m k : ℕ} {X : Fin m → Set ι}
    (hPD : (primalGraph F.matrix).IsPathDecompositionOfWidthLe X k) (σ : ι → Bool) :
    (compileQBF_of_pathwidth F hPD).eval σ = F.eval σ := by
  rw [QuantifiedCNF.eval_eq]; dsimp only [compileQBF_of_pathwidth]
  induction F.blocks generalizing σ with
  | nil => exact eval_compilePathwidthOBDD F.matrix hPD σ
  | cons b rest ih =>
    simp only [List.foldr_cons]
    rw [eval_forgetQBFBlock]
    rcases b with ⟨q, Z⟩
    rw [Bool.eq_iff_iff]
    cases q
    · simp only [QuantifiedCNF.evalPrefix_ex_cons, QuantifiedCNF.evalPrefix_nil]
      constructor
      · rintro ⟨τ, hτ, hB⟩; exact ⟨τ, hτ, by rwa [← ih τ]⟩
      · rintro ⟨τ, hτ, hR⟩; exact ⟨τ, hτ, by rwa [ih τ]⟩
    · simp only [QuantifiedCNF.evalPrefix_all_cons, QuantifiedCNF.evalPrefix_nil]
      constructor
      · intro h τ hτ; rw [← ih τ]; exact h τ hτ
      · intro h τ hτ; rw [ih τ]; exact h τ hτ

end Papers.lipics_stacs_2019_18
