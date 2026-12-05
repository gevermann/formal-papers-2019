module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sixie Yu, Kai Zhou, P. Jeffrey Brantingham,
   Yevgeniy Vorobeychik, "Computing Equilibria in Binary Networked Public Goods Games",
   arXiv:1911.05788, https://arxiv.org/abs/1911.05788. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1911_05788.ComplexityCommon
public import Papers.arxiv_1911_05788.Defs
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import Mathlib.Tactic.Linarith

/-!
# NP-Completeness of PSNE in Heterogeneous BNPGs (Theorem 3.1)

Formalization of **Theorem 3.1** (`\label{thm-hard}`, `main.tex:254-302`) of *Computing Equilibria
in Binary Networked Public Goods Games* (`arXiv:1911.05788`): deciding whether a heterogeneous BNPG
admits a pure-strategy Nash equilibrium (PSNE) is NP-complete.

## Main definitions

* `Papers.arxiv_1911_05788.HeteroBNPGInstance`: finite heterogeneous BNPG instance with integer
  investment costs and per-player integer externality tables.
* `Papers.arxiv_1911_05788.encHeteroBNPG`: binary encoding of `HeteroBNPGInstance`.
* `Papers.arxiv_1911_05788.HeteroBNPGPSNE`: the PSNE existence decision problem.
* `Papers.arxiv_1911_05788.heteroBNPGVerifier`: polynomial-time verifier for `HeteroBNPGPSNE`.
* `Papers.arxiv_1911_05788.independentSetToHeteroBNPG`: polynomial-time Karp reduction from
  `Cslib.Complexity.IndependentSet` to `HeteroBNPGPSNE`.

## Main results

* `Papers.arxiv_1911_05788.heteroBNPGPSNE_mem_NP`: `HeteroBNPGPSNE ∈ NP encHeteroBNPG`.
* `Papers.arxiv_1911_05788.polyTimeReducible_independentSet_heteroBNPGPSNE`: polynomial-time
  reduction from `Cslib.Complexity.IndependentSet`.
* `Papers.arxiv_1911_05788.heteroBNPGPSNE_npComplete`: **Theorem 3.1**, `HeteroBNPGPSNE` is
  `Cslib.Complexity.NPComplete` under `encHeteroBNPG`.
* `Papers.arxiv_1911_05788.heteroBNPGPSNE_nonvacuity`: concrete valid YES and NO instances.
-/

public section

namespace Papers.arxiv_1911_05788

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private theorem list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- A finite heterogeneous Binary Networked Public Goods game instance with integer investment
costs and integer-valued externality tables. Player `i < costs.length` has cost `costs.getD i 0`
and externality function `m ↦ evalTable (externalities.getD i []) m`. -/
@[ext]
structure HeteroBNPGInstance where
  /-- List of undirected edges between player indices `0, ..., costs.length - 1`. -/
  edges : List (ℕ × ℕ)
  /-- Investment cost `c_i ∈ ℤ` for each player `i`. -/
  costs : List ℤ
  /-- Externality table `g_i` for each player `i`. -/
  externalities : List (List ℤ)
  deriving DecidableEq, Repr, Inhabited

/-- Tuple encoding underlying `encHeteroBNPG`. -/
private abbrev encHeteroTuple :=
  encPair (encList (encPair encNat encNat))
    (encPair (encList encIntBin) (encList (encList encIntBin)))

/-- Binary encoding of `HeteroBNPGInstance` as a nested framed tuple of its fields. -/
def encHeteroBNPG : HeteroBNPGInstance ↪ List Bool :=
  ⟨fun x ↦ encHeteroTuple (x.edges, (x.costs, x.externalities)),
    fun x y h ↦ by
      have h' := encHeteroTuple.injective h
      rcases x with ⟨e₁, c₁, g₁⟩
      rcases y with ⟨e₂, c₂, g₂⟩
      simp only [Prod.mk.injEq] at h'
      rcases h' with ⟨rfl, rfl, rfl⟩
      rfl⟩

private theorem length_costs_le_encHeteroBNPG (x : HeteroBNPGInstance) :
    x.costs.length ≤ (encHeteroBNPG x).length := by
  have h1 : x.costs.length ≤ (encList encIntBin x.costs).length :=
    length_le_length_encList encIntBin x.costs
  have h2 : (encList encIntBin x.costs).length ≤
      (encPair (encList encIntBin) (encList (encList encIntBin))
        (x.costs, x.externalities)).length :=
    length_le_encPair_left (encList encIntBin) (encList (encList encIntBin))
      (x.costs, x.externalities)
  have h3 : (encPair (encList encIntBin) (encList (encList encIntBin))
      (x.costs, x.externalities)).length ≤ (encHeteroBNPG x).length :=
    length_le_encPair_right (encList (encPair encNat encNat))
      (encPair (encList encIntBin) (encList (encList encIntBin)))
      (x.edges, (x.costs, x.externalities))
  exact h1.trans (h2.trans h3)

private theorem computableInPolyTime_hetero_tuple :
    ComputableInPolyTime (fun x : HeteroBNPGInstance ↦ (x.edges, (x.costs, x.externalities)))
      encHeteroBNPG encHeteroTuple :=
  of_eq fun _ ↦ rfl

private theorem computableInPolyTime_hetero_ofTuple :
    ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × (List ℤ × List (List ℤ)) ↦
        HeteroBNPGInstance.mk p.1 p.2.1 p.2.2)
      encHeteroTuple encHeteroBNPG :=
  of_eq fun _ ↦ rfl

attribute [local irreducible] encHeteroBNPG encIntBin encNat encUnary encBool encBits encPair
  encList

private theorem computableInPolyTime_hetero_edges :
    ComputableInPolyTime HeteroBNPGInstance.edges encHeteroBNPG (encList (encPair encNat encNat)) :=
  (fst _ _).comp computableInPolyTime_hetero_tuple

private theorem computableInPolyTime_hetero_costs :
    ComputableInPolyTime HeteroBNPGInstance.costs encHeteroBNPG (encList encIntBin) :=
  (fst _ _).comp ((snd _ _).comp computableInPolyTime_hetero_tuple)

private theorem computableInPolyTime_hetero_externalities :
    ComputableInPolyTime HeteroBNPGInstance.externalities encHeteroBNPG
      (encList (encList encIntBin)) :=
  (snd _ _).comp ((snd _ _).comp computableInPolyTime_hetero_tuple)

private theorem computableInPolyTime_hetero_mk {γ : Type} {encIn : γ ↪ List Bool}
    {e : γ → List (ℕ × ℕ)} {c : γ → List ℤ} {g : γ → List (List ℤ)}
    (he : ComputableInPolyTime e encIn (encList (encPair encNat encNat)))
    (hc : ComputableInPolyTime c encIn (encList encIntBin))
    (hg : ComputableInPolyTime g encIn (encList (encList encIntBin))) :
    ComputableInPolyTime (fun x ↦ HeteroBNPGInstance.mk (e x) (c x) (g x)) encIn encHeteroBNPG :=
  computableInPolyTime_hetero_ofTuple.comp (he.prod (hc.prod hg))

namespace HeteroBNPGInstance

/-- A `HeteroBNPGInstance` is valid if it provides one non-decreasing externality table per
player. -/
def Valid (x : HeteroBNPGInstance) : Prop :=
  x.externalities.length = x.costs.length ∧ ∀ tbl ∈ x.externalities, isNonDecreasing tbl = true

/-- Boolean decision procedure for `HeteroBNPGInstance.Valid`. -/
def validBool (x : HeteroBNPGInstance) : Bool :=
  decide (x.externalities.length = x.costs.length) && x.externalities.all isNonDecreasing

/-- `validBool` decides `HeteroBNPGInstance.Valid`. -/
theorem validBool_eq_true_iff (x : HeteroBNPGInstance) :
    x.validBool = true ↔ x.Valid := by
  simp [validBool, Valid, List.all_eq_true]

/-- Realize a valid `HeteroBNPGInstance` as a `BNPG (Fin x.costs.length)`. -/
def toBNPG (x : HeteroBNPGInstance) (hx : x.Valid) : BNPG (Fin x.costs.length) where
  graph :=
    { Adj := fun i j ↦ edgeAdjBool x.edges i.val j.val = true
      symm := ⟨fun i j h ↦ edgeAdjBool_symm x.edges i.val j.val h⟩
      loopless := ⟨fun i h ↦ edgeAdjBool_irrefl x.edges i.val h⟩ }
  externality i m := (evalTable (x.externalities.getD i.val []) m : ℝ)
  externality_mono i := by
    have hi : i.val < x.externalities.length := hx.1.symm ▸ i.isLt
    rw [list_getD_eq_getElem _ _ hi]
    exact evalTable_mono (hx.2 _ (List.getElem_mem hi))
  cost i := (x.costs.getD i.val 0 : ℝ)

/-- Adjacency in `x.toBNPG hx` agrees with `edgeAdjBool x.edges`. -/
theorem toBNPG_adj_iff (x : HeteroBNPGInstance) (hx : x.Valid) (i j : Fin x.costs.length) :
    (x.toBNPG hx).graph.Adj i j ↔ edgeAdjBool x.edges i.val j.val = true := by
  rfl

/-- Cost in `x.toBNPG hx` equals the integer entry `x.costs.getD i 0` cast to `ℝ`. -/
theorem toBNPG_cost (x : HeteroBNPGInstance) (hx : x.Valid) (i : Fin x.costs.length) :
    (x.toBNPG hx).cost i = (x.costs.getD i.val 0 : ℝ) := by
  rfl

/-- Externality in `x.toBNPG hx` equals `evalTable (x.externalities.getD i []) m` cast to `ℝ`. -/
theorem toBNPG_externality (x : HeteroBNPGInstance) (hx : x.Valid) (i : Fin x.costs.length)
    (m : ℕ) :
    (x.toBNPG hx).externality i m = (evalTable (x.externalities.getD i.val []) m : ℝ) := by
  rfl

/-- Decidability of adjacency in `x.toBNPG hx`. -/
instance instDecidableRelToBNPGAdj (x : HeteroBNPGInstance) (hx : x.Valid) :
    DecidableRel (x.toBNPG hx).graph.Adj :=
  fun i j ↦ decidable_of_iff (edgeAdjBool x.edges i.val j.val = true)
    (x.toBNPG_adj_iff hx i j).symm

end HeteroBNPGInstance

/-- The decision problem **HeteroBNPGPSNE** (Theorem 3.1, `main.tex:254-256`):
valid finite heterogeneous BNPG instances that admit a pure-strategy Nash equilibrium. -/
def HeteroBNPGPSNE : Set HeteroBNPGInstance :=
  {x | ∃ hx : x.Valid, ∃ s : Fin x.costs.length → Bool, (x.toBNPG hx).IsPSNE s}

/-- Polynomial-time verifier for `HeteroBNPGPSNE`: interprets bit `i` of the certificate `w` as
player `i`'s binary action and checks `Valid` together with Eq. `\eqref{eqn-condition-2}` at every
player `i < x.costs.length`. -/
def heteroBNPGVerifier : HeteroBNPGInstance × List Bool → Bool
  | (x, w) =>
    let n := x.costs.length
    x.validBool &&
      (List.range n).all fun i ↦
        let m := (List.range n).countP fun j ↦ edgeAdjBool x.edges i j && w.getD j false
        let tbl := x.externalities.getD i []
        let delta := evalTable tbl (m + 1) - evalTable tbl m
        let c := x.costs.getD i 0
        if w.getD i false then decide (c ≤ delta) else decide (delta ≤ c)

private theorem hetero_countP_eq_investingNeighbors (x : HeteroBNPGInstance) (hx : x.Valid)
    (w : List Bool) (i : Fin x.costs.length) :
    (List.range x.costs.length).countP (fun j ↦ edgeAdjBool x.edges i.val j && w.getD j false) =
      (x.toBNPG hx).investingNeighbors (fun j : Fin x.costs.length ↦ w.getD j.val false) i := by
  rw [countP_range_eq_card_filter_fin, BNPG.investingNeighbors_eq_card]
  congr 1; ext j
  simp [SimpleGraph.mem_neighborFinset, HeteroBNPGInstance.toBNPG_adj_iff]

private theorem heteroBNPGVerifier_eq_true_iff (x : HeteroBNPGInstance) (w : List Bool) :
    heteroBNPGVerifier (x, w) = true ↔
      ∃ hx : x.Valid, (x.toBNPG hx).IsPSNE (fun i : Fin x.costs.length ↦ w.getD i.val false) := by
  simp only [heteroBNPGVerifier, Bool.and_eq_true, HeteroBNPGInstance.validBool_eq_true_iff]
  constructor
  · rintro ⟨hx, hall⟩
    refine ⟨hx, (BNPG.isPSNE_iff_delta _ _).mpr fun i ↦ ?_⟩
    rw [List.all_eq_true] at hall
    have hi := hall i.val (List.mem_range.mpr i.isLt)
    rw [hetero_countP_eq_investingNeighbors x hx w i] at hi
    rw [BNPG.deltaExternality_eq, HeteroBNPGInstance.toBNPG_externality,
      HeteroBNPGInstance.toBNPG_externality, HeteroBNPGInstance.toBNPG_cost]
    cases hwi : w.getD i.val false
    · simp only [hwi, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hi
      exact ⟨(fun h ↦ by cases h), fun _ ↦ by exact_mod_cast hi⟩
    · simp only [hwi, ↓reduceIte, decide_eq_true_eq] at hi
      exact ⟨fun _ ↦ by exact_mod_cast hi, (fun h ↦ by cases h)⟩
  · rintro ⟨hx, hpsne⟩
    refine ⟨hx, List.all_eq_true.mpr fun i hi ↦ ?_⟩
    rw [List.mem_range] at hi
    have hdelta := ((BNPG.isPSNE_iff_delta _ _).mp hpsne) ⟨i, hi⟩
    rw [hetero_countP_eq_investingNeighbors x hx w ⟨i, hi⟩]
    rw [BNPG.deltaExternality_eq, HeteroBNPGInstance.toBNPG_externality,
      HeteroBNPGInstance.toBNPG_externality, HeteroBNPGInstance.toBNPG_cost] at hdelta
    cases hwi : w.getD i false
    · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      exact_mod_cast hdelta.2 hwi
    · simp only [↓reduceIte, decide_eq_true_eq]
      exact_mod_cast hdelta.1 hwi

private theorem isVerifier_heteroBNPGVerifier :
    IsVerifier encHeteroBNPG Polynomial.X heteroBNPGVerifier HeteroBNPGPSNE := by
  refine IsVerifier.of_padding (fun x w _ h ↦ ?_) (fun x ⟨hx, s, hs⟩ ↦ ?_)
  · obtain ⟨hx, hpsne⟩ := (heteroBNPGVerifier_eq_true_iff x w).mp h
    exact ⟨hx, _, hpsne⟩
  · refine ⟨List.ofFn s, ?_, fun k ↦ ?_⟩
    · simp only [List.length_ofFn, Polynomial.eval_X]
      exact length_costs_le_encHeteroBNPG x
    · rw [heteroBNPGVerifier_eq_true_iff]
      refine ⟨hx, ?_⟩
      have hfun : (fun i : Fin x.costs.length ↦
          (List.ofFn s ++ List.replicate k false).getD i.val false) = s := by
        funext i
        have hi : i.val < (List.ofFn s).length := by simp [i.isLt]
        rw [list_getD_eq_getElem _ _ (Nat.lt_of_lt_of_le hi (by simp)),
          List.getElem_append_left hi, List.getElem_ofFn]
      simpa only [hfun] using hs

private theorem computableInPolyTime_heteroBNPGVerifier :
    ComputableInPolyTime heteroBNPGVerifier (encPair encHeteroBNPG encBits) encBool := by
  unfold heteroBNPGVerifier HeteroBNPGInstance.validBool
  have hx : ComputableInPolyTime (fun p : HeteroBNPGInstance × List Bool ↦ p.1)
      (encPair encHeteroBNPG encBits) encHeteroBNPG := fst _ _
  have hw : ComputableInPolyTime (fun p : HeteroBNPGInstance × List Bool ↦ p.2)
      (encPair encHeteroBNPG encBits) encBits := snd _ _
  have hedges : ComputableInPolyTime (fun p : HeteroBNPGInstance × List Bool ↦ p.1.edges)
      (encPair encHeteroBNPG encBits) (encList (encPair encNat encNat)) :=
    computableInPolyTime_hetero_edges.comp hx
  have hcosts : ComputableInPolyTime (fun p : HeteroBNPGInstance × List Bool ↦ p.1.costs)
      (encPair encHeteroBNPG encBits) (encList encIntBin) :=
    computableInPolyTime_hetero_costs.comp hx
  have hexts : ComputableInPolyTime (fun p : HeteroBNPGInstance × List Bool ↦ p.1.externalities)
      (encPair encHeteroBNPG encBits) (encList (encList encIntBin)) :=
    computableInPolyTime_hetero_externalities.comp hx
  have hn : ComputableInPolyTime (fun p : HeteroBNPGInstance × List Bool ↦ p.1.costs.length)
      (encPair encHeteroBNPG encBits) encUnary := (length_list encIntBin).comp hcosts
  have hglen : ComputableInPolyTime
      (fun p : HeteroBNPGInstance × List Bool ↦ p.1.externalities.length)
      (encPair encHeteroBNPG encBits) encUnary := (length_list (encList encIntBin)).comp hexts
  have hvalid : ComputableInPolyTime
      (fun p : HeteroBNPGInstance × List Bool ↦
        decide (p.1.externalities.length = p.1.costs.length) &&
          p.1.externalities.all isNonDecreasing)
      (encPair encHeteroBNPG encBits) encBool := by
    have hlenEq : ComputableInPolyTime
        (fun p : HeteroBNPGInstance × List Bool ↦
          decide (p.1.externalities.length = p.1.costs.length))
        (encPair encHeteroBNPG encBits) encBool :=
      (bool_and' (unary_le' hglen hn) (unary_le' hn hglen)).of_enc_eq fun p ↦ by
        congr 1; rw [Bool.eq_iff_iff]; simp; omega
    have hallMono : ComputableInPolyTime
        (fun p : HeteroBNPGInstance × List Bool ↦ p.1.externalities.all isNonDecreasing)
        (encPair encHeteroBNPG encBits) encBool :=
      allWithInput hexts (computableInPolyTime_isNonDecreasing.comp (snd _ _))
    exact bool_and' hlenEq hallMono
  have hrange : ComputableInPolyTime
      (fun p : HeteroBNPGInstance × List Bool ↦ List.range p.1.costs.length)
      (encPair encHeteroBNPG encBits) (encList encUnary) := range.comp hn
  refine bool_and' hvalid (allWithInput hrange ?_)
  have hqp : ComputableInPolyTime (fun q : (HeteroBNPGInstance × List Bool) × ℕ ↦ q.1)
      (encPair (encPair encHeteroBNPG encBits) encUnary) (encPair encHeteroBNPG encBits) :=
    fst _ _
  have hqi : ComputableInPolyTime (fun q : (HeteroBNPGInstance × List Bool) × ℕ ↦ q.2)
      (encPair (encPair encHeteroBNPG encBits) encUnary) encUnary := snd _ _
  have hm : ComputableInPolyTime
      (fun q : (HeteroBNPGInstance × List Bool) × ℕ ↦
        (List.range q.1.1.costs.length).countP fun j ↦
          edgeAdjBool q.1.1.edges q.2 j && q.1.2.getD j false)
      (encPair (encPair encHeteroBNPG encBits) encUnary) encUnary := by
    refine countPWithInput (hrange.comp hqp) ?_
    have hrq := fst (encPair (encPair encHeteroBNPG encBits) encUnary) encUnary
    have hrj := snd (encPair (encPair encHeteroBNPG encBits) encUnary) encUnary
    exact bool_and'
      (computableInPolyTime_edgeAdjBool (hedges.comp (hqp.comp hrq)) (hqi.comp hrq) hrj)
      (bitsGetDWithInput (hw.comp (hqp.comp hrq)) hrj false)
  have htbl : ComputableInPolyTime
      (fun q : (HeteroBNPGInstance × List Bool) × ℕ ↦ q.1.1.externalities.getD q.2 [])
      (encPair (encPair encHeteroBNPG encBits) encUnary) (encList encIntBin) :=
    listGetDWithInput (hexts.comp hqp) hqi []
  have hdelta : ComputableInPolyTime
      (fun q : (HeteroBNPGInstance × List Bool) × ℕ ↦
        evalTable (q.1.1.externalities.getD q.2 [])
            (((List.range q.1.1.costs.length).countP fun j ↦
              edgeAdjBool q.1.1.edges q.2 j && q.1.2.getD j false) + 1) -
          evalTable (q.1.1.externalities.getD q.2 [])
            ((List.range q.1.1.costs.length).countP fun j ↦
              edgeAdjBool q.1.1.edges q.2 j && q.1.2.getD j false))
      (encPair (encPair encHeteroBNPG encBits) encUnary) encIntBin :=
    intBin_sub'
      (computableInPolyTime_evalTable.comp (htbl.prod (unary_add' hm (const 1))))
      (computableInPolyTime_evalTable.comp (htbl.prod hm))
  have hc : ComputableInPolyTime
      (fun q : (HeteroBNPGInstance × List Bool) × ℕ ↦ q.1.1.costs.getD q.2 0)
      (encPair (encPair encHeteroBNPG encBits) encUnary) encIntBin :=
    listGetDWithInput (hcosts.comp hqp) hqi 0
  have hact : ComputableInPolyTime
      (fun q : (HeteroBNPGInstance × List Bool) × ℕ ↦ q.1.2.getD q.2 false)
      (encPair (encPair encHeteroBNPG encBits) encUnary) encBool :=
    bitsGetDWithInput (hw.comp hqp) hqi false
  exact ite' hact (intBin_le.comp (hc.prod hdelta)) (intBin_le.comp (hdelta.prod hc))

/-- `HeteroBNPGPSNE` belongs to `Cslib.Complexity.NP`. -/
theorem heteroBNPGPSNE_mem_NP : HeteroBNPGPSNE ∈ NP encHeteroBNPG :=
  ⟨Polynomial.X, heteroBNPGVerifier, computableInPolyTime_heteroBNPGVerifier,
    isVerifier_heteroBNPGVerifier⟩

/-- Fixed valid YES instance for `HeteroBNPGPSNE` (single isolated player with zero cost and
constant externality). -/
def heteroYesInstance : HeteroBNPGInstance :=
  { edges := [], costs := [0], externalities := [[0]] }

/-- Fixed valid NO instance for `HeteroBNPGPSNE` (two-player anti-coordination/coordination
example from Section 3, scaled by 2 to integers). -/
def heteroNoInstance : HeteroBNPGInstance :=
  { edges := [(0, 1)], costs := [1, 1], externalities := [[0, 2], [0, 0, 2]] }

private theorem heteroYesInstance_mem : heteroYesInstance ∈ HeteroBNPGPSNE := by
  have hv : heteroYesInstance.Valid := ⟨rfl, by simp [heteroYesInstance, isNonDecreasing_eq]⟩
  refine ⟨hv, fun _ ↦ false, (BNPG.isPSNE_iff_delta _ _).mpr fun i ↦ ?_⟩
  have hlen : heteroYesInstance.costs.length = 1 := rfl
  have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
  subst hi
  have hcnt : (heteroYesInstance.toBNPG hv).investingNeighbors (fun _ ↦ false) ⟨0, by decide⟩ =
      0 := by
    rw [BNPG.investingNeighbors_eq_card]
    simp
  rw [hcnt, BNPG.deltaExternality_eq, HeteroBNPGInstance.toBNPG_externality,
    HeteroBNPGInstance.toBNPG_externality, HeteroBNPGInstance.toBNPG_cost]
  exact ⟨(fun h ↦ by cases h), fun _ ↦ by simp [heteroYesInstance, evalTable_eq]⟩

private theorem heteroNoInstance_valid : heteroNoInstance.Valid := by
  refine ⟨rfl, ?_⟩
  intro tbl htbl
  simp only [heteroNoInstance, List.mem_cons, List.not_mem_nil, or_false] at htbl
  rcases htbl with rfl | rfl <;> (rw [isNonDecreasing_eq]; decide)

private theorem heteroNoInstance_notMem : heteroNoInstance ∉ HeteroBNPGPSNE := by
  rintro ⟨hv, s, hs⟩
  have hdelta := (BNPG.isPSNE_iff_delta _ _).mp hs
  have hlen : heteroNoInstance.costs.length = 2 := rfl
  let p0 : Fin heteroNoInstance.costs.length := ⟨0, by decide⟩
  let p1 : Fin heteroNoInstance.costs.length := ⟨1, by decide⟩
  have hN0 : (heteroNoInstance.toBNPG hv).graph.neighborFinset p0 = {p1} := by
    ext j
    simp only [SimpleGraph.mem_neighborFinset, HeteroBNPGInstance.toBNPG_adj_iff,
      Finset.mem_singleton]
    have hj : j.val = 0 ∨ j.val = 1 := by omega
    rcases hj with h | h
    · have hj0 : j = p0 := Fin.ext h
      subst hj0
      simp [p0, p1, heteroNoInstance, edgeAdjBool_eq]
    · have hj1 : j = p1 := Fin.ext h
      subst hj1
      simp [p0, p1, heteroNoInstance, edgeAdjBool_eq]
  have hN1 : (heteroNoInstance.toBNPG hv).graph.neighborFinset p1 = {p0} := by
    ext j
    simp only [SimpleGraph.mem_neighborFinset, HeteroBNPGInstance.toBNPG_adj_iff,
      Finset.mem_singleton]
    have hj : j.val = 0 ∨ j.val = 1 := by omega
    rcases hj with h | h
    · have hj0 : j = p0 := Fin.ext h
      subst hj0
      simp [p0, p1, heteroNoInstance, edgeAdjBool_eq]
    · have hj1 : j = p1 := Fin.ext h
      subst hj1
      simp [p0, p1, heteroNoInstance, edgeAdjBool_eq]
  have hn0 : (heteroNoInstance.toBNPG hv).investingNeighbors s p0 = (s p1).toNat := by
    rw [BNPG.investingNeighbors_eq_card, hN0, Finset.filter_singleton]
    cases h1 : s p1 <;> simp
  have hn1 : (heteroNoInstance.toBNPG hv).investingNeighbors s p1 = (s p0).toNat := by
    rw [BNPG.investingNeighbors_eq_card, hN1, Finset.filter_singleton]
    cases h0 : s p0 <;> simp
  have hp0 := hdelta p0
  have hp1 := hdelta p1
  rw [hn0, BNPG.deltaExternality_eq, HeteroBNPGInstance.toBNPG_externality,
    HeteroBNPGInstance.toBNPG_externality, HeteroBNPGInstance.toBNPG_cost] at hp0
  rw [hn1, BNPG.deltaExternality_eq, HeteroBNPGInstance.toBNPG_externality,
    HeteroBNPGInstance.toBNPG_externality, HeteroBNPGInstance.toBNPG_cost] at hp1
  cases h0 : s p0 <;> cases h1 : s p1
  · have hle := hp0.2 h0; simp [p0, h1, heteroNoInstance, evalTable_eq] at hle
  · have hle := hp1.1 h1; simp [p1, h0, heteroNoInstance, evalTable_eq] at hle; linarith
  · have hle := hp1.2 h1; simp [p1, h0, heteroNoInstance, evalTable_eq] at hle
  · have hle := hp0.1 h0; simp [p0, h1, heteroNoInstance, evalTable_eq] at hle; linarith

/-- Externality table of the auxiliary threshold player `t` in the Theorem 3.1 reduction:
for `k ≥ 2`, `g_t(0) = g_t(1) = 0` and `g_t(m) = 2m` for `2 ≤ m ≤ k` (clamping at `2k`), giving
`Δg_t(0) = 0 < 1`, `Δg_t(m) ≥ 2 > 1` for `1 ≤ m < k`, and `Δg_t(m) = 0 < 1` for `m ≥ k`. -/
def heteroExtTableT (k : ℕ) : List ℤ :=
  if k ≤ 1 then [0]
  else (List.range (k + 1)).map fun m : ℕ ↦ if m ≤ 1 then (0 : ℤ) else 2 * (m : ℤ)

private theorem isNonDecreasing_heteroExtTableT (k : ℕ) :
    isNonDecreasing (heteroExtTableT k) = true := by
  unfold heteroExtTableT
  split_ifs with hk
  · rw [isNonDecreasing_eq]; decide
  · simp only [isNonDecreasing_eq, List.all_eq_true, decide_eq_true_eq]
    intro p hp
    rw [List.mem_iff_getElem] at hp
    obtain ⟨idx, hidx, rfl⟩ := hp
    simp only [List.length_zip, List.length_tail, List.length_map, List.length_range] at hidx
    simp only [List.getElem_zip, List.getElem_tail, List.getElem_map, List.getElem_range]
    split_ifs <;> omega

private theorem heteroExtTableT_delta_zero (k : ℕ) :
    evalTable (heteroExtTableT k) 1 - evalTable (heteroExtTableT k) 0 = 0 := by
  unfold heteroExtTableT
  split_ifs with hk
  · simp [evalTable_eq]
  · rw [evalTable_eq_getElem (by simp; omega), evalTable_eq_getElem (by simp)]
    simp

private theorem heteroExtTableT_delta_lt {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m < k) :
    2 ≤ evalTable (heteroExtTableT k) (m + 1) - evalTable (heteroExtTableT k) m := by
  have hk : ¬(k ≤ 1) := by omega
  simp only [heteroExtTableT, hk, ↓reduceIte]
  rw [evalTable_eq_getElem (by simp; omega), evalTable_eq_getElem (by simp; omega)]
  simp only [List.getElem_map, List.getElem_range]
  split_ifs <;> omega

private theorem heteroExtTableT_delta_ge {k m : ℕ} (hkm : k ≤ m) :
    evalTable (heteroExtTableT k) (m + 1) - evalTable (heteroExtTableT k) m = 0 := by
  unfold heteroExtTableT
  split_ifs with hk
  · simp [evalTable_eq]
  · set tbl := (List.range (k + 1)).map fun j : ℕ ↦ if j ≤ 1 then (0 : ℤ) else 2 * (j : ℤ)
    have hlen : tbl.length = k + 1 := by simp [tbl]
    have hne : tbl ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    rw [evalTable_eq_last hne (by omega), evalTable_eq_last hne (by omega)]
    ring

/-- Polynomial-time Karp reduction from `Cslib.Complexity.IndependentSet` to `HeteroBNPGPSNE`
(Theorem 3.1, `main.tex:259-277`, scaled by 2 to integers). -/
def independentSetToHeteroBNPG (x : IndependentSetInstance) : HeteroBNPGInstance :=
  let V := x.graph.distinctVertices
  let n := V.length
  if decide (x.m ≤ 0) then
    heteroYesInstance
  else if decide (n < x.m) then
    heteroNoInstance
  else
    let k := min n x.m
    let edges := graphIndexEdges x.graph ++ (List.range n).map fun i ↦ (i, n)
    let costs := List.replicate (n + 1) (1 : ℤ)
    let externalities := List.replicate n ([0, 2] : List ℤ) ++ [heteroExtTableT k]
    { edges, costs, externalities }

private theorem independentSetToHeteroBNPG_mem_iff (x : IndependentSetInstance) :
    independentSetToHeteroBNPG x ∈ HeteroBNPGPSNE ↔ x ∈ IndependentSet := by
  unfold independentSetToHeteroBNPG
  dsimp only
  set V := x.graph.distinctVertices
  set n := V.length
  by_cases hm0 : x.m ≤ 0
  · simp only [hm0, decide_true, ↓reduceIte]
    refine ⟨fun _ ↦ ?_, fun _ ↦ heteroYesInstance_mem⟩
    have hmEq : x.m = 0 := Nat.eq_zero_of_le_zero hm0
    exact (mem_IndependentSet_iff_fin x).mpr ⟨∅, by simp [hmEq], by simp⟩
  · simp only [hm0, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hnm : n < x.m
    · simp only [hnm, decide_true, ↓reduceIte]
      refine ⟨fun h ↦ absurd h heteroNoInstance_notMem, fun hx ↦ ?_⟩
      have hle := Graph.le_card_of_mem_IndependentSet hx
      rw [← Graph.length_distinctVertices] at hle
      exact absurd hle (not_le_of_gt hnm)
    · simp only [hnm, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hpos : 1 ≤ x.m := by omega
      have hmn : x.m ≤ n := by omega
      have hk : min n x.m = x.m := Nat.min_eq_right hmn
      set inst : HeteroBNPGInstance :=
        { edges := graphIndexEdges x.graph ++ (List.range n).map fun i ↦ (i, n)
          costs := List.replicate (n + 1) (1 : ℤ)
          externalities := List.replicate n ([0, 2] : List ℤ) ++ [heteroExtTableT (min n x.m)] }
      have hlenC : inst.costs.length = n + 1 := by simp [inst]
      have hvalid : inst.Valid := by
        refine ⟨by simp [inst], fun tbl htbl ↦ ?_⟩
        simp only [inst, List.mem_append, List.mem_replicate, List.mem_singleton] at htbl
        rcases htbl with ⟨_, rfl⟩ | rfl
        · rw [isNonDecreasing_eq]; decide
        · exact isNonDecreasing_heteroExtTableT _
      have hadj_lt : ∀ (i j : Fin inst.costs.length), i.val < n → j.val < n →
          ((inst.toBNPG hvalid).graph.Adj i j ↔
            x.graph.toSimpleGraph.Adj (V.getD i.val 0) (V.getD j.val 0)) := by
        intro i j hi hj
        rw [HeteroBNPGInstance.toBNPG_adj_iff, edgeAdjBool_eq]
        simp only [inst, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
          List.mem_append, List.mem_map, List.mem_range, mem_graphIndexEdges_iff, Prod.mk.injEq]
        constructor
        · rintro ⟨_, (⟨_, _, h⟩ | ⟨a, _, _, h2⟩) | (⟨_, _, h⟩ | ⟨a, _, _, h2⟩)⟩
          · exact h
          · omega
          · exact h.symm
          · omega
        · intro h
          have hne : i.val ≠ j.val := fun heq ↦ by
            rw [heq] at h; exact x.graph.toSimpleGraph.loopless.irrefl _ h
          exact ⟨hne, Or.inl (Or.inl ⟨hi, hj, h⟩)⟩
      have hadj_t : ∀ (i t : Fin inst.costs.length),
          i.val < n → t.val = n → (inst.toBNPG hvalid).graph.Adj i t := by
        intro i t hi ht
        rw [HeteroBNPGInstance.toBNPG_adj_iff, edgeAdjBool_eq]
        simp only [inst, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
          List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq]
        exact ⟨by omega, Or.inl (Or.inr ⟨i.val, hi, rfl, ht.symm⟩)⟩
      have hcost : ∀ i : Fin inst.costs.length, (inst.toBNPG hvalid).cost i = 1 := by
        intro i
        rw [HeteroBNPGInstance.toBNPG_cost, list_getD_eq_getElem _ _ i.isLt]
        simp [inst]
      have hext_lt : ∀ (i : Fin inst.costs.length), i.val < n → ∀ m,
          (inst.toBNPG hvalid).externality i m = (evalTable [0, 2] m : ℝ) := by
        intro i hi m
        rw [HeteroBNPGInstance.toBNPG_externality]
        have hlenG : inst.externalities.length = n + 1 := by simp [inst]
        rw [list_getD_eq_getElem _ _ (by omega)]
        simp only [inst]
        rw [List.getElem_append_left (by simp [hi]), List.getElem_replicate]
      have hext_t : ∀ (t : Fin inst.costs.length), t.val = n → ∀ m,
          (inst.toBNPG hvalid).externality t m = (evalTable (heteroExtTableT x.m) m : ℝ) := by
        intro t ht m
        rw [HeteroBNPGInstance.toBNPG_externality]
        have hlenG : inst.externalities.length = n + 1 := by simp [inst]
        rw [list_getD_eq_getElem _ _ (by omega)]
        simp only [inst, hk]
        rw [List.getElem_append_right (by simp [ht])]
        simp [ht]
      let tFin : Fin inst.costs.length := ⟨n, by omega⟩
      constructor
      · rintro ⟨hv, s, hs⟩
        have hs : (inst.toBNPG hvalid).IsPSNE s := hs
        have hdelta := (BNPG.isPSNE_iff_delta _ _).mp hs
        have hst : s tFin = false := by
          by_contra hst_ne
          have hst_true : s tFin = true := by cases h : s tFin <;> simp_all
          have hall_false : ∀ i : Fin inst.costs.length, i.val < n → s i = false := by
            intro i hi
            by_contra hsi_ne
            have hsi_true : s i = true := by cases h : s i <;> simp_all
            have hni_pos : 1 ≤ (inst.toBNPG hvalid).investingNeighbors s i := by
              rw [BNPG.investingNeighbors_eq_card]
              exact Finset.card_pos.mpr ⟨tFin, Finset.mem_filter.mpr
                ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (hadj_t i tFin hi rfl), hst_true⟩⟩
            have hle := (hdelta i).1 hsi_true
            rw [hcost, BNPG.deltaExternality_eq, hext_lt i hi, hext_lt i hi] at hle
            have heval1 : evalTable [0, 2] ((inst.toBNPG hvalid).investingNeighbors s i + 1) = 2 :=
              evalTable_eq_last (by simp) (by simp)
            have heval0 : evalTable [0, 2] ((inst.toBNPG hvalid).investingNeighbors s i) = 2 :=
              evalTable_eq_last (by simp) (by simp; omega)
            rw [heval1, heval0] at hle; norm_num at hle
          have hnt0 : (inst.toBNPG hvalid).investingNeighbors s tFin = 0 := by
            rw [BNPG.investingNeighbors_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro j hjN hsj
            have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hjN
            have hjne : j ≠ tFin := ((inst.toBNPG hvalid).graph.ne_of_adj hadj).symm
            have hjlt : j.val < n := by
              have := j.isLt; have : j.val ≠ n := fun h ↦ hjne (Fin.ext h); omega
            exact absurd hsj (by rw [hall_false j hjlt]; decide)
          have hle := (hdelta tFin).1 hst_true
          rw [hnt0, hcost, BNPG.deltaExternality_eq, hext_t tFin rfl, hext_t tFin rfl] at hle
          have hzR : ((evalTable (heteroExtTableT x.m) 1 : ℝ) -
              evalTable (heteroExtTableT x.m) 0) = 0 := by
            exact_mod_cast heteroExtTableT_delta_zero x.m
          linarith
        let S : Finset (Fin n) :=
          Finset.univ.filter fun i : Fin n ↦ s ⟨i.val, by omega⟩ = true
        have hS_ind : (S : Set (Fin n)).Pairwise fun i j ↦
            ¬x.graph.toSimpleGraph.Adj (V.getD i.val 0) (V.getD j.val 0) := by
          intro i hi j hj hij hadj
          simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
          let i' : Fin inst.costs.length := ⟨i.val, by omega⟩
          let j' : Fin inst.costs.length := ⟨j.val, by omega⟩
          have hadj' : (inst.toBNPG hvalid).graph.Adj i' j' :=
            (hadj_lt i' j' i.isLt j.isLt).mpr hadj
          have hni_pos : 1 ≤ (inst.toBNPG hvalid).investingNeighbors s i' := by
            rw [BNPG.investingNeighbors_eq_card]
            exact Finset.card_pos.mpr ⟨j', Finset.mem_filter.mpr
              ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj', hj⟩⟩
          have hle := (hdelta i').1 hi
          rw [hcost, BNPG.deltaExternality_eq, hext_lt i' i.isLt, hext_lt i' i.isLt] at hle
          have heval1 : evalTable [0, 2] ((inst.toBNPG hvalid).investingNeighbors s i' + 1) = 2 :=
            evalTable_eq_last (by simp) (by simp)
          have heval0 : evalTable [0, 2] ((inst.toBNPG hvalid).investingNeighbors s i') = 2 :=
            evalTable_eq_last (by simp) (by simp; omega)
          rw [heval1, heval0] at hle; norm_num at hle
        have hS_pos : 1 ≤ S.card := by
          by_contra h0
          have hSempty : S = ∅ := Finset.card_eq_zero.mp (by omega)
          let p0 : Fin inst.costs.length := ⟨0, by omega⟩
          have hs0 : s p0 = false := by
            by_contra hne
            have ht : s p0 = true := by cases h : s p0 <;> simp_all
            have hmem : (⟨0, by omega⟩ : Fin n) ∈ S :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
            rw [hSempty] at hmem; simp at hmem
          have hn0 : (inst.toBNPG hvalid).investingNeighbors s p0 = 0 := by
            rw [BNPG.investingNeighbors_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro j _ hsj
            by_cases hj : j.val < n
            · have hmem : (⟨j.val, hj⟩ : Fin n) ∈ S :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsj⟩
              rw [hSempty] at hmem; simp at hmem
            · have hjlt := j.isLt
              have hjt : j = tFin := Fin.ext (show j.val = n by omega)
              rw [hjt, hst] at hsj; cases hsj
          have hle := (hdelta p0).2 hs0
          rw [hn0, hcost, BNPG.deltaExternality_eq, hext_lt p0 (by dsimp [p0]; omega),
            hext_lt p0 (by dsimp [p0]; omega)] at hle
          simp [evalTable_eq] at hle
        have hnt_eq : (inst.toBNPG hvalid).investingNeighbors s tFin = S.card := by
          rw [BNPG.investingNeighbors_eq_card]
          refine Finset.card_bij (fun j hj ↦ ⟨j.val, by
            simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hj
            have hne : j ≠ tFin := ((inst.toBNPG hvalid).graph.ne_of_adj hj.1).symm
            have : j.val ≠ n := fun h ↦ hne (Fin.ext h)
            have := j.isLt
            omega⟩) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩
          · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
          · intro i hi
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr
              ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
                (hadj_t ⟨i.val, by omega⟩ tFin i.isLt rfl).symm, hi⟩, rfl⟩
        have hScard : x.m ≤ S.card := by
          by_contra hlt
          push Not at hlt
          have hle := (hdelta tFin).2 hst
          rw [hnt_eq, hcost, BNPG.deltaExternality_eq, hext_t tFin rfl, hext_t tFin rfl] at hle
          have h2R : (2 : ℝ) ≤ (evalTable (heteroExtTableT x.m) (S.card + 1) : ℝ) -
              evalTable (heteroExtTableT x.m) S.card := by
            exact_mod_cast heteroExtTableT_delta_lt hS_pos hlt
          linarith
        obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq hScard
        exact (mem_IndependentSet_iff_fin x).mpr
          ⟨S', hS'card, hS_ind.mono (Finset.coe_subset.mpr hS'sub)⟩
      · intro hx
        obtain ⟨S₀, hS₀card, hS₀pair⟩ := (mem_IndependentSet_iff_fin x).mp hx
        let H : SimpleGraph (Fin n) :=
          { Adj := fun i j ↦ x.graph.toSimpleGraph.Adj (V.getD i.val 0) (V.getD j.val 0)
            symm := ⟨fun _ _ h ↦ h.symm⟩
            loopless := ⟨fun i h ↦ x.graph.toSimpleGraph.loopless.irrefl _ h⟩ }
        obtain ⟨S, hSsub, hSind, hSmax⟩ := exists_maximal_indepSet_superset H hS₀pair
        have hScard : x.m ≤ S.card := hS₀card ▸ Finset.card_le_card hSsub
        let s : Fin inst.costs.length → Bool := fun i ↦
          if hi : i.val < n then decide (⟨i.val, hi⟩ ∈ S) else false
        refine ⟨hvalid, s, (BNPG.isPSNE_iff_delta _ _).mpr fun i ↦ ?_⟩
        by_cases hi : i.val < n
        · let iFin : Fin n := ⟨i.val, hi⟩
          by_cases hiS : iFin ∈ S
          · have hsi : s i = true := by simp [s, hi, iFin, hiS]
            have hni : (inst.toBNPG hvalid).investingNeighbors s i = 0 := by
              rw [BNPG.investingNeighbors_eq_card, Finset.card_eq_zero,
                Finset.filter_eq_empty_iff]
              intro j hjN hsj
              have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hjN
              by_cases hj : j.val < n
              · have hjS : (⟨j.val, hj⟩ : Fin n) ∈ S := by simpa [s, hj] using hsj
                have hne : iFin ≠ ⟨j.val, hj⟩ := fun heq ↦
                  (inst.toBNPG hvalid).graph.ne_of_adj hadj
                    (Fin.ext (congrArg (Fin.val : Fin n → ℕ) heq))
                exact hSind hiS hjS hne ((hadj_lt i j hi hj).mp hadj)
              · simp [s, hj] at hsj
            rw [hni, hcost, BNPG.deltaExternality_eq, hext_lt i hi, hext_lt i hi]
            exact ⟨fun _ ↦ by simp [evalTable_eq], (fun h ↦ by rw [hsi] at h; cases h)⟩
          · have hsi : s i = false := by simp [s, hi, iFin, hiS]
            obtain ⟨u, huS, hadju⟩ := hSmax iFin hiS
            have hni_pos : 1 ≤ (inst.toBNPG hvalid).investingNeighbors s i := by
              rw [BNPG.investingNeighbors_eq_card]
              refine Finset.card_pos.mpr ⟨⟨u.val, by omega⟩, Finset.mem_filter.mpr
                ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
                  ((hadj_lt i ⟨u.val, by omega⟩ hi u.isLt).mpr hadju), ?_⟩⟩
              simp [s, u.isLt, huS]
            rw [hcost, BNPG.deltaExternality_eq, hext_lt i hi, hext_lt i hi]
            have heval1 : evalTable [0, 2] ((inst.toBNPG hvalid).investingNeighbors s i + 1) = 2 :=
              evalTable_eq_last (by simp) (by simp)
            have heval0 : evalTable [0, 2] ((inst.toBNPG hvalid).investingNeighbors s i) = 2 :=
              evalTable_eq_last (by simp) (by simp; omega)
            rw [heval1, heval0]
            exact ⟨(fun h ↦ by rw [hsi] at h; cases h), fun _ ↦ by norm_num⟩
        · have hit : i.val = n := by omega
          have hsi : s i = false := by simp [s, hi]
          have hnt_eq : (inst.toBNPG hvalid).investingNeighbors s i = S.card := by
            rw [BNPG.investingNeighbors_eq_card]
            refine Finset.card_bij (fun j hj ↦ ⟨j.val, by
              simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hj
              by_contra hge
              simp [s, hge] at hj⟩) ?_ ?_ ?_
            · intro j hj
              simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hj
              have hlt : j.val < n := by by_contra hge; simp [s, hge] at hj
              simpa [s, hlt] using hj.2
            · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
            · intro u huS
              refine ⟨⟨u.val, by omega⟩, Finset.mem_filter.mpr
                ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
                  (hadj_t ⟨u.val, by omega⟩ i u.isLt hit).symm, ?_⟩, rfl⟩
              simp [s, u.isLt, huS]
          rw [hnt_eq, hcost, BNPG.deltaExternality_eq, hext_t i hit, hext_t i hit]
          have hzR : ((evalTable (heteroExtTableT x.m) (S.card + 1) : ℝ) -
              evalTable (heteroExtTableT x.m) S.card) = 0 := by
            exact_mod_cast heteroExtTableT_delta_ge hScard
          exact ⟨(fun h ↦ by rw [hsi] at h; cases h), fun _ ↦ by linarith⟩

private theorem computableInPolyTime_heteroExtTableT :
    ComputableInPolyTime heteroExtTableT encUnary (encList encIntBin) := by
  unfold heteroExtTableT
  have hle1 : ComputableInPolyTime (fun k : ℕ ↦ decide (k ≤ 1)) encUnary encBool :=
    unary_le' id' (const 1)
  have hrange : ComputableInPolyTime (fun k : ℕ ↦ List.range (k + 1)) encUnary (encList encUnary) :=
    range.comp (unary_add' id' (const 1))
  have hmap : ComputableInPolyTime
      (fun k : ℕ ↦ (List.range (k + 1)).map fun m : ℕ ↦ if m ≤ 1 then (0 : ℤ) else 2 * (m : ℤ))
      encUnary (encList encIntBin) := by
    refine mapWithInput hrange ?_
    have hm : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.2) (encPair encUnary encUnary) encUnary :=
      snd _ _
    have hmle : ComputableInPolyTime (fun p : ℕ × ℕ ↦ decide (p.2 ≤ 1))
        (encPair encUnary encUnary) encBool := unary_le' hm (const 1)
    have hval : ComputableInPolyTime (fun p : ℕ × ℕ ↦ (2 : ℤ) * (p.2 : ℤ))
        (encPair encUnary encUnary) encIntBin :=
      intBin_mul' (const (2 : ℤ)) (intBin_natCast_unary.comp hm)
    exact (ite' hmle (const (0 : ℤ)) hval).of_enc_eq fun p ↦ by
      congr 1; by_cases h : p.2 ≤ 1 <;> simp [h]
  exact (ite' hle1 (const ([0] : List ℤ)) hmap).of_enc_eq fun k ↦ by
    congr 1; by_cases h : k ≤ 1 <;> simp [h]

private theorem computableInPolyTime_independentSetToHeteroBNPG :
    ComputableInPolyTime independentSetToHeteroBNPG encIndependentSetInstance encHeteroBNPG := by
  unfold independentSetToHeteroBNPG
  have hG : ComputableInPolyTime IndependentSetInstance.graph encIndependentSetInstance encGraph :=
    encIndependentSetInstance_graph_polyTime id'
  have hm : ComputableInPolyTime IndependentSetInstance.m encIndependentSetInstance encNat :=
    encIndependentSetInstance_m_polyTime id'
  have hV : ComputableInPolyTime (fun x : IndependentSetInstance ↦ x.graph.distinctVertices)
      encIndependentSetInstance (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hG
  have hn : ComputableInPolyTime (fun x : IndependentSetInstance ↦ x.graph.distinctVertices.length)
      encIndependentSetInstance encUnary := (length_list encNat).comp hV
  have hnB : ComputableInPolyTime (fun x : IndependentSetInstance ↦ x.graph.distinctVertices.length)
      encIndependentSetInstance encNat := unary_to_binary.comp hn
  have hcond1 : ComputableInPolyTime (fun x : IndependentSetInstance ↦ decide (x.m ≤ 0))
      encIndependentSetInstance encBool := binary_le' hm (const 0)
  have hcond2 : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦ decide (x.graph.distinctVertices.length < x.m))
      encIndependentSetInstance encBool := binary_lt' hnB hm
  have hk : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦ min x.graph.distinctVertices.length x.m)
      encIndependentSetInstance encUnary := binary_min_unary' hn hm
  have hstar : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦
        (List.range x.graph.distinctVertices.length).map fun i ↦
          (i, x.graph.distinctVertices.length))
      encIndependentSetInstance (encList (encPair encNat encNat)) := by
    refine mapWithInput (range.comp hn) ?_
    have hiB : ComputableInPolyTime (fun p : IndependentSetInstance × ℕ ↦ p.2)
        (encPair encIndependentSetInstance encUnary) encNat :=
      unary_to_binary.comp (snd _ _)
    have hnB' : ComputableInPolyTime
        (fun p : IndependentSetInstance × ℕ ↦ p.1.graph.distinctVertices.length)
        (encPair encIndependentSetInstance encUnary) encNat :=
      hnB.comp (fst _ _)
    exact hiB.prod hnB'
  have hedges : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦
        graphIndexEdges x.graph ++
          (List.range x.graph.distinctVertices.length).map fun i ↦
            (i, x.graph.distinctVertices.length))
      encIndependentSetInstance (encList (encPair encNat encNat)) :=
    (listAppend (encPair encNat encNat)).comp
      ((computableInPolyTime_graphIndexEdges.comp hG).prod hstar)
  have hcosts : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦
        List.replicate (x.graph.distinctVertices.length + 1) (1 : ℤ))
      encIndependentSetInstance (encList encIntBin) :=
    replicate (unary_add' hn (const 1)) (const (1 : ℤ))
  have hexts : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦
        List.replicate x.graph.distinctVertices.length ([0, 2] : List ℤ) ++
          [heteroExtTableT (min x.graph.distinctVertices.length x.m)])
      encIndependentSetInstance (encList (encList encIntBin)) := by
    have hrep : ComputableInPolyTime
        (fun x : IndependentSetInstance ↦
          List.replicate x.graph.distinctVertices.length ([0, 2] : List ℤ))
        encIndependentSetInstance (encList (encList encIntBin)) :=
      replicate hn (const ([0, 2] : List ℤ))
    have hsing : ComputableInPolyTime
        (fun x : IndependentSetInstance ↦
          [heteroExtTableT (min x.graph.distinctVertices.length x.m)])
        encIndependentSetInstance (encList (encList encIntBin)) :=
      (cons (encList encIntBin)).comp
        ((computableInPolyTime_heteroExtTableT.comp hk).prod (const []))
    exact (listAppend (encList encIntBin)).comp (hrep.prod hsing)
  have hmain := computableInPolyTime_hetero_mk hedges hcosts hexts
  exact ite' hcond1 (const heteroYesInstance) (ite' hcond2 (const heteroNoInstance) hmain)

/-- `Cslib.Complexity.IndependentSet` reduces in polynomial time to `HeteroBNPGPSNE`. -/
theorem polyTimeReducible_independentSet_heteroBNPGPSNE :
    PolyTimeReducible encIndependentSetInstance encHeteroBNPG IndependentSet HeteroBNPGPSNE :=
  ⟨independentSetToHeteroBNPG, computableInPolyTime_independentSetToHeteroBNPG,
    fun x ↦ (independentSetToHeteroBNPG_mem_iff x).symm⟩

/-- `HeteroBNPGPSNE` is `Cslib.Complexity.NPHard`. -/
theorem heteroBNPGPSNE_npHard : NPHard encHeteroBNPG HeteroBNPGPSNE :=
  IndependentSet_npHard.trans polyTimeReducible_independentSet_heteroBNPGPSNE

/-- **Theorem 3.1** (`\label{thm-hard}`, `main.tex:254-302`): deciding whether a heterogeneous BNPG
game has a pure-strategy Nash equilibrium is NP-complete. -/
theorem heteroBNPGPSNE_npComplete : NPComplete encHeteroBNPG HeteroBNPGPSNE :=
  ⟨heteroBNPGPSNE_mem_NP, heteroBNPGPSNE_npHard⟩

/-- Non-vacuity witness for `HeteroBNPGPSNE`: there exist valid finite heterogeneous BNPG
instances both inside and outside `HeteroBNPGPSNE`. -/
theorem heteroBNPGPSNE_nonvacuity :
    ∃ x₁ x₂ : HeteroBNPGInstance,
      x₁ ∈ HeteroBNPGPSNE ∧ x₂.Valid ∧ x₂ ∉ HeteroBNPGPSNE :=
  ⟨heteroYesInstance, heteroNoInstance, heteroYesInstance_mem,
    heteroNoInstance_valid, heteroNoInstance_notMem⟩

end Papers.arxiv_1911_05788
