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
# NP-Completeness of Non-Trivial PSNE in Homogeneous BNPGs (Theorem 4.1)

Formalization of **Theorem 4.1** (`\label{th:homo-hard}`, `main.tex:653-656`) of *Computing
Equilibria in Binary Networked Public Goods Games* (`arXiv:1911.05788`): deciding whether a
homogeneous BNPG admits a non-trivial pure-strategy Nash equilibrium (PSNE) is NP-complete.

## Main definitions

* `Papers.arxiv_1911_05788.HomogeneousBNPGInstance`: finite homogeneous BNPG instance with
  integer investment costs and a single shared integer externality table.
* `Papers.arxiv_1911_05788.encHomogeneousBNPG`: binary encoding of `HomogeneousBNPGInstance`.
* `Papers.arxiv_1911_05788.HomogeneousBNPGNonTrivialPSNE`: the non-trivial PSNE existence
  decision problem.
* `Papers.arxiv_1911_05788.homogeneousBNPGVerifier`: polynomial-time verifier for
  `HomogeneousBNPGNonTrivialPSNE`.
* `Papers.arxiv_1911_05788.independentSetToHomogeneousBNPG`: polynomial-time Karp reduction from
  `Cslib.Complexity.IndependentSet` to `HomogeneousBNPGNonTrivialPSNE`.

## Main results

* `Papers.arxiv_1911_05788.HomogeneousBNPGInstance.toBNPG_isHomogeneous`: every valid instance
  realizes a homogeneous BNPG.
* `Papers.arxiv_1911_05788.homogeneousBNPGNonTrivialPSNE_mem_NP`:
  `HomogeneousBNPGNonTrivialPSNE ∈ NP encHomogeneousBNPG`.
* `Papers.arxiv_1911_05788.polyTimeReducible_independentSet_homogeneousBNPGNonTrivialPSNE`:
  polynomial-time reduction from `Cslib.Complexity.IndependentSet`.
* `Papers.arxiv_1911_05788.homogeneousBNPGNonTrivialPSNE_npComplete`: **Theorem 4.1**,
  `HomogeneousBNPGNonTrivialPSNE` is `Cslib.Complexity.NPComplete` under `encHomogeneousBNPG`.
* `Papers.arxiv_1911_05788.homogeneousBNPGNonTrivialPSNE_nonvacuity`: concrete valid YES and NO
  instances.
-/

public section

namespace Papers.arxiv_1911_05788

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private theorem list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- A finite homogeneous Binary Networked Public Goods game instance with integer investment costs
and a single shared integer-valued externality table `externality`. -/
@[ext]
structure HomogeneousBNPGInstance where
  /-- List of undirected edges between player indices `0, ..., costs.length - 1`. -/
  edges : List (ℕ × ℕ)
  /-- Investment cost `c_i ∈ ℤ` for each player `i`. -/
  costs : List ℤ
  /-- Shared externality table `g` common to all players. -/
  externality : List ℤ
  deriving DecidableEq, Repr, Inhabited

/-- Tuple encoding underlying `encHomogeneousBNPG`. -/
private abbrev encHomoTuple :=
  encPair (encList (encPair encNat encNat))
    (encPair (encList encIntBin) (encList encIntBin))

/-- Binary encoding of `HomogeneousBNPGInstance` as a nested framed tuple of its fields. -/
def encHomogeneousBNPG : HomogeneousBNPGInstance ↪ List Bool :=
  ⟨fun x ↦ encHomoTuple (x.edges, (x.costs, x.externality)),
    fun x y h ↦ by
      have h' := encHomoTuple.injective h
      rcases x with ⟨e₁, c₁, g₁⟩
      rcases y with ⟨e₂, c₂, g₂⟩
      simp only [Prod.mk.injEq] at h'
      rcases h' with ⟨rfl, rfl, rfl⟩
      rfl⟩

private theorem length_costs_le_encHomogeneousBNPG (x : HomogeneousBNPGInstance) :
    x.costs.length ≤ (encHomogeneousBNPG x).length := by
  have h1 : x.costs.length ≤ (encList encIntBin x.costs).length :=
    length_le_length_encList encIntBin x.costs
  have h2 : (encList encIntBin x.costs).length ≤
      (encPair (encList encIntBin) (encList encIntBin) (x.costs, x.externality)).length :=
    length_le_encPair_left (encList encIntBin) (encList encIntBin) (x.costs, x.externality)
  have h3 : (encPair (encList encIntBin) (encList encIntBin) (x.costs, x.externality)).length ≤
      (encHomogeneousBNPG x).length :=
    length_le_encPair_right (encList (encPair encNat encNat))
      (encPair (encList encIntBin) (encList encIntBin))
      (x.edges, (x.costs, x.externality))
  exact h1.trans (h2.trans h3)

private theorem computableInPolyTime_homo_tuple :
    ComputableInPolyTime (fun x : HomogeneousBNPGInstance ↦ (x.edges, (x.costs, x.externality)))
      encHomogeneousBNPG encHomoTuple :=
  of_eq fun _ ↦ rfl

private theorem computableInPolyTime_homo_ofTuple :
    ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × (List ℤ × List ℤ) ↦
        HomogeneousBNPGInstance.mk p.1 p.2.1 p.2.2)
      encHomoTuple encHomogeneousBNPG :=
  of_eq fun _ ↦ rfl

attribute [local irreducible] encHomogeneousBNPG encIntBin encNat encUnary encBool encBits encPair
  encList

private theorem computableInPolyTime_homo_edges :
    ComputableInPolyTime HomogeneousBNPGInstance.edges encHomogeneousBNPG
      (encList (encPair encNat encNat)) :=
  (fst _ _).comp computableInPolyTime_homo_tuple

private theorem computableInPolyTime_homo_costs :
    ComputableInPolyTime HomogeneousBNPGInstance.costs encHomogeneousBNPG (encList encIntBin) :=
  (fst _ _).comp ((snd _ _).comp computableInPolyTime_homo_tuple)

private theorem computableInPolyTime_homo_externality :
    ComputableInPolyTime HomogeneousBNPGInstance.externality encHomogeneousBNPG
      (encList encIntBin) :=
  (snd _ _).comp ((snd _ _).comp computableInPolyTime_homo_tuple)

private theorem computableInPolyTime_homo_mk {γ : Type} {encIn : γ ↪ List Bool}
    {e : γ → List (ℕ × ℕ)} {c : γ → List ℤ} {g : γ → List ℤ}
    (he : ComputableInPolyTime e encIn (encList (encPair encNat encNat)))
    (hc : ComputableInPolyTime c encIn (encList encIntBin))
    (hg : ComputableInPolyTime g encIn (encList encIntBin)) :
    ComputableInPolyTime (fun x ↦ HomogeneousBNPGInstance.mk (e x) (c x) (g x))
      encIn encHomogeneousBNPG :=
  computableInPolyTime_homo_ofTuple.comp (he.prod (hc.prod hg))

namespace HomogeneousBNPGInstance

/-- A `HomogeneousBNPGInstance` is valid if its shared externality table is non-decreasing. -/
def Valid (x : HomogeneousBNPGInstance) : Prop :=
  isNonDecreasing x.externality = true

/-- Realize a valid `HomogeneousBNPGInstance` as a homogeneous `BNPG (Fin x.costs.length)`. -/
def toBNPG (x : HomogeneousBNPGInstance) (hx : x.Valid) : BNPG (Fin x.costs.length) where
  graph :=
    { Adj := fun i j ↦ edgeAdjBool x.edges i.val j.val = true
      symm := ⟨fun i j h ↦ edgeAdjBool_symm x.edges i.val j.val h⟩
      loopless := ⟨fun i h ↦ edgeAdjBool_irrefl x.edges i.val h⟩ }
  externality _ m := (evalTable x.externality m : ℝ)
  externality_mono _ := evalTable_mono hx
  cost i := (x.costs.getD i.val 0 : ℝ)

/-- Every `HomogeneousBNPGInstance.toBNPG` is a homogeneous BNPG. -/
theorem toBNPG_isHomogeneous (x : HomogeneousBNPGInstance) (hx : x.Valid) :
    (x.toBNPG hx).IsHomogeneous :=
  (BNPG.isHomogeneous_iff _).mpr fun _ _ ↦ rfl

/-- Adjacency in `x.toBNPG hx` agrees with `edgeAdjBool x.edges`. -/
theorem toBNPG_adj_iff (x : HomogeneousBNPGInstance) (hx : x.Valid)
    (i j : Fin x.costs.length) :
    (x.toBNPG hx).graph.Adj i j ↔ edgeAdjBool x.edges i.val j.val = true := by
  rfl

/-- Cost in `x.toBNPG hx` equals `x.costs.getD i 0` cast to `ℝ`. -/
theorem toBNPG_cost (x : HomogeneousBNPGInstance) (hx : x.Valid) (i : Fin x.costs.length) :
    (x.toBNPG hx).cost i = (x.costs.getD i.val 0 : ℝ) := by
  rfl

/-- Externality in `x.toBNPG hx` equals `evalTable x.externality m` cast to `ℝ`. -/
theorem toBNPG_externality (x : HomogeneousBNPGInstance) (hx : x.Valid)
    (i : Fin x.costs.length) (m : ℕ) :
    (x.toBNPG hx).externality i m = (evalTable x.externality m : ℝ) := by
  rfl

/-- Decidability of adjacency in `x.toBNPG hx`. -/
instance instDecidableRelToBNPGAdj (x : HomogeneousBNPGInstance) (hx : x.Valid) :
    DecidableRel (x.toBNPG hx).graph.Adj :=
  fun i j ↦ decidable_of_iff (edgeAdjBool x.edges i.val j.val = true)
    (x.toBNPG_adj_iff hx i j).symm

end HomogeneousBNPGInstance

/-- The decision problem **HomogeneousBNPGNonTrivialPSNE** (Theorem 4.1,
`main.tex:653-656`): valid finite homogeneous BNPG instances that admit a non-trivial PSNE. -/
def HomogeneousBNPGNonTrivialPSNE : Set HomogeneousBNPGInstance :=
  {x | ∃ hx : x.Valid, ∃ s : Fin x.costs.length → Bool, (x.toBNPG hx).IsNonTrivialPSNE s}

/-- Polynomial-time verifier for `HomogeneousBNPGNonTrivialPSNE`: checks table monotonicity,
best-response equilibrium at every player, and non-triviality (at least one `true` and one `false`
entry among players `0, ..., x.costs.length - 1`). -/
def homogeneousBNPGVerifier : HomogeneousBNPGInstance × List Bool → Bool
  | (x, w) =>
    let n := x.costs.length
    isNonDecreasing x.externality &&
      ((List.range n).any fun i ↦ w.getD i false) &&
      ((List.range n).any fun i ↦ !(w.getD i false)) &&
      (List.range n).all fun i ↦
        let m := (List.range n).countP fun j ↦ edgeAdjBool x.edges i j && w.getD j false
        let delta := evalTable x.externality (m + 1) - evalTable x.externality m
        let c := x.costs.getD i 0
        if w.getD i false then decide (c ≤ delta) else decide (delta ≤ c)

private theorem homo_countP_eq_investingNeighbors (x : HomogeneousBNPGInstance) (hx : x.Valid)
    (w : List Bool) (i : Fin x.costs.length) :
    (List.range x.costs.length).countP (fun j ↦ edgeAdjBool x.edges i.val j && w.getD j false) =
      (x.toBNPG hx).investingNeighbors (fun j : Fin x.costs.length ↦ w.getD j.val false) i := by
  rw [countP_range_eq_card_filter_fin, BNPG.investingNeighbors_eq_card]
  congr 1; ext j
  simp [SimpleGraph.mem_neighborFinset, HomogeneousBNPGInstance.toBNPG_adj_iff]

private theorem homogeneousBNPGVerifier_eq_true_iff (x : HomogeneousBNPGInstance) (w : List Bool) :
    homogeneousBNPGVerifier (x, w) = true ↔
      ∃ hx : x.Valid,
        (x.toBNPG hx).IsNonTrivialPSNE (fun i : Fin x.costs.length ↦ w.getD i.val false) := by
  simp only [homogeneousBNPGVerifier, Bool.and_eq_true, List.any_eq_true, List.mem_range,
    Bool.not_eq_true']
  constructor
  · rintro ⟨⟨⟨hx0, ⟨i1, hi1, h1⟩⟩, ⟨i0, hi0, h0⟩⟩, hall⟩
    have hx : x.Valid := hx0
    refine ⟨hx,
      (BNPG.isNonTrivialPSNE_iff _ _).mpr ⟨(BNPG.isPSNE_iff_delta _ _).mpr fun i ↦ ?_, ?_⟩⟩
    · rw [List.all_eq_true] at hall
      have hi := hall i.val (List.mem_range.mpr i.isLt)
      rw [homo_countP_eq_investingNeighbors x hx w i] at hi
      rw [BNPG.deltaExternality_eq, HomogeneousBNPGInstance.toBNPG_externality,
        HomogeneousBNPGInstance.toBNPG_externality, HomogeneousBNPGInstance.toBNPG_cost]
      cases hwi : w.getD i.val false
      · simp only [hwi, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hi
        exact ⟨(fun h ↦ by cases h), fun _ ↦ by exact_mod_cast hi⟩
      · simp only [hwi, ↓reduceIte, decide_eq_true_eq] at hi
        exact ⟨fun _ ↦ by exact_mod_cast hi, (fun h ↦ by cases h)⟩
    · rw [isTrivialProfile_iff]
      rintro (hf | ht)
      · have := hf ⟨i1, hi1⟩; rw [h1] at this; cases this
      · have := ht ⟨i0, hi0⟩; rw [h0] at this; cases this
  · rintro ⟨hx, hnt⟩
    have hpsne := hnt.isPSNE
    have hnotriv := hnt.not_trivial
    rw [isTrivialProfile_iff] at hnotriv
    push Not at hnotriv
    obtain ⟨⟨i1, h1⟩, ⟨i0, h0⟩⟩ := hnotriv
    have h1' : w.getD i1.val false = true := by cases h : w.getD i1.val false <;> simp_all
    have h0' : w.getD i0.val false = false := by cases h : w.getD i0.val false <;> simp_all
    refine ⟨⟨⟨hx, ⟨i1.val, i1.isLt, h1'⟩⟩, ⟨i0.val, i0.isLt, h0'⟩⟩,
      List.all_eq_true.mpr fun i hi ↦ ?_⟩
    rw [List.mem_range] at hi
    have hdelta := ((BNPG.isPSNE_iff_delta _ _).mp hpsne) ⟨i, hi⟩
    rw [homo_countP_eq_investingNeighbors x hx w ⟨i, hi⟩]
    rw [BNPG.deltaExternality_eq, HomogeneousBNPGInstance.toBNPG_externality,
      HomogeneousBNPGInstance.toBNPG_externality, HomogeneousBNPGInstance.toBNPG_cost] at hdelta
    cases hwi : w.getD i false
    · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      exact_mod_cast hdelta.2 hwi
    · simp only [↓reduceIte, decide_eq_true_eq]
      exact_mod_cast hdelta.1 hwi

private theorem isVerifier_homogeneousBNPGVerifier :
    IsVerifier encHomogeneousBNPG Polynomial.X homogeneousBNPGVerifier
      HomogeneousBNPGNonTrivialPSNE := by
  refine IsVerifier.of_padding (fun x w _ h ↦ ?_) (fun x ⟨hx, s, hs⟩ ↦ ?_)
  · obtain ⟨hx, hnt⟩ := (homogeneousBNPGVerifier_eq_true_iff x w).mp h
    exact ⟨hx, _, hnt⟩
  · refine ⟨List.ofFn s, ?_, fun k ↦ ?_⟩
    · simp only [List.length_ofFn, Polynomial.eval_X]
      exact length_costs_le_encHomogeneousBNPG x
    · rw [homogeneousBNPGVerifier_eq_true_iff]
      refine ⟨hx, ?_⟩
      have hfun : (fun i : Fin x.costs.length ↦
          (List.ofFn s ++ List.replicate k false).getD i.val false) = s := by
        funext i
        have hi : i.val < (List.ofFn s).length := by simp [i.isLt]
        rw [list_getD_eq_getElem _ _ (Nat.lt_of_lt_of_le hi (by simp)),
          List.getElem_append_left hi, List.getElem_ofFn]
      simpa only [hfun] using hs

private theorem computableInPolyTime_homogeneousBNPGVerifier :
    ComputableInPolyTime homogeneousBNPGVerifier (encPair encHomogeneousBNPG encBits) encBool := by
  unfold homogeneousBNPGVerifier
  have hx : ComputableInPolyTime (fun p : HomogeneousBNPGInstance × List Bool ↦ p.1)
      (encPair encHomogeneousBNPG encBits) encHomogeneousBNPG := fst _ _
  have hw : ComputableInPolyTime (fun p : HomogeneousBNPGInstance × List Bool ↦ p.2)
      (encPair encHomogeneousBNPG encBits) encBits := snd _ _
  have hedges : ComputableInPolyTime (fun p : HomogeneousBNPGInstance × List Bool ↦ p.1.edges)
      (encPair encHomogeneousBNPG encBits) (encList (encPair encNat encNat)) :=
    computableInPolyTime_homo_edges.comp hx
  have hcosts : ComputableInPolyTime (fun p : HomogeneousBNPGInstance × List Bool ↦ p.1.costs)
      (encPair encHomogeneousBNPG encBits) (encList encIntBin) :=
    computableInPolyTime_homo_costs.comp hx
  have hext : ComputableInPolyTime (fun p : HomogeneousBNPGInstance × List Bool ↦ p.1.externality)
      (encPair encHomogeneousBNPG encBits) (encList encIntBin) :=
    computableInPolyTime_homo_externality.comp hx
  have hn : ComputableInPolyTime (fun p : HomogeneousBNPGInstance × List Bool ↦ p.1.costs.length)
      (encPair encHomogeneousBNPG encBits) encUnary := (length_list encIntBin).comp hcosts
  have hrange : ComputableInPolyTime
      (fun p : HomogeneousBNPGInstance × List Bool ↦ List.range p.1.costs.length)
      (encPair encHomogeneousBNPG encBits) (encList encUnary) := range.comp hn
  have hmono : ComputableInPolyTime
      (fun p : HomogeneousBNPGInstance × List Bool ↦ isNonDecreasing p.1.externality)
      (encPair encHomogeneousBNPG encBits) encBool :=
    computableInPolyTime_isNonDecreasing.comp hext
  have hanyT : ComputableInPolyTime
      (fun p : HomogeneousBNPGInstance × List Bool ↦
        (List.range p.1.costs.length).any fun i ↦ p.2.getD i false)
      (encPair encHomogeneousBNPG encBits) encBool :=
    anyWithInput hrange (bitsGetDWithInput (hw.comp (fst _ _)) (snd _ _) false)
  have hanyF : ComputableInPolyTime
      (fun p : HomogeneousBNPGInstance × List Bool ↦
        (List.range p.1.costs.length).any fun i ↦ !(p.2.getD i false))
      (encPair encHomogeneousBNPG encBits) encBool :=
    anyWithInput hrange
      (bool_not.comp (bitsGetDWithInput (hw.comp (fst _ _)) (snd _ _) false))
  refine bool_and' (bool_and' (bool_and' hmono hanyT) hanyF) (allWithInput hrange ?_)
  have hqp : ComputableInPolyTime (fun q : (HomogeneousBNPGInstance × List Bool) × ℕ ↦ q.1)
      (encPair (encPair encHomogeneousBNPG encBits) encUnary)
      (encPair encHomogeneousBNPG encBits) := fst _ _
  have hqi : ComputableInPolyTime (fun q : (HomogeneousBNPGInstance × List Bool) × ℕ ↦ q.2)
      (encPair (encPair encHomogeneousBNPG encBits) encUnary) encUnary := snd _ _
  have hm : ComputableInPolyTime
      (fun q : (HomogeneousBNPGInstance × List Bool) × ℕ ↦
        (List.range q.1.1.costs.length).countP fun j ↦
          edgeAdjBool q.1.1.edges q.2 j && q.1.2.getD j false)
      (encPair (encPair encHomogeneousBNPG encBits) encUnary) encUnary := by
    refine countPWithInput (hrange.comp hqp) ?_
    have hrq := fst (encPair (encPair encHomogeneousBNPG encBits) encUnary) encUnary
    have hrj := snd (encPair (encPair encHomogeneousBNPG encBits) encUnary) encUnary
    exact bool_and'
      (computableInPolyTime_edgeAdjBool (hedges.comp (hqp.comp hrq)) (hqi.comp hrq) hrj)
      (bitsGetDWithInput (hw.comp (hqp.comp hrq)) hrj false)
  have htbl := hext.comp hqp
  have hdelta := intBin_sub'
    (computableInPolyTime_evalTable.comp (htbl.prod (unary_add' hm (const 1))))
    (computableInPolyTime_evalTable.comp (htbl.prod hm))
  have hc := listGetDWithInput (hcosts.comp hqp) hqi 0
  have hact := bitsGetDWithInput (hw.comp hqp) hqi false
  exact ite' hact (intBin_le.comp (hc.prod hdelta)) (intBin_le.comp (hdelta.prod hc))

/-- `HomogeneousBNPGNonTrivialPSNE` belongs to `Cslib.Complexity.NP`. -/
theorem homogeneousBNPGNonTrivialPSNE_mem_NP :
    HomogeneousBNPGNonTrivialPSNE ∈ NP encHomogeneousBNPG :=
  ⟨Polynomial.X, homogeneousBNPGVerifier, computableInPolyTime_homogeneousBNPGVerifier,
    isVerifier_homogeneousBNPGVerifier⟩

/-- Fixed valid YES instance for `HomogeneousBNPGNonTrivialPSNE` (two adjacent players with
`c = 1`, `g = [0, 2, 2]`, admitting non-trivial PSNE `(true, false)`). -/
def homoYesInstance : HomogeneousBNPGInstance :=
  { edges := [(0, 1)], costs := [1, 1], externality := [0, 2, 2] }

/-- Fixed valid NO instance for `HomogeneousBNPGNonTrivialPSNE` (the Section 4.1 three-player
homogeneous path `P₃` with no PSNE, scaled by 2 to integers). -/
def homoNoInstance : HomogeneousBNPGInstance :=
  { edges := [(0, 1), (1, 2)], costs := [2, 4, 6], externality := [9, 12, 19, 20] }

private theorem homoYesInstance_mem : homoYesInstance ∈ HomogeneousBNPGNonTrivialPSNE := by
  have hv : homoYesInstance.Valid := by
    change isNonDecreasing [0, 2, 2] = true; rw [isNonDecreasing_eq]; decide
  have hlen : homoYesInstance.costs.length = 2 := rfl
  let s : Fin homoYesInstance.costs.length → Bool := fun i ↦ decide (i.val = 0)
  let p0 : Fin homoYesInstance.costs.length := ⟨0, by decide⟩
  let p1 : Fin homoYesInstance.costs.length := ⟨1, by decide⟩
  have hN0 : (homoYesInstance.toBNPG hv).graph.neighborFinset p0 = {p1} := by
    ext j
    simp only [SimpleGraph.mem_neighborFinset, HomogeneousBNPGInstance.toBNPG_adj_iff,
      Finset.mem_singleton]
    have hj : j.val = 0 ∨ j.val = 1 := by omega
    rcases hj with h | h
    · have hj0 : j = p0 := Fin.ext h; subst hj0
      simp [p0, p1, homoYesInstance, edgeAdjBool_eq]
    · have hj1 : j = p1 := Fin.ext h; subst hj1
      simp [p0, p1, homoYesInstance, edgeAdjBool_eq]
  have hN1 : (homoYesInstance.toBNPG hv).graph.neighborFinset p1 = {p0} := by
    ext j
    simp only [SimpleGraph.mem_neighborFinset, HomogeneousBNPGInstance.toBNPG_adj_iff,
      Finset.mem_singleton]
    have hj : j.val = 0 ∨ j.val = 1 := by omega
    rcases hj with h | h
    · have hj0 : j = p0 := Fin.ext h; subst hj0
      simp [p0, p1, homoYesInstance, edgeAdjBool_eq]
    · have hj1 : j = p1 := Fin.ext h; subst hj1
      simp [p0, p1, homoYesInstance, edgeAdjBool_eq]
  refine ⟨hv, s,
    (BNPG.isNonTrivialPSNE_iff _ _).mpr ⟨(BNPG.isPSNE_iff_delta _ _).mpr fun i ↦ ?_, ?_⟩⟩
  · have hi : i = p0 ∨ i = p1 := by
      have : i.val = 0 ∨ i.val = 1 := by omega
      rcases this with h | h <;> [left; right] <;> exact Fin.ext h
    rcases hi with rfl | rfl
    · have hn0 : (homoYesInstance.toBNPG hv).investingNeighbors s p0 = 0 := by
        rw [BNPG.investingNeighbors_eq_card, hN0, Finset.filter_singleton]; simp [s, p1]
      rw [hn0, BNPG.deltaExternality_eq, HomogeneousBNPGInstance.toBNPG_externality,
        HomogeneousBNPGInstance.toBNPG_externality, HomogeneousBNPGInstance.toBNPG_cost]
      exact ⟨fun _ ↦ by simp [p0, homoYesInstance, evalTable_eq],
        (fun h ↦ by simp [s, p0] at h)⟩
    · have hn1 : (homoYesInstance.toBNPG hv).investingNeighbors s p1 = 1 := by
        rw [BNPG.investingNeighbors_eq_card, hN1, Finset.filter_singleton]; simp [s, p0]
      rw [hn1, BNPG.deltaExternality_eq, HomogeneousBNPGInstance.toBNPG_externality,
        HomogeneousBNPGInstance.toBNPG_externality, HomogeneousBNPGInstance.toBNPG_cost]
      exact ⟨(fun h ↦ by simp [s, p1] at h),
        fun _ ↦ by simp [p1, homoYesInstance, evalTable_eq]⟩
  · rw [isTrivialProfile_iff]
    rintro (hf | ht)
    · have := hf p0; simp [s, p0] at this
    · have := ht p1; simp [s, p1] at this

private theorem homoNoInstance_valid : homoNoInstance.Valid := by
  change isNonDecreasing [9, 12, 19, 20] = true; rw [isNonDecreasing_eq]; decide

private theorem homoNoInstance_notMem : homoNoInstance ∉ HomogeneousBNPGNonTrivialPSNE := by
  rintro ⟨hv, s, hnt⟩
  have hdelta := (BNPG.isPSNE_iff_delta _ _).mp hnt.isPSNE
  have hlen : homoNoInstance.costs.length = 3 := rfl
  let p0 : Fin homoNoInstance.costs.length := ⟨0, by decide⟩
  let p1 : Fin homoNoInstance.costs.length := ⟨1, by decide⟩
  let p2 : Fin homoNoInstance.costs.length := ⟨2, by decide⟩
  have hN0 : (homoNoInstance.toBNPG hv).graph.neighborFinset p0 = {p1} := by
    ext j
    simp only [SimpleGraph.mem_neighborFinset, HomogeneousBNPGInstance.toBNPG_adj_iff,
      Finset.mem_singleton]
    have hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
    rcases hj with h | h | h
    · have : j = p0 := Fin.ext h; subst this; simp [p0, p1, homoNoInstance, edgeAdjBool_eq]
    · have : j = p1 := Fin.ext h; subst this; simp [p0, p1, homoNoInstance, edgeAdjBool_eq]
    · have : j = p2 := Fin.ext h; subst this; simp [p0, p1, p2, homoNoInstance, edgeAdjBool_eq]
  have hN2 : (homoNoInstance.toBNPG hv).graph.neighborFinset p2 = {p1} := by
    ext j
    simp only [SimpleGraph.mem_neighborFinset, HomogeneousBNPGInstance.toBNPG_adj_iff,
      Finset.mem_singleton]
    have hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
    rcases hj with h | h | h
    · have : j = p0 := Fin.ext h; subst this; simp [p0, p1, p2, homoNoInstance, edgeAdjBool_eq]
    · have : j = p1 := Fin.ext h; subst this; simp [p1, p2, homoNoInstance, edgeAdjBool_eq]
    · have : j = p2 := Fin.ext h; subst this; simp [p1, p2, homoNoInstance, edgeAdjBool_eq]
  have hN1 : (homoNoInstance.toBNPG hv).graph.neighborFinset p1 = {p0, p2} := by
    ext j
    simp only [SimpleGraph.mem_neighborFinset, HomogeneousBNPGInstance.toBNPG_adj_iff,
      Finset.mem_insert, Finset.mem_singleton]
    have hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
    rcases hj with h | h | h
    · have : j = p0 := Fin.ext h; subst this; simp [p0, p1, homoNoInstance, edgeAdjBool_eq]
    · have : j = p1 := Fin.ext h; subst this; simp [p0, p1, p2, homoNoInstance, edgeAdjBool_eq]
    · have : j = p2 := Fin.ext h; subst this; simp [p1, p2, homoNoInstance, edgeAdjBool_eq]
  have hn0 : (homoNoInstance.toBNPG hv).investingNeighbors s p0 = (s p1).toNat := by
    rw [BNPG.investingNeighbors_eq_card, hN0, Finset.filter_singleton]
    cases h1 : s p1 <;> simp
  have hn2 : (homoNoInstance.toBNPG hv).investingNeighbors s p2 = (s p1).toNat := by
    rw [BNPG.investingNeighbors_eq_card, hN2, Finset.filter_singleton]
    cases h1 : s p1 <;> simp
  have hn1 : (homoNoInstance.toBNPG hv).investingNeighbors s p1 = (s p0).toNat + (s p2).toNat := by
    rw [BNPG.investingNeighbors_eq_card, hN1, Finset.filter_insert, Finset.filter_singleton]
    have h02 : p0 ≠ p2 := by decide
    cases h0 : s p0 <;> cases h2 : s p2 <;> simp [h02]
  have hp0 := hdelta p0; have hp1 := hdelta p1; have hp2 := hdelta p2
  rw [hn0, BNPG.deltaExternality_eq, HomogeneousBNPGInstance.toBNPG_externality,
    HomogeneousBNPGInstance.toBNPG_externality, HomogeneousBNPGInstance.toBNPG_cost] at hp0
  rw [hn1, BNPG.deltaExternality_eq, HomogeneousBNPGInstance.toBNPG_externality,
    HomogeneousBNPGInstance.toBNPG_externality, HomogeneousBNPGInstance.toBNPG_cost] at hp1
  rw [hn2, BNPG.deltaExternality_eq, HomogeneousBNPGInstance.toBNPG_externality,
    HomogeneousBNPGInstance.toBNPG_externality, HomogeneousBNPGInstance.toBNPG_cost] at hp2
  cases h0 : s p0 <;> cases h1 : s p1 <;> cases h2 : s p2
  · have hle := hp0.2 h0; simp [p0, h1, homoNoInstance, evalTable_eq] at hle; linarith
  · have hle := hp0.2 h0; simp [p0, h1, homoNoInstance, evalTable_eq] at hle; linarith
  · have hle := hp0.2 h0; simp [p0, h1, homoNoInstance, evalTable_eq] at hle; linarith
  · have hle := hp0.2 h0; simp [p0, h1, homoNoInstance, evalTable_eq] at hle; linarith
  · have hle := hp1.2 h1; simp [p1, h0, h2, homoNoInstance, evalTable_eq] at hle; linarith
  · have hle := hp2.1 h2; simp [p2, h1, homoNoInstance, evalTable_eq] at hle; linarith
  · have hle := hp2.2 h2; simp [p2, h1, homoNoInstance, evalTable_eq] at hle; linarith
  · have hle := hp1.1 h1; simp [p1, h0, h2, homoNoInstance, evalTable_eq] at hle; linarith

/-- Shared integer externality value `g(m)` for the Theorem 4.1 homogeneous reduction with target
`k ≥ 1`: its finite differences are `Δg(0) = 6`, `Δg(1) = 2`, `Δg(m) = 4` for `2 ≤ m ≤ k`, and
`Δg(m) = 2` for `m ≥ k + 1`. -/
def homoExtVal (k m : ℕ) : ℤ :=
  if m = 0 then 0
  else if m = 1 then 6
  else if m ≤ k + 1 then 4 * (m : ℤ)
  else 2 * (m : ℤ) + 2 * (k : ℤ) + 2

/-- Shared externality table of length `n + 3` for the Theorem 4.1 homogeneous reduction. -/
def homoExtTable (n k : ℕ) : List ℤ :=
  (List.range (n + 3)).map (homoExtVal k)

private theorem homoExtVal_diff {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    homoExtVal k (m + 1) - homoExtVal k m =
      if m = 0 then 6
      else if m = 1 then 2
      else if m ≤ k then 4
      else 2 := by
  rcases m with _ | _ | m
  · simp [homoExtVal]
  · have h2 : 2 ≤ k + 1 := by omega
    simp [homoExtVal, h2]
  · have hne0 : m + 2 ≠ 0 := by omega
    have hne1 : m + 2 ≠ 1 := by omega
    have hsne0 : m + 2 + 1 ≠ 0 := by omega
    have hsne1 : m + 2 + 1 ≠ 1 := by omega
    by_cases hlek : m + 2 ≤ k
    · have h1 : m + 2 ≤ k + 1 := by omega
      have h2 : m + 2 + 1 ≤ k + 1 := by omega
      simp only [homoExtVal, hne0, hne1, hsne0, hsne1, hlek, h1, h2, ↓reduceIte]
      push_cast; ring
    · by_cases heq : m + 2 = k + 1
      · have h1 : m + 2 ≤ k + 1 := by omega
        have h2 : ¬(m + 2 + 1 ≤ k + 1) := by omega
        simp only [homoExtVal, hne0, hne1, hsne0, hsne1, hlek, h1, h2, ↓reduceIte]
        have hcast : ((m + 2 : ℕ) : ℤ) = (k : ℤ) + 1 := by exact_mod_cast heq
        push_cast; linarith
      · have h1 : ¬(m + 2 ≤ k + 1) := by omega
        have h2 : ¬(m + 2 + 1 ≤ k + 1) := by omega
        simp only [homoExtVal, hne0, hne1, hsne0, hsne1, hlek, h1, h2, ↓reduceIte]
        push_cast; ring

private theorem isNonDecreasing_homoExtTable {n k : ℕ} (hk : 1 ≤ k) :
    isNonDecreasing (homoExtTable n k) = true := by
  simp only [homoExtTable, isNonDecreasing_eq, List.all_eq_true, decide_eq_true_eq]
  intro p hp
  rw [List.mem_iff_getElem] at hp
  obtain ⟨idx, hidx, rfl⟩ := hp
  simp only [List.length_zip, List.length_tail, List.length_map, List.length_range] at hidx
  simp only [List.getElem_zip, List.getElem_tail, List.getElem_map, List.getElem_range]
  have hd := homoExtVal_diff hk idx
  split_ifs at hd <;> omega

private theorem evalTable_homoExtTable_delta {n k m : ℕ} (hk : 1 ≤ k) (hm : m ≤ n + 1) :
    evalTable (homoExtTable n k) (m + 1) - evalTable (homoExtTable n k) m =
      if m = 0 then 6
      else if m = 1 then 2
      else if m ≤ k then 4
      else 2 := by
  unfold homoExtTable
  rw [evalTable_eq_getElem (by simp; omega), evalTable_eq_getElem (by simp; omega)]
  simp only [List.getElem_map, List.getElem_range]
  exact homoExtVal_diff hk m

/-- Polynomial-time Karp reduction from `Cslib.Complexity.IndependentSet` to
`HomogeneousBNPGNonTrivialPSNE` (Theorem 4.1, `main.tex:653-656`).
For `1 ≤ k ≤ n`, it constructs `n + 2` players (`0..n-1` for vertices of `G`, anchor `a = n`,
threshold `t = n + 1`) with costs `(5, ..., 5, 1, 3)` and shared externality `homoExtTable n k`. -/
def independentSetToHomogeneousBNPG (x : IndependentSetInstance) : HomogeneousBNPGInstance :=
  let V := x.graph.distinctVertices
  let n := V.length
  if decide (x.m ≤ 0) then
    homoYesInstance
  else if decide (n < x.m) then
    homoNoInstance
  else
    let k := min n x.m
    let edges :=
      graphIndexEdges x.graph ++ ((n, n + 1) :: (List.range n).map fun i ↦ (i, n + 1))
    let costs := List.replicate n (5 : ℤ) ++ [1, 3]
    let externality := homoExtTable n k
    { edges, costs, externality }

/-- Core homogeneous gadget instance constructed from `(G, k)` when `1 ≤ k ≤ |V(G)|`. -/
private def homoGadget (G : Graph) (k : ℕ) : HomogeneousBNPGInstance :=
  let n := G.distinctVertices.length
  { edges := graphIndexEdges G ++ ((n, n + 1) :: (List.range n).map fun i ↦ (i, n + 1))
    costs := List.replicate n (5 : ℤ) ++ [1, 3]
    externality := homoExtTable n k }

private theorem homoGadget_valid (G : Graph) {k : ℕ} (hk : 1 ≤ k) :
    (homoGadget G k).Valid := by
  simpa [homoGadget, HomogeneousBNPGInstance.Valid] using isNonDecreasing_homoExtTable hk

private theorem homoGadget_costs_len (G : Graph) (k : ℕ) :
    (homoGadget G k).costs.length = G.distinctVertices.length + 2 := by
  simp [homoGadget]

private theorem homoGadget_investingNeighbors_le (G : Graph) {k : ℕ} (hk : 1 ≤ k)
    (s : Fin (homoGadget G k).costs.length → Bool) (i : Fin (homoGadget G k).costs.length) :
    ((homoGadget G k).toBNPG (homoGadget_valid G hk)).investingNeighbors s i ≤
      G.distinctVertices.length + 1 := by
  have hlen := homoGadget_costs_len G k
  rw [BNPG.investingNeighbors_eq_card]
  have hsub : (((homoGadget G k).toBNPG (homoGadget_valid G hk)).graph.neighborFinset i).filter
      (fun j ↦ s j = true) ⊆ Finset.univ.erase i := by
    intro j hj
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hj
    exact Finset.mem_erase.mpr
      ⟨(((homoGadget G k).toBNPG (homoGadget_valid G hk)).graph.ne_of_adj hj.1).symm,
        Finset.mem_univ j⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hcard
  omega

private theorem homoGadget_adj_lt (G : Graph) {k : ℕ} (hk : 1 ≤ k)
    (i j : Fin (homoGadget G k).costs.length)
    (hi : i.val < G.distinctVertices.length) (hj : j.val < G.distinctVertices.length) :
    ((homoGadget G k).toBNPG (homoGadget_valid G hk)).graph.Adj i j ↔
      G.toSimpleGraph.Adj (G.distinctVertices.getD i.val 0) (G.distinctVertices.getD j.val 0) := by
  rw [HomogeneousBNPGInstance.toBNPG_adj_iff, edgeAdjBool_eq]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  dsimp only [homoGadget]
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    mem_graphIndexEdges_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨_, (⟨_, _, h⟩ | ⟨_, h2⟩ | ⟨_, _, _, h2⟩) |
      (⟨_, _, h⟩ | ⟨_, h2⟩ | ⟨_, _, _, h2⟩)⟩
    · exact h
    · omega
    · omega
    · exact h.symm
    · omega
    · omega
  · intro h
    have hne : i.val ≠ j.val := fun heq ↦ by
      rw [heq] at h; exact G.toSimpleGraph.loopless.irrefl _ h
    exact ⟨hne, Or.inl (Or.inl ⟨hi, hj, h⟩)⟩

private theorem homoGadget_adj_at (G : Graph) {k : ℕ} (hk : 1 ≤ k) :
    ((homoGadget G k).toBNPG (homoGadget_valid G hk)).graph.Adj
      ⟨G.distinctVertices.length, by rw [homoGadget_costs_len]; omega⟩
      ⟨G.distinctVertices.length + 1, by rw [homoGadget_costs_len]; omega⟩ := by
  rw [HomogeneousBNPGInstance.toBNPG_adj_iff, edgeAdjBool_eq]
  simp [homoGadget]

private theorem homoGadget_adj_it (G : Graph) {k : ℕ} (hk : 1 ≤ k)
    (i : Fin (homoGadget G k).costs.length) (hi : i.val < G.distinctVertices.length) :
    ((homoGadget G k).toBNPG (homoGadget_valid G hk)).graph.Adj i
      ⟨G.distinctVertices.length + 1, by rw [homoGadget_costs_len]; omega⟩ := by
  rw [HomogeneousBNPGInstance.toBNPG_adj_iff, edgeAdjBool_eq]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  dsimp only [homoGadget]
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range, Prod.mk.injEq]
  exact ⟨by omega, Or.inl (Or.inr (Or.inr ⟨i.val, hi, rfl, trivial⟩))⟩

private theorem homoGadget_not_adj_ia (G : Graph) {k : ℕ} (hk : 1 ≤ k)
    (i : Fin (homoGadget G k).costs.length) (hi : i.val < G.distinctVertices.length) :
    ¬((homoGadget G k).toBNPG (homoGadget_valid G hk)).graph.Adj i
      ⟨G.distinctVertices.length, by rw [homoGadget_costs_len]; omega⟩ := by
  intro hadj
  rw [HomogeneousBNPGInstance.toBNPG_adj_iff, edgeAdjBool_eq] at hadj
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hadj
  dsimp only [homoGadget] at hadj
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    mem_graphIndexEdges_iff, Prod.mk.injEq] at hadj
  rcases hadj.2 with (⟨_, h2, _⟩ | ⟨_, h2⟩ | ⟨_, _, _, h2⟩) |
    (⟨h1, _, _⟩ | ⟨_, h2⟩ | ⟨_, _, _, h2⟩) <;> omega

private theorem homoGadget_cost_lt (G : Graph) {k : ℕ} (hk : 1 ≤ k)
    (i : Fin (homoGadget G k).costs.length) (hi : i.val < G.distinctVertices.length) :
    ((homoGadget G k).toBNPG (homoGadget_valid G hk)).cost i = 5 := by
  rw [HomogeneousBNPGInstance.toBNPG_cost, list_getD_eq_getElem _ _ i.isLt]
  simp only [homoGadget]
  rw [List.getElem_append_left (by simp [hi]), List.getElem_replicate]
  norm_num

private theorem homoGadget_cost_a (G : Graph) {k : ℕ} (hk : 1 ≤ k) :
    ((homoGadget G k).toBNPG (homoGadget_valid G hk)).cost
      ⟨G.distinctVertices.length, by rw [homoGadget_costs_len]; omega⟩ = 1 := by
  rw [HomogeneousBNPGInstance.toBNPG_cost, list_getD_eq_getElem _ _ (Fin.isLt _)]
  simp only [homoGadget]
  rw [List.getElem_append_right (by simp)]
  simp

private theorem homoGadget_cost_t (G : Graph) {k : ℕ} (hk : 1 ≤ k) :
    ((homoGadget G k).toBNPG (homoGadget_valid G hk)).cost
      ⟨G.distinctVertices.length + 1, by rw [homoGadget_costs_len]; omega⟩ = 3 := by
  rw [HomogeneousBNPGInstance.toBNPG_cost, list_getD_eq_getElem _ _ (Fin.isLt _)]
  simp only [homoGadget]
  rw [List.getElem_append_right (by simp)]
  simp

private theorem homoGadget_delta_eq (G : Graph) {k : ℕ} (hk : 1 ≤ k)
    (i : Fin (homoGadget G k).costs.length) {m : ℕ} (hm : m ≤ G.distinctVertices.length + 1) :
    ((homoGadget G k).toBNPG (homoGadget_valid G hk)).deltaExternality i m =
      ((if m = 0 then (6 : ℤ)
        else if m = 1 then 2
        else if m ≤ k then 4
        else 2) : ℝ) := by
  rw [BNPG.deltaExternality_eq, HomogeneousBNPGInstance.toBNPG_externality,
    HomogeneousBNPGInstance.toBNPG_externality]
  simp only [homoGadget]
  exact_mod_cast evalTable_homoExtTable_delta hk hm

private theorem homoGadget_mp (G : Graph) (m : ℕ) (hpos : 1 ≤ m)
    (hmn : m ≤ G.distinctVertices.length) :
    homoGadget G m ∈ HomogeneousBNPGNonTrivialPSNE →
      (⟨G, m⟩ : IndependentSetInstance) ∈ IndependentSet := by
  rintro ⟨hv, s, hnt⟩
  have hvalid := homoGadget_valid G hpos
  have hnt : ((homoGadget G m).toBNPG hvalid).IsNonTrivialPSNE s := hnt
  let V := G.distinctVertices
  let n := G.distinctVertices.length
  have hlenC := homoGadget_costs_len G m
  have hdelta := (BNPG.isPSNE_iff_delta _ _).mp hnt.isPSNE
  let aFin : Fin (homoGadget G m).costs.length := ⟨n, by omega⟩
  let tFin : Fin (homoGadget G m).costs.length := ⟨n + 1, by omega⟩
  have hsa : s aFin = true := by
    by_contra hne
    have hf : s aFin = false := by cases h : s aFin <;> simp_all
    have hle := (hdelta aFin).2 hf
    rw [homoGadget_cost_a G hpos,
      homoGadget_delta_eq G hpos aFin (homoGadget_investingNeighbors_le G hpos s aFin)] at hle
    split_ifs at hle <;> norm_num at hle
  have hst : s tFin = false := by
    by_contra hne
    have ht : s tFin = true := by cases h : s tFin <;> simp_all
    have hall_false : ∀ i : Fin (homoGadget G m).costs.length, i.val < n → s i = false := by
      intro i hi
      by_contra hsi_ne
      have hsi : s i = true := by cases h : s i <;> simp_all
      have hni_pos : 1 ≤ ((homoGadget G m).toBNPG hvalid).investingNeighbors s i := by
        rw [BNPG.investingNeighbors_eq_card]
        exact Finset.card_pos.mpr ⟨tFin, Finset.mem_filter.mpr
          ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (homoGadget_adj_it G hpos i hi), ht⟩⟩
      have hle := (hdelta i).1 hsi
      rw [homoGadget_cost_lt G hpos i hi,
        homoGadget_delta_eq G hpos i (homoGadget_investingNeighbors_le G hpos s i)] at hle
      have hne0 : ((homoGadget G m).toBNPG hvalid).investingNeighbors s i ≠ 0 := by omega
      simp only [hne0, ↓reduceIte] at hle
      split_ifs at hle <;> norm_num at hle
    have hnt1 : ((homoGadget G m).toBNPG hvalid).investingNeighbors s tFin = 1 := by
      rw [BNPG.investingNeighbors_eq_card]
      have hset : (((homoGadget G m).toBNPG hvalid).graph.neighborFinset tFin).filter
          (fun j ↦ s j = true) = {aFin} := by
        ext j
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨hadj, hsj⟩
          by_cases hj : j.val < n
          · rw [hall_false j hj] at hsj; cases hsj
          · have hjne : j ≠ tFin :=
              (((homoGadget G m).toBNPG hvalid).graph.ne_of_adj hadj).symm
            have : j.val ≠ n + 1 := fun h ↦ hjne (Fin.ext h)
            have := j.isLt
            exact Fin.ext (show j.val = n by omega)
        · rintro rfl
          exact ⟨(homoGadget_adj_at G hpos).symm, hsa⟩
      rw [hset, Finset.card_singleton]
    have hle := (hdelta tFin).1 ht
    rw [hnt1, homoGadget_cost_t G hpos, homoGadget_delta_eq G hpos tFin (by omega)] at hle
    norm_num at hle
  let S : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n ↦ s ⟨i.val, by omega⟩ = true
  have hS_ind : (S : Set (Fin n)).Pairwise fun i j ↦
      ¬G.toSimpleGraph.Adj (V.getD i.val 0) (V.getD j.val 0) := by
    intro i hi j hj hij hadj
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    let i' : Fin (homoGadget G m).costs.length := ⟨i.val, by omega⟩
    let j' : Fin (homoGadget G m).costs.length := ⟨j.val, by omega⟩
    have hni_pos : 1 ≤ ((homoGadget G m).toBNPG hvalid).investingNeighbors s i' := by
      rw [BNPG.investingNeighbors_eq_card]
      exact Finset.card_pos.mpr ⟨j', Finset.mem_filter.mpr
        ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
          ((homoGadget_adj_lt G hpos i' j' i.isLt j.isLt).mpr hadj), hj⟩⟩
    have hle := (hdelta i').1 hi
    rw [homoGadget_cost_lt G hpos i' i.isLt,
      homoGadget_delta_eq G hpos i' (homoGadget_investingNeighbors_le G hpos s i')] at hle
    have hne0 : ((homoGadget G m).toBNPG hvalid).investingNeighbors s i' ≠ 0 := by omega
    simp only [hne0, ↓reduceIte] at hle
    split_ifs at hle <;> norm_num at hle
  have hS_pos : 1 ≤ S.card := by
    by_contra h0
    have hSempty : S = ∅ := Finset.card_eq_zero.mp (by omega)
    let p0 : Fin (homoGadget G m).costs.length := ⟨0, by omega⟩
    have hs0 : s p0 = false := by
      by_contra hne
      have ht : s p0 = true := by cases h : s p0 <;> simp_all
      have hmem : (⟨0, by dsimp [n]; omega⟩ : Fin n) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
      rw [hSempty] at hmem; simp at hmem
    have hn0 : ((homoGadget G m).toBNPG hvalid).investingNeighbors s p0 = 0 := by
      rw [BNPG.investingNeighbors_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j hjN hsj
      have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hjN
      by_cases hj : j.val < n
      · have hmem : (⟨j.val, hj⟩ : Fin n) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsj⟩
        rw [hSempty] at hmem; simp at hmem
      · by_cases hja : j.val = n
        · exact homoGadget_not_adj_ia G hpos p0 (by dsimp [p0, n]; omega)
            (by convert hadj using 1; exact Fin.ext hja.symm)
        · have := j.isLt
          have hjt : j = tFin := Fin.ext (show j.val = n + 1 by omega)
          rw [hjt, hst] at hsj; cases hsj
    have hle := (hdelta p0).2 hs0
    rw [hn0, homoGadget_cost_lt G hpos p0 (by dsimp [p0, n]; omega),
      homoGadget_delta_eq G hpos p0 (Nat.zero_le _)] at hle
    norm_num at hle
  have hnt_eq : ((homoGadget G m).toBNPG hvalid).investingNeighbors s tFin = S.card + 1 := by
    rw [BNPG.investingNeighbors_eq_card]
    let T := (((homoGadget G m).toBNPG hvalid).graph.neighborFinset tFin).filter fun j ↦
      s j = true
    have haT : aFin ∈ T := Finset.mem_filter.mpr
      ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (homoGadget_adj_at G hpos).symm, hsa⟩
    rw [← Finset.card_erase_add_one haT]
    congr 1
    refine Finset.card_bij (fun j hj ↦ ⟨j.val, by
      simp only [T, Finset.mem_erase, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hj
      have hne_t : j ≠ tFin :=
        (((homoGadget G m).toBNPG hvalid).graph.ne_of_adj hj.2.1).symm
      have : j.val ≠ n := fun h ↦ hj.1 (Fin.ext h)
      have : j.val ≠ n + 1 := fun h ↦ hne_t (Fin.ext h)
      have := j.isLt
      omega⟩) ?_ ?_ ?_
    · intro j hj
      simp only [T, Finset.mem_erase, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2.2⟩
    · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
    · intro u huS
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at huS
      refine ⟨⟨u.val, by omega⟩, Finset.mem_erase.mpr
        ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [aFin] at this; omega,
          Finset.mem_filter.mpr
            ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
              (homoGadget_adj_it G hpos ⟨u.val, by omega⟩ u.isLt).symm, huS⟩⟩, rfl⟩
  have hScard : m ≤ S.card := by
    by_contra hlt
    push Not at hlt
    have hle := (hdelta tFin).2 hst
    rw [hnt_eq, homoGadget_cost_t G hpos, homoGadget_delta_eq G hpos tFin (by
      have : S.card ≤ n := by simpa using Finset.card_le_univ S
      omega)] at hle
    have hne0 : S.card + 1 ≠ 0 := by omega
    have hne1 : S.card + 1 ≠ 1 := by omega
    have hlek : S.card + 1 ≤ m := by omega
    simp only [hne0, hne1, hlek, ↓reduceIte] at hle
    norm_num at hle
  obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq hScard
  exact (mem_IndependentSet_iff_fin ⟨G, m⟩).mpr
    ⟨S', hS'card, hS_ind.mono (Finset.coe_subset.mpr hS'sub)⟩

private theorem homoGadget_mpr (G : Graph) (m : ℕ) (hpos : 1 ≤ m) :
    (⟨G, m⟩ : IndependentSetInstance) ∈ IndependentSet →
      homoGadget G m ∈ HomogeneousBNPGNonTrivialPSNE := by
  intro hx
  let V := G.distinctVertices
  let n := G.distinctVertices.length
  have hvalid := homoGadget_valid G hpos
  have hlenC := homoGadget_costs_len G m
  let aFin : Fin (homoGadget G m).costs.length := ⟨n, by omega⟩
  let tFin : Fin (homoGadget G m).costs.length := ⟨n + 1, by omega⟩
  obtain ⟨S₀, hS₀card, hS₀pair⟩ := (mem_IndependentSet_iff_fin ⟨G, m⟩).mp hx
  let H : SimpleGraph (Fin n) :=
    { Adj := fun i j ↦ G.toSimpleGraph.Adj (V.getD i.val 0) (V.getD j.val 0)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun i h ↦ G.toSimpleGraph.loopless.irrefl _ h⟩ }
  obtain ⟨S, hSsub, hSind, hSmax⟩ := exists_maximal_indepSet_superset H hS₀pair
  have hScard : m ≤ S.card := by
    have := Finset.card_le_card hSsub
    dsimp only at hS₀card
    omega
  let s : Fin (homoGadget G m).costs.length → Bool := fun i ↦
    if hi : i.val < n then decide (⟨i.val, hi⟩ ∈ S) else decide (i.val = n)
  have hsa : s aFin = true := by simp [s, aFin]
  have hst : s tFin = false := by simp [s, tFin]
  refine ⟨hvalid, s,
    (BNPG.isNonTrivialPSNE_iff _ _).mpr ⟨(BNPG.isPSNE_iff_delta _ _).mpr fun i ↦ ?_, ?_⟩⟩
  · by_cases hi : i.val < n
    · let iFin : Fin n := ⟨i.val, hi⟩
      by_cases hiS : iFin ∈ S
      · have hsi : s i = true := by simp [s, hi, iFin, hiS]
        have hni : ((homoGadget G m).toBNPG hvalid).investingNeighbors s i = 0 := by
          rw [BNPG.investingNeighbors_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j hjN hsj
          have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hjN
          by_cases hj : j.val < n
          · have hjS : (⟨j.val, hj⟩ : Fin n) ∈ S := by simpa [s, hj] using hsj
            have hne : iFin ≠ ⟨j.val, hj⟩ := fun heq ↦
              ((homoGadget G m).toBNPG hvalid).graph.ne_of_adj hadj
                (Fin.ext (congrArg (Fin.val : Fin n → ℕ) heq))
            exact hSind hiS hjS hne ((homoGadget_adj_lt G hpos i j hi hj).mp hadj)
          · by_cases hja : j.val = n
            · exact homoGadget_not_adj_ia G hpos i hi
                (by convert hadj using 1; exact Fin.ext hja.symm)
            · simp [s, hj, hja] at hsj
        rw [hni, homoGadget_cost_lt G hpos i hi, homoGadget_delta_eq G hpos i (Nat.zero_le _)]
        exact ⟨fun _ ↦ by norm_num, (fun h ↦ by rw [hsi] at h; cases h)⟩
      · have hsi : s i = false := by simp [s, hi, iFin, hiS]
        obtain ⟨u, huS, hadju⟩ := hSmax iFin hiS
        have hni_pos : 1 ≤ ((homoGadget G m).toBNPG hvalid).investingNeighbors s i := by
          rw [BNPG.investingNeighbors_eq_card]
          refine Finset.card_pos.mpr ⟨⟨u.val, by omega⟩, Finset.mem_filter.mpr
            ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
              ((homoGadget_adj_lt G hpos i ⟨u.val, by omega⟩ hi u.isLt).mpr hadju), ?_⟩⟩
          simp [s, u.isLt, huS]
        rw [homoGadget_cost_lt G hpos i hi,
          homoGadget_delta_eq G hpos i (homoGadget_investingNeighbors_le G hpos s i)]
        have hne0 : ((homoGadget G m).toBNPG hvalid).investingNeighbors s i ≠ 0 := by omega
        simp only [hne0, ↓reduceIte]
        refine ⟨(fun h ↦ by rw [hsi] at h; cases h), fun _ ↦ ?_⟩
        split_ifs <;> norm_num
    · by_cases hia : i.val = n
      · have hieq : i = aFin := Fin.ext hia
        rw [hieq, homoGadget_cost_a G hpos,
          homoGadget_delta_eq G hpos aFin (homoGadget_investingNeighbors_le G hpos s aFin)]
        refine ⟨fun _ ↦ ?_, (fun h ↦ by rw [hsa] at h; cases h)⟩
        split_ifs <;> norm_num
      · have hit : i = tFin := Fin.ext (show i.val = n + 1 by have := i.isLt; omega)
        have hnt_eq : ((homoGadget G m).toBNPG hvalid).investingNeighbors s tFin = S.card + 1 := by
          rw [BNPG.investingNeighbors_eq_card]
          let T := (((homoGadget G m).toBNPG hvalid).graph.neighborFinset tFin).filter fun j ↦
            s j = true
          have haT : aFin ∈ T := Finset.mem_filter.mpr
            ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (homoGadget_adj_at G hpos).symm, hsa⟩
          rw [← Finset.card_erase_add_one haT]
          congr 1
          refine Finset.card_bij (fun j hj ↦ ⟨j.val, by
            simp only [T, Finset.mem_erase, Finset.mem_filter,
              SimpleGraph.mem_neighborFinset] at hj
            have hne_t : j ≠ tFin :=
              (((homoGadget G m).toBNPG hvalid).graph.ne_of_adj hj.2.1).symm
            have : j.val ≠ n := fun h ↦ hj.1 (Fin.ext h)
            have : j.val ≠ n + 1 := fun h ↦ hne_t (Fin.ext h)
            have := j.isLt
            omega⟩) ?_ ?_ ?_
          · intro j hj
            simp only [T, Finset.mem_erase, Finset.mem_filter,
              SimpleGraph.mem_neighborFinset] at hj
            have hlt : j.val < n := by
              have hne_t : j ≠ tFin :=
                (((homoGadget G m).toBNPG hvalid).graph.ne_of_adj hj.2.1).symm
              have : j.val ≠ n := fun h ↦ hj.1 (Fin.ext h)
              have : j.val ≠ n + 1 := fun h ↦ hne_t (Fin.ext h)
              have := j.isLt
              omega
            simpa [s, hlt] using hj.2.2
          · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
          · intro u huS
            refine ⟨⟨u.val, by omega⟩, Finset.mem_erase.mpr
              ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [aFin] at this; omega,
                Finset.mem_filter.mpr
                  ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
                    (homoGadget_adj_it G hpos ⟨u.val, by omega⟩ u.isLt).symm,
                    by simp [s, u.isLt, huS]⟩⟩, rfl⟩
        rw [hit, hnt_eq, homoGadget_cost_t G hpos, homoGadget_delta_eq G hpos tFin (by
          have : S.card ≤ n := by simpa using Finset.card_le_univ S
          omega)]
        have hne0 : S.card + 1 ≠ 0 := by omega
        have hne1 : S.card + 1 ≠ 1 := by omega
        have hgt : ¬(S.card + 1 ≤ m) := by omega
        simp only [hne0, hne1, hgt, ↓reduceIte]
        exact ⟨(fun h ↦ by rw [hst] at h; cases h), fun _ ↦ by norm_num⟩
  · rw [isTrivialProfile_iff]
    rintro (hf | ht)
    · have := hf aFin; rw [hsa] at this; cases this
    · have := ht tFin; rw [hst] at this; cases this

private theorem independentSetToHomogeneousBNPG_mem_iff (x : IndependentSetInstance) :
    independentSetToHomogeneousBNPG x ∈ HomogeneousBNPGNonTrivialPSNE ↔ x ∈ IndependentSet := by
  rcases x with ⟨G, m⟩
  unfold independentSetToHomogeneousBNPG
  dsimp only
  by_cases hm0 : m ≤ 0
  · simp only [hm0, decide_true, ↓reduceIte]
    refine ⟨fun _ ↦ ?_, fun _ ↦ homoYesInstance_mem⟩
    have hmEq : m = 0 := Nat.eq_zero_of_le_zero hm0
    exact (mem_IndependentSet_iff_fin ⟨G, m⟩).mpr ⟨∅, by simp [hmEq], by simp⟩
  · simp only [hm0, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hnm : G.distinctVertices.length < m
    · simp only [hnm, decide_true, ↓reduceIte]
      refine ⟨fun h ↦ absurd h homoNoInstance_notMem, fun hx ↦ ?_⟩
      have hle := Graph.le_card_of_mem_IndependentSet hx
      rw [← Graph.length_distinctVertices] at hle
      exact absurd hle (not_le_of_gt hnm)
    · simp only [hnm, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hpos : 1 ≤ m := by omega
      have hmn : m ≤ G.distinctVertices.length := by omega
      have hk : min G.distinctVertices.length m = m := Nat.min_eq_right hmn
      rw [hk]
      exact ⟨homoGadget_mp G m hpos hmn, homoGadget_mpr G m hpos⟩

private theorem computableInPolyTime_homoExtVal :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ homoExtVal p.1 p.2)
      (encPair encUnary encUnary) encIntBin := by
  unfold homoExtVal
  have hk : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1) (encPair encUnary encUnary) encUnary :=
    fst _ _
  have hm : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.2) (encPair encUnary encUnary) encUnary :=
    snd _ _
  have hm0 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ decide (p.2 = 0))
      (encPair encUnary encUnary) encBool :=
    (unary_le' hm (const 0)).of_enc_eq fun p ↦ by congr 1; rw [Bool.eq_iff_iff]; simp
  have hm1 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ decide (p.2 = 1))
      (encPair encUnary encUnary) encBool :=
    (bool_and' (unary_le' hm (const 1)) (unary_le' (const 1) hm)).of_enc_eq fun p ↦ by
      congr 1; rw [Bool.eq_iff_iff]; simp; omega
  have hmle : ComputableInPolyTime (fun p : ℕ × ℕ ↦ decide (p.2 ≤ p.1 + 1))
      (encPair encUnary encUnary) encBool :=
    unary_le' hm (unary_add' hk (const 1))
  have hkZ : ComputableInPolyTime (fun p : ℕ × ℕ ↦ (p.1 : ℤ))
      (encPair encUnary encUnary) encIntBin := intBin_natCast_unary.comp hk
  have hmZ : ComputableInPolyTime (fun p : ℕ × ℕ ↦ (p.2 : ℤ))
      (encPair encUnary encUnary) encIntBin := intBin_natCast_unary.comp hm
  have h4m : ComputableInPolyTime (fun p : ℕ × ℕ ↦ (4 : ℤ) * (p.2 : ℤ))
      (encPair encUnary encUnary) encIntBin := intBin_mul' (const (4 : ℤ)) hmZ
  have h2mk : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ (2 : ℤ) * (p.2 : ℤ) + (2 : ℤ) * (p.1 : ℤ) + 2)
      (encPair encUnary encUnary) encIntBin :=
    intBin_add' (intBin_add' (intBin_mul' (const (2 : ℤ)) hmZ) (intBin_mul' (const (2 : ℤ)) hkZ))
      (const (2 : ℤ))
  exact (ite' hm0 (const (0 : ℤ)) (ite' hm1 (const (6 : ℤ)) (ite' hmle h4m h2mk))).of_enc_eq
    fun p ↦ by congr 1; split_ifs <;> simp_all; omega

private theorem computableInPolyTime_homoExtTable :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ homoExtTable p.1 p.2)
      (encPair encUnary encUnary) (encList encIntBin) := by
  unfold homoExtTable
  have hrange : ComputableInPolyTime (fun p : ℕ × ℕ ↦ List.range (p.1 + 3))
      (encPair encUnary encUnary) (encList encUnary) :=
    range.comp (unary_add' (fst encUnary encUnary) (const 3))
  refine mapWithInput hrange ?_
  have hk : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
    (snd encUnary encUnary).comp (fst _ _)
  have hm : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := snd _ _
  exact computableInPolyTime_homoExtVal.comp (hk.prod hm)

private theorem computableInPolyTime_independentSetToHomogeneousBNPG :
    ComputableInPolyTime independentSetToHomogeneousBNPG
      encIndependentSetInstance encHomogeneousBNPG := by
  unfold independentSetToHomogeneousBNPG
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
  have hnp1B : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦ x.graph.distinctVertices.length + 1)
      encIndependentSetInstance encNat := unary_to_binary.comp (unary_add' hn (const 1))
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
          (i, x.graph.distinctVertices.length + 1))
      encIndependentSetInstance (encList (encPair encNat encNat)) := by
    refine mapWithInput (range.comp hn) ?_
    have hiB : ComputableInPolyTime (fun p : IndependentSetInstance × ℕ ↦ p.2)
        (encPair encIndependentSetInstance encUnary) encNat :=
      unary_to_binary.comp (snd _ _)
    exact hiB.prod (hnp1B.comp (fst _ _))
  have hstarPlus : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦
        (x.graph.distinctVertices.length, x.graph.distinctVertices.length + 1) ::
          (List.range x.graph.distinctVertices.length).map fun i ↦
            (i, x.graph.distinctVertices.length + 1))
      encIndependentSetInstance (encList (encPair encNat encNat)) :=
    (cons (encPair encNat encNat)).comp ((hnB.prod hnp1B).prod hstar)
  have hedges : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦
        graphIndexEdges x.graph ++
          ((x.graph.distinctVertices.length, x.graph.distinctVertices.length + 1) ::
            (List.range x.graph.distinctVertices.length).map fun i ↦
              (i, x.graph.distinctVertices.length + 1)))
      encIndependentSetInstance (encList (encPair encNat encNat)) :=
    (listAppend (encPair encNat encNat)).comp
      ((computableInPolyTime_graphIndexEdges.comp hG).prod hstarPlus)
  have hcosts : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦
        List.replicate x.graph.distinctVertices.length (5 : ℤ) ++ [1, 3])
      encIndependentSetInstance (encList encIntBin) :=
    (listAppend encIntBin).comp ((replicate hn (const (5 : ℤ))).prod (const ([1, 3] : List ℤ)))
  have hext : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦
        homoExtTable x.graph.distinctVertices.length (min x.graph.distinctVertices.length x.m))
      encIndependentSetInstance (encList encIntBin) :=
    computableInPolyTime_homoExtTable.comp (hn.prod hk)
  have hmain := computableInPolyTime_homo_mk hedges hcosts hext
  exact ite' hcond1 (const homoYesInstance) (ite' hcond2 (const homoNoInstance) hmain)

/-- `Cslib.Complexity.IndependentSet` reduces in polynomial time to
`HomogeneousBNPGNonTrivialPSNE`. -/
theorem polyTimeReducible_independentSet_homogeneousBNPGNonTrivialPSNE :
    PolyTimeReducible encIndependentSetInstance encHomogeneousBNPG
      IndependentSet HomogeneousBNPGNonTrivialPSNE :=
  ⟨independentSetToHomogeneousBNPG, computableInPolyTime_independentSetToHomogeneousBNPG,
    fun x ↦ (independentSetToHomogeneousBNPG_mem_iff x).symm⟩

/-- `HomogeneousBNPGNonTrivialPSNE` is `Cslib.Complexity.NPHard`. -/
theorem homogeneousBNPGNonTrivialPSNE_npHard :
    NPHard encHomogeneousBNPG HomogeneousBNPGNonTrivialPSNE :=
  IndependentSet_npHard.trans polyTimeReducible_independentSet_homogeneousBNPGNonTrivialPSNE

/-- **Theorem 4.1** (`\label{th:homo-hard}`, `main.tex:653-656`): deciding whether a homogeneous
BNPG game has a non-trivial pure-strategy Nash equilibrium is NP-complete. -/
theorem homogeneousBNPGNonTrivialPSNE_npComplete :
    NPComplete encHomogeneousBNPG HomogeneousBNPGNonTrivialPSNE :=
  ⟨homogeneousBNPGNonTrivialPSNE_mem_NP, homogeneousBNPGNonTrivialPSNE_npHard⟩

/-- Non-vacuity witness for `HomogeneousBNPGNonTrivialPSNE`: there exist valid finite homogeneous
BNPG instances both inside and outside `HomogeneousBNPGNonTrivialPSNE`. -/
theorem homogeneousBNPGNonTrivialPSNE_nonvacuity :
    ∃ x₁ x₂ : HomogeneousBNPGInstance,
      x₁ ∈ HomogeneousBNPGNonTrivialPSNE ∧ x₂.Valid ∧ x₂ ∉ HomogeneousBNPGNonTrivialPSNE :=
  ⟨homoYesInstance, homoNoInstance, homoYesInstance_mem,
    homoNoInstance_valid, homoNoInstance_notMem⟩

end Papers.arxiv_1911_05788
