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

public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Problems.SetCover
public import Papers.arxiv_1906_12334.BiRegularLabelCover

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.PCP.Approximation.SetCover.LundYannakakis
import CslibFrontier.Computability.PCP.Encoded.Count
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Pairing

/-!
# Maximum Coverage Definitions, Set Cover NP-Hardness, and Feige Hypergrid Reduction

This module defines the Maximum Coverage (MC) decision and gap promise problems on
`Cslib.Complexity.SetSystem`, derives NP-hardness of unweighted Set Cover from
`Cslib.Complexity.GapSetCover_npHard`, and constructs Feige's polynomial-time $r$-hyperedge
hypergrid reduction from bi-regular Label Cover along with its polynomial-time certificate,
normalization invariants, and completeness proof.

Soundness and `GapMaxCoverage_npHard` are completed in `FeigeMaxCoverage.lean`.

## Main definitions

* `Papers.arxiv_1906_12334.setSystemCovered`: elements of `S.ground` covered by an index set `C`.
* `Papers.arxiv_1906_12334.setSystemOptCoverage`: maximum number of elements of `S.ground`
  coverable by at most `b` candidate sets of `S`.
* `Papers.arxiv_1906_12334.MaxCoverage`: exact decision problem for Maximum Coverage.
* `Papers.arxiv_1906_12334.IsNormMaxCoverage`: normalized Maximum Coverage instances with
  duplicate-free nonempty ground set and `1 ≤ b ≤ S.sets.length`.
* `Papers.arxiv_1906_12334.GapMaxCoverage`: gap promise problem separating normalized MC
  instances with covered fraction at least `c` from those with covered fraction at most `s`.
* `Papers.arxiv_1906_12334.feigeReduction`: Feige's $r$-hyperedge hypergrid reduction mapping a
  bi-regular Label Cover instance to a Maximum Coverage instance.

## Main results

* `Papers.arxiv_1906_12334.SetCover_npHard`: unweighted Set Cover is NP-hard.
* `Papers.arxiv_1906_12334.isPolyTime_feigeReduction`: `feigeReduction` is computable in
  polynomial time.
* `Papers.arxiv_1906_12334.feigeReduction_complete`: satisfiable bi-regular Label Cover
  instances map to full-coverage Maximum Coverage instances.
-/

public section

namespace Papers.arxiv_1906_12334

open Cslib.Complexity Cslib.PCP Cslib.PCP.Encoded Finset Turing.MultiTapeTM

section MaxCoverageDefs

/-- The finite set of ground elements of `S` covered by the candidate-set selection `C`. -/
def setSystemCovered (S : SetSystem) (C : Finset (Fin S.sets.length)) : Finset ℕ :=
  S.ground.toFinset.filter fun u ↦ ∃ i ∈ C, u ∈ S.sets[i]

/-- Membership characterization of `setSystemCovered`. -/
theorem mem_setSystemCovered_iff {S : SetSystem} {C : Finset (Fin S.sets.length)} {u : ℕ} :
    u ∈ setSystemCovered S C ↔ u ∈ S.ground ∧ ∃ i ∈ C, u ∈ S.sets[i] := by
  simp [setSystemCovered]

/-- Optimal number of elements of `S.ground` coverable by at most `b` candidate sets. -/
def setSystemOptCoverage (S : SetSystem) (b : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin S.sets.length))).filter fun C ↦ #C ≤ b).sup
    fun C ↦ #(setSystemCovered S C)

/-- Any selection of at most `b` sets covers at most `setSystemOptCoverage S b` elements. -/
theorem card_setSystemCovered_le_opt {S : SetSystem} {b : ℕ}
    {C : Finset (Fin S.sets.length)} (hC : #C ≤ b) :
    #(setSystemCovered S C) ≤ setSystemOptCoverage S b :=
  Finset.le_sup (f := fun C ↦ #(setSystemCovered S C))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩)

/-- The optimum `setSystemOptCoverage S b` is attained by some selection `C` with `#C ≤ b`. -/
theorem exists_card_setSystemCovered_eq_opt (S : SetSystem) (b : ℕ) :
    ∃ C : Finset (Fin S.sets.length), #C ≤ b ∧
      #(setSystemCovered S C) = setSystemOptCoverage S b := by
  let F : Finset (Finset (Fin S.sets.length)) := Finset.univ.filter fun C ↦ #C ≤ b
  have hne : F.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩⟩
  obtain ⟨C, hCF, hmax⟩ := Finset.exists_max_image F (fun C ↦ #(setSystemCovered S C)) hne
  refine ⟨C, (Finset.mem_filter.mp hCF).2, le_antisymm ?_ ?_⟩
  · exact Finset.le_sup (f := fun C ↦ #(setSystemCovered S C)) hCF
  · exact Finset.sup_le fun C' hC' ↦ hmax C' hC'

/-- `setSystemOptCoverage S b` is bounded above by the number of distinct ground elements. -/
theorem setSystemOptCoverage_le_card_ground (S : SetSystem) (b : ℕ) :
    setSystemOptCoverage S b ≤ #S.ground.toFinset := by
  obtain ⟨C, _, hC⟩ := exists_card_setSystemCovered_eq_opt S b
  rw [← hC]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Exact binary encoding of Maximum Coverage instances `((S, b), t)`. -/
abbrev encMaxCoverage : (SetSystem × ℕ) × ℕ ↪ List Bool :=
  encPair encSetCover encNat

/-- Decision version of Maximum Coverage: at most `b` sets cover at least `t` ground elements. -/
def MaxCoverage : Set ((SetSystem × ℕ) × ℕ) :=
  {p | p.2 ≤ setSystemOptCoverage p.1.1 p.1.2}

/-- Normalized Maximum Coverage instances: duplicate-free nonempty ground set and
`1 ≤ b ≤ S.sets.length`. -/
structure IsNormMaxCoverage (p : SetSystem × ℕ) : Prop where
  /-- The ground list has no duplicate elements. -/
  ground_nodup : p.1.ground.Nodup
  /-- The ground list is nonempty. -/
  ground_nonempty : p.1.ground ≠ []
  /-- The selection budget is positive. -/
  budget_pos : 0 < p.2
  /-- The selection budget does not exceed the number of available sets. -/
  budget_le_sets : p.2 ≤ p.1.sets.length

/-- Gap Maximum Coverage promise problem on normalized instances: yes-instances cover at least
fraction `c` of the ground set; no-instances cover at most fraction `s`. -/
noncomputable def GapMaxCoverage (c s : ℝ) : PromiseProblem (SetSystem × ℕ) :=
  (PromiseProblem.gapMax
    (fun p : SetSystem × ℕ ↦ (setSystemOptCoverage p.1 p.2 : ℝ) / #p.1.ground.toFinset)
    (fun _ ↦ c) (fun _ ↦ s)).restrict {p | IsNormMaxCoverage p}

theorem mem_yes_GapMaxCoverage {c s : ℝ} {p : SetSystem × ℕ} :
    p ∈ (GapMaxCoverage c s).yes ↔
      c ≤ (setSystemOptCoverage p.1 p.2 : ℝ) / #p.1.ground.toFinset ∧ IsNormMaxCoverage p := by
  simp [GapMaxCoverage]

theorem mem_no_GapMaxCoverage {c s : ℝ} {p : SetSystem × ℕ} :
    p ∈ (GapMaxCoverage c s).no ↔
      ((setSystemOptCoverage p.1 p.2 : ℝ) / #p.1.ground.toFinset ≤ s ∧ s < c) ∧
        IsNormMaxCoverage p := by
  simp [GapMaxCoverage]

/-- Unweighted Set Cover is NP-hard (immediate from `GapSetCover_npHard` at ratio `2`). -/
theorem SetCover_npHard : NPHard encSetCover SetCover := by
  refine (GapSetCover_npHard (c := 2) (by norm_num)).npHard_of_subset ?_ ?_
  · intro ⟨S, k⟩ hyes
    rw [GapSetCover, mem_yes_GapSetCoverFn] at hyes
    exact mem_SetCover_iff_optCoverSize.mpr hyes
  · rw [Set.disjoint_left]
    intro ⟨S, k⟩ hcov hno
    rw [GapSetCover, mem_no_GapSetCoverFn] at hno
    rw [mem_SetCover_iff_optCoverSize] at hcov
    have hle : (S.optCoverSize : ℝ) ≤ k := Nat.cast_le.mpr hcov.2
    linarith [hno.2.1, hno.2.2]

end MaxCoverageDefs

section AnalyticHelpers

/-- Elementary lower bound `(1 - 1 / r) ^ r ≥ exp(-1) - 1 / (r - 1)` for `r ≥ 3`. -/
theorem exp_neg_one_sub_le_one_sub_inv_pow {r : ℕ} (hr : 3 ≤ r) :
    Real.exp (-1) - 1 / ((r : ℝ) - 1) ≤ (1 - 1 / (r : ℝ)) ^ r := by
  have hr_pos : (0 : ℝ) < r := by positivity
  have hrm1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (3 : ℝ) ≤ r := Nat.cast_le.mpr hr
    linarith
  have hbase_pos : (0 : ℝ) < 1 - 1 / (r : ℝ) := by
    rw [sub_pos, div_lt_one hr_pos]
    have : (3 : ℝ) ≤ r := Nat.cast_le.mpr hr
    linarith
  have hinv_eq : (1 - 1 / (r : ℝ))⁻¹ = (r : ℝ) / ((r : ℝ) - 1) := by
    field_simp
  have hlog_inv : Real.log ((r : ℝ) / ((r : ℝ) - 1)) ≤ 1 / ((r : ℝ) - 1) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hr_pos hrm1_pos)
    have hsub : (r : ℝ) / ((r : ℝ) - 1) - 1 = 1 / ((r : ℝ) - 1) := by
      field_simp; ring
    linarith
  have hlog_base : -(1 / ((r : ℝ) - 1)) ≤ Real.log (1 - 1 / (r : ℝ)) := by
    have h1 : Real.log (1 - 1 / (r : ℝ)) = -Real.log ((1 - 1 / (r : ℝ))⁻¹) := by
      rw [Real.log_inv, neg_neg]
    rw [h1, hinv_eq]
    linarith
  have hmul : -1 - 1 / ((r : ℝ) - 1) ≤ (r : ℝ) * Real.log (1 - 1 / (r : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hlog_base hr_pos.le
    have heq : (r : ℝ) * -(1 / ((r : ℝ) - 1)) = -1 - 1 / ((r : ℝ) - 1) := by
      field_simp; ring
    linarith
  have hexp1 : Real.exp (-1) * Real.exp (-(1 / ((r : ℝ) - 1))) ≤ (1 - 1 / (r : ℝ)) ^ r := by
    rw [← Real.exp_add]
    have hpow : (1 - 1 / (r : ℝ)) ^ r = Real.exp ((r : ℝ) * Real.log (1 - 1 / (r : ℝ))) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbase_pos, mul_comm]
    rw [hpow]
    exact Real.exp_le_exp.mpr (by linarith)
  have hexp2 : 1 - 1 / ((r : ℝ) - 1) ≤ Real.exp (-(1 / ((r : ℝ) - 1))) := by
    have h := Real.add_one_le_exp (-(1 / ((r : ℝ) - 1)))
    linarith
  have hexp_le1 : Real.exp (-1) ≤ 1 := by simp
  have hprod : Real.exp (-1) * (1 - 1 / ((r : ℝ) - 1)) ≤ (1 - 1 / (r : ℝ)) ^ r :=
    (mul_le_mul_of_nonneg_left hexp2 (Real.exp_pos _).le).trans hexp1
  have hfinal : Real.exp (-1) - 1 / ((r : ℝ) - 1) ≤ Real.exp (-1) * (1 - 1 / ((r : ℝ) - 1)) := by
    have hdiv_nonneg : 0 ≤ 1 / ((r : ℝ) - 1) := by positivity
    nlinarith
  exact hfinal.trans hprod

/-- Jensen's inequality for `s ↦ q ^ s` with `0 < q`: average of `q ^ (s i)` over a nonempty
finite set `t` is at least `q ^ (average of s i)`. -/
theorem rpow_avg_le_avg_pow {ι : Type*} (t : Finset ι) (ht : t.Nonempty)
    {q : ℝ} (hq0 : 0 < q) (s : ι → ℕ) :
    q ^ ((∑ i ∈ t, (s i : ℝ)) / (#t : ℝ)) ≤ (∑ i ∈ t, q ^ (s i)) / (#t : ℝ) := by
  have ht_pos : (0 : ℝ) < #t := Nat.cast_pos.mpr ht.card_pos
  have hconv := convexOn_exp.map_sum_le (t := t) (w := fun _ ↦ (1 : ℝ) / #t)
    (p := fun i ↦ (s i : ℝ) * Real.log q)
    (fun _ _ ↦ by positivity)
    (by simp [ht_pos.ne'])
    (fun _ _ ↦ Set.mem_univ _)
  have hlhs : Real.exp (∑ i ∈ t, ((1 : ℝ) / #t) • ((s i : ℝ) * Real.log q)) =
      q ^ ((∑ i ∈ t, (s i : ℝ)) / (#t : ℝ)) := by
    rw [Real.rpow_def_of_pos hq0]
    congr 1
    simp only [smul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hrhs : ∑ i ∈ t, ((1 : ℝ) / #t) • Real.exp ((s i : ℝ) * Real.log q) =
      (∑ i ∈ t, q ^ (s i)) / (#t : ℝ) := by
    simp only [smul_eq_mul]
    rw [← Finset.mul_sum, one_div, inv_mul_eq_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq0, mul_comm]
  rw [← hlhs, ← hrhs]
  exact hconv

end AnalyticHelpers

section HypergridConstruction

/-- All `r`-tuples (as lists of length `r`) of entries from `l`. -/
def tupleLists : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | r + 1, l => l.flatMap fun a ↦ (tupleLists r l).map (a :: ·)

theorem mem_tupleLists_iff :
    ∀ {r : ℕ} {l ts : List ℕ}, ts ∈ tupleLists r l ↔ ts.length = r ∧ ∀ a ∈ ts, a ∈ l
  | 0, l, ts => by
    simp only [tupleLists, List.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h, fun _ ha ↦ by simp [h] at ha⟩, fun ⟨h, _⟩ ↦ h⟩
  | r + 1, l, ts => by
    simp only [tupleLists, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨a, ha, rest, hrest, rfl⟩
      obtain ⟨hlen, hmem⟩ := mem_tupleLists_iff.mp hrest
      refine ⟨by simp [hlen], fun b hb ↦ ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact ha
      · exact hmem b hb'
    · rintro ⟨hlen, hmem⟩
      cases ts with
      | nil => simp at hlen
      | cons a rest =>
        refine ⟨a, hmem a (List.mem_cons_self ..), rest,
          mem_tupleLists_iff.mpr ⟨Nat.succ.inj hlen,
            fun b hb ↦ hmem b (List.mem_cons_of_mem _ hb)⟩, rfl⟩

theorem nodup_tupleLists : ∀ (r : ℕ) {l : List ℕ}, l.Nodup → (tupleLists r l).Nodup
  | 0, _, _ => List.nodup_singleton []
  | r + 1, l, hl => by
    rw [tupleLists, List.nodup_flatMap]
    refine ⟨fun a _ ↦ (nodup_tupleLists r hl).map (fun _ _ h ↦ (List.cons.inj h).2), ?_⟩
    refine hl.imp fun {a b} hab ↦ List.disjoint_left.mpr fun x hx hy ↦ ?_
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨_, _, heq⟩
    exact hab (List.cons.inj heq).1.symm

/-- Fixed-arity pairing encoding of the first `r` entries of a list of naturals. -/
def encodeTupleFixed : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | r + 1, ts => Nat.pair (ts.headD 0) (encodeTupleFixed r ts.tail)

theorem encodeTupleFixed_inj :
    ∀ {r : ℕ} {ts₁ ts₂ : List ℕ}, ts₁.length = r → ts₂.length = r →
      encodeTupleFixed r ts₁ = encodeTupleFixed r ts₂ → ts₁ = ts₂
  | 0, ts₁, ts₂, h1, h2, _ => by
    rw [List.length_eq_zero_iff.mp h1, List.length_eq_zero_iff.mp h2]
  | r + 1, ts₁, ts₂, h1, h2, heq => by
    cases ts₁ with
    | nil => simp at h1
    | cons a₁ rest₁ =>
      cases ts₂ with
      | nil => simp at h2
      | cons a₂ rest₂ =>
        simp only [encodeTupleFixed, List.headD_cons, List.tail_cons, Nat.pair_eq_pair] at heq
        have hrest := encodeTupleFixed_inj (Nat.succ.inj h1) (Nat.succ.inj h2) heq.2
        rw [heq.1, hrest]

private lemma isPolyTime_tupleLists (r : ℕ) :
    ComputableInPolyTime (tupleLists r) (encList encUnary) (encList (encList encUnary)) := by
  induction r with
  | zero => exact .const [[]]
  | succ r ih =>
    change ComputableInPolyTime
      (fun l : List ℕ ↦ l.flatMap fun a ↦ (tupleLists r l).map (a :: ·)) _ _
    refine ComputableInPolyTime.flatMapWithInput .id' ?_
    exact ComputableInPolyTime.mapWithInput (f := fun p rest ↦ p.2 :: rest)
      (ih.comp (.fst _ _))
      ((ComputableInPolyTime.cons encUnary).comp
        (((ComputableInPolyTime.snd _ _).comp (.fst _ _)).prod (.snd _ _)))

private lemma isPolyTime_encodeTupleFixed (r : ℕ) :
    ComputableInPolyTime (encodeTupleFixed r) (encList encUnary) encNat := by
  induction r with
  | zero => exact .const 0
  | succ r ih =>
    change ComputableInPolyTime
      (fun ts : List ℕ ↦ Nat.pair (ts.headD 0) (encodeTupleFixed r ts.tail)) _ _
    exact ComputableInPolyTime.binary_pair'
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.headD (encA := encUnary) 0))
      (ih.comp (ComputableInPolyTime.listTail encUnary))

/-! ### Active vertices and incident edges of a Label Cover graph -/

/-- Active left vertices of a Label Cover instance (vertices with at least one outgoing edge). -/
def activeLeft {β γ : Type} (g : Cslib.PCP.Encoded.Graph (β → γ)) : List ℕ :=
  (List.range g.vertices).filter fun u ↦ g.edges.any fun e ↦ e.src == u

/-- Active right vertices of a Label Cover instance (vertices with at least one incoming edge). -/
def activeRight {β γ : Type} (g : Cslib.PCP.Encoded.Graph (β → γ)) : List ℕ :=
  (List.range g.vertices).filter fun v ↦ g.edges.any fun e ↦ e.dst == v

/-- List of edge indices incident to right vertex `v`. -/
def incEdgeIdxs {β γ : Type} (fallback : γ) (g : Cslib.PCP.Encoded.Graph (β → γ))
    (v : ℕ) : List ℕ :=
  (List.range g.edges.length).filter fun idx ↦
    (g.edges.getD idx ⟨0, 0, fun _ ↦ fallback⟩).dst == v

theorem mem_activeLeft_iff {β γ : Type} {g : Cslib.PCP.Encoded.Graph (β → γ)}
    (hwf : g.WellFormed) {u : ℕ} :
    u ∈ activeLeft g ↔ ∃ e ∈ g.edges, e.src = u := by
  simp only [activeLeft, List.mem_filter, List.mem_range, List.any_eq_true, beq_iff_eq]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨e, he, hsu⟩ ↦ ⟨hsu ▸ (hwf e he).1, e, he, hsu⟩⟩

theorem mem_activeRight_iff {β γ : Type} {g : Cslib.PCP.Encoded.Graph (β → γ)}
    (hwf : g.WellFormed) {v : ℕ} :
    v ∈ activeRight g ↔ ∃ e ∈ g.edges, e.dst = v := by
  simp only [activeRight, List.mem_filter, List.mem_range, List.any_eq_true, beq_iff_eq]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨e, he, hdv⟩ ↦ ⟨hdv ▸ (hwf e he).2, e, he, hdv⟩⟩

theorem nodup_activeLeft {β γ : Type} (g : Cslib.PCP.Encoded.Graph (β → γ)) :
    (activeLeft g).Nodup :=
  List.nodup_range.filter _

theorem nodup_activeRight {β γ : Type} (g : Cslib.PCP.Encoded.Graph (β → γ)) :
    (activeRight g).Nodup :=
  List.nodup_range.filter _

theorem nodup_incEdgeIdxs {β γ : Type} (fallback : γ)
    (g : Cslib.PCP.Encoded.Graph (β → γ)) (v : ℕ) :
    (incEdgeIdxs fallback g v).Nodup :=
  List.nodup_range.filter _

theorem mem_incEdgeIdxs_iff {β γ : Type} (fallback : γ)
    (g : Cslib.PCP.Encoded.Graph (β → γ)) (v idx : ℕ) :
    idx ∈ incEdgeIdxs fallback g v ↔
      ∃ h : idx < g.edges.length, (g.edges[idx]'h).dst = v := by
  simp only [incEdgeIdxs, List.mem_filter, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨hlt, hdst⟩
    refine ⟨hlt, ?_⟩
    simpa [List.getD_eq_getElem?_getD, hlt] using hdst
  · rintro ⟨hlt, hdst⟩
    exact ⟨hlt, by simpa [List.getD_eq_getElem?_getD, hlt] using hdst⟩

/-! ### Feige's $r$-hyperedge hypergrid `SetSystem` -/

private def coversTuple {β γ : Type} (r : ℕ) (fallback : γ)
    (g : Cslib.PCP.Encoded.Graph (β → γ)) (u : ℕ) (a : β) (x : γ → Fin r)
    (ts : List ℕ) : Bool :=
  (List.finRange r).any fun j ↦
    let d := g.edges.getD (ts.getD j.1 0) ⟨0, 0, fun _ ↦ fallback⟩
    d.src == u && decide (x (d.constraint a) = j)

/-- Ground universe of Feige's $r$-hyperedge hypergrid set system. -/
@[expose] def feigeGround {β γ : Type} (r : ℕ) (fallback : γ) (gridLen : ℕ)
    (g : Cslib.PCP.Encoded.Graph (β → γ)) : List ℕ :=
  (activeRight g).flatMap fun v ↦
    (tupleLists r (incEdgeIdxs fallback g v)).flatMap fun ts ↦
      (List.range gridLen).map fun xi ↦
        Nat.pair (Nat.pair v (encodeTupleFixed r ts)) xi

/-- Candidate set associated to left vertex `u` and left label `a` in Feige's reduction. -/
def feigeSetFor {β γ : Type} (r : ℕ) (fallback : γ)
    (xs : List (γ → Fin r)) (g : Cslib.PCP.Encoded.Graph (β → γ)) (u : ℕ) (a : β) : List ℕ :=
  (activeRight g).flatMap fun v ↦
    (tupleLists r (incEdgeIdxs fallback g v)).flatMap fun ts ↦
      (xs.zipIdx.filter fun p ↦ coversTuple r fallback g u a p.1 ts).map fun p ↦
        Nat.pair (Nat.pair v (encodeTupleFixed r ts)) p.2

/-- Candidate set family of Feige's $r$-hyperedge hypergrid set system. -/
@[expose] def feigeSets {β γ : Type} (r : ℕ) (fallback : γ)
    (bs : List β) (xs : List (γ → Fin r)) (g : Cslib.PCP.Encoded.Graph (β → γ)) :
    List (List ℕ) :=
  (activeLeft g).flatMap fun u ↦ bs.map fun a ↦ feigeSetFor r fallback xs g u a

/-- Feige's $r$-hyperedge hypergrid reduction from bi-regular Label Cover to Maximum Coverage. -/
@[expose] def feigeReduction {β γ : Type} (r : ℕ) (fallback : γ)
    (bs : List β) (xs : List (γ → Fin r)) (g : Cslib.PCP.Encoded.Graph (β → γ)) :
    SetSystem × ℕ :=
  (⟨feigeGround r fallback xs.length g, feigeSets r fallback bs xs g⟩, (activeLeft g).length)

/-! ### Polynomial-time certificates for `feigeReduction` -/

private lemma isPolyTime_activeLeft {β γ : Type} (encC : (β → γ) ↪ List Bool) :
    ComputableInPolyTime (activeLeft (β := β) (γ := γ))
      (Graph.encoding encC) (encList encUnary) := by
  unfold activeLeft
  refine ComputableInPolyTime.filterWithInput
    (ComputableInPolyTime.unary_range' (Graph.isPolyTime_vertices .id')) ?_
  refine ComputableInPolyTime.anyWithInput (Graph.isPolyTime_edges (.fst _ _)) ?_
  exact ComputableInPolyTime.unary_beq' (Edge.isPolyTime_src (.snd _ _))
    ((ComputableInPolyTime.snd _ _).comp (.fst _ _))

private lemma isPolyTime_activeRight {β γ : Type} (encC : (β → γ) ↪ List Bool) :
    ComputableInPolyTime (activeRight (β := β) (γ := γ))
      (Graph.encoding encC) (encList encUnary) := by
  unfold activeRight
  refine ComputableInPolyTime.filterWithInput
    (ComputableInPolyTime.unary_range' (Graph.isPolyTime_vertices .id')) ?_
  refine ComputableInPolyTime.anyWithInput (Graph.isPolyTime_edges (.fst _ _)) ?_
  exact ComputableInPolyTime.unary_beq' (Edge.isPolyTime_dst (.snd _ _))
    ((ComputableInPolyTime.snd _ _).comp (.fst _ _))

private lemma isPolyTime_incEdgeIdxs {β γ : Type} (encC : (β → γ) ↪ List Bool) (fallback : γ) :
    ComputableInPolyTime (fun p : Cslib.PCP.Encoded.Graph (β → γ) × ℕ ↦
        incEdgeIdxs fallback p.1 p.2)
      (encPair (Graph.encoding encC) encUnary) (encList encUnary) := by
  unfold incEdgeIdxs
  refine ComputableInPolyTime.filterWithInput
    (ComputableInPolyTime.unary_range'
      ((ComputableInPolyTime.length_list (Edge.encoding encC)).comp
        (Graph.isPolyTime_edges (.fst _ _)))) ?_
  have hedge : ComputableInPolyTime
      (fun q : (Cslib.PCP.Encoded.Graph (β → γ) × ℕ) × ℕ ↦
        q.1.1.edges.getD q.2 ⟨0, 0, fun _ ↦ fallback⟩)
      (encPair (encPair (Graph.encoding encC) encUnary) encUnary) (Edge.encoding encC) :=
    ComputableInPolyTime.listGetDWithInput
      (Graph.isPolyTime_edges ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
      (.snd _ _) ⟨0, 0, fun _ ↦ fallback⟩
  exact ComputableInPolyTime.unary_beq' (Edge.isPolyTime_dst hedge)
    ((ComputableInPolyTime.snd _ _).comp (.fst _ _))

private lemma isPolyTime_feigeGround {β γ : Type} (encC : (β → γ) ↪ List Bool)
    (r : ℕ) (fallback : γ) (gridLen : ℕ) :
    ComputableInPolyTime (feigeGround (β := β) r fallback gridLen)
      (Graph.encoding encC) (encList encNat) := by
  unfold feigeGround
  refine ComputableInPolyTime.flatMapWithInput (isPolyTime_activeRight encC) ?_
  refine ComputableInPolyTime.flatMapWithInput
    ((isPolyTime_tupleLists r).comp (isPolyTime_incEdgeIdxs encC fallback)) ?_
  refine ComputableInPolyTime.mapWithInput
    (.const (encOut := encList encNat) (List.range gridLen)) ?_
  exact ComputableInPolyTime.binary_pair'
    (ComputableInPolyTime.binary_pair'
      (ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))))
      ((isPolyTime_encodeTupleFixed r).comp ((ComputableInPolyTime.snd _ _).comp (.fst _ _))))
    (.snd _ _)

private lemma isPolyTime_coversTuple {β γ : Type} [Finite β] [Finite γ]
    (encC : (β → γ) ↪ List Bool) (r : ℕ) (fallback : γ) (a : β) (x : γ → Fin r) :
    ComputableInPolyTime
      (fun q : ((Cslib.PCP.Encoded.Graph (β → γ) × ℕ) × ℕ) × List ℕ ↦
        coversTuple r fallback q.1.1.1 q.1.1.2 a x q.2)
      (encPair (encPair (encPair (Graph.encoding encC) encUnary) encUnary) (encList encUnary))
      encBool := by
  unfold coversTuple
  refine ComputableInPolyTime.anyConst (List.finRange r) fun j _ ↦ ?_
  have hidx : ComputableInPolyTime
      (fun q : ((Cslib.PCP.Encoded.Graph (β → γ) × ℕ) × ℕ) × List ℕ ↦ q.2.getD j.1 0)
      (encPair (encPair (encPair (Graph.encoding encC) encUnary) encUnary) (encList encUnary))
      encUnary :=
    ComputableInPolyTime.listGetDWithInput (.snd _ _) (.const j.1) 0
  have hg : ComputableInPolyTime
      (fun q : ((Cslib.PCP.Encoded.Graph (β → γ) × ℕ) × ℕ) × List ℕ ↦ q.1.1.1)
      (encPair (encPair (encPair (Graph.encoding encC) encUnary) encUnary) (encList encUnary))
      (Graph.encoding encC) :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
  have hu : ComputableInPolyTime
      (fun q : ((Cslib.PCP.Encoded.Graph (β → γ) × ℕ) × ℕ) × List ℕ ↦ q.1.1.2)
      (encPair (encPair (encPair (Graph.encoding encC) encUnary) encUnary) (encList encUnary))
      encUnary :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
  have hedge : ComputableInPolyTime
      (fun q : ((Cslib.PCP.Encoded.Graph (β → γ) × ℕ) × ℕ) × List ℕ ↦
        q.1.1.1.edges.getD (q.2.getD j.1 0) ⟨0, 0, fun _ ↦ fallback⟩)
      (encPair (encPair (encPair (Graph.encoding encC) encUnary) encUnary) (encList encUnary))
      (Edge.encoding encC) :=
    ComputableInPolyTime.listGetDWithInput (Graph.isPolyTime_edges hg) hidx
      ⟨0, 0, fun _ ↦ fallback⟩
  have hchk : ComputableInPolyTime (fun c : β → γ ↦ decide (x (c a) = j)) encC encBool :=
    .of_finite _
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.unary_beq' (Edge.isPolyTime_src hedge) hu)
    (hchk.comp (Edge.isPolyTime_constraint hedge))

private lemma isPolyTime_feigeSetFor {β γ : Type} [Finite β] [Finite γ]
    (encC : (β → γ) ↪ List Bool) (r : ℕ) (fallback : γ) (xs : List (γ → Fin r)) (a : β) :
    ComputableInPolyTime
      (fun p : Cslib.PCP.Encoded.Graph (β → γ) × ℕ ↦ feigeSetFor r fallback xs p.1 p.2 a)
      (encPair (Graph.encoding encC) encUnary) (encList encNat) := by
  unfold feigeSetFor
  refine ComputableInPolyTime.flatMapWithInput
    ((isPolyTime_activeRight encC).comp (.fst _ _)) ?_
  refine ComputableInPolyTime.flatMapWithInput
    ((isPolyTime_tupleLists r).comp
      ((isPolyTime_incEdgeIdxs encC fallback).comp
        (((ComputableInPolyTime.fst _ _).comp (.fst _ _)).prod (.snd _ _)))) ?_
  refine ComputableInPolyTime.mapFilterConst xs.zipIdx
    (fun p _ ↦ isPolyTime_coversTuple encC r fallback a p.1)
    (fun p _ ↦ ComputableInPolyTime.binary_pair'
      (ComputableInPolyTime.binary_pair'
        (ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.snd _ _).comp (.fst _ _)))
        ((isPolyTime_encodeTupleFixed r).comp (.snd _ _)))
      (.const p.2))

/-- Feige's reduction is computable in polynomial time for every fixed finite label alphabets
`β, γ` and fixed hyperedge arity `r`. -/
theorem isPolyTime_feigeReduction {β γ : Type} [Finite β] [Finite γ]
    (encC : (β → γ) ↪ List Bool) (r : ℕ) (fallback : γ) (bs : List β) (xs : List (γ → Fin r)) :
    ComputableInPolyTime (feigeReduction r fallback bs xs) (Graph.encoding encC) encSetCover := by
  unfold feigeReduction feigeSets
  have hsets : ComputableInPolyTime (feigeSets r fallback bs xs)
      (Graph.encoding encC) encNatSetList :=
    ComputableInPolyTime.flatMapWithInput (isPolyTime_activeLeft encC)
      (ComputableInPolyTime.mapConst bs fun a _ ↦ isPolyTime_feigeSetFor encC r fallback xs a)
  exact (computableInPolyTime_setSystemMk
    (isPolyTime_feigeGround encC r fallback xs.length) hsets).prod
    (ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encUnary).comp (isPolyTime_activeLeft encC)))

/-! ### Exact structural & combinatorial characterization of `feigeReduction` -/

theorem nodup_feigeGround {β γ : Type} (r : ℕ) (fallback : γ) (gridLen : ℕ)
    (g : Cslib.PCP.Encoded.Graph (β → γ)) :
    (feigeGround r fallback gridLen g).Nodup := by
  unfold feigeGround
  rw [List.nodup_flatMap]
  refine ⟨fun v _ ↦ ?_, (nodup_activeRight g).imp fun {v₁ v₂} hne z hz₁ hz₂ ↦ ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun ts _ ↦ List.nodup_range.map (fun _ _ h ↦ (Nat.pair_eq_pair.mp h).2),
      (nodup_tupleLists r (nodup_incEdgeIdxs fallback g v)).imp_of_mem
        fun {ts₁ ts₂} h1 h2 hne z hz₁ hz₂ ↦ ?_⟩
    rcases List.mem_map.mp hz₁ with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hz₂ with ⟨_, _, heq⟩
    have hp := (Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp heq).1).2
    have hlen1 := (mem_tupleLists_iff.mp h1).1
    have hlen2 := (mem_tupleLists_iff.mp h2).1
    exact hne (encodeTupleFixed_inj hlen1 hlen2 hp.symm)
  · rcases List.mem_flatMap.mp hz₁ with ⟨_, _, h1⟩
    rcases List.mem_flatMap.mp hz₂ with ⟨_, _, h2⟩
    rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩
    rcases List.mem_map.mp h2 with ⟨_, _, heq⟩
    exact hne (Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp heq).1).1.symm

/-- Mathematical set of `r`-hyperedges `(v, t)` of a Label Cover graph `g`: `v` is an active right
vertex and `t : Fin r → Fin g.edges.length` selects `r` edges with destination `v`. -/
def hyperedgeFinset {β γ : Type} (g : Cslib.PCP.Encoded.Graph (β → γ)) (r : ℕ) :
    Finset (Σ _v : ℕ, Fin r → Fin g.edges.length) :=
  (activeRight g).toFinset.sigma fun v ↦
    Fintype.piFinset fun _ : Fin r ↦
      Finset.univ.filter fun idx : Fin g.edges.length ↦ (g.edges[idx]).dst = v

theorem hyperedgeFinset_eq_sigma {β γ : Type} (g : Cslib.PCP.Encoded.Graph (β → γ)) (r : ℕ) :
    hyperedgeFinset g r = (activeRight g).toFinset.sigma fun v ↦
      Fintype.piFinset fun _ : Fin r ↦
        Finset.univ.filter fun idx : Fin g.edges.length ↦ (g.edges[idx]).dst = v := by
  ext h
  simp [hyperedgeFinset]

theorem mem_hyperedgeFinset_iff {β γ : Type} {g : Cslib.PCP.Encoded.Graph (β → γ)} {r : ℕ}
    {h : Σ _v : ℕ, Fin r → Fin g.edges.length} :
    h ∈ hyperedgeFinset g r ↔
      h.1 ∈ activeRight g ∧ ∀ j : Fin r, (g.edges[h.2 j]).dst = h.1 := by
  simp [hyperedgeFinset]

theorem encodeTuple_ofFn_mem_tupleLists {β γ : Type} (fallback : γ)
    {g : Cslib.PCP.Encoded.Graph (β → γ)} {r : ℕ} {v : ℕ} {t : Fin r → Fin g.edges.length}
    (ht : ∀ j : Fin r, (g.edges[t j]).dst = v) :
    (List.ofFn fun j : Fin r ↦ (t j).1) ∈ tupleLists r (incEdgeIdxs fallback g v) := by
  rw [mem_tupleLists_iff]
  refine ⟨List.length_ofFn, fun a ha ↦ ?_⟩
  rcases List.mem_ofFn.mp ha with ⟨j, rfl⟩
  exact (mem_incEdgeIdxs_iff fallback g v (t j).1).mpr ⟨(t j).isLt, ht j⟩

theorem exists_ofFn_of_mem_tupleLists {β γ : Type} (fallback : γ)
    {g : Cslib.PCP.Encoded.Graph (β → γ)} {r : ℕ} {v : ℕ} {ts : List ℕ}
    (hts : ts ∈ tupleLists r (incEdgeIdxs fallback g v)) :
    ∃ t : Fin r → Fin g.edges.length,
      (∀ j : Fin r, (g.edges[t j]).dst = v) ∧ (List.ofFn fun j ↦ (t j).1) = ts := by
  obtain ⟨hlen, hmem⟩ := mem_tupleLists_iff.mp hts
  have hlt : ∀ j : Fin r, ts[j.1]'(by omega) < g.edges.length := fun j ↦
    ((mem_incEdgeIdxs_iff fallback g v _).mp (hmem _ (List.getElem_mem (by omega)))).1
  refine ⟨fun j ↦ ⟨ts[j.1]'(by omega), hlt j⟩, fun j ↦ ?_, ?_⟩
  · exact ((mem_incEdgeIdxs_iff fallback g v _).mp (hmem _ (List.getElem_mem (by omega)))).2
  · refine List.ext_getElem (by simp [hlen]) fun i hi _ ↦ ?_
    simp

/-- Feige's reduction produces normalized Maximum Coverage instances from bi-regular Label Cover. -/
theorem isNorm_feigeReduction {β γ : Type}
    [Nonempty β] {r : ℕ} (hr : 1 ≤ r) (fallback : γ)
    {bs : List β} (hbs : ∀ a, a ∈ bs) {xs : List (γ → Fin r)} (hxs : ∀ x, x ∈ xs)
    {g : Cslib.PCP.Encoded.Graph (β → γ)} (hbi : IsBiRegularLabelCover g) :
    IsNormMaxCoverage (feigeReduction r fallback bs xs g) := by
  obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil g.edges hbi.edges_nonempty
  obtain ⟨idx₀, hidx₀_lt, hidx₀_eq⟩ := List.mem_iff_getElem.mp he₀
  have hv₀ : e₀.dst ∈ activeRight g :=
    (mem_activeRight_iff hbi.wellFormed).mpr ⟨e₀, he₀, rfl⟩
  have hu₀ : e₀.src ∈ activeLeft g :=
    (mem_activeLeft_iff hbi.wellFormed).mpr ⟨e₀, he₀, rfl⟩
  have hinc₀ : idx₀ ∈ incEdgeIdxs fallback g e₀.dst :=
    (mem_incEdgeIdxs_iff fallback g e₀.dst idx₀).mpr ⟨hidx₀_lt, hidx₀_eq ▸ rfl⟩
  have hts₀ : List.replicate r idx₀ ∈ tupleLists r (incEdgeIdxs fallback g e₀.dst) :=
    mem_tupleLists_iff.mpr ⟨List.length_replicate, fun a ha ↦ (List.eq_of_mem_replicate ha) ▸ hinc₀⟩
  have hxs_pos : 0 < xs.length := by
    have : Nonempty (γ → Fin r) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
    exact List.length_pos_of_mem (hxs (Classical.arbitrary _))
  have hbs_pos : 1 ≤ bs.length := List.length_pos_of_mem (hbs (Classical.arbitrary _))
  refine ⟨nodup_feigeGround r fallback xs.length g, ?_, List.length_pos_of_mem hu₀, ?_⟩
  · intro hempty
    have hmem : Nat.pair (Nat.pair e₀.dst (encodeTupleFixed r (List.replicate r idx₀))) 0 ∈
        feigeGround r fallback xs.length g := by
      unfold feigeGround
      exact List.mem_flatMap.mpr ⟨e₀.dst, hv₀, List.mem_flatMap.mpr
        ⟨List.replicate r idx₀, hts₀, List.mem_map.mpr ⟨0, List.mem_range.mpr hxs_pos, rfl⟩⟩⟩
    dsimp only [feigeReduction] at hempty
    rw [hempty] at hmem
    simp at hmem
  · dsimp only [feigeReduction, feigeSets]
    rw [List.length_flatMap]
    simp only [List.length_map, List.map_const', List.sum_replicate, smul_eq_mul]
    exact Nat.le_mul_of_pos_right _ hbs_pos

/-- Number of candidate sets emitted by `feigeReduction`. -/
theorem length_feigeReduction_sets {β γ : Type} (r : ℕ) (fallback : γ)
    (bs : List β) (xs : List (γ → Fin r)) (g : Cslib.PCP.Encoded.Graph (β → γ)) :
    (feigeReduction r fallback bs xs g).1.sets.length = (activeLeft g).length * bs.length := by
  simp only [feigeReduction, feigeSets, List.length_flatMap, List.length_map, List.map_const',
    List.sum_replicate, smul_eq_mul]

/-- Ground-element membership characterization for `feigeReduction`. -/
theorem mem_feigeReduction_ground_iff {β γ : Type} {r : ℕ} (fallback : γ)
    {bs : List β} {xs : List (γ → Fin r)} {g : Cslib.PCP.Encoded.Graph (β → γ)} {z : ℕ} :
    z ∈ (feigeReduction r fallback bs xs g).1.ground ↔
      ∃ v ∈ activeRight g, ∃ ts ∈ tupleLists r (incEdgeIdxs fallback g v),
        ∃ xi < xs.length, Nat.pair (Nat.pair v (encodeTupleFixed r ts)) xi = z := by
  simp only [feigeReduction, feigeGround, List.mem_flatMap, List.mem_map, List.mem_range]

/-- Exact cardinality of the ground universe `(feigeGround ...).toFinset`. -/
theorem card_feigeGround_eq {β γ : Type} [Fintype γ] [DecidableEq γ]
    {r : ℕ} (fallback : γ) {xs : List (γ → Fin r)}
    (hxs_nodup : xs.Nodup) (hxs_all : ∀ x, x ∈ xs)
    (g : Cslib.PCP.Encoded.Graph (β → γ)) :
    #(feigeGround r fallback xs.length g).toFinset =
      #(hyperedgeFinset g r) * Fintype.card (γ → Fin r) := by
  classical
  have hxs_len : xs.length = Fintype.card (γ → Fin r) := by
    rw [← List.toFinset_card_of_nodup hxs_nodup, ← Finset.card_univ]
    congr 1; ext x; simp [hxs_all x]
  rw [← hxs_len]
  have hprod : #(hyperedgeFinset g r) * xs.length =
      #(hyperedgeFinset g r ×ˢ (Finset.univ : Finset (Fin xs.length))) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  rw [hprod]
  symm
  let F : (Σ _v : ℕ, Fin r → Fin g.edges.length) × Fin xs.length → ℕ := fun p ↦
    Nat.pair (Nat.pair p.1.1 (encodeTupleFixed r (List.ofFn fun j ↦ (p.1.2 j).1))) p.2.1
  refine Finset.card_bij (fun p _ ↦ F p) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_)
    (fun z hz ↦ ?_)
  · rcases Finset.mem_product.mp hp with ⟨hh, _⟩
    obtain ⟨hv, ht⟩ := mem_hyperedgeFinset_iff.mp hh
    rw [List.mem_toFinset]
    unfold feigeGround
    exact List.mem_flatMap.mpr ⟨p.1.1, hv, List.mem_flatMap.mpr
      ⟨List.ofFn fun j ↦ (p.1.2 j).1, encodeTuple_ofFn_mem_tupleLists fallback ht,
        List.mem_map.mpr ⟨p.2.1, List.mem_range.mpr p.2.isLt, rfl⟩⟩⟩
  · have hpair := Nat.pair_eq_pair.mp heq
    have hpair1 := Nat.pair_eq_pair.mp hpair.1
    have hts := encodeTupleFixed_inj List.length_ofFn List.length_ofFn hpair1.2
    have ht : p₁.1.2 = p₂.1.2 := funext fun j ↦ Fin.ext (by
      have hget := congrArg (fun l : List ℕ ↦ l[j.1]?) hts
      simpa using hget)
    exact Prod.ext (Sigma.ext hpair1.1 (heq_of_eq ht)) (Fin.ext hpair.2)
  · rw [List.mem_toFinset] at hz
    unfold feigeGround at hz
    rcases List.mem_flatMap.mp hz with ⟨v, hv, hz1⟩
    rcases List.mem_flatMap.mp hz1 with ⟨ts, hts, hz2⟩
    rcases List.mem_map.mp hz2 with ⟨xi, hxi, rfl⟩
    have hxilt : xi < xs.length := List.mem_range.mp hxi
    obtain ⟨t, ht, hofFn⟩ := exists_ofFn_of_mem_tupleLists fallback hts
    refine ⟨(⟨v, t⟩, ⟨xi, hxilt⟩), Finset.mem_product.mpr
      ⟨mem_hyperedgeFinset_iff.mpr ⟨hv, ht⟩, Finset.mem_univ _⟩, ?_⟩
    dsimp only [F]
    rw [hofFn]

/-- Membership characterization for a ground element `(h, xi)` in `feigeSetFor`. -/
theorem mem_feigeSetFor_iff {β γ : Type} {r : ℕ} (fallback : γ)
    {xs : List (γ → Fin r)} {g : Cslib.PCP.Encoded.Graph (β → γ)}
    {h : Σ _v : ℕ, Fin r → Fin g.edges.length} (hh : h ∈ hyperedgeFinset g r)
    {xi : ℕ} (hxi : xi < xs.length) (u : ℕ) (a : β) :
    Nat.pair (Nat.pair h.1 (encodeTupleFixed r (List.ofFn fun j ↦ (h.2 j).1))) xi ∈
        feigeSetFor r fallback xs g u a ↔
      ∃ j : Fin r, (g.edges[h.2 j]).src = u ∧
        (xs[xi]'hxi) ((g.edges[h.2 j]).constraint a) = j := by
  obtain ⟨hv, ht⟩ := mem_hyperedgeFinset_iff.mp hh
  unfold feigeSetFor
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨v', _, ts', hts', ⟨x', xi'⟩, ⟨hzip, hcov⟩, heq⟩
    have hpair := Nat.pair_eq_pair.mp heq
    have hpair1 := Nat.pair_eq_pair.mp hpair.1
    have hts_eq : ts' = List.ofFn fun j ↦ (h.2 j).1 :=
      encodeTupleFixed_inj (mem_tupleLists_iff.mp hts').1 List.length_ofFn hpair1.2
    have hx_eq : x' = xs[xi]'hxi := by
      have hget := List.mk_mem_zipIdx_iff_getElem?.mp hzip
      have hxi_eq : xi' = xi := hpair.2
      rw [hxi_eq, List.getElem?_eq_getElem hxi, Option.some.injEq] at hget
      exact hget.symm
    rw [hts_eq, hx_eq] at hcov
    unfold coversTuple at hcov
    rcases List.any_eq_true.mp hcov with ⟨j, _, hj⟩
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hj
    have hget_ts : (List.ofFn fun i : Fin r ↦ (h.2 i).1).getD j.1 0 = (h.2 j).1 := by
      simp [List.getD_eq_getElem?_getD, j.isLt]
    have hget_edge : g.edges.getD (h.2 j).1 ⟨0, 0, fun _ ↦ fallback⟩ = g.edges[h.2 j] := by
      simp [List.getD_eq_getElem?_getD, (h.2 j).isLt]
    rw [hget_ts, hget_edge] at hj
    exact ⟨j, hj.1, hj.2⟩
  · rintro ⟨j, hsrc, hx⟩
    refine ⟨h.1, hv, List.ofFn fun i ↦ (h.2 i).1, encodeTuple_ofFn_mem_tupleLists fallback ht,
      (xs[xi]'hxi, xi), ⟨?_, ?_⟩, rfl⟩
    · rw [List.mk_mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hxi]
    · unfold coversTuple
      refine List.any_eq_true.mpr ⟨j, List.mem_finRange j, ?_⟩
      have hget_ts : (List.ofFn fun i : Fin r ↦ (h.2 i).1).getD j.1 0 = (h.2 j).1 := by
        simp [List.getD_eq_getElem?_getD, j.isLt]
      have hget_edge : g.edges.getD (h.2 j).1 ⟨0, 0, fun _ ↦ fallback⟩ = g.edges[h.2 j] := by
        simp [List.getD_eq_getElem?_getD, (h.2 j).isLt]
      rw [hget_ts, hget_edge]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨hsrc, hx⟩

/-! ### Completeness of Feige's reduction -/

/-- Completeness of Feige's reduction: satisfiable bi-regular Label Cover instances map to
Maximum Coverage instances whose entire ground universe is coverable by `b` sets. -/
theorem feigeReduction_complete {β γ : Type} [DecidableEq γ]
    {r : ℕ} (fallback : γ) {bs : List β} (hbs : ∀ a, a ∈ bs)
    {xs : List (γ → Fin r)}
    {g : Cslib.PCP.Encoded.Graph (β → γ)} (hbi : IsBiRegularLabelCover g)
    (hsat : (g.toGraph projectionEval).Satisfiable) :
    setSystemOptCoverage (feigeReduction r fallback bs xs g).1
        (feigeReduction r fallback bs xs g).2 =
      #(feigeReduction r fallback bs xs g).1.ground.toFinset := by
  classical
  obtain ⟨ℓ, ρ, hℓρ⟩ := (satisfiable_toGraph_projectionEval_iff g).mp hsat
  let S := (feigeReduction r fallback bs xs g).1
  let b := (feigeReduction r fallback bs xs g).2
  have hmem_sets : ∀ u ∈ activeLeft g, ∃ i : Fin S.sets.length,
      S.sets[i] = feigeSetFor r fallback xs g u (ℓ u) := fun u hu ↦ by
    have hmem : feigeSetFor r fallback xs g u (ℓ u) ∈ S.sets := by
      dsimp only [S, feigeReduction, feigeSets]
      exact List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨ℓ u, hbs (ℓ u), rfl⟩⟩
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨⟨i, hi⟩, heq⟩
  let pick : ℕ → Fin S.sets.length := fun u ↦
    if hu : u ∈ activeLeft g then (hmem_sets u hu).choose
    else ⟨0, by
      obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil g.edges hbi.edges_nonempty
      have hu₀ : e₀.src ∈ activeLeft g := (mem_activeLeft_iff hbi.wellFormed).mpr ⟨e₀, he₀, rfl⟩
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) (hmem_sets e₀.src hu₀).choose.isLt⟩
  let C : Finset (Fin S.sets.length) := (activeLeft g).toFinset.image pick
  have hC_card : #C ≤ b := by
    calc #C ≤ #(activeLeft g).toFinset := Finset.card_image_le
      _ = (activeLeft g).length := List.toFinset_card_of_nodup (nodup_activeLeft g)
      _ = b := rfl
  refine le_antisymm (setSystemOptCoverage_le_card_ground S b) ?_
  refine le_trans ?_ (card_setSystemCovered_le_opt hC_card)
  refine Finset.card_le_card fun z hz ↦ ?_
  rw [mem_setSystemCovered_iff]
  have hz' : z ∈ S.ground := List.mem_toFinset.mp hz
  refine ⟨hz', ?_⟩
  dsimp only [S, feigeReduction] at hz'
  unfold feigeGround at hz'
  rcases List.mem_flatMap.mp hz' with ⟨v, hv, hz1⟩
  rcases List.mem_flatMap.mp hz1 with ⟨ts, hts, hz2⟩
  rcases List.mem_map.mp hz2 with ⟨xi, hxi, rfl⟩
  have hxilt : xi < xs.length := List.mem_range.mp hxi
  obtain ⟨t, ht, hofFn⟩ := exists_ofFn_of_mem_tupleLists fallback hts
  let x := xs[xi]'hxilt
  let j : Fin r := x (ρ v)
  let d := g.edges[t j]
  have hd_mem : d ∈ g.edges := List.getElem_mem (t j).isLt
  have hu_mem : d.src ∈ activeLeft g := (mem_activeLeft_iff hbi.wellFormed).mpr ⟨d, hd_mem, rfl⟩
  refine ⟨pick d.src, Finset.mem_image.mpr ⟨d.src, List.mem_toFinset.mpr hu_mem, rfl⟩, ?_⟩
  have hpick_eq : S.sets[pick d.src] = feigeSetFor r fallback xs g d.src (ℓ d.src) := by
    simp only [pick, hu_mem, ↓reduceDIte]
    exact (hmem_sets d.src hu_mem).choose_spec
  rw [hpick_eq, ← hofFn]
  have hh : (⟨v, t⟩ : Σ _v : ℕ, Fin r → Fin g.edges.length) ∈ hyperedgeFinset g r :=
    mem_hyperedgeFinset_iff.mpr ⟨hv, ht⟩
  refine (mem_feigeSetFor_iff fallback hh hxilt d.src (ℓ d.src)).mpr ⟨j, rfl, ?_⟩
  have hsat_d : d.constraint (ℓ d.src) = ρ d.dst := hℓρ d hd_mem
  have hdst_d : d.dst = v := ht j
  rw [hsat_d, hdst_d]

end HypergridConstruction

end Papers.arxiv_1906_12334
