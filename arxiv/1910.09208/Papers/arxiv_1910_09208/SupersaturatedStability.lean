module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
József Balogh, Wojciech Samotij, "An efficient container lemma", arXiv:1910.09208 (v2),
https://arxiv.org/abs/1910.09208. Original paper copyright (c) 2019 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosStone
import PaperLib.Combinatorics.ExtremalGraphTheory.TuranStability
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Supersaturated Stability for Cliques

This module defines graph-stability predicates (`IsCloseToPartite`, `IsFarFromPartite`,
`IsFarFromPartiteReal`), minimum monochromatic edge counts (`minMonoEdges`), and quantitative bounds
for Mathlib's `SimpleGraph.turanNumber`, and proves the supersaturated stability lemma for cliques
(Balogh–Bushaw–Collares–Liu–Morris–Sharifzadeh 2017): every `n`-vertex graph `G` that is `t`-far
from being `r`-partite contains at least
`(n ^ (r - 1) / (exp (2 * r) * r!)) * (e(G) + t - (1 - 1 / r) * n ^ 2 / 2)` copies of `K_{r + 1}`.

## Main declarations

- `Papers.arxiv_1910_09208.IsCloseToPartite`, `Papers.arxiv_1910_09208.IsFarFromPartite`,
  `Papers.arxiv_1910_09208.IsFarFromPartiteReal`: graph-stability predicates with coloring
  characterizations and monotonicity lemmas.
- `Papers.arxiv_1910_09208.turanNumber_le_real`,
  `Papers.arxiv_1910_09208.sub_le_turanNumber_real`,
  `Papers.arxiv_1910_09208.two_pow_turanNumber_le_card_colorable`: real upper/lower bounds and
  `r`-colorable graph count lower bound on `SimpleGraph.turanNumber`.
- `Papers.arxiv_1910_09208.minMonoEdges`: minimum monochromatic edges over all `r`-colorings.
- `Papers.arxiv_1910_09208.supersaturated_stability_minMonoEdges`,
  `Papers.arxiv_1910_09208.lemma_supersaturated_stability_cliques`: unconditional and `t`-far
  supersaturated stability lower bounds on `K_{r+1}` counts.

## Source correspondence

Corresponds to `balogh2020.tex`
(`arXiv:1910.09208v2`), Section Section 6.3:
- `$t$-close` / `$t$-far` from `$r$-partite`: `Papers.arxiv_1910_09208.IsCloseToPartite`,
  `Papers.arxiv_1910_09208.IsFarFromPartite`, `Papers.arxiv_1910_09208.IsFarFromPartiteReal`.
- Lemma 6.3:
  `Papers.arxiv_1910_09208.lemma_supersaturated_stability_cliques` (and
  `Papers.arxiv_1910_09208.supersaturated_stability_minMonoEdges`).

-/

@[expose] public section

namespace Papers.arxiv_1910_09208

open Finset SimpleGraph

/-! ### 1. Graph Stability Predicates -/

section StabilityDefs

variable {V : Type*} [Fintype V]

/-- The finset of monochromatic edges of `G` under a vertex coloring `c : V → Fin r`. -/
def monoEdgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (c : V → Fin r) :
    Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦
    Sym2.lift ⟨fun u v ↦ decide (c u = c v), fun _ _ ↦ by simp [eq_comm]⟩ e = true

/-- Definitional unfolding of `monoEdgeFinset`. -/
lemma monoEdgeFinset_def (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (c : V → Fin r) :
    monoEdgeFinset G c =
      G.edgeFinset.filter fun e ↦
        Sym2.lift ⟨fun u v ↦ decide (c u = c v), fun _ _ ↦ by simp [eq_comm]⟩ e = true := rfl

/-- Membership characterization for `monoEdgeFinset`. -/
@[simp, grind =]
lemma mem_monoEdgeFinset_iff (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (c : V → Fin r)
    (u v : V) : s(u, v) ∈ monoEdgeFinset G c ↔ G.Adj u v ∧ c u = c v := by simp [monoEdgeFinset]

/-- Monochromatic edges form a subset of `G.edgeFinset`. -/
lemma monoEdgeFinset_subset (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (c : V → Fin r) :
    monoEdgeFinset G c ⊆ G.edgeFinset := Finset.filter_subset _ _

/-- Deleting all monochromatic edges under `c : V → Fin r` produces an `r`-colorable graph. -/
lemma colorable_deleteEdges_monoEdgeFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c : V → Fin r) :
    (G.deleteEdges (monoEdgeFinset G c : Set (Sym2 V))).Colorable r := by
  refine ⟨SimpleGraph.Coloring.mk c fun hadj hceq ↦ ?_⟩
  rw [SimpleGraph.deleteEdges_adj, Finset.mem_coe, mem_monoEdgeFinset_iff] at hadj
  exact hadj.2 ⟨hadj.1, hceq⟩

/-- A finite simple graph `G` is `t`-close to being `r`-partite if it contains an `r`-colorable
subgraph `G'` with at least `e(G) - t` edges. -/
def IsCloseToPartite (G : SimpleGraph V) [DecidableRel G.Adj] (r t : ℕ) : Prop :=
  ∃ G' : SimpleGraph V, G' ≤ G ∧ G'.Colorable r ∧
    ∀ [DecidableRel G'.Adj], G.edgeFinset.card ≤ G'.edgeFinset.card + t

/-- Definitional unfolding of `IsCloseToPartite`. -/
lemma isCloseToPartite_def (G : SimpleGraph V) [DecidableRel G.Adj] (r t : ℕ) :
    IsCloseToPartite G r t =
      (∃ G' : SimpleGraph V, G' ≤ G ∧ G'.Colorable r ∧
        ∀ [DecidableRel G'.Adj], G.edgeFinset.card ≤ G'.edgeFinset.card + t) := rfl

/-- Characterization of `IsCloseToPartite` using classical edge finsets. -/
@[simp, grind =]
lemma isCloseToPartite_iff (G : SimpleGraph V) [DecidableRel G.Adj] (r t : ℕ) :
    IsCloseToPartite G r t ↔
      ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
        G' ≤ G ∧ G'.Colorable r ∧ G.edgeFinset.card ≤ G'.edgeFinset.card + t := by
  classical
  refine ⟨fun ⟨G', hle, hcol, hcard⟩ ↦ ⟨G', inferInstance, hle, hcol, hcard⟩, ?_⟩
  rintro ⟨G', hdec, hle, hcol, hcard⟩
  refine ⟨G', hle, hcol, ?_⟩
  intro hdec'
  have heq : (@SimpleGraph.edgeFinset V G' (@SimpleGraph.fintypeEdgeSet V G' _ hdec)).card =
      (@SimpleGraph.edgeFinset V G' (@SimpleGraph.fintypeEdgeSet V G' _ hdec')).card := by
    simp only [SimpleGraph.edgeFinset_card]
    exact congrArg (@Fintype.card _) (Subsingleton.elim _ _)
  exact heq ▸ hcard

/-- A finite simple graph `G` is `t`-close to being `r`-partite if and only if some vertex
coloring `c : V → Fin r` produces at most `t` monochromatic edges in `G`. -/
theorem isCloseToPartite_iff_exists_coloring (G : SimpleGraph V) [DecidableRel G.Adj] (r t : ℕ) :
    IsCloseToPartite G r t ↔ ∃ c : V → Fin r, (monoEdgeFinset G c).card ≤ t := by
  classical
  constructor
  · rw [isCloseToPartite_iff]
    rintro ⟨G', hdec, hle, ⟨col⟩, hcard⟩
    refine ⟨fun v ↦ col v, ?_⟩
    have hdisj : Disjoint (monoEdgeFinset G (fun v ↦ col v)) G'.edgeFinset := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      induction e using Sym2.ind with | _ u v =>
      exact col.valid (SimpleGraph.mem_edgeFinset.mp he2)
        ((mem_monoEdgeFinset_iff G _ u v).mp he1).2
    have hunion : monoEdgeFinset G (fun v ↦ col v) ∪ G'.edgeFinset ⊆ G.edgeFinset :=
      Finset.union_subset (monoEdgeFinset_subset G _) fun _ he ↦ SimpleGraph.edgeFinset_mono hle he
    have hsum : (monoEdgeFinset G (fun v ↦ col v)).card + G'.edgeFinset.card ≤
        G.edgeFinset.card :=
      (Finset.card_union_of_disjoint hdisj).symm ▸ Finset.card_le_card hunion
    omega
  · rintro ⟨c, hc⟩
    rw [isCloseToPartite_iff]
    let G' := G.deleteEdges (monoEdgeFinset G c : Set (Sym2 V))
    refine ⟨G', inferInstance, SimpleGraph.deleteEdges_le _,
      colorable_deleteEdges_monoEdgeFinset G c, ?_⟩
    have hedge : G'.edgeFinset = G.edgeFinset \ monoEdgeFinset G c := by
      ext e; simp only [G', SimpleGraph.edgeFinset_deleteEdges, Finset.mem_sdiff]
    rw [hedge, Finset.card_sdiff_of_subset (monoEdgeFinset_subset G c)]
    have hle := Finset.card_le_card (monoEdgeFinset_subset G c)
    omega

/-- `IsCloseToPartite` is monotone in the edge-deletion budget `t`. -/
theorem IsCloseToPartite.mono_threshold {G : SimpleGraph V} [DecidableRel G.Adj] {r t₁ t₂ : ℕ}
    (h : IsCloseToPartite G r t₁) (ht : t₁ ≤ t₂) : IsCloseToPartite G r t₂ := by
  rw [isCloseToPartite_iff_exists_coloring] at h ⊢
  exact let ⟨c, hc⟩ := h; ⟨c, hc.trans ht⟩

/-- `IsCloseToPartite` is downward-closed under passing to subgraphs. -/
theorem IsCloseToPartite.mono_graph {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] {r t : ℕ} (h : IsCloseToPartite G₂ r t) (hle : G₁ ≤ G₂) :
    IsCloseToPartite G₁ r t := by
  classical
  rw [isCloseToPartite_iff_exists_coloring] at h ⊢
  obtain ⟨c, hc⟩ := h
  refine ⟨c, (Finset.card_le_card fun e he ↦ ?_).trans hc⟩
  induction e using Sym2.ind with | _ u v =>
  rw [mem_monoEdgeFinset_iff] at he ⊢
  exact ⟨hle he.1, he.2⟩

/-- A finite simple graph `G` is `t`-far from being `r`-partite if it is not `t`-close to being
`r`-partite. -/
def IsFarFromPartite (G : SimpleGraph V) [DecidableRel G.Adj] (r t : ℕ) : Prop :=
  ¬ IsCloseToPartite G r t

/-- Definitional unfolding of `IsFarFromPartite`. -/
lemma isFarFromPartite_def (G : SimpleGraph V) [DecidableRel G.Adj] (r t : ℕ) :
    IsFarFromPartite G r t = ¬ IsCloseToPartite G r t := rfl

/-- Characterization of `IsFarFromPartite`. -/
@[simp, grind =]
lemma isFarFromPartite_iff (G : SimpleGraph V) [DecidableRel G.Adj] (r t : ℕ) :
    IsFarFromPartite G r t ↔ ¬ IsCloseToPartite G r t := Iff.rfl

/-- A graph `G` is `t`-far from being `r`-partite if and only if every `r`-coloring of `V` has
strictly more than `t` monochromatic edges in `G`. -/
theorem isFarFromPartite_iff_forall_coloring (G : SimpleGraph V) [DecidableRel G.Adj] (r t : ℕ) :
    IsFarFromPartite G r t ↔ ∀ c : V → Fin r, t < (monoEdgeFinset G c).card := by
  rw [isFarFromPartite_iff, isCloseToPartite_iff_exists_coloring]; push Not; rfl

/-- `IsFarFromPartite` is antitone in the threshold `t`. -/
theorem IsFarFromPartite.anti_threshold {G : SimpleGraph V} [DecidableRel G.Adj] {r t₁ t₂ : ℕ}
    (h : IsFarFromPartite G r t₂) (ht : t₁ ≤ t₂) : IsFarFromPartite G r t₁ :=
  fun hc ↦ h (hc.mono_threshold ht)

/-- `IsFarFromPartite` is upward-closed under adding edges. -/
theorem IsFarFromPartite.mono_graph {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] {r t : ℕ} (h : IsFarFromPartite G₁ r t) (hle : G₁ ≤ G₂) :
    IsFarFromPartite G₂ r t :=
  fun hc ↦ h (hc.mono_graph hle)

/-- Real-threshold version of `IsFarFromPartite`: every `r`-coloring of `G` has strictly more than
`t` monochromatic edges (equivalently, `G` is `⌊t⌋₊`-far from being `r`-partite when `0 ≤ t`). -/
def IsFarFromPartiteReal (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (t : ℝ) : Prop :=
  ∀ c : V → Fin r, t < ((monoEdgeFinset G c).card : ℝ)

/-- Definitional unfolding of `IsFarFromPartiteReal`. -/
lemma isFarFromPartiteReal_def (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (t : ℝ) :
    IsFarFromPartiteReal G r t = ∀ c : V → Fin r, t < ((monoEdgeFinset G c).card : ℝ) := rfl

/-- Characterization of `IsFarFromPartiteReal`. -/
@[simp, grind =]
lemma isFarFromPartiteReal_iff (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (t : ℝ) :
    IsFarFromPartiteReal G r t ↔ ∀ c : V → Fin r, t < ((monoEdgeFinset G c).card : ℝ) := Iff.rfl

/-- For nonnegative real thresholds `t`, `IsFarFromPartiteReal G r t` is equivalent to
`IsFarFromPartite G r ⌊t⌋₊`. -/
theorem isFarFromPartiteReal_iff_isFarFromPartite_floor (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    IsFarFromPartiteReal G r t ↔ IsFarFromPartite G r (Nat.floor t) := by
  rw [isFarFromPartiteReal_iff, isFarFromPartite_iff_forall_coloring]
  exact forall_congr' fun _ ↦ (Nat.floor_lt ht).symm

end StabilityDefs

/-! ### 2. Quantitative Bounds on `SimpleGraph.turanNumber` -/

section TuranBounds

/-- Turán's theorem: every `K_{r+1}`-free finite simple graph has at most
`SimpleGraph.turanNumber |V| r` edges. -/
theorem card_edgeFinset_le_turanNumber_of_cliqueFree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hcf : G.CliqueFree (r + 1)) :
    G.edgeFinset.card ≤ SimpleGraph.turanNumber (Fintype.card V) r :=
  hcf.card_edgeFinset_le

/-- Every `r`-colorable finite simple graph is `K_{r+1}`-free and hence has at most
`SimpleGraph.turanNumber |V| r` edges. -/
theorem card_edgeFinset_le_turanNumber_of_colorable {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hcol : G.Colorable r) :
    G.edgeFinset.card ≤ SimpleGraph.turanNumber (Fintype.card V) r := by
  refine card_edgeFinset_le_turanNumber_of_cliqueFree G fun s hs ↦ ?_
  obtain ⟨c⟩ := hcol
  have hcard : (Finset.univ : Finset (Fin r)).card < s.card := by
    rw [Finset.card_univ, Fintype.card_fin, hs.card_eq]; omega
  obtain ⟨u, hu, v, hv, huv, hceq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (fun x _ ↦ Finset.mem_univ (c x))
  exact c.valid (hs.isClique hu hv huv) hceq

/-- Real upper bound `SimpleGraph.turanNumber n r ≤ (1 - 1 / r) * n^2 / 2` for `0 < r`. -/
theorem turanNumber_le_real (n r : ℕ) (hr : 0 < r) :
    (SimpleGraph.turanNumber n r : ℝ) ≤ (1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2) :=
  SimpleGraph.card_edgeFinset_turanGraph_le_real n r hr

/-- Quantitative lower bound `(1 - 1 / r) * n^2 / 2 - n ≤ SimpleGraph.turanNumber n r` for
`0 < r`. -/
theorem sub_le_turanNumber_real (n r : ℕ) (hr : 0 < r) :
    (1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2) - (n : ℝ) ≤ (SimpleGraph.turanNumber n r : ℝ) := by
  by_cases hrn : r ≤ n
  · linarith [SimpleGraph.sub_le_card_edgeFinset_turanGraph_real n r hr,
      (Nat.cast_le.mpr hrn : (r : ℝ) ≤ (n : ℝ)),
      show (SimpleGraph.turanNumber n r : ℝ) =
        ((SimpleGraph.turanGraph n r).edgeFinset.card : ℝ) from rfl]
  · push Not at hrn
    have htop : SimpleGraph.turanGraph n r = ⊤ :=
      SimpleGraph.turanGraph_eq_top.mpr (Or.inr hrn.le)
    have hset : (SimpleGraph.turanGraph n r).edgeFinset =
        (⊤ : SimpleGraph (Fin n)).edgeFinset := by ext e; simp [htop]
    have hcard : SimpleGraph.turanNumber n r = n.choose 2 := by
      rw [show SimpleGraph.turanNumber n r = (SimpleGraph.turanGraph n r).edgeFinset.card from rfl,
        hset, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    have h2choose : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have hchoose_real : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      have hcast : (2 * (n.choose 2 : ℝ)) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast h2choose
      have hpred : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by cases n <;> simp
      linarith
    rw [hcard, hchoose_real]
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    have h1 : (1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2) =
        (n : ℝ) ^ 2 / 2 - (n : ℝ) ^ 2 / (2 * (r : ℝ)) := by field_simp [hr_pos.ne']
    linarith [Nat.cast_nonneg (α := ℝ) n,
      (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 / (2 * (r : ℝ)))]

/-- Every subgraph of `turanGraph n r` is `r`-colorable (for `0 < r`), yielding at least
`2 ^ (SimpleGraph.turanNumber n r)` `r`-colorable graphs on `Fin n`. -/
theorem two_pow_turanNumber_le_card_colorable (n r : ℕ) (hr : 0 < r)
    [DecidablePred fun G : SimpleGraph (Fin n) ↦ G.Colorable r] :
    2 ^ SimpleGraph.turanNumber n r ≤
      ((Finset.univ : Finset (SimpleGraph (Fin n))).filter fun G ↦ G.Colorable r).card := by
  classical
  let T := SimpleGraph.turanGraph n r
  have hT_col : T.Colorable r :=
    ⟨SimpleGraph.Coloring.mk (fun v ↦ ⟨v.val % r, Nat.mod_lt _ hr⟩)
      fun hadj hceq ↦ hadj (congrArg Fin.val hceq)⟩
  let f : Finset (Sym2 (Fin n)) → SimpleGraph (Fin n) :=
    fun S ↦ SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))
  have hmaps : ∀ S ∈ T.edgeFinset.powerset,
      f S ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter fun G ↦ G.Colorable r := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hle : f S ≤ T := fun u v huv ↦ by
      rw [SimpleGraph.fromEdgeSet_adj] at huv
      exact SimpleGraph.mem_edgeFinset.mp (Finset.mem_powerset.mp hS huv.1)
    obtain ⟨c⟩ := hT_col
    exact ⟨c.comp (SimpleGraph.Hom.ofLE hle)⟩
  have hinj : Set.InjOn f (T.edgeFinset.powerset : Set (Finset (Sym2 (Fin n)))) := by
    intro S₁ hS₁ S₂ hS₂ heq
    rw [Finset.mem_coe, Finset.mem_powerset] at hS₁ hS₂
    ext e; induction e using Sym2.ind with | _ u v =>
    have hne₁ : s(u, v) ∈ S₁ → u ≠ v := fun h ↦ T.not_isDiag_of_mem_edgeFinset (hS₁ h)
    have hne₂ : s(u, v) ∈ S₂ → u ≠ v := fun h ↦ T.not_isDiag_of_mem_edgeFinset (hS₂ h)
    have hadj : (f S₁).Adj u v ↔ (f S₂).Adj u v := by rw [heq]
    simp only [f, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe] at hadj
    exact ⟨fun h ↦ (hadj.mp ⟨h, hne₁ h⟩).1, fun h ↦ (hadj.mpr ⟨h, hne₂ h⟩).1⟩
  calc 2 ^ SimpleGraph.turanNumber n r = T.edgeFinset.powerset.card := by
        rw [Finset.card_powerset]
    _ ≤ ((Finset.univ : Finset (SimpleGraph (Fin n))).filter fun G ↦ G.Colorable r).card :=
        Finset.card_le_card_of_injOn f (fun S hS ↦ Finset.mem_coe.mpr (hmaps S hS)) hinj

end TuranBounds

/-! ### 3. Supersaturated Stability for Cliques -/

section SupersaturatedStability

/-- Minimum number of edges to delete from `G` to make it `r`-partite (for `0 < r`), i.e.,
the minimum number of monochromatic edges over all `c : V → Fin r`. -/
noncomputable def minMonoEdges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (hr : 0 < r) : ℕ := by
  classical
  have hne : (Finset.univ : Finset (V → Fin r)).Nonempty := ⟨fun _ ↦ ⟨0, hr⟩, Finset.mem_univ _⟩
  exact Finset.min' (Finset.univ.image fun c : V → Fin r ↦ (monoEdgeFinset G c).card)
    (Finset.Nonempty.image hne _)

/-- Definitional unfolding of `minMonoEdges`. -/
lemma minMonoEdges_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (hr : 0 < r) :
    minMonoEdges G r hr = by
      classical
      have hne : (Finset.univ : Finset (V → Fin r)).Nonempty :=
        ⟨fun _ ↦ ⟨0, hr⟩, Finset.mem_univ _⟩
      exact Finset.min' (Finset.univ.image fun c : V → Fin r ↦ (monoEdgeFinset G c).card)
        (Finset.Nonempty.image hne _) :=
  rfl

/-- Every `r`-coloring of `G` has at least `minMonoEdges G r hr` monochromatic edges. -/
theorem minMonoEdges_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (hr : 0 < r) (c : V → Fin r) :
    minMonoEdges G r hr ≤ (monoEdgeFinset G c).card := by
  classical
  unfold minMonoEdges
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ c))

/-- There exists an `r`-coloring of `G` attaining `minMonoEdges G r hr`. -/
theorem exists_coloring_card_eq_minMonoEdges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (hr : 0 < r) :
    ∃ c : V → Fin r, (monoEdgeFinset G c).card = minMonoEdges G r hr := by
  classical
  unfold minMonoEdges
  have hne : (Finset.univ : Finset (V → Fin r)).Nonempty := ⟨fun _ ↦ ⟨0, hr⟩, Finset.mem_univ _⟩
  obtain ⟨c, -, hc⟩ := Finset.mem_image.mp (Finset.min'_mem
    (Finset.univ.image fun c : V → Fin r ↦ (monoEdgeFinset G c).card)
    (Finset.Nonempty.image hne _))
  exact ⟨c, hc⟩

private lemma sum_adj_nat_eq_two_mul_card_edgeFinset {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] :
    (∑ u : W, ∑ v : W, if H.Adj u v then 1 else 0) = 2 * H.edgeFinset.card := by
  classical
  rw [← H.sum_degrees_eq_twice_card_edges]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_filter]
  congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]

private lemma two_mul_card_monoEdgeFinset {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {r : ℕ} (c : W → Fin r) :
    2 * (monoEdgeFinset H c).card =
      ∑ u : W, ∑ v : W, if H.Adj u v ∧ c u = c v then 1 else 0 := by
  classical
  let Hmono : SimpleGraph W :=
    { Adj := fun u v ↦ H.Adj u v ∧ c u = c v
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun u h ↦ H.loopless.irrefl u h.1⟩ }
  have heq : Hmono.edgeFinset = monoEdgeFinset H c := by
    ext e; induction e using Sym2.ind with | _ u v => simp [Hmono]
  have hsum := sum_adj_nat_eq_two_mul_card_edgeFinset Hmono
  rwa [heq, eq_comm] at hsum

private lemma card_cliqueFinset_one {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] :
    (H.cliqueFinset 1).card = Fintype.card W := by
  rw [← Finset.card_univ]
  refine (Finset.card_bij (fun v _ ↦ ({v} : Finset W)) ?_ ?_ ?_).symm
  · exact fun v _ ↦ H.mem_cliqueFinset_iff.mpr (SimpleGraph.isNClique_singleton.mpr rfl)
  · exact fun _ _ _ _ h ↦ Finset.singleton_injective h
  · intro C hC
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (H.mem_cliqueFinset_iff.mp hC).card_eq
    exact ⟨v, Finset.mem_univ v, rfl⟩

private lemma card_cliqueFinset_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.cliqueFinset 2).card = G.edgeFinset.card := by
  classical
  have h2 : 2 * (G.cliqueFinset 2).card = 2 * G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    let E2 := (Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦ G.Adj p.1 p.2
    have hE2 : E2.card = ∑ v : V, G.degree v := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext; simp [SimpleGraph.mem_neighborFinset]
    rw [← hE2]
    have hmaps : ∀ p ∈ E2, ({p.1, p.2} : Finset V) ∈ G.cliqueFinset 2 := fun p hp ↦ by
      rw [G.mem_cliqueFinset_iff]
      refine (SimpleGraph.isNClique_singleton.mpr rfl).insert fun x hx ↦ ?_
      rw [Finset.mem_singleton.mp hx]
      exact (Finset.mem_filter.mp hp).2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ C ∈ G.cliqueFinset 2,
        (E2.filter fun p ↦ ({p.1, p.2} : Finset V) = C).card = 2 := fun C hC ↦ by
      have hCcl := G.mem_cliqueFinset_iff.mp hC
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hCcl.card_eq
      have hadj : G.Adj a b := hCcl.isClique (by simp) (by simp) hab
      have hset : E2.filter (fun p ↦ ({p.1, p.2} : Finset V) = {a, b}) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [E2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        refine ⟨fun ⟨hxy, heq⟩ ↦ ?_, ?_⟩
        · have hx : x = a ∨ x = b := by simpa using (heq ▸ by simp : x ∈ ({a, b} : Finset V))
          have hy : y = a ∨ y = b := by simpa using (heq ▸ by simp : y ∈ ({a, b} : Finset V))
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          all_goals first
            | exact (hxy.ne rfl).elim | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hadj, rfl⟩
          · exact ⟨hadj.symm, by ext w; simp; tauto⟩
      rw [hset, Finset.card_pair (fun h ↦ hab (congrArg Prod.fst h))]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

private lemma card_cliqueFinset_filter_mem_eq_induce_neighbor {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (k : ℕ) :
    ((G.cliqueFinset (k + 1)).filter (v ∈ ·)).card =
      ((G.induce (G.neighborFinset v : Set V)).cliqueFinset k).card := by
  classical
  let Nv := G.neighborFinset v
  let H := G.induce (Nv : Set V)
  let emb : (Nv : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hv_not : ∀ C : Finset (Nv : Set V), v ∉ C.map emb := fun C h ↦ by
    obtain ⟨y, -, hy⟩ := Finset.mem_map.mp h
    exact G.loopless.irrefl v (hy ▸ (SimpleGraph.mem_neighborFinset G v y.1).mp y.2)
  refine (Finset.card_bij (fun C _ ↦ insert v (C.map emb)) ?_ ?_ ?_).symm
  · intro C hC
    rw [Finset.mem_filter, G.mem_cliqueFinset_iff]
    have hCcl := H.mem_cliqueFinset_iff.mp hC
    refine ⟨?_, Finset.mem_insert_self v _⟩
    have hmap : G.IsNClique k (C.map emb) := by
      refine ⟨fun x hx y hy hxy ↦ ?_, by rw [Finset.card_map, hCcl.card_eq]⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
      exact hCcl.isClique ha hb fun h ↦ hxy (congrArg emb h)
    refine hmap.insert fun x hx ↦ ?_
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hx
    exact (SimpleGraph.mem_neighborFinset G v y.1).mp y.2
  · intro C₁ _ C₂ _ heq
    refine Finset.map_injective emb ?_
    rw [← Finset.erase_insert (hv_not C₁), ← Finset.erase_insert (hv_not C₂), heq]
  · intro T hT
    rw [Finset.mem_filter, G.mem_cliqueFinset_iff] at hT
    obtain ⟨hTcl, hvT⟩ := hT
    let T' := T.erase v
    have hT'_sub : ∀ x ∈ T', x ∈ Nv := fun x hx ↦
      (SimpleGraph.mem_neighborFinset G v x).mpr
        (hTcl.isClique hvT (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx).symm)
    let toNv : {x // x ∈ T'} ↪ (Nv : Set V) :=
      ⟨fun x ↦ ⟨x.1, hT'_sub x.1 x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    let C : Finset (Nv : Set V) := T'.attach.map toNv
    refine ⟨C, ?_, ?_⟩
    · rw [H.mem_cliqueFinset_iff]
      refine ⟨fun a ha b hb hab ↦ ?_, ?_⟩
      · obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp ha
        obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hb
        exact hTcl.isClique (Finset.mem_of_mem_erase x.2) (Finset.mem_of_mem_erase y.2)
          fun h ↦ hab (Subtype.ext h)
      · rw [Finset.card_map, Finset.card_attach, Finset.card_erase_of_mem hvT, hTcl.card_eq]; omega
    · have hCmap : C.map emb = T' := by
        ext x
        simp only [C, Finset.mem_map, Finset.mem_attach, true_and]
        exact ⟨fun ⟨a, ⟨y, hy⟩, hx⟩ ↦ by subst hy; exact hx ▸ y.2,
          fun hx ↦ ⟨toNv ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩⟩
      rw [hCmap, Finset.insert_erase hvT]

private lemma mul_card_cliqueFinset_eq_sum_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (k + 1) * (G.cliqueFinset (k + 1)).card =
      ∑ v : V, ((G.induce (G.neighborFinset v : Set V)).cliqueFinset k).card := by
  classical
  have h1 : (k + 1) * (G.cliqueFinset (k + 1)).card =
      ∑ T ∈ G.cliqueFinset (k + 1), T.card := by
    trans ∑ _T ∈ G.cliqueFinset (k + 1), (k + 1)
    · rw [Finset.sum_const, smul_eq_mul, mul_comm]
    · exact Finset.sum_congr rfl fun T hT ↦ ((G.mem_cliqueFinset_iff.mp hT).card_eq).symm
  have h2 : ∑ T ∈ G.cliqueFinset (k + 1), T.card =
      ∑ T ∈ G.cliqueFinset (k + 1), ∑ v : V, if v ∈ T then 1 else 0 :=
    Finset.sum_congr rfl fun T _ ↦ by rw [← Finset.card_filter]; congr 1; ext v; simp
  rw [h1, h2, Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ ↦ by
    rw [← Finset.card_filter, card_cliqueFinset_filter_mem_eq_induce_neighbor]

private lemma card_cliqueFinset_eq_of_iso {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    [DecidableEq W₁] [DecidableEq W₂] {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (e : H₁ ≃g H₂) (k : ℕ) :
    (H₁.cliqueFinset k).card = (H₂.cliqueFinset k).card := by
  let emb₁ : W₁ ↪ W₂ := ⟨e, e.injective⟩
  let emb₂ : W₂ ↪ W₁ := ⟨e.symm, e.symm.injective⟩
  refine Finset.card_bij (fun C _ ↦ C.map emb₁) ?_ ?_ ?_
  · intro C hC
    have hCcl := H₁.mem_cliqueFinset_iff.mp hC
    rw [H₂.mem_cliqueFinset_iff]
    refine ⟨fun x hx y hy hxy ↦ ?_, by rw [Finset.card_map, hCcl.card_eq]⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact e.map_rel_iff.mpr (hCcl.isClique ha hb fun h ↦ hxy (congrArg emb₁ h))
  · exact fun _ _ _ _ h ↦ Finset.map_injective emb₁ h
  · intro D hD
    have hDcl := H₂.mem_cliqueFinset_iff.mp hD
    refine ⟨D.map emb₂, ?_, ?_⟩
    · rw [H₁.mem_cliqueFinset_iff]
      refine ⟨fun x hx y hy hxy ↦ ?_, by rw [Finset.card_map, hDcl.card_eq]⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
      exact e.symm.map_rel_iff.mpr (hDcl.isClique ha hb fun h ↦ hxy (congrArg emb₂ h))
    · ext x
      simp only [emb₁, emb₂, Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨_, ⟨z, hz, hy⟩, hx⟩ ↦ hx ▸ hy ▸ (e.apply_symm_apply z).symm ▸ hz,
        fun hx ↦ ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩⟩

/-! #### 3.1. Weighted Füredi Defect and Potential -/

private def furediDefect {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    {j : ℕ} (c : W → Fin j) : ℤ :=
  (∑ u : W, ∑ v : W, if H.Adj u v then (1 : ℤ) else 0) +
    (∑ u : W, ∑ v : W, if H.Adj u v ∧ c u = c v then (1 : ℤ) else 0) -
    (∑ u : W, ∑ v : W, if c u ≠ c v then (1 : ℤ) else 0)

private noncomputable def furediPotential {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (j : ℕ) (hj : 1 ≤ j) : ℝ := by
  classical
  have hne : (Finset.univ : Finset (W → Fin j)).Nonempty := ⟨fun _ ↦ ⟨0, hj⟩, Finset.mem_univ _⟩
  exact Finset.univ.inf' hne fun c ↦ (furediDefect H c : ℝ)

private lemma furediPotential_le {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {j : ℕ} (hj : 1 ≤ j) (c : W → Fin j) :
    furediPotential H j hj ≤ (furediDefect H c : ℝ) := by
  classical
  unfold furediPotential
  exact Finset.inf'_le _ (Finset.mem_univ c)

private lemma exists_furediDefect_eq {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {j : ℕ} (hj : 1 ≤ j) :
    ∃ c : W → Fin j, (furediDefect H c : ℝ) = furediPotential H j hj := by
  classical
  unfold furediPotential
  have hne : (Finset.univ : Finset (W → Fin j)).Nonempty := ⟨fun _ ↦ ⟨0, hj⟩, Finset.mem_univ _⟩
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_inf' hne (fun c : W → Fin j ↦ (furediDefect H c : ℝ))
  exact ⟨c, hc.symm⟩

private lemma furediDefect_comp_iso {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (e : H₁ ≃g H₂) {j : ℕ} (c : W₂ → Fin j) :
    furediDefect H₁ (c ∘ e) = furediDefect H₂ c := by
  unfold furediDefect
  have h1 : (∑ u : W₁, ∑ v : W₁, if H₁.Adj u v then (1 : ℤ) else 0) =
      ∑ u : W₂, ∑ v : W₂, if H₂.Adj u v then (1 : ℤ) else 0 :=
    Fintype.sum_equiv e _ _ fun _ ↦ Fintype.sum_equiv e _ _ fun _ ↦ by simp [e.map_rel_iff]
  have h2 : (∑ u : W₁, ∑ v : W₁, if H₁.Adj u v ∧ c (e u) = c (e v) then (1 : ℤ) else 0) =
      ∑ u : W₂, ∑ v : W₂, if H₂.Adj u v ∧ c u = c v then (1 : ℤ) else 0 :=
    Fintype.sum_equiv e _ _ fun _ ↦ Fintype.sum_equiv e _ _ fun _ ↦ by simp [e.map_rel_iff]
  have h3 : (∑ u : W₁, ∑ v : W₁, if c (e u) ≠ c (e v) then (1 : ℤ) else 0) =
      ∑ u : W₂, ∑ v : W₂, if c u ≠ c v then (1 : ℤ) else 0 :=
    Fintype.sum_equiv e _ _ fun _ ↦ Fintype.sum_equiv e _ _ fun _ ↦ rfl
  dsimp only [Function.comp_apply]
  rw [h1, h2, h3]

private lemma furediPotential_eq_of_iso {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (e : H₁ ≃g H₂) {j : ℕ} (hj : 1 ≤ j) :
    furediPotential H₁ j hj = furediPotential H₂ j hj := by
  apply le_antisymm
  · obtain ⟨c₂, hc₂⟩ := exists_furediDefect_eq H₂ hj
    exact (furediPotential_le H₁ hj (c₂ ∘ e)).trans_eq (by rw [furediDefect_comp_iso e c₂, hc₂])
  · obtain ⟨c₁, hc₁⟩ := exists_furediDefect_eq H₁ hj
    exact (furediPotential_le H₂ hj (c₁ ∘ e.symm)).trans_eq
      (by rw [furediDefect_comp_iso e.symm c₁, hc₁])

private lemma two_mul_excess_le_furediPotential {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {r : ℕ} (hr : 1 ≤ r) :
    2 * ((H.edgeFinset.card : ℝ) + (minMonoEdges H r hr : ℝ) -
        (1 - 1 / (r : ℝ)) * ((Fintype.card W : ℝ) ^ 2 / 2)) ≤
      furediPotential H r hr := by
  classical
  obtain ⟨c, hc⟩ := exists_furediDefect_eq H hr
  rw [← hc]
  let Kc : SimpleGraph W :=
    { Adj := fun u v ↦ c u ≠ c v, symm := ⟨fun _ _ h ↦ h.symm⟩, loopless := ⟨fun _ h ↦ h rfl⟩ }
  have h1 : (∑ u : W, ∑ v : W, if H.Adj u v then (1 : ℤ) else 0) =
      2 * (H.edgeFinset.card : ℤ) := by exact_mod_cast sum_adj_nat_eq_two_mul_card_edgeFinset H
  have h2 : (∑ u : W, ∑ v : W, if H.Adj u v ∧ c u = c v then (1 : ℤ) else 0) =
      2 * ((monoEdgeFinset H c).card : ℤ) := by
    exact_mod_cast (two_mul_card_monoEdgeFinset H c).symm
  have h3 : (∑ u : W, ∑ v : W, if c u ≠ c v then (1 : ℤ) else 0) =
      2 * (Kc.edgeFinset.card : ℤ) := by exact_mod_cast sum_adj_nat_eq_two_mul_card_edgeFinset Kc
  have hKc_le : (Kc.edgeFinset.card : ℝ) ≤
      (1 - 1 / (r : ℝ)) * ((Fintype.card W : ℝ) ^ 2 / 2) :=
    (Nat.cast_le.mpr (card_edgeFinset_le_turanNumber_of_colorable Kc
      ⟨SimpleGraph.Coloring.mk c fun hadj hceq ↦ hadj hceq⟩)).trans
      (turanNumber_le_real (Fintype.card W) r hr)
  have hmin_le : (minMonoEdges H r hr : ℝ) ≤ ((monoEdgeFinset H c).card : ℝ) :=
    Nat.cast_le.mpr (minMonoEdges_le H r hr c)
  have hdef : (furediDefect H c : ℝ) =
      2 * (H.edgeFinset.card : ℝ) + 2 * ((monoEdgeFinset H c).card : ℝ) -
        2 * (Kc.edgeFinset.card : ℝ) := by
    unfold furediDefect; rw [h1, h2, h3]; push_cast; ring
  linarith

private lemma furediPotential_one {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] :
    furediPotential H 1 le_rfl = 4 * ((H.cliqueFinset 2).card : ℝ) := by
  have hconst : ∀ c : W → Fin 1, (furediDefect H c : ℝ) = 4 * ((H.cliqueFinset 2).card : ℝ) := by
    intro c
    have h1 : (∑ u : W, ∑ v : W, if H.Adj u v then (1 : ℤ) else 0) =
        2 * (H.edgeFinset.card : ℤ) := by exact_mod_cast sum_adj_nat_eq_two_mul_card_edgeFinset H
    have h2 : (∑ u : W, ∑ v : W, if H.Adj u v ∧ c u = c v then (1 : ℤ) else 0) =
        2 * (H.edgeFinset.card : ℤ) := by
      rw [← h1]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
        simp [Subsingleton.elim (c u) (c v)]
    have h3 : (∑ u : W, ∑ v : W, if c u ≠ c v then (1 : ℤ) else 0) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ by
        simp [Subsingleton.elim (c u) (c v)]
    unfold furediDefect
    rw [h1, h2, h3, card_cliqueFinset_two]
    push_cast; ring
  apply le_antisymm
  · exact (furediPotential_le H le_rfl (fun _ ↦ 0)).trans_eq (hconst _)
  · obtain ⟨c, hc⟩ := exists_furediDefect_eq H le_rfl
    rw [← hc, hconst c]

private lemma sum_coe_set {W : Type*} (s : Finset W) (f : W → ℤ) :
    (∑ u : (s : Set W), f u.1) = ∑ u ∈ s, f u :=
  Finset.sum_bij (fun u _ ↦ u.1) (fun u _ ↦ u.2) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

private lemma sum_coe_set_two {W : Type*} (s : Finset W) (f : W → W → ℤ) :
    (∑ u : (s : Set W), ∑ v : (s : Set W), f u.1 v.1) = ∑ u ∈ s, ∑ v ∈ s, f u v := by
  trans ∑ u : (s : Set W), ∑ v ∈ s, f u.1 v
  · exact Finset.sum_congr rfl fun u _ ↦ sum_coe_set s (f u.1)
  · exact sum_coe_set s (fun u ↦ ∑ v ∈ s, f u v)

private lemma furediDefect_neighbor_step {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {j : ℕ} (x : W)
    (cx : ↑(H.neighborFinset x : Set W) → Fin j) :
    let Wx := H.neighborFinset x
    let c : W → Fin (j + 1) := fun u ↦
      if hu : u ∈ Wx then (cx ⟨u, hu⟩).castSucc else Fin.last j
    furediDefect H c = furediDefect (H.induce (Wx : Set W)) cx +
      2 * ∑ u ∈ Finset.univ \ Wx, ((H.degree u : ℤ) - (H.degree x : ℤ)) := by
  intro Wx c
  let Rx := Finset.univ \ Wx
  have hdisj : Disjoint Wx Rx := Finset.disjoint_sdiff
  have hunion : Wx ∪ Rx = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hc_W : ∀ {u : W} (hu : u ∈ Wx), c u = (cx ⟨u, hu⟩).castSucc := fun {u} hu ↦ by simp [c, hu]
  have hc_R : ∀ {u : W} (hu : u ∈ Rx), c u = Fin.last j := fun {u} hu ↦ by
    simp [c, (Finset.mem_sdiff.mp hu).2]
  have split_sum : ∀ g : W → W → ℤ,
      (∑ u : W, ∑ v : W, g u v) =
        (∑ u ∈ Wx, ∑ v ∈ Wx, g u v) + (∑ u ∈ Wx, ∑ v ∈ Rx, g u v) +
        (∑ u ∈ Rx, ∑ v ∈ Wx, g u v) + (∑ u ∈ Rx, ∑ v ∈ Rx, g u v) := fun g ↦ by
    rw [← hunion]; simp_rw [Finset.sum_union hdisj, Finset.sum_add_distrib]; ring
  have hA_WW : (∑ u ∈ Wx, ∑ v ∈ Wx, if H.Adj u v then (1 : ℤ) else 0) =
      ∑ u : (Wx : Set W), ∑ v : (Wx : Set W),
        if (H.induce (Wx : Set W)).Adj u v then (1 : ℤ) else 0 :=
    (sum_coe_set_two Wx fun u v ↦ if H.Adj u v then 1 else 0).symm
  have hA_symm : (∑ u ∈ Wx, ∑ v ∈ Rx, if H.Adj u v then (1 : ℤ) else 0) =
      ∑ u ∈ Rx, ∑ v ∈ Wx, if H.Adj u v then (1 : ℤ) else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [H.adj_comm]
  have hB_WW : (∑ u ∈ Wx, ∑ v ∈ Wx, if H.Adj u v ∧ c u = c v then (1 : ℤ) else 0) =
      ∑ u : (Wx : Set W), ∑ v : (Wx : Set W),
        if (H.induce (Wx : Set W)).Adj u v ∧ cx u = cx v then (1 : ℤ) else 0 := by
    rw [← sum_coe_set_two Wx fun u v ↦ if H.Adj u v ∧ c u = c v then 1 else 0]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    simp [hc_W u.2, hc_W v.2]
  have hB_WR : (∑ u ∈ Wx, ∑ v ∈ Rx, if H.Adj u v ∧ c u = c v then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun _ hu ↦ Finset.sum_eq_zero fun _ hv ↦ by
      simp [hc_W hu, hc_R hv, Fin.castSucc_ne_last]
  have hB_RW : (∑ u ∈ Rx, ∑ v ∈ Wx, if H.Adj u v ∧ c u = c v then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun _ hu ↦ Finset.sum_eq_zero fun _ hv ↦ by
      simp [hc_R hu, hc_W hv, (Fin.castSucc_ne_last _).symm]
  have hB_RR : (∑ u ∈ Rx, ∑ v ∈ Rx, if H.Adj u v ∧ c u = c v then (1 : ℤ) else 0) =
      ∑ u ∈ Rx, ∑ v ∈ Rx, if H.Adj u v then (1 : ℤ) else 0 :=
    Finset.sum_congr rfl fun _ hu ↦ Finset.sum_congr rfl fun _ hv ↦ by simp [hc_R hu, hc_R hv]
  have hC_WW : (∑ u ∈ Wx, ∑ v ∈ Wx, if c u ≠ c v then (1 : ℤ) else 0) =
      ∑ u : (Wx : Set W), ∑ v : (Wx : Set W), if cx u ≠ cx v then (1 : ℤ) else 0 := by
    rw [← sum_coe_set_two Wx fun u v ↦ if c u ≠ c v then 1 else 0]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    simp [hc_W u.2, hc_W v.2]
  have hC_WR : (∑ u ∈ Wx, ∑ v ∈ Rx, if c u ≠ c v then (1 : ℤ) else 0) =
      (Wx.card : ℤ) * (Rx.card : ℤ) := by
    rw [Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl (g := fun _ ↦ (1 : ℤ)) fun v hv ↦ by
      simp [hc_W hu, hc_R hv, Fin.castSucc_ne_last]]
    simp
  have hC_RW : (∑ u ∈ Rx, ∑ v ∈ Wx, if c u ≠ c v then (1 : ℤ) else 0) =
      (Rx.card : ℤ) * (Wx.card : ℤ) := by
    rw [Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl (g := fun _ ↦ (1 : ℤ)) fun v hv ↦ by
      simp [hc_R hu, hc_W hv, (Fin.castSucc_ne_last _).symm]]
    simp
  have hC_RR : (∑ u ∈ Rx, ∑ v ∈ Rx, if c u ≠ c v then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun _ hu ↦ Finset.sum_eq_zero fun _ hv ↦ by simp [hc_R hu, hc_R hv]
  have hdeg_R : (∑ u ∈ Rx, ∑ v ∈ Wx, if H.Adj u v then (1 : ℤ) else 0) +
      (∑ u ∈ Rx, ∑ v ∈ Rx, if H.Adj u v then (1 : ℤ) else 0) =
      ∑ u ∈ Rx, (H.degree u : ℤ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_union hdisj, hunion, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hnat : (∑ v : W, if H.Adj u v then (1 : ℕ) else 0) = (H.neighborFinset u).card := by
      rw [← Finset.card_filter]; congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
    exact_mod_cast hnat
  have hdeg_x : ∑ _u ∈ Rx, (H.degree x : ℤ) = (Rx.card : ℤ) * (Wx.card : ℤ) := by
    rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
  unfold furediDefect
  rw [split_sum (fun u v ↦ if H.Adj u v then 1 else 0),
    split_sum (fun u v ↦ if H.Adj u v ∧ c u = c v then 1 else 0),
    split_sum (fun u v ↦ if c u ≠ c v then 1 else 0),
    hA_WW, hA_symm, hB_WW, hB_WR, hB_RW, hB_RR, hC_WW, hC_WR, hC_RW, hC_RR,
    Finset.sum_sub_distrib, hdeg_x]
  linarith [hdeg_R]

private lemma pow_sub_mul_sub_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    0 ≤ (a ^ k - b ^ k) * (a - b) := by
  rcases le_total a b with hab | hba
  · nlinarith [pow_le_pow_left₀ ha hab k]
  · nlinarith [pow_le_pow_left₀ hb hba k]

private lemma sum_deg_pow_mul_furediPotential_succ_le {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {j : ℕ} (hj : 1 ≤ j) :
    (∑ x : W, (H.degree x : ℝ) ^ (j - 1)) * furediPotential H (j + 1) (by omega) ≤
      ∑ x : W, (H.degree x : ℝ) ^ (j - 1) *
        furediPotential (H.induce (H.neighborFinset x : Set W)) j hj := by
  classical
  have hvert : ∀ x : W,
      (H.degree x : ℝ) ^ (j - 1) * furediPotential H (j + 1) (by omega) ≤
        (H.degree x : ℝ) ^ (j - 1) *
          furediPotential (H.induce (H.neighborFinset x : Set W)) j hj +
        2 * ∑ u ∈ Finset.univ \ H.neighborFinset x,
          (H.degree x : ℝ) ^ (j - 1) * ((H.degree u : ℝ) - (H.degree x : ℝ)) := fun x ↦ by
    obtain ⟨cx, hcx⟩ := exists_furediDefect_eq (H.induce (H.neighborFinset x : Set W)) hj
    let c : W → Fin (j + 1) := fun u ↦
      if hu : u ∈ H.neighborFinset x then (cx ⟨u, hu⟩).castSucc else Fin.last j
    have hstep : furediDefect H c = furediDefect (H.induce (H.neighborFinset x : Set W)) cx +
        2 * ∑ u ∈ Finset.univ \ H.neighborFinset x, ((H.degree u : ℤ) - (H.degree x : ℤ)) :=
      furediDefect_neighbor_step H x cx
    have hid : (furediDefect H c : ℝ) =
        furediPotential (H.induce (H.neighborFinset x : Set W)) j hj +
          2 * ∑ u ∈ Finset.univ \ H.neighborFinset x, ((H.degree u : ℝ) - (H.degree x : ℝ)) := by
      rw [← hcx, hstep]; push_cast; rfl
    have hmul := mul_le_mul_of_nonneg_left
      ((furediPotential_le H (by omega : 1 ≤ j + 1) c).trans_eq hid)
      (by positivity : 0 ≤ (H.degree x : ℝ) ^ (j - 1))
    rwa [mul_add, ← mul_assoc, mul_comm ((H.degree x : ℝ) ^ (j - 1)) 2, mul_assoc,
      Finset.mul_sum] at hmul
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hvert x
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  let g : W → W → ℝ := fun x u ↦
    if ¬ H.Adj x u then (H.degree x : ℝ) ^ (j - 1) * ((H.degree u : ℝ) - (H.degree x : ℝ)) else 0
  have hg_eq : (∑ x : W, ∑ u ∈ Finset.univ \ H.neighborFinset x,
      (H.degree x : ℝ) ^ (j - 1) * ((H.degree u : ℝ) - (H.degree x : ℝ))) =
      ∑ x : W, ∑ u : W, g x u :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [← Finset.sum_filter]; congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
  have hg_nonpos : ∑ x : W, ∑ u : W, g x u ≤ 0 := by
    have hpair : 2 * ∑ x : W, ∑ u : W, g x u = ∑ x : W, ∑ u : W, (g x u + g u x) := by
      have hcomm : (∑ x : W, ∑ u : W, g x u) = ∑ x : W, ∑ u : W, g u x := Finset.sum_comm
      calc 2 * ∑ x : W, ∑ u : W, g x u
          = (∑ x : W, ∑ u : W, g x u) + ∑ x : W, ∑ u : W, g u x := by linarith
        _ = ∑ x : W, ∑ u : W, (g x u + g u x) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_add_distrib).symm
    have hterm_le : ∀ x u : W, g x u + g u x ≤ 0 := fun x u ↦ by
      by_cases hadj : H.Adj x u
      · simp [g, hadj, hadj.symm]
      · have hadj' : ¬ H.Adj u x := fun h ↦ hadj h.symm
        simp only [g, hadj, hadj', not_false_eq_true, ↓reduceIte]
        linarith [pow_sub_mul_sub_nonneg (Nat.cast_nonneg (H.degree u))
          (Nat.cast_nonneg (H.degree x)) (j - 1)]
    linarith [Finset.sum_nonpos fun x (_ : x ∈ Finset.univ) ↦
      Finset.sum_nonpos fun u (_ : u ∈ Finset.univ) ↦ hterm_le x u]
  rw [hg_eq] at hsum
  linarith

private lemma furediPotential_succ_le_avg {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (j : ℕ) :
    (j + 1 : ℝ) * furediPotential H (j + 1) (by omega) ≤
      2 * (j + 2 : ℝ) * (H.edgeFinset.card : ℝ) -
        (j : ℝ) * (Fintype.card W : ℝ) * ((Fintype.card W : ℝ) - 1) := by
  classical
  let M : ℝ := (Fintype.card (W → Fin (j + 1)) : ℝ)
  have hM_pos : 0 < M := by dsimp only [M]; rw [Fintype.card_fun, Fintype.card_fin]; positivity
  have hpair_eq : ∀ {u v : W}, u ≠ v →
      (j + 1 : ℝ) * (∑ c : W → Fin (j + 1), if c u = c v then (1 : ℝ) else 0) = M ∧
      (j + 1 : ℝ) * (∑ c : W → Fin (j + 1), if c u ≠ c v then (1 : ℝ) else 0) = (j : ℝ) * M := by
    intro u v huv
    let eu : (W → Fin (j + 1)) ≃ Fin (j + 1) × ({w : W // w ≠ u} → Fin (j + 1)) :=
      { toFun := fun c ↦ (c u, fun w ↦ c w.1)
        invFun := fun p w ↦ if hw : w = u then p.1 else p.2 ⟨w, hw⟩
        left_inv := fun c ↦ by ext w; by_cases hw : w = u <;> simp [hw]
        right_inv := fun ⟨a, g⟩ ↦ by
          ext
          · simp
          · rename_i w; simp [w.2] }
    let R : ℝ := (Fintype.card ({w : W // w ≠ u} → Fin (j + 1)) : ℝ)
    have hM_split : M = (j + 1 : ℝ) * R := by
      have hcard := Fintype.card_congr eu
      rw [Fintype.card_prod, Fintype.card_fin] at hcard
      dsimp only [M, R]; exact_mod_cast hcard
    let v' : {w : W // w ≠ u} := ⟨v, huv.symm⟩
    have heq_sum : (∑ c : W → Fin (j + 1), if c u = c v then (1 : ℝ) else 0) = R := by
      rw [Fintype.sum_equiv eu _ (fun p ↦ if p.1 = p.2 v' then (1 : ℝ) else 0)
        (fun c ↦ by simp [eu, v']), Fintype.sum_prod_type_right,
        Finset.sum_congr rfl fun g _ ↦ (by simp :
          (∑ a : Fin (j + 1), if a = g v' then (1 : ℝ) else 0) = 1),
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hne_sum : (∑ c : W → Fin (j + 1), if c u ≠ c v then (1 : ℝ) else 0) = (j : ℝ) * R := by
      have htot : ∀ c : W → Fin (j + 1),
          (if c u = c v then (1 : ℝ) else 0) + (if c u ≠ c v then (1 : ℝ) else 0) = 1 :=
        fun c ↦ by by_cases h : c u = c v <;> simp [h]
      have hsum_tot : (∑ c : W → Fin (j + 1), if c u = c v then (1 : ℝ) else 0) +
          (∑ c : W → Fin (j + 1), if c u ≠ c v then (1 : ℝ) else 0) = M := by
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun c _ ↦ htot c,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have hM_add : M = (j : ℝ) * R + R := by rw [hM_split]; ring
      linarith
    exact ⟨by rw [heq_sum, hM_split], by rw [hne_sum, hM_split]; ring⟩
  have hsum_inf : M * furediPotential H (j + 1) (by omega) ≤
      ∑ c : W → Fin (j + 1), (furediDefect H c : ℝ) := by
    have hle := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) ↦
      furediPotential_le H (by omega : 1 ≤ j + 1) c
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, M] using hle
  have hsum_defect :
      (j + 1 : ℝ) * ∑ c : W → Fin (j + 1), (furediDefect H c : ℝ) =
        M * (2 * (j + 2 : ℝ) * (H.edgeFinset.card : ℝ) -
          (j : ℝ) * (Fintype.card W : ℝ) * ((Fintype.card W : ℝ) - 1)) := by
    have hcast : ∀ c : W → Fin (j + 1), (furediDefect H c : ℝ) =
        (∑ u : W, ∑ v : W, if H.Adj u v then (1 : ℝ) else 0) +
        (∑ u : W, ∑ v : W, if H.Adj u v ∧ c u = c v then (1 : ℝ) else 0) -
        (∑ u : W, ∑ v : W, if c u ≠ c v then (1 : ℝ) else 0) := fun _ ↦ by
      unfold furediDefect; push_cast; rfl
    simp_rw [hcast, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hadj_r : (∑ u : W, ∑ v : W, if H.Adj u v then (1 : ℝ) else 0) =
        2 * (H.edgeFinset.card : ℝ) := by exact_mod_cast sum_adj_nat_eq_two_mul_card_edgeFinset H
    have hS1 : (∑ _c : W → Fin (j + 1), ∑ u : W, ∑ v : W, if H.Adj u v then (1 : ℝ) else 0) =
        M * (2 * (H.edgeFinset.card : ℝ)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hadj_r]
    have hS2 : (j + 1 : ℝ) *
        (∑ c : W → Fin (j + 1), ∑ u : W, ∑ v : W, if H.Adj u v ∧ c u = c v then (1 : ℝ) else 0) =
        M * (2 * (H.edgeFinset.card : ℝ)) := by
      simp_rw [ite_and]; rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (W → Fin (j + 1))))]
      rw [Finset.mul_sum]
      have hrow : ∀ u : W, (j + 1 : ℝ) *
          (∑ v : W, ∑ c : W → Fin (j + 1),
            if H.Adj u v then if c u = c v then (1 : ℝ) else 0 else 0) =
          M * ∑ v : W, if H.Adj u v then (1 : ℝ) else 0 := fun u ↦ by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hadj : H.Adj u v
        · simp only [hadj, ↓reduceIte, mul_one]; exact (hpair_eq hadj.ne).1
        · simp [hadj]
      simp_rw [hrow, ← Finset.mul_sum, hadj_r]
    have hS3 : (j + 1 : ℝ) *
        (∑ c : W → Fin (j + 1), ∑ u : W, ∑ v : W, if c u ≠ c v then (1 : ℝ) else 0) =
        M * ((j : ℝ) * (Fintype.card W : ℝ) * ((Fintype.card W : ℝ) - 1)) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (W → Fin (j + 1))))]
      rw [Finset.mul_sum]
      have hrow : ∀ u : W, (j + 1 : ℝ) *
          (∑ v : W, ∑ c : W → Fin (j + 1), if c u ≠ c v then (1 : ℝ) else 0) =
          ((Fintype.card W : ℝ) - 1) * ((j : ℝ) * M) := fun u ↦ by
        rw [Finset.mul_sum]
        have hv_eq : (∑ v : W, (j + 1 : ℝ) * ∑ c : W → Fin (j + 1),
            if c u ≠ c v then (1 : ℝ) else 0) =
            ∑ v : W, if u ≠ v then (j : ℝ) * M else 0 :=
          Finset.sum_congr rfl fun v _ ↦ by
            by_cases huv : u = v
            · subst huv; simp
            · simp only [Ne, huv, not_false_eq_true, ↓reduceIte]; exact (hpair_eq huv).2
        rw [hv_eq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hflt : (Finset.univ.filter fun v : W ↦ u ≠ v) = Finset.univ.erase u := by
          ext v; simp [eq_comm]
        rw [hflt, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
          Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨u⟩), Nat.cast_one]
      simp_rw [hrow]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    rw [mul_sub, mul_add, hS1, hS2, hS3]; ring
  have hmul := mul_le_mul_of_nonneg_left hsum_inf (by positivity : 0 ≤ (j + 1 : ℝ))
  rw [hsum_defect] at hmul
  exact le_of_mul_le_mul_left (by linarith) hM_pos

/-! #### 3.2. Independent-Set `N`-Blow-Up -/

private def blowup {W : Type*} (H : SimpleGraph W) (N : ℕ) : SimpleGraph (W × Fin N) where
  Adj p q := H.Adj p.1 q.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun p h ↦ H.loopless.irrefl p.1 h⟩

private instance instDecidableRelBlowup {W : Type*} (H : SimpleGraph W) [DecidableRel H.Adj]
    (N : ℕ) : DecidableRel (blowup H N).Adj :=
  fun p q ↦ inferInstanceAs (Decidable (H.Adj p.1 q.1))

private lemma blowup_degree {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (N : ℕ) (p : W × Fin N) :
    (blowup H N).degree p = H.degree p.1 * N := by
  classical
  have hnb : (blowup H N).neighborFinset p = H.neighborFinset p.1 ×ˢ Finset.univ := by
    ext ⟨u, i⟩
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_product, SimpleGraph.mem_neighborFinset]
    simp [blowup]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_product, Finset.card_univ,
    Fintype.card_fin, SimpleGraph.card_neighborFinset_eq_degree]

private lemma blowup_card_edgeFinset {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (N : ℕ) :
    (blowup H N).edgeFinset.card = N ^ 2 * H.edgeFinset.card := by
  classical
  have h2B := (blowup H N).sum_degrees_eq_twice_card_edges
  simp_rw [blowup_degree] at h2B
  rw [Fintype.sum_prod_type] at h2B
  have hinner : ∀ u : W, (∑ _i : Fin N, H.degree u * N) = N ^ 2 * H.degree u := fun u ↦ by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  simp_rw [hinner, ← Finset.mul_sum, H.sum_degrees_eq_twice_card_edges] at h2B
  refine Nat.eq_of_mul_eq_mul_left zero_lt_two ?_
  rw [← h2B]; ring

private def blowupInduceNeighborIso {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (N : ℕ) (p : W × Fin N) :
    (blowup H N).induce ((blowup H N).neighborFinset p : Set (W × Fin N)) ≃g
      blowup (H.induce (H.neighborFinset p.1 : Set W)) N where
  toFun q := (⟨q.1.1, (SimpleGraph.mem_neighborFinset H p.1 q.1.1).mpr
    ((SimpleGraph.mem_neighborFinset (blowup H N) p q.1).mp q.2)⟩, q.1.2)
  invFun r := ⟨(r.1.1, r.2), (SimpleGraph.mem_neighborFinset (blowup H N) p (r.1.1, r.2)).mpr
    ((SimpleGraph.mem_neighborFinset H p.1 r.1.1).mp r.1.2)⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  map_rel_iff' := Iff.rfl

private lemma blowup_card_cliqueFinset {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (N : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ((blowup H N).cliqueFinset k).card = N ^ k * (H.cliqueFinset k).card := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m generalizing W with
  | zero =>
    rw [Nat.add_zero, pow_one, card_cliqueFinset_one, card_cliqueFinset_one,
      Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]
  | succ m ih =>
    have hstepB := mul_card_cliqueFinset_eq_sum_neighbor (blowup H N) (m + 1)
    have hstepH := mul_card_cliqueFinset_eq_sum_neighbor H (m + 1)
    have hterm : ∀ p : W × Fin N,
        (((blowup H N).induce ((blowup H N).neighborFinset p : Set _)).cliqueFinset
          (m + 1)).card =
          N ^ (1 + m) * ((H.induce (H.neighborFinset p.1 : Set W)).cliqueFinset (m + 1)).card :=
      fun p ↦ by
        rw [card_cliqueFinset_eq_of_iso (blowupInduceNeighborIso H N p) (m + 1),
          Nat.add_comm m 1, ih (H.induce (H.neighborFinset p.1 : Set W)) (by omega)]
    simp_rw [hterm] at hstepB
    rw [Fintype.sum_prod_type] at hstepB
    have hinner : ∀ v : W,
        (∑ _i : Fin N, N ^ (1 + m) *
          ((H.induce (H.neighborFinset v : Set W)).cliqueFinset (m + 1)).card) =
        N ^ (1 + (m + 1)) *
          ((H.induce (H.neighborFinset v : Set W)).cliqueFinset (m + 1)).card := fun v ↦ by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← mul_assoc,
        show N * N ^ (1 + m) = N ^ (1 + (m + 1)) by rw [← pow_succ', Nat.add_assoc]]
    simp_rw [hinner, ← Finset.mul_sum, ← hstepH] at hstepB
    rw [show 1 + (m + 1) = m + 1 + 1 by omega]
    refine Nat.eq_of_mul_eq_mul_left (by omega : 0 < m + 1 + 1) ?_
    rw [hstepB]; ring

private lemma blowup_minMonoEdges_ge {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (N : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    N ^ 2 * minMonoEdges H r hr ≤ minMonoEdges (blowup H N) r hr := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  obtain ⟨cB, hcB⟩ := exists_coloring_card_eq_minMonoEdges (blowup H N) r hr
  rw [← hcB]
  by_cases hW2 : Fintype.card W ≤ 1
  · have hempty : H.edgeFinset = ∅ := by
      ext e; induction e using Sym2.ind with | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.notMem_empty,
        iff_false]
      intro hadj
      have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp hW2
      exact hadj.ne (Subsingleton.elim u v)
    have hle := minMonoEdges_le H r hr (fun _ ↦ ⟨0, hr⟩)
    have hsub := monoEdgeFinset_subset H (fun _ ↦ ⟨0, hr⟩)
    rw [hempty, Finset.subset_empty] at hsub
    have hmin0 : minMonoEdges H r hr = 0 := by simpa [hsub] using hle
    simp [hmin0]
  · push Not at hW2
    have hlow : N ^ Fintype.card W * (2 * minMonoEdges H r hr) ≤
        ∑ f : W → Fin N, 2 * (monoEdgeFinset H (fun v ↦ cB (v, f v))).card := by
      have hle := Finset.sum_le_sum fun (f : W → Fin N) (_ : f ∈ Finset.univ) ↦
        Nat.mul_le_mul_left 2 (minMonoEdges_le H r hr (fun v ↦ cB (v, f v)))
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        smul_eq_mul] using hle
    have hpair : ∀ {u v : W}, u ≠ v →
        (∑ f : W → Fin N, if cB (u, f u) = cB (v, f v) then 1 else 0) =
          N ^ (Fintype.card W - 2) *
            ∑ a : Fin N, ∑ b : Fin N, if cB (u, a) = cB (v, b) then 1 else 0 := by
      intro u v huv
      let euv : (W → Fin N) ≃ (Fin N × Fin N) × ({w : W // w ≠ u ∧ w ≠ v} → Fin N) :=
        { toFun := fun f ↦ ((f u, f v), fun w ↦ f w.1)
          invFun := fun p w ↦
            if hwu : w = u then p.1.1 else if hwv : w = v then p.1.2 else p.2 ⟨w, hwu, hwv⟩
          left_inv := fun f ↦ by
            ext w
            by_cases hwu : w = u
            · subst hwu; simp
            · by_cases hwv : w = v
              · subst hwv; simp [hwu]
              · simp [hwu, hwv]
          right_inv := fun ⟨⟨a, b⟩, g⟩ ↦ by
            ext
            · simp
            · simp [huv.symm]
            · rename_i w; simp [w.2.1, w.2.2] }
      have hcard_rest : Fintype.card ({w : W // w ≠ u ∧ w ≠ v} → Fin N) =
          N ^ (Fintype.card W - 2) := by
        rw [Fintype.card_fun, Fintype.card_fin]
        congr 1
        have hsub : Fintype.card {w : W // w ≠ u ∧ w ≠ v} =
            ((Finset.univ.erase u).erase v).card := by
          rw [Fintype.card_subtype]; congr 1; ext w; simp [and_comm]
        rw [hsub, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
        omega
      rw [Fintype.sum_equiv euv _ (fun p ↦ if cB (u, p.1.1) = cB (v, p.1.2) then 1 else 0)
        (fun f ↦ by simp [euv]), Fintype.sum_prod_type_right]
      trans ∑ _y : {w : W // w ≠ u ∧ w ≠ v} → Fin N,
        ∑ a : Fin N, ∑ b : Fin N, if cB (u, a) = cB (v, b) then 1 else 0
      · exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type
          (fun x : _ × _ ↦ if cB (u, x.1) = cB (v, x.2) then 1 else 0)
      · rw [Finset.sum_const, Finset.card_univ, hcard_rest, smul_eq_mul]
    have hexact : (∑ f : W → Fin N, 2 * (monoEdgeFinset H (fun v ↦ cB (v, f v))).card) =
        N ^ (Fintype.card W - 2) * (2 * (monoEdgeFinset (blowup H N) cB).card) := by
      simp_rw [two_mul_card_monoEdgeFinset H, ite_and]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (W → Fin N)))]
      have hrow : ∀ u v : W,
          (∑ f : W → Fin N, if H.Adj u v then if cB (u, f u) = cB (v, f v) then 1 else 0 else 0) =
            N ^ (Fintype.card W - 2) *
              ∑ a : Fin N, ∑ b : Fin N,
                if H.Adj u v ∧ cB (u, a) = cB (v, b) then 1 else 0 := fun u v ↦ by
        by_cases hadj : H.Adj u v
        · simp only [hadj, ↓reduceIte, true_and]; exact hpair hadj.ne
        · simp [hadj]
      simp_rw [hrow, ← Finset.mul_sum]
      congr 1
      rw [two_mul_card_monoEdgeFinset (blowup H N) cB, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp_rw [Fintype.sum_prod_type]
      exact Finset.sum_comm
    rw [hexact, show N ^ Fintype.card W = N ^ (Fintype.card W - 2) * N ^ 2 by
      rw [← pow_add, show Fintype.card W - 2 + 2 = Fintype.card W by omega]] at hlow
    have hlow' : (2 * N ^ (Fintype.card W - 2)) * (N ^ 2 * minMonoEdges H r hr) ≤
        (2 * N ^ (Fintype.card W - 2)) * (monoEdgeFinset (blowup H N) cB).card := by
      calc (2 * N ^ (Fintype.card W - 2)) * (N ^ 2 * minMonoEdges H r hr)
          = N ^ (Fintype.card W - 2) * N ^ 2 * (2 * minMonoEdges H r hr) := by ring
        _ ≤ N ^ (Fintype.card W - 2) * (2 * (monoEdgeFinset (blowup H N) cB).card) := hlow
        _ = (2 * N ^ (Fintype.card W - 2)) * (monoEdgeFinset (blowup H N) cB).card := by ring
    exact Nat.le_of_mul_le_mul_left hlow' (Nat.mul_pos zero_lt_two (Nat.pow_pos hN))

/-! #### 3.3. Power-Mean Inequality and Telescoping Induction -/

private lemma card_mul_mean_pow_le_sum_pow {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) (hs : s.Nonempty) (k : ℕ) :
    (s.card : ℝ) * ((∑ x ∈ s, f x) / (s.card : ℝ)) ^ k ≤ ∑ x ∈ s, f x ^ k := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  induction k with
  | zero => simp
  | succ k ih =>
    have hcheb : (∑ x ∈ s, f x ^ k) * (∑ y ∈ s, f y) ≤
        (s.card : ℝ) * ∑ x ∈ s, f x ^ (k + 1) := by
      have hid : 2 * ((s.card : ℝ) * (∑ x ∈ s, f x ^ (k + 1)) -
          (∑ x ∈ s, f x ^ k) * (∑ y ∈ s, f y)) =
          ∑ x ∈ s, ∑ y ∈ s, (f x ^ k - f y ^ k) * (f x - f y) := by
        have hterm : ∀ x y : α, (f x ^ k - f y ^ k) * (f x - f y) =
            (f x ^ (k + 1) + f y ^ (k + 1)) - (f x ^ k * f y + f y ^ k * f x) :=
          fun _ _ ↦ by ring
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          nsmul_eq_mul, ← Finset.mul_sum]
        have hprod1 : (∑ x ∈ s, f x ^ k * ∑ y ∈ s, f y) =
            (∑ x ∈ s, f x ^ k) * (∑ y ∈ s, f y) := (Finset.sum_mul _ _ _).symm
        have hprod2 : (∑ x ∈ s, ∑ y ∈ s, f y ^ k * f x) =
            (∑ y ∈ s, f y ^ k) * (∑ x ∈ s, f x) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ (Finset.sum_mul _ _ _).symm
        linarith
      linarith [Finset.sum_nonneg fun x hx ↦ Finset.sum_nonneg fun y hy ↦
        pow_sub_mul_sub_nonneg (hf x hx) (hf y hy) k]
    have hmean_nn : 0 ≤ (∑ x ∈ s, f x) / (s.card : ℝ) :=
      div_nonneg (Finset.sum_nonneg hf) hcard_pos.le
    calc (s.card : ℝ) * ((∑ x ∈ s, f x) / (s.card : ℝ)) ^ (k + 1)
        = ((s.card : ℝ) * ((∑ x ∈ s, f x) / (s.card : ℝ)) ^ k) *
            ((∑ x ∈ s, f x) / (s.card : ℝ)) := by rw [pow_succ]; ring
      _ ≤ (∑ x ∈ s, f x ^ k) * ((∑ x ∈ s, f x) / (s.card : ℝ)) :=
          mul_le_mul_of_nonneg_right ih hmean_nn
      _ = ((∑ x ∈ s, f x ^ k) * (∑ y ∈ s, f y)) / (s.card : ℝ) := (mul_div_assoc _ _ _).symm
      _ ≤ ((s.card : ℝ) * ∑ x ∈ s, f x ^ (k + 1)) / (s.card : ℝ) :=
          div_le_div_of_nonneg_right hcheb hcard_pos.le
      _ = ∑ x ∈ s, f x ^ (k + 1) := mul_div_cancel_left₀ _ hcard_pos.ne'

private noncomputable def furediCoeff (j : ℕ) : ℝ :=
  4 * (j : ℝ) ^ (j - 1) * ((j + 1 : ℕ) : ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ)

private lemma furediCoeff_nonneg (j : ℕ) : 0 ≤ furediCoeff j := by
  unfold furediCoeff; positivity

private lemma furediCoeff_one : furediCoeff 1 = 4 := by
  unfold furediCoeff; norm_num

private lemma furediCoeff_succ {j : ℕ} (hj : 1 ≤ j) :
    furediCoeff j * (j + 2 : ℝ) * (((j + 2 : ℝ) / (j : ℝ)) ^ (j - 1)) *
      (((j + 1 : ℝ) / (j : ℝ))) = furediCoeff (j + 1) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hfac : (j : ℝ) * ((j - 1).factorial : ℝ) = (j.factorial : ℝ) := by
    exact_mod_cast Nat.mul_factorial_pred (by omega : j ≠ 0)
  have hfac_pos : (0 : ℝ) < ((j - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  unfold furediCoeff
  simp only [Nat.add_sub_cancel]
  rw [div_pow, ← hfac]
  push_cast
  field_simp [hj_pos.ne', hfac_pos.ne']
  have hp1 : (j + 1 : ℝ) ^ j = (j + 1 : ℝ) * (j + 1 : ℝ) ^ (j - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hj]
  have hp2 : (j + 1 + 1 : ℝ) ^ j = (j + 2 : ℝ) * (j + 2 : ℝ) ^ (j - 1) := by
    rw [show (j + 1 + 1 : ℝ) = (j + 2 : ℝ) by ring, ← pow_succ', Nat.sub_add_cancel hj]
  rw [hp1, hp2]; ring

private lemma ratio_pow_le_succ_div {m j : ℕ} (hj : 1 ≤ j) (hm : 2 * j ^ 2 + 2 ≤ m) :
    ((m : ℝ) / ((m : ℝ) - 1)) ^ (j - 1) ≤ ((j + 1 : ℝ) / (j : ℝ)) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hm_ge4 : 4 ≤ m := by nlinarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge4
    linarith
  have hden_pos : 0 < 2 * (j : ℝ) - 1 := by linarith
  have h1 : (m : ℝ) / ((m : ℝ) - 1) ≤ Real.exp (1 / ((m : ℝ) - 1)) := by
    rw [show (m : ℝ) / ((m : ℝ) - 1) = 1 / ((m : ℝ) - 1) + 1 by field_simp [hm1_pos.ne']; ring]
    exact Real.add_one_le_exp _
  have h2 : ((m : ℝ) / ((m : ℝ) - 1)) ^ (j - 1) ≤
      Real.exp (((j - 1 : ℕ) : ℝ) / ((m : ℝ) - 1)) := by
    calc ((m : ℝ) / ((m : ℝ) - 1)) ^ (j - 1)
        ≤ (Real.exp (1 / ((m : ℝ) - 1))) ^ (j - 1) :=
          pow_le_pow_left₀ (by positivity) h1 (j - 1)
      _ = Real.exp (((j - 1 : ℕ) : ℝ) / ((m : ℝ) - 1)) := by rw [← Real.exp_nat_mul, mul_one_div]
  have h3 : ((j - 1 : ℕ) : ℝ) / ((m : ℝ) - 1) ≤ 1 / (2 * (j : ℝ)) := by
    rw [div_le_div_iff₀ hm1_pos (by positivity)]
    have hj_sub : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.sub_le j 1
    have hm_r : 2 * (j : ℝ) ^ 2 + 2 ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have h4 : Real.exp (1 / (2 * (j : ℝ))) ≤ (2 * (j : ℝ)) / (2 * (j : ℝ) - 1) := by
    have hexp_neg := Real.add_one_le_exp (-(1 / (2 * (j : ℝ))))
    have hlhs : -(1 / (2 * (j : ℝ))) + 1 = (2 * (j : ℝ) - 1) / (2 * (j : ℝ)) := by
      field_simp [hj_pos.ne']; ring
    rw [hlhs, Real.exp_neg] at hexp_neg
    rw [le_div_iff₀ hden_pos]
    have hmul := mul_le_mul_of_nonneg_left hexp_neg (Real.exp_pos (1 / (2 * (j : ℝ)))).le
    rw [mul_inv_cancel₀ (Real.exp_pos _).ne', ← mul_div_assoc, div_le_one (by positivity)] at hmul
    exact hmul
  have h5 : (2 * (j : ℝ)) / (2 * (j : ℝ) - 1) ≤ (j + 1 : ℝ) / (j : ℝ) := by
    rw [div_le_div_iff₀ hden_pos hj_pos]; nlinarith
  exact h2.trans ((Real.exp_le_exp.mpr h3).trans (h4.trans h5))

private lemma blowup_furediPotential_le_cliqueFinset {r : ℕ} :
    let N := 2 * r ^ 2 + 2
    ∀ {j : ℕ} (hj1 : 1 ≤ j), j ≤ r → ∀ {W : Type*} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj],
      (Fintype.card (W × Fin N) : ℝ) ^ (j - 1) * furediPotential (blowup H N) j hj1 ≤
        furediCoeff j * (((blowup H N).cliqueFinset (j + 1)).card : ℝ) := by
  intro N j hj1 hjr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj1
  induction k with
  | zero =>
    intro W _ _ H _
    simp [furediPotential_one, furediCoeff_one]
  | succ k ih =>
    intro W _ _ H _
    let j := 1 + k
    have hj_ge1 : 1 ≤ j := by omega
    have hj_le_r : j ≤ r := by omega
    let B := blowup H N
    let m := Fintype.card (W × Fin N)
    change (m : ℝ) ^ ((j + 1) - 1) * furediPotential B (j + 1) _ ≤
      furediCoeff (j + 1) * ((B.cliqueFinset (j + 2)).card : ℝ)
    rw [Nat.add_sub_cancel]
    by_cases hpos : furediPotential B (j + 1) (by omega) ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hpos).trans
        (mul_nonneg (furediCoeff_nonneg _) (Nat.cast_nonneg _))
    · push Not at hpos
      have havg := furediPotential_succ_le_avg B j
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj_ge1
      have hprod_pos : 0 < (j + 1 : ℝ) * furediPotential B (j + 1) (by omega) :=
        mul_pos (by positivity) hpos
      have hW_pos : 1 ≤ Fintype.card W := by
        by_contra hW0
        have : IsEmpty W := Fintype.card_eq_zero_iff.mp (by omega)
        have he0 : B.edgeFinset = ∅ := Finset.eq_empty_of_isEmpty _
        have hm0 : Fintype.card (W × Fin N) = 0 := Fintype.card_eq_zero
        rw [he0, hm0, Finset.card_empty, Nat.cast_zero] at havg
        linarith
      have hm_ge_N : 2 * j ^ 2 + 2 ≤ m := by
        have hm_eq : m = Fintype.card W * N := by simp [m]
        have hN_le : N ≤ m := hm_eq ▸ Nat.le_mul_of_pos_left N hW_pos
        have hj_sq : j ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hj_le_r 2
        dsimp only [N] at hN_le; omega
      have hm_ge4 : 4 ≤ m := by nlinarith
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
        have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge4
        linarith
      have hsum_deg_gt : ((j : ℝ) / (j + 2 : ℝ)) * (m : ℝ) * ((m : ℝ) - 1) <
          ∑ p : W × Fin N, (B.degree p : ℝ) := by
        have h2e : (∑ p : W × Fin N, (B.degree p : ℝ)) = 2 * (B.edgeFinset.card : ℝ) := by
          exact_mod_cast B.sum_degrees_eq_twice_card_edges
        rw [h2e, div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        dsimp only [B, m] at havg ⊢; nlinarith
      let Sdeg : ℝ := ∑ p : W × Fin N, (B.degree p : ℝ) ^ (j - 1)
      let C_factor : ℝ := (((j + 2 : ℝ) / (j : ℝ)) ^ (j - 1)) * (((j + 1 : ℝ) / (j : ℝ)))
      have hB_ne : (Finset.univ : Finset (W × Fin N)).Nonempty :=
        Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega : 0 < m))
      have hpmean := card_mul_mean_pow_le_sum_pow Finset.univ
        (fun p _ ↦ Nat.cast_nonneg (B.degree p)) hB_ne (j - 1)
      rw [Finset.card_univ] at hpmean
      have hmean_ge : ((j : ℝ) / (j + 2 : ℝ)) * ((m : ℝ) - 1) ≤
          (∑ p : W × Fin N, (B.degree p : ℝ)) / (m : ℝ) := by
        rw [le_div_iff₀ hm_pos]; dsimp only [m] at hsum_deg_gt; linarith
      have hSdeg_ge : (m : ℝ) * (((j : ℝ) / (j + 2 : ℝ)) * ((m : ℝ) - 1)) ^ (j - 1) ≤ Sdeg :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmean_ge (j - 1))
          hm_pos.le).trans hpmean
      have hmj_le : (m : ℝ) ^ j ≤ Sdeg * C_factor := by
        have hrat := ratio_pow_le_succ_div hj_ge1 hm_ge_N
        have hid_m : (m : ℝ) ^ j =
            ((m : ℝ) * (((j : ℝ) / (j + 2 : ℝ)) * ((m : ℝ) - 1)) ^ (j - 1)) *
              (((j + 2 : ℝ) / (j : ℝ)) ^ (j - 1)) *
              (((m : ℝ) / ((m : ℝ) - 1)) ^ (j - 1)) := by
          have hmj : (m : ℝ) ^ j = (m : ℝ) * (m : ℝ) ^ (j - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hj_ge1]
          rw [hmj, mul_pow, div_pow, div_pow, div_pow]
          field_simp [hj_pos.ne', hm1_pos.ne']
        rw [hid_m]
        have hstep1 := mul_le_mul_of_nonneg_right hSdeg_ge
          (by positivity : 0 ≤ (((j + 2 : ℝ) / (j : ℝ)) ^ (j - 1)))
        exact (mul_le_mul hstep1 hrat (by positivity) (by positivity)).trans_eq (mul_assoc _ _ _)
      have hdeg_step := sum_deg_pow_mul_furediPotential_succ_le B hj_ge1
      have hnb_bound : ∀ p : W × Fin N,
          (B.degree p : ℝ) ^ (j - 1) *
              furediPotential (B.induce (B.neighborFinset p : Set _)) j hj_ge1 ≤
            furediCoeff j *
              (((B.induce (B.neighborFinset p : Set _)).cliqueFinset (j + 1)).card : ℝ) := by
        intro p
        have hiso := blowupInduceNeighborIso H N p
        have hdeg_eq : B.degree p = Fintype.card ((H.neighborFinset p.1 : Set W) × Fin N) := by
          rw [blowup_degree, Fintype.card_prod, Fintype.card_fin]
          congr 1
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact ((Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_coe)).trans
            (Fintype.card_coe (H.neighborFinset p.1))).symm
        rw [hdeg_eq, furediPotential_eq_of_iso hiso hj_ge1,
          card_cliqueFinset_eq_of_iso hiso (j + 1)]
        exact ih hj_ge1 hj_le_r (H.induce (H.neighborFinset p.1 : Set W))
      have hsum_nb : ∑ p : W × Fin N,
          (B.degree p : ℝ) ^ (j - 1) *
            furediPotential (B.induce (B.neighborFinset p : Set _)) j hj_ge1 ≤
          furediCoeff j * ((j + 2 : ℝ) * ((B.cliqueFinset (j + 2)).card : ℝ)) := by
        calc ∑ p : W × Fin N, _
            ≤ ∑ p : W × Fin N, furediCoeff j *
                (((B.induce (B.neighborFinset p : Set _)).cliqueFinset (j + 1)).card : ℝ) :=
              Finset.sum_le_sum fun p _ ↦ hnb_bound p
          _ = furediCoeff j * ∑ p : W × Fin N,
                (((B.induce (B.neighborFinset p : Set _)).cliqueFinset (j + 1)).card : ℝ) :=
              (Finset.mul_sum _ _ _).symm
          _ = furediCoeff j * ((j + 2 : ℝ) * ((B.cliqueFinset (j + 2)).card : ℝ)) := by
              congr 1
              have hcl_r : ((j + 1 + 1 : ℕ) : ℝ) * ((B.cliqueFinset (j + 1 + 1)).card : ℝ) =
                  ∑ p : W × Fin N,
                    (((B.induce (B.neighborFinset p : Set _)).cliqueFinset (j + 1)).card : ℝ) := by
                exact_mod_cast mul_card_cliqueFinset_eq_sum_neighbor B (j + 1)
              rw [← hcl_r]; push_cast; ring
      have hC_nn : 0 ≤ C_factor := by dsimp only [C_factor]; positivity
      calc (m : ℝ) ^ j * furediPotential B (j + 1) (by omega)
          ≤ (Sdeg * C_factor) * furediPotential B (j + 1) (by omega) :=
            mul_le_mul_of_nonneg_right hmj_le hpos.le
        _ = C_factor * (Sdeg * furediPotential B (j + 1) (by omega)) := by ring
        _ ≤ C_factor * (furediCoeff j * ((j + 2 : ℝ) * ((B.cliqueFinset (j + 2)).card : ℝ))) :=
            mul_le_mul_of_nonneg_left (hdeg_step.trans hsum_nb) hC_nn
        _ = (furediCoeff j * (j + 2 : ℝ) * (((j + 2 : ℝ) / (j : ℝ)) ^ (j - 1)) *
              (((j + 1 : ℝ) / (j : ℝ)))) * ((B.cliqueFinset (j + 2)).card : ℝ) := by
            dsimp only [C_factor]; ring
        _ = furediCoeff (j + 1) * ((B.cliqueFinset (j + 2)).card : ℝ) := by
            rw [furediCoeff_succ hj_ge1]

/-! #### 3.4. Bounding `furediCoeff r` and Concluding Stability -/

private lemma pow_div_factorial_le_exp_real {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ k / (k.factorial : ℝ) ≤ Real.exp x := by
  have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
  exact (Finset.single_le_sum (f := fun i ↦ x ^ i / (i.factorial : ℝ))
    (fun _ _ ↦ by positivity) hmem).trans (Real.sum_le_exp_of_nonneg hx (k + 1))

private lemma furediCoeff_le_two_mul_exp_factorial {r : ℕ} (hr : 1 ≤ r) :
    furediCoeff r ≤ 2 * Real.exp (2 * (r : ℝ)) * (r.factorial : ℝ) := by
  by_cases hr5 : r ≤ 5
  · have hexp1 : (2.7 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
    have hexp2r : (2.7 : ℝ) ^ (2 * r) ≤ Real.exp (2 * (r : ℝ)) := by
      rw [show Real.exp (2 * (r : ℝ)) = (Real.exp 1) ^ (2 * r) by
        rw [← Real.exp_nat_mul]; push_cast; ring_nf]
      exact pow_le_pow_left₀ (by norm_num) hexp1 (2 * r)
    interval_cases r <;>
      { unfold furediCoeff; simp only [Nat.reduceSub, Nat.reduceAdd, Nat.factorial]
        push_cast at hexp2r ⊢; linarith }
  · push Not at hr5
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    have hfac1_pos : (0 : ℝ) < ((r - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hb1 := pow_div_factorial_le_exp_real hr_pos.le (r - 1)
    have hb2 := pow_div_factorial_le_exp_real hr_pos.le r
    have hb3 : (((r : ℝ) + 1) / (r : ℝ)) ^ (r - 1) ≤ 3 := by
      have hstep1 : ((r : ℝ) + 1) / (r : ℝ) ≤ Real.exp (1 / (r : ℝ)) := by
        rw [show ((r : ℝ) + 1) / (r : ℝ) = 1 / (r : ℝ) + 1 by field_simp [hr_pos.ne']; ring]
        exact Real.add_one_le_exp _
      have hstep2 : (((r : ℝ) + 1) / (r : ℝ)) ^ (r - 1) ≤
          Real.exp (((r - 1 : ℕ) : ℝ) / (r : ℝ)) :=
        (pow_le_pow_left₀ (by positivity) hstep1 (r - 1)).trans_eq
          (by rw [← Real.exp_nat_mul, mul_one_div])
      have hle1 : ((r - 1 : ℕ) : ℝ) / (r : ℝ) ≤ 1 :=
        (div_le_one hr_pos).mpr (by exact_mod_cast Nat.sub_le r 1)
      exact hstep2.trans ((Real.exp_le_exp.mpr hle1).trans
        (Real.exp_one_lt_d9.le.trans (by norm_num)))
    let P : ℝ := ((r : ℝ) ^ (r - 1) / ((r - 1).factorial : ℝ)) *
      ((r : ℝ) ^ r / (r.factorial : ℝ)) * ((((r : ℝ) + 1) / (r : ℝ)) ^ (r - 1))
    have hprod_le : P ≤ Real.exp (2 * (r : ℝ)) * 3 := by
      have h12 := (mul_le_mul hb1 hb2 (by positivity) (by positivity)).trans_eq
        (by rw [← Real.exp_add]; ring_nf :
          Real.exp (r : ℝ) * Real.exp (r : ℝ) = Real.exp (2 * (r : ℝ)))
      exact mul_le_mul h12 hb3 (by positivity) (by positivity)
    have hid : furediCoeff r = (4 / (r : ℝ)) * P * (r.factorial : ℝ) := by
      unfold furediCoeff; dsimp only [P]
      have hpow_r : (r : ℝ) ^ r = (r : ℝ) * (r : ℝ) ^ (r - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hr]
      rw [div_pow, hpow_r]; push_cast; field_simp [hr_pos.ne', hfac1_pos.ne', hfac_pos.ne']
    have h4r_le : (4 / (r : ℝ)) * 3 ≤ 2 := by
      have hr6 : (6 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 6 ≤ r from hr5)
      rw [div_mul_eq_mul_div, div_le_iff₀ hr_pos]
      linarith
    rw [hid]
    calc (4 / (r : ℝ)) * P * (r.factorial : ℝ)
        ≤ (4 / (r : ℝ)) * (Real.exp (2 * (r : ℝ)) * 3) * (r.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hprod_le (by positivity)) (by positivity)
      _ = ((4 / (r : ℝ)) * 3) * Real.exp (2 * (r : ℝ)) * (r.factorial : ℝ) := by ring
      _ ≤ 2 * Real.exp (2 * (r : ℝ)) * (r.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h4r_le (by positivity)) (by positivity)

/-- Unconditional supersaturated stability for cliques in terms of `minMonoEdges`: for every
nonempty `n`-vertex graph `G` and `r ≥ 1`, `G` contains at least
`(n ^ (r - 1) / (exp (2 * r) * r!)) * (e(G) + minMonoEdges G r hr - (1 - 1 / r) * n ^ 2 / 2)`
copies of `K_{r + 1}`. -/
theorem supersaturated_stability_minMonoEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hn : 1 ≤ Fintype.card V)
    (hr : 1 ≤ r) :
    ((Fintype.card V : ℝ) ^ (r - 1) / (Real.exp (2 * (r : ℝ)) * (r.factorial : ℝ))) *
        ((G.edgeFinset.card : ℝ) + (minMonoEdges G r hr : ℝ) -
          (1 - 1 / (r : ℝ)) * ((Fintype.card V : ℝ) ^ 2 / 2)) ≤
      ((G.cliqueFinset (r + 1)).card : ℝ) := by
  let N : ℕ := 2 * r ^ 2 + 2
  let excess : ℝ := (G.edgeFinset.card : ℝ) + (minMonoEdges G r hr : ℝ) -
    (1 - 1 / (r : ℝ)) * ((Fintype.card V : ℝ) ^ 2 / 2)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp only [N]; positivity
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hn
  have hden_pos : 0 < Real.exp (2 * (r : ℝ)) * (r.factorial : ℝ) :=
    mul_pos (Real.exp_pos _) (Nat.cast_pos.mpr (Nat.factorial_pos r))
  let B := blowup G N
  have hphi_low := two_mul_excess_le_furediPotential B hr
  have hedgeB : (B.edgeFinset.card : ℝ) = (N : ℝ) ^ 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast blowup_card_edgeFinset G N
  have hmonoB : (N : ℝ) ^ 2 * (minMonoEdges G r hr : ℝ) ≤ (minMonoEdges B r hr : ℝ) := by
    exact_mod_cast blowup_minMonoEdges_ge G N hr
  have hcardB : (Fintype.card (V × Fin N) : ℝ) = (Fintype.card V : ℝ) * (N : ℝ) := by simp
  have hexcess_B : 2 * (N : ℝ) ^ 2 * excess ≤ furediPotential B r hr := by
    rw [hedgeB, hcardB] at hphi_low; dsimp only [excess]
    linarith [mul_le_mul_of_nonneg_left hmonoB (zero_le_two (α := ℝ))]
  have htel := blowup_furediPotential_le_cliqueFinset hr le_rfl G
  have hclB : ((B.cliqueFinset (r + 1)).card : ℝ) =
      (N : ℝ) ^ (r + 1) * ((G.cliqueFinset (r + 1)).card : ℝ) := by
    exact_mod_cast blowup_card_cliqueFinset G N (by omega : 1 ≤ r + 1)
  have hcoeff := furediCoeff_le_two_mul_exp_factorial hr
  have hcomb : ((Fintype.card (V × Fin N) : ℝ) ^ (r - 1)) * (2 * (N : ℝ) ^ 2 * excess) ≤
      (2 * Real.exp (2 * (r : ℝ)) * (r.factorial : ℝ)) *
        ((N : ℝ) ^ (r + 1) * ((G.cliqueFinset (r + 1)).card : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hexcess_B
      (pow_pos (mul_pos hn_pos hN_pos) (r - 1)).le
    rw [← hcardB] at h1
    have h2 := htel.trans (mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _))
    rw [hclB] at h2; exact h1.trans h2
  rw [hcardB, mul_pow] at hcomb
  have hN_pow : (N : ℝ) ^ (r - 1) * (N : ℝ) ^ 2 = (N : ℝ) ^ (r + 1) := by
    rw [← pow_add, show r - 1 + 2 = r + 1 by omega]
  have hcomb' : (2 * (N : ℝ) ^ (r + 1)) * ((Fintype.card V : ℝ) ^ (r - 1) * excess) ≤
      (2 * (N : ℝ) ^ (r + 1)) * ((Real.exp (2 * (r : ℝ)) * (r.factorial : ℝ)) *
        ((G.cliqueFinset (r + 1)).card : ℝ)) := by
    calc (2 * (N : ℝ) ^ (r + 1)) * ((Fintype.card V : ℝ) ^ (r - 1) * excess)
        = (2 * ((N : ℝ) ^ (r - 1) * (N : ℝ) ^ 2)) *
            ((Fintype.card V : ℝ) ^ (r - 1) * excess) := by rw [hN_pow]
      _ = ((Fintype.card V : ℝ) ^ (r - 1) * (N : ℝ) ^ (r - 1)) *
            (2 * (N : ℝ) ^ 2 * excess) := by ring
      _ ≤ (2 * Real.exp (2 * (r : ℝ)) * (r.factorial : ℝ)) *
            ((N : ℝ) ^ (r + 1) * ((G.cliqueFinset (r + 1)).card : ℝ)) := hcomb
      _ = (2 * (N : ℝ) ^ (r + 1)) * ((Real.exp (2 * (r : ℝ)) * (r.factorial : ℝ)) *
            ((G.cliqueFinset (r + 1)).card : ℝ)) := by ring
  have hcancel := le_of_mul_le_mul_left hcomb' (by positivity : 0 < 2 * (N : ℝ) ^ (r + 1))
  change ((Fintype.card V : ℝ) ^ (r - 1) / (Real.exp (2 * (r : ℝ)) * (r.factorial : ℝ))) *
      excess ≤ ((G.cliqueFinset (r + 1)).card : ℝ)
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]; linarith

/-- **Lemma 6.3, BBCLMS 2017):** For positive integers
`n`, `r`, and `t`, every `n`-vertex graph `G` that is `t`-far from being `r`-partite contains at
least `(n ^ (r - 1) / (exp (2 * r) * r!)) * (e(G) + t - (1 - 1 / r) * n ^ 2 / 2)` copies of
`K_{r + 1}`. -/
theorem lemma_supersaturated_stability_cliques {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r t : ℕ} (hn : 1 ≤ Fintype.card V)
    (hr : 1 ≤ r) (ht : 1 ≤ t) (hfar : IsFarFromPartite G r t) :
    ((Fintype.card V : ℝ) ^ (r - 1) / (Real.exp (2 * (r : ℝ)) * (r.factorial : ℝ))) *
        ((G.edgeFinset.card : ℝ) + (t : ℝ) -
          (1 - 1 / (r : ℝ)) * ((Fintype.card V : ℝ) ^ 2 / 2)) ≤
      ((G.cliqueFinset (r + 1)).card : ℝ) := by
  obtain ⟨c, hc⟩ := exists_coloring_card_eq_minMonoEdges G r hr
  have hfar' := (isFarFromPartite_iff_forall_coloring G r (t - 1)).mp
    (hfar.anti_threshold (Nat.sub_le t 1)) c
  have ht_le : t ≤ minMonoEdges G r hr := by
    rw [← Nat.sub_add_cancel ht, ← hc]; exact Nat.succ_le_of_lt hfar'
  have ht_real : (t : ℝ) ≤ (minMonoEdges G r hr : ℝ) := Nat.cast_le.mpr ht_le
  have hcoef_nn : 0 ≤ (Fintype.card V : ℝ) ^ (r - 1) /
      (Real.exp (2 * (r : ℝ)) * (r.factorial : ℝ)) :=
    (div_pos (pow_pos (Nat.cast_pos.mpr hn) (r - 1))
      (mul_pos (Real.exp_pos _) (Nat.cast_pos.mpr (Nat.factorial_pos r)))).le
  exact (mul_le_mul_of_nonneg_left (by linarith) hcoef_nn).trans
    (supersaturated_stability_minMonoEdges G hn hr)

end SupersaturatedStability

end Papers.arxiv_1910_09208
