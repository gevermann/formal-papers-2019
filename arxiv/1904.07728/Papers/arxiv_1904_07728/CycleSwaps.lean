module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan Anh Pham, "On restricted colorings of
   $(d,s)$-edge colorable graphs", arXiv:1904.07728v2 (2019-05-25),
   https://arxiv.org/abs/1904.07728. Original paper copyright (c) 2019 Lan Anh Pham, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_1904_07728.Defs
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Sparse Forbidden Lists, $4$-Cycle Swaps, and Allowed Cycles

Definitions and foundational theorems for $\beta$-sparse list assignments, conflict edges,
list-avoiding proper $d$-edge colorings, $2$-colored $4$-cycle swaps, allowed cycles, and
simultaneous swaps on pairwise edge-disjoint cycles from Lan Anh Pham, *"On restricted colorings of
$(d,s)$-edge colorable graphs"*, `arXiv:1904.07728v2` (2019-05-25; Sections 1 and 2), formalized
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1904_07728.IsBetaSparse`: $\beta$-sparse list assignments of forbidden colors.
* `Papers.arxiv_1904_07728.IsConflictEdge`, `Papers.arxiv_1904_07728.AvoidsList`, and
  `Papers.arxiv_1904_07728.IsAvoidable`: conflict edges and list-avoiding proper $d$-edge
  colorings.
* `Papers.arxiv_1904_07728.swapEdgeSet` and `Papers.arxiv_1904_07728.swapCycle`: color interchange
  along an edge set or a $2$-colored $4$-cycle, preserving properness.
* `Papers.arxiv_1904_07728.IsAllowedCycle` and `Papers.arxiv_1904_07728.allowedCyclesContaining`:
  allowed $2$-colored $4$-cycles and their endpoint/list characterization.
* `Papers.arxiv_1904_07728.swapDisjointCycles`,
  `Papers.arxiv_1904_07728.isProperEdgeColoring_swapDisjointCycles`, and
  `Papers.arxiv_1904_07728.avoidsList_swapDisjointCycles`: simultaneous swaps on pairwise
  edge-disjoint cycles.
* `Papers.arxiv_1904_07728.SatisfiesPermutedConditions` and
  `Papers.arxiv_1904_07728.SatisfiesPermutedConditionsLiteral`: permuted-coloring conditions
  $(a), (b), (c)$ (repaired $> (1 - \tau) s - 1$ bound and literal $\ge (1 - \tau) s$ variant).

## Source correspondence

* Section 1 (`main.tex`, lines 95–99, 137–152): avoidable lists and $\beta$-sparse list
  assignments.
* Section 2 (`main.tex`, lines 258–295, 480–486): conflict edges, $4$-cycle swaps, allowed cycles,
  simultaneous disjoint swaps, and permuted-coloring conditions.

## Formalization notes

Both the repaired bound `SatisfiesPermutedConditions` and the literal variant
`SatisfiesPermutedConditionsLiteral` are defined here; see `PermutationLemma.lean` and
`README.md` (`## Formalization Notes`) for the `hypercubeGraph 11` counterexample and sharp repair
of Lemma 2.1(c).
-/

public section

namespace Papers.arxiv_1904_07728

open SimpleGraph

section SparseListsAndSwaps

variable {V K : Type*}

/-- A list assignment $L : E(G) \to \mathrm{Finset}(\mathrm{Fin}\, d)$ is *$\beta$-sparse* with
respect to $(s, h)$ if:
(i) $|L(e)| \le \beta s$ for each $e \in E(G)$;
(ii) at every vertex $v \in V(G)$, each color occurs in at most $\beta s$ lists of incident edges;
(iii) for every $6$-neighborhood $W$ and every standard matching $M$, each color appears at most
$\beta s$ times in lists of edges of $M \cap E(W)$. -/
def IsBetaSparse (G : SimpleGraph V) (d s : ℕ) (h : G.EdgeLabeling (Fin d)) (β : ℝ)
    (L : G.edgeSet → Finset (Fin d)) : Prop :=
  (∀ e : G.edgeSet, ((L e).card : ℝ) ≤ β * s) ∧
    (∀ (v : V) (c : Fin d),
      (Set.ncard {e : G.edgeSet | v ∈ (e : Sym2 V) ∧ c ∈ L e} : ℝ) ≤ β * s) ∧
    (∀ (e₀ : G.edgeSet) (M : Set (Sym2 V)), IsStandardMatching h M → ∀ c : Fin d,
      (Set.ncard {e : G.edgeSet |
        (e : Sym2 V) ∈ M ∩ (edgeNeighborhood G 6 e₀).edgeSet ∧ c ∈ L e} : ℝ) ≤ β * s)

lemma isBetaSparse_def (G : SimpleGraph V) (d s : ℕ) (h : G.EdgeLabeling (Fin d)) (β : ℝ)
    (L : G.edgeSet → Finset (Fin d)) :
    IsBetaSparse G d s h β L =
      ((∀ e : G.edgeSet, ((L e).card : ℝ) ≤ β * s) ∧
        (∀ (v : V) (c : Fin d),
          (Set.ncard {e : G.edgeSet | v ∈ (e : Sym2 V) ∧ c ∈ L e} : ℝ) ≤ β * s) ∧
        (∀ (e₀ : G.edgeSet) (M : Set (Sym2 V)), IsStandardMatching h M → ∀ c : Fin d,
          (Set.ncard {e : G.edgeSet |
            (e : Sym2 V) ∈ M ∩ (edgeNeighborhood G 6 e₀).edgeSet ∧ c ∈ L e} : ℝ) ≤ β * s)) := by
  rfl

@[simp, grind =]
theorem isBetaSparse_iff {G : SimpleGraph V} {d s : ℕ} {h : G.EdgeLabeling (Fin d)} {β : ℝ}
    {L : G.edgeSet → Finset (Fin d)} :
    IsBetaSparse G d s h β L ↔
      (∀ e : G.edgeSet, ((L e).card : ℝ) ≤ β * s) ∧
        (∀ (v : V) (c : Fin d),
          (Set.ncard {e : G.edgeSet | v ∈ (e : Sym2 V) ∧ c ∈ L e} : ℝ) ≤ β * s) ∧
        (∀ (e₀ : G.edgeSet) (M : Set (Sym2 V)), IsStandardMatching h M → ∀ c : Fin d,
          (Set.ncard {e : G.edgeSet |
            (e : Sym2 V) ∈ M ∩ (edgeNeighborhood G 6 e₀).edgeSet ∧ c ∈ L e} : ℝ) ≤ β * s) :=
  Iff.rfl

theorem IsBetaSparse.mono {G : SimpleGraph V} {d s : ℕ} {h : G.EdgeLabeling (Fin d)}
    {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) {L : G.edgeSet → Finset (Fin d)}
    (hL : IsBetaSparse G d s h β₁ L) : IsBetaSparse G d s h β₂ L := by
  have hmul : β₁ * (s : ℝ) ≤ β₂ * (s : ℝ) :=
    mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg s)
  exact ⟨fun e ↦ (hL.1 e).trans hmul,
    fun v c ↦ (hL.2.1 v c).trans hmul,
    fun e₀ M hM c ↦ (hL.2.2 e₀ M hM c).trans hmul⟩

/-- An edge $e \in E(G)$ is a *conflict edge* of $\varphi$ with respect to $L$ if
$\varphi(e) \in L(e)$. -/
def IsConflictEdge {G : SimpleGraph V} (L : G.edgeSet → Finset K) (φ : G.EdgeLabeling K)
    (e : G.edgeSet) : Prop :=
  φ e ∈ L e

lemma isConflictEdge_def {G : SimpleGraph V} (L : G.edgeSet → Finset K) (φ : G.EdgeLabeling K)
    (e : G.edgeSet) : IsConflictEdge L φ e = (φ e ∈ L e) := by
  rfl

@[simp, grind =]
theorem isConflictEdge_iff {G : SimpleGraph V} {L : G.edgeSet → Finset K} {φ : G.EdgeLabeling K}
    {e : G.edgeSet} : IsConflictEdge L φ e ↔ φ e ∈ L e :=
  Iff.rfl

/-- An edge coloring $\varphi$ of $G$ *avoids* $L$ if $\varphi$ is a proper edge coloring and
$\varphi(e) \notin L(e)$ for every edge $e \in E(G)$. -/
def AvoidsList (G : SimpleGraph V) (L : G.edgeSet → Finset K) (φ : G.EdgeLabeling K) : Prop :=
  G.IsProperEdgeColoring φ ∧ ∀ e : G.edgeSet, φ e ∉ L e

lemma avoidsList_def (G : SimpleGraph V) (L : G.edgeSet → Finset K) (φ : G.EdgeLabeling K) :
    AvoidsList G L φ = (G.IsProperEdgeColoring φ ∧ ∀ e : G.edgeSet, φ e ∉ L e) := by
  rfl

@[simp, grind =]
theorem avoidsList_iff {G : SimpleGraph V} {L : G.edgeSet → Finset K} {φ : G.EdgeLabeling K} :
    AvoidsList G L φ ↔ G.IsProperEdgeColoring φ ∧ ∀ e : G.edgeSet, φ e ∉ L e :=
  Iff.rfl

/-- A list assignment $L : E(G) \to \mathrm{Finset}(\mathrm{Fin}\, d)$ is *avoidable* if $G$ admits
a proper $d$-edge coloring that avoids $L$. -/
def IsAvoidable (G : SimpleGraph V) {d : ℕ} (L : G.edgeSet → Finset (Fin d)) : Prop :=
  ∃ φ : G.EdgeLabeling (Fin d), AvoidsList G L φ

lemma isAvoidable_def (G : SimpleGraph V) {d : ℕ} (L : G.edgeSet → Finset (Fin d)) :
    IsAvoidable G L = ∃ φ : G.EdgeLabeling (Fin d), AvoidsList G L φ := by
  rfl

@[simp, grind =]
theorem isAvoidable_iff {G : SimpleGraph V} {d : ℕ} {L : G.edgeSet → Finset (Fin d)} :
    IsAvoidable G L ↔ ∃ φ : G.EdgeLabeling (Fin d), AvoidsList G L φ :=
  Iff.rfl

/-- Interchange two colors $c_1, c_2$ on a subset $C \subseteq E(G)$, leaving all edges outside $C$
unchanged. -/
noncomputable def swapEdgeSet {G : SimpleGraph V} (C : Set (Sym2 V)) (c₁ c₂ : K)
    (φ : G.EdgeLabeling K) : G.EdgeLabeling K := by
  classical
  exact EdgeLabeling.mk
    (fun u v huv ↦ if s(u, v) ∈ C then Equiv.swap c₁ c₂ (φ.get u v huv) else φ.get u v huv)
    (fun u v huv ↦ by rw [Sym2.eq_swap, EdgeLabeling.get_comm u v huv.symm])

theorem swapEdgeSet_get_of_mem {G : SimpleGraph V} {C : Set (Sym2 V)} (c₁ c₂ : K)
    (φ : G.EdgeLabeling K) {u v : V} (huv : G.Adj u v) (hmem : s(u, v) ∈ C) [DecidableEq K] :
    (swapEdgeSet C c₁ c₂ φ).get u v huv = Equiv.swap c₁ c₂ (φ.get u v huv) := by
  classical
  rw [swapEdgeSet, EdgeLabeling.get_mk]
  split_ifs
  simp only [Equiv.swap_apply_def]
  split_ifs <;> rfl

theorem swapEdgeSet_get_of_notMem {G : SimpleGraph V} {C : Set (Sym2 V)} (c₁ c₂ : K)
    (φ : G.EdgeLabeling K) {u v : V} (huv : G.Adj u v) (hnmem : s(u, v) ∉ C) :
    (swapEdgeSet C c₁ c₂ φ).get u v huv = φ.get u v huv := by
  classical
  rw [swapEdgeSet, EdgeLabeling.get_mk]
  split_ifs
  rfl

theorem swapEdgeSet_apply_of_mem {G : SimpleGraph V} {C : Set (Sym2 V)} (c₁ c₂ : K)
    (φ : G.EdgeLabeling K) {e : G.edgeSet} (hmem : (e : Sym2 V) ∈ C) [DecidableEq K] :
    swapEdgeSet C c₁ c₂ φ e = Equiv.swap c₁ c₂ (φ e) := by
  obtain ⟨e_val, he⟩ := e
  induction e_val using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := by simpa using he
    simpa [EdgeLabeling.get_eq] using swapEdgeSet_get_of_mem c₁ c₂ φ huv hmem

theorem swapEdgeSet_apply_of_notMem {G : SimpleGraph V} {C : Set (Sym2 V)} (c₁ c₂ : K)
    (φ : G.EdgeLabeling K) {e : G.edgeSet} (hnmem : (e : Sym2 V) ∉ C) :
    swapEdgeSet C c₁ c₂ φ e = φ e := by
  obtain ⟨e_val, he⟩ := e
  induction e_val using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := by simpa using he
    simpa [EdgeLabeling.get_eq] using swapEdgeSet_get_of_notMem c₁ c₂ φ huv hnmem

theorem swapEdgeSet_comm {G : SimpleGraph V} (C : Set (Sym2 V)) (c₁ c₂ : K)
    (φ : G.EdgeLabeling K) :
    swapEdgeSet C c₁ c₂ φ = swapEdgeSet C c₂ c₁ φ := by
  classical
  ext u v huv
  by_cases hm : s(u, v) ∈ C
  · rw [swapEdgeSet_get_of_mem c₁ c₂ φ huv hm, swapEdgeSet_get_of_mem c₂ c₁ φ huv hm,
      Equiv.swap_comm]
  · rw [swapEdgeSet_get_of_notMem c₁ c₂ φ huv hm, swapEdgeSet_get_of_notMem c₂ c₁ φ huv hm]

/-- A *swap in $\varphi$* along a $2$-colored $4$-cycle $C$: interchanges the two colors of $C$ on
the edges of $C$ and leaves all other edges unchanged. -/
noncomputable def swapCycle {G : SimpleGraph V} (φ : G.EdgeLabeling K) (C : Set (Sym2 V)) :
    G.EdgeLabeling K := by
  classical
  exact if h : ∃ p : K × K, p.1 ≠ p.2 ∧ cycleColors φ C = {p.1, p.2} then
    swapEdgeSet C (Classical.choose h).1 (Classical.choose h).2 φ
  else φ

theorem swapCycle_eq_swapEdgeSet {G : SimpleGraph V} {φ : G.EdgeLabeling K} {C : Set (Sym2 V)}
    {c₁ c₂ : K} (hne : c₁ ≠ c₂) (hcol : cycleColors φ C = {c₁, c₂}) :
    swapCycle φ C = swapEdgeSet C c₁ c₂ φ := by
  classical
  have hex : ∃ p : K × K, p.1 ≠ p.2 ∧ cycleColors φ C = {p.1, p.2} := ⟨(c₁, c₂), hne, hcol⟩
  have hspec := Classical.choose_spec hex
  have hpair : ({(Classical.choose hex).1, (Classical.choose hex).2} : Set K) = {c₁, c₂} :=
    hspec.2.symm.trans hcol
  have hm1 : (Classical.choose hex).1 ∈ ({c₁, c₂} : Set K) := by rw [← hpair]; simp
  have hm2 : (Classical.choose hex).2 ∈ ({c₁, c₂} : Set K) := by rw [← hpair]; simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm1 hm2
  have hbody : swapEdgeSet C (Classical.choose hex).1 (Classical.choose hex).2 φ =
      swapEdgeSet C c₁ c₂ φ := by
    rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
    · exact False.elim (hspec.1 (h1.trans h2.symm))
    · rw [h1, h2]
    · rw [h1, h2, swapEdgeSet_comm]
    · exact False.elim (hspec.1 (h1.trans h2.symm))
  rw [swapCycle, dite_eq_left_of_eq_true (eq_true hex)]
  exact hbody

theorem swapCycle_apply_of_notMem {G : SimpleGraph V} (φ : G.EdgeLabeling K) (C : Set (Sym2 V))
    {e : G.edgeSet} (he : (e : Sym2 V) ∉ C) : swapCycle φ C e = φ e := by
  classical
  simp only [swapCycle]
  split_ifs with hex
  · exact swapEdgeSet_apply_of_notMem _ _ φ he
  · rfl

/-- Swapping the two colors on a $2$-colored $4$-cycle in a proper edge coloring preserves
properness. -/
theorem IsTwoColoredFourCycle.isProperEdgeColoring_swapCycle {G : SimpleGraph V}
    {φ : G.EdgeLabeling K} (hprop : G.IsProperEdgeColoring φ) {C : Set (Sym2 V)}
    (hC : IsTwoColoredFourCycle G φ C) :
    G.IsProperEdgeColoring (swapCycle φ C) := by
  classical
  rcases isTwoColoredFourCycle_iff.mp hC with ⟨u, v, z, t, huv_ne, huz_ne, hut_ne, hvz_ne,
    hvt_ne, hzt_ne, huv, hvz, hzt, htu, rfl, hc1, hc2, hne⟩
  set C₀ : Set (Sym2 V) := {s(u, v), s(v, z), s(z, t), s(t, u)}
  have hcol : cycleColors φ C₀ = {φ.get u v huv, φ.get v z hvz} :=
    IsTwoColoredFourCycle.cycleColors_eq_pair hc1 hc2
  rw [swapCycle_eq_swapEdgeSet hne hcol]
  rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj] at hprop ⊢
  intro x w₁ w₂ hw₁ hw₂ heq
  set c₁ := φ.get u v huv
  set c₂ := φ.get v z hvz
  have hC₀_vertex : ∀ {a b : V} (hab : G.Adj a b),
      (φ.get a b hab = c₁ ∨ φ.get a b hab = c₂) →
      (a = u ∨ a = v ∨ a = z ∨ a = t) → s(a, b) ∈ C₀ := by
    intro a b hab hcol_ab ha
    rcases ha with rfl | rfl | rfl | rfl
    · rcases hcol_ab with hc | hc
      · have hb : b = v := hprop a b v hab huv (by
          simpa [c₁, EdgeLabeling.get_eq] using hc)
        subst hb; simp [C₀]
      · have hb : b = t := hprop a b t hab htu.symm (by
          have hcomm : φ.get t a htu = φ.get a t htu.symm := φ.get_comm a t htu
          simpa [c₂, EdgeLabeling.get_eq] using (hc.trans hc2).trans hcomm)
        subst hb; simp [C₀, Sym2.eq_swap]
    · rcases hcol_ab with hc | hc
      · have hb : b = u := hprop a b u hab huv.symm (by
          have hcomm : φ.get u a huv = φ.get a u huv.symm := φ.get_comm a u huv
          simpa [c₁, EdgeLabeling.get_eq] using hc.trans hcomm)
        subst hb; simp [C₀, Sym2.eq_swap]
      · have hb : b = z := hprop a b z hab hvz (by
          simpa [c₂, EdgeLabeling.get_eq] using hc)
        subst hb; simp [C₀]
    · rcases hcol_ab with hc | hc
      · have hb : b = t := hprop a b t hab hzt (by
          simpa [c₁, EdgeLabeling.get_eq] using hc.trans hc1)
        subst hb; simp [C₀]
      · have hb : b = v := hprop a b v hab hvz.symm (by
          have hcomm : φ.get v a hvz = φ.get a v hvz.symm := φ.get_comm a v hvz
          simpa [c₂, EdgeLabeling.get_eq] using hc.trans hcomm)
        subst hb; simp [C₀, Sym2.eq_swap]
    · rcases hcol_ab with hc | hc
      · have hb : b = z := hprop a b z hab hzt.symm (by
          have hcomm : φ.get z a hzt = φ.get a z hzt.symm := φ.get_comm a z hzt
          simpa [c₁, EdgeLabeling.get_eq] using (hc.trans hc1).trans hcomm)
        subst hb; simp [C₀, Sym2.eq_swap]
      · have hb : b = u := hprop a b u hab htu (by
          simpa [c₂, EdgeLabeling.get_eq] using hc.trans hc2)
        subst hb; simp [C₀]
  have hget_eq : (swapEdgeSet C₀ c₁ c₂ φ).get x w₁ hw₁ =
      (swapEdgeSet C₀ c₁ c₂ φ).get x w₂ hw₂ := by
    simpa [EdgeLabeling.get_eq] using heq
  by_cases hx : x = u ∨ x = v ∨ x = z ∨ x = t
  · have hact : ∀ {w : V} (hw : G.Adj x w),
        (swapEdgeSet C₀ c₁ c₂ φ).get x w hw = Equiv.swap c₁ c₂ (φ.get x w hw) := by
      intro w hw
      by_cases hm : s(x, w) ∈ C₀
      · exact swapEdgeSet_get_of_mem c₁ c₂ φ hw hm
      · rw [swapEdgeSet_get_of_notMem c₁ c₂ φ hw hm]
        symm
        apply Equiv.swap_apply_of_ne_of_ne
        · intro hc; exact hm (hC₀_vertex hw (Or.inl hc) hx)
        · intro hc; exact hm (hC₀_vertex hw (Or.inr hc) hx)
    rw [hact hw₁, hact hw₂] at hget_eq
    have hφ_eq := (Equiv.swap c₁ c₂).injective hget_eq
    exact hprop x w₁ w₂ hw₁ hw₂ (by simpa [EdgeLabeling.get_eq] using hφ_eq)
  · have hnot : ∀ w : V, s(x, w) ∉ C₀ := by
      intro w hm
      simp only [C₀, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hm
      rcases hm with (⟨rfl, -⟩ | ⟨rfl, -⟩) | (⟨rfl, -⟩ | ⟨rfl, -⟩) |
          (⟨rfl, -⟩ | ⟨rfl, -⟩) | (⟨rfl, -⟩ | ⟨rfl, -⟩) <;>
        exact hx (by tauto)
    rw [swapEdgeSet_get_of_notMem c₁ c₂ φ hw₁ (hnot w₁),
      swapEdgeSet_get_of_notMem c₁ c₂ φ hw₂ (hnot w₂)] at hget_eq
    exact hprop x w₁ w₂ hw₁ hw₂ (by simpa [EdgeLabeling.get_eq] using hget_eq)

/-- A $4$-cycle $C$ in $G$ is an *allowed cycle* under $\varphi$ with respect to $L$ if $C$ is a
$2$-colored $4$-cycle under $\varphi$ and swapping colors on $C$ yields a proper coloring in which
none of the edges of $C$ is a conflict edge. -/
def IsAllowedCycle (G : SimpleGraph V) (L : G.edgeSet → Finset K) (φ : G.EdgeLabeling K)
    (C : Set (Sym2 V)) : Prop :=
  IsTwoColoredFourCycle G φ C ∧
    G.IsProperEdgeColoring (swapCycle φ C) ∧
    ∀ e : G.edgeSet, (e : Sym2 V) ∈ C → ¬ IsConflictEdge L (swapCycle φ C) e

lemma isAllowedCycle_def (G : SimpleGraph V) (L : G.edgeSet → Finset K) (φ : G.EdgeLabeling K)
    (C : Set (Sym2 V)) :
    IsAllowedCycle G L φ C =
      (IsTwoColoredFourCycle G φ C ∧
        G.IsProperEdgeColoring (swapCycle φ C) ∧
        ∀ e : G.edgeSet, (e : Sym2 V) ∈ C → ¬ IsConflictEdge L (swapCycle φ C) e) := by
  rfl

@[simp, grind =]
theorem isAllowedCycle_iff {G : SimpleGraph V} {L : G.edgeSet → Finset K} {φ : G.EdgeLabeling K}
    {C : Set (Sym2 V)} :
    IsAllowedCycle G L φ C ↔
      IsTwoColoredFourCycle G φ C ∧
        G.IsProperEdgeColoring (swapCycle φ C) ∧
        ∀ e : G.edgeSet, (e : Sym2 V) ∈ C → ¬ IsConflictEdge L (swapCycle φ C) e :=
  Iff.rfl

/-- Characterization of an allowed cycle $C = \{uv, vz, zt, tu\}$ under a proper coloring $\varphi$:
swapping $c_1 = \varphi(uv) = \varphi(zt)$ and $c_2 = \varphi(vz) = \varphi(tu)$ avoids $L$ on $C$
iff $c_2 \notin L(uv) \cup L(zt)$ and $c_1 \notin L(vz) \cup L(tu)$. -/
theorem isAllowedCycle_rooted_iff {G : SimpleGraph V} {L : G.edgeSet → Finset K}
    {φ : G.EdgeLabeling K} (hprop : G.IsProperEdgeColoring φ)
    {u v z t : V} (h1 : u ≠ v) (h2 : u ≠ z) (h3 : u ≠ t) (h4 : v ≠ z) (h5 : v ≠ t) (h6 : z ≠ t)
    (huv : G.Adj u v) (hvz : G.Adj v z) (hzt : G.Adj z t) (htu : G.Adj t u)
    (hc1 : φ.get u v huv = φ.get z t hzt) (hc2 : φ.get v z hvz = φ.get t u htu)
    (hne : φ.get u v huv ≠ φ.get v z hvz) :
    IsAllowedCycle G L φ {s(u, v), s(v, z), s(z, t), s(t, u)} ↔
      φ.get v z hvz ∉ L ⟨s(u, v), huv⟩ ∧
      φ.get v z hvz ∉ L ⟨s(z, t), hzt⟩ ∧
      φ.get u v huv ∉ L ⟨s(v, z), hvz⟩ ∧
      φ.get u v huv ∉ L ⟨s(t, u), htu⟩ := by
  classical
  set C₀ : Set (Sym2 V) := {s(u, v), s(v, z), s(z, t), s(t, u)}
  have hC : IsTwoColoredFourCycle G φ C₀ :=
    isTwoColoredFourCycle_iff.mpr
      ⟨u, v, z, t, h1, h2, h3, h4, h5, h6, huv, hvz, hzt, htu, rfl, hc1, hc2, hne⟩
  have hcol := IsTwoColoredFourCycle.cycleColors_eq_pair hc1 hc2
  have hswap := swapCycle_eq_swapEdgeSet (C := C₀) hne hcol
  rw [isAllowedCycle_iff]
  constructor
  · rintro ⟨-, -, hall⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h0 := hall ⟨s(u, v), huv⟩ (by simp [C₀])
      rw [isConflictEdge_iff, hswap, swapEdgeSet_apply_of_mem _ _ φ (by simp [C₀]),
        ← EdgeLabeling.get_eq φ u v huv, Equiv.swap_apply_left] at h0
      exact h0
    · have h0 := hall ⟨s(z, t), hzt⟩ (by simp [C₀])
      rw [isConflictEdge_iff, hswap, swapEdgeSet_apply_of_mem _ _ φ (by simp [C₀]),
        ← EdgeLabeling.get_eq φ z t hzt, ← hc1, Equiv.swap_apply_left] at h0
      exact h0
    · have h0 := hall ⟨s(v, z), hvz⟩ (by simp [C₀])
      rw [isConflictEdge_iff, hswap, swapEdgeSet_apply_of_mem _ _ φ (by simp [C₀]),
        ← EdgeLabeling.get_eq φ v z hvz, Equiv.swap_apply_right] at h0
      exact h0
    · have h0 := hall ⟨s(t, u), htu⟩ (by simp [C₀])
      rw [isConflictEdge_iff, hswap, swapEdgeSet_apply_of_mem _ _ φ (by simp [C₀]),
        ← EdgeLabeling.get_eq φ t u htu, ← hc2, Equiv.swap_apply_right] at h0
      exact h0
  · rintro ⟨h_uv, h_zt, h_vz, h_tu⟩
    refine ⟨hC, hC.isProperEdgeColoring_swapCycle hprop, ?_⟩
    rintro ⟨e_val, he⟩ hm
    rw [isConflictEdge_iff, hswap]
    rcases hm with rfl | rfl | rfl | rfl
    · rw [swapEdgeSet_apply_of_mem _ _ φ (by simp [C₀]), ← EdgeLabeling.get_eq φ u v huv,
        Equiv.swap_apply_left]
      exact h_uv
    · rw [swapEdgeSet_apply_of_mem _ _ φ (by simp [C₀]), ← EdgeLabeling.get_eq φ v z hvz,
        Equiv.swap_apply_right]
      exact h_vz
    · rw [swapEdgeSet_apply_of_mem _ _ φ (by simp [C₀]), ← EdgeLabeling.get_eq φ z t hzt, ← hc1,
        Equiv.swap_apply_left]
      exact h_zt
    · rw [swapEdgeSet_apply_of_mem _ _ φ (by simp [C₀]), ← EdgeLabeling.get_eq φ t u htu, ← hc2,
        Equiv.swap_apply_right]
      exact h_tu

/-- The set of allowed $2$-colored $4$-cycles in $G$ under $\varphi$ (with respect to $L$)
containing $e$. -/
def allowedCyclesContaining (G : SimpleGraph V) (L : G.edgeSet → Finset K) (φ : G.EdgeLabeling K)
    (e : G.edgeSet) : Set (Set (Sym2 V)) :=
  {C | IsAllowedCycle G L φ C ∧ (e : Sym2 V) ∈ C}

lemma allowedCyclesContaining_def (G : SimpleGraph V) (L : G.edgeSet → Finset K)
    (φ : G.EdgeLabeling K) (e : G.edgeSet) :
    allowedCyclesContaining G L φ e = {C | IsAllowedCycle G L φ C ∧ (e : Sym2 V) ∈ C} := by
  rfl

@[simp, grind =]
theorem mem_allowedCyclesContaining_iff {G : SimpleGraph V} {L : G.edgeSet → Finset K}
    {φ : G.EdgeLabeling K} {e : G.edgeSet} {C : Set (Sym2 V)} :
    C ∈ allowedCyclesContaining G L φ e ↔ IsAllowedCycle G L φ C ∧ (e : Sym2 V) ∈ C :=
  Iff.rfl

theorem allowedCyclesContaining_subset_twoColoredFourCyclesContaining
    (G : SimpleGraph V) (L : G.edgeSet → Finset K) (φ : G.EdgeLabeling K) (e : G.edgeSet) :
    allowedCyclesContaining G L φ e ⊆ twoColoredFourCyclesContaining G φ e :=
  fun _ ⟨hA, he⟩ ↦ mem_twoColoredFourCyclesContaining_iff.mpr ⟨hA.1, he⟩

/-- Simultaneous swap on a family $P$ of pairwise edge-disjoint cycles: an edge $e$ belonging to
a cycle $C \in P$ receives `swapCycle φ C e`, and edges outside $\bigcup P$ keep `φ e`. -/
noncomputable def swapDisjointCycles {G : SimpleGraph V} (φ : G.EdgeLabeling K)
    (P : Set (Set (Sym2 V))) : G.EdgeLabeling K := by
  classical
  exact EdgeLabeling.mk
    (fun u v huv ↦
      if h : ∃ C ∈ P, s(u, v) ∈ C then
        (swapCycle φ (Classical.choose h)).get u v huv
      else φ.get u v huv)
    (fun u v huv ↦ by
      split_ifs with h1 h2 h2
      · have hEq : Classical.choose h1 = Classical.choose h2 := by
          congr 1; ext C; rw [Sym2.eq_swap]
        rw [hEq, EdgeLabeling.get_comm u v huv.symm]
      · exfalso; apply h2; rcases h1 with ⟨C, hCP, hm⟩
        exact ⟨C, hCP, by simpa [Sym2.eq_swap] using hm⟩
      · exfalso; apply h1; rcases h2 with ⟨C, hCP, hm⟩
        exact ⟨C, hCP, by simpa [Sym2.eq_swap] using hm⟩
      · exact EdgeLabeling.get_comm u v huv.symm)

theorem swapDisjointCycles_apply_of_mem {G : SimpleGraph V} (φ : G.EdgeLabeling K)
    {P : Set (Set (Sym2 V))} (hdisj : P.PairwiseDisjoint id) {C : Set (Sym2 V)} (hCP : C ∈ P)
    {e : G.edgeSet} (heC : (e : Sym2 V) ∈ C) :
    swapDisjointCycles φ P e = swapCycle φ C e := by
  classical
  obtain ⟨e_val, he⟩ := e
  induction e_val using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := by simpa using he
    rw [← EdgeLabeling.get_eq (swapDisjointCycles φ P) u v huv,
      ← EdgeLabeling.get_eq (swapCycle φ C) u v huv]
    rw [swapDisjointCycles, EdgeLabeling.get_mk]
    split_ifs with hex
    · obtain ⟨hC'_P, hC'_mem⟩ := Classical.choose_spec hex
      have hEq : Classical.choose hex = C := by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hC'_P hCP hne) hC'_mem heC
      rw [hEq]
    · exact False.elim (hex ⟨C, hCP, heC⟩)

theorem swapDisjointCycles_apply_of_notMem {G : SimpleGraph V} (φ : G.EdgeLabeling K)
    {P : Set (Set (Sym2 V))} {e : G.edgeSet} (he : ∀ C ∈ P, (e : Sym2 V) ∉ C) :
    swapDisjointCycles φ P e = φ e := by
  classical
  obtain ⟨e_val, he_mem⟩ := e
  induction e_val using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := by simpa using he_mem
    rw [← EdgeLabeling.get_eq (swapDisjointCycles φ P) u v huv,
      ← EdgeLabeling.get_eq φ u v huv]
    rw [swapDisjointCycles, EdgeLabeling.get_mk]
    split_ifs with hex
    · rcases hex with ⟨C, hCP, hm⟩
      exact False.elim (he C hCP hm)
    · rfl

private lemma swapCycle_rooted_first_eq {G : SimpleGraph V} {φ : G.EdgeLabeling K}
    {x w z t : V} {hw : G.Adj x w} {hvz : G.Adj w z} {hzt : G.Adj z t} {htu : G.Adj t x}
    {C : Set (Sym2 V)} (hC_eq : C = {s(x, w), s(w, z), s(z, t), s(t, x)})
    (hc1 : φ.get x w hw = φ.get z t hzt) (hc2 : φ.get w z hvz = φ.get t x htu)
    (hne : φ.get x w hw ≠ φ.get w z hvz) :
    swapCycle φ C ⟨s(x, w), hw⟩ = φ ⟨s(x, t), htu.symm⟩ := by
  classical
  have hcol := IsTwoColoredFourCycle.cycleColors_eq_pair hc1 hc2
  have hmem : (⟨s(x, w), hw⟩ : G.edgeSet).val ∈ ({s(x, w), s(w, z), s(z, t), s(t, x)} :
      Set (Sym2 V)) := by simp
  rw [hC_eq, swapCycle_eq_swapEdgeSet hne hcol, swapEdgeSet_apply_of_mem _ _ φ hmem,
    ← EdgeLabeling.get_eq φ x w hw, Equiv.swap_apply_left, hc2,
    ← EdgeLabeling.get_comm t x htu.symm, EdgeLabeling.get_eq]

/-- Simultaneously swapping on any family of pairwise edge-disjoint $2$-colored $4$-cycles in a
proper edge coloring $\varphi$ yields a proper edge coloring. -/
theorem isProperEdgeColoring_swapDisjointCycles {G : SimpleGraph V} {φ : G.EdgeLabeling K}
    (hprop : G.IsProperEdgeColoring φ) {P : Set (Set (Sym2 V))} (hdisj : P.PairwiseDisjoint id)
    (hcycles : ∀ C ∈ P, IsTwoColoredFourCycle G φ C) :
    G.IsProperEdgeColoring (swapDisjointCycles φ P) := by
  rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj]
  intro x w₁ w₂ hw₁ hw₂ heq
  let e₁ : G.edgeSet := ⟨s(x, w₁), hw₁⟩
  let e₂ : G.edgeSet := ⟨s(x, w₂), hw₂⟩
  by_cases h1 : ∃ C₁ ∈ P, (e₁ : Sym2 V) ∈ C₁
  · obtain ⟨C₁, hC₁P, he₁C₁⟩ := h1
    have h1_val : swapDisjointCycles φ P e₁ = swapCycle φ C₁ e₁ :=
      swapDisjointCycles_apply_of_mem φ hdisj hC₁P he₁C₁
    by_cases h2 : (e₂ : Sym2 V) ∈ C₁
    · have h2_val : swapDisjointCycles φ P e₂ = swapCycle φ C₁ e₂ :=
        swapDisjointCycles_apply_of_mem φ hdisj hC₁P h2
      have hpropC₁ := (hcycles C₁ hC₁P).isProperEdgeColoring_swapCycle hprop
      rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj] at hpropC₁
      exact hpropC₁ x w₁ w₂ hw₁ hw₂ (h1_val.symm.trans (heq.trans h2_val))
    · exfalso
      rcases (hcycles C₁ hC₁P).exists_rooted_of_mem hw₁ he₁C₁ with
        ⟨z₁, t₁, -, -, -, -, -, -, hvz₁, hzt₁, htu₁, hC₁_eq, hc1₁, hc2₁, hne₁⟩
      have hswap₁ := swapCycle_rooted_first_eq hC₁_eq hc1₁ hc2₁ hne₁
      by_cases h2' : ∃ C₂ ∈ P, (e₂ : Sym2 V) ∈ C₂
      · obtain ⟨C₂, hC₂P, he₂C₂⟩ := h2'
        have hC₁₂_ne : C₁ ≠ C₂ := fun hEq ↦ h2 (hEq ▸ he₂C₂)
        have h2_val : swapDisjointCycles φ P e₂ = swapCycle φ C₂ e₂ :=
          swapDisjointCycles_apply_of_mem φ hdisj hC₂P he₂C₂
        rcases (hcycles C₂ hC₂P).exists_rooted_of_mem hw₂ he₂C₂ with
          ⟨z₂, t₂, -, -, -, -, -, -, hvz₂, hzt₂, htu₂, hC₂_eq, hc1₂, hc2₂, hne₂⟩
        have hswap₂ := swapCycle_rooted_first_eq hC₂_eq hc1₂ hc2₂ hne₂
        have ht_eq : t₁ = t₂ := by
          have hφ_eq : φ ⟨s(x, t₁), htu₁.symm⟩ = φ ⟨s(x, t₂), htu₂.symm⟩ :=
            hswap₁.symm.trans (h1_val.symm.trans (heq.trans (h2_val.trans hswap₂)))
          rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj] at hprop
          exact hprop x t₁ t₂ htu₁.symm htu₂.symm hφ_eq
        subst ht_eq
        have hm1 : s(t₁, x) ∈ C₁ := by rw [hC₁_eq]; simp
        have hm2 : s(t₁, x) ∈ C₂ := by rw [hC₂_eq]; simp
        exact Set.disjoint_left.mp (hdisj hC₁P hC₂P hC₁₂_ne) hm1 hm2
      · have h2_val : swapDisjointCycles φ P e₂ = φ e₂ :=
          swapDisjointCycles_apply_of_notMem φ (fun C hCP hm ↦ h2' ⟨C, hCP, hm⟩)
        have ht_eq : t₁ = w₂ := by
          have hφ_eq : φ ⟨s(x, t₁), htu₁.symm⟩ = φ e₂ :=
            hswap₁.symm.trans (h1_val.symm.trans (heq.trans h2_val))
          rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj] at hprop
          exact hprop x t₁ w₂ htu₁.symm hw₂ hφ_eq
        subst ht_eq
        apply h2
        rw [hC₁_eq]; simp [e₂, Sym2.eq_swap]
  · have h1_val : swapDisjointCycles φ P e₁ = φ e₁ :=
      swapDisjointCycles_apply_of_notMem φ (fun C hCP hm ↦ h1 ⟨C, hCP, hm⟩)
    by_cases h2 : ∃ C₂ ∈ P, (e₂ : Sym2 V) ∈ C₂
    · exfalso
      obtain ⟨C₂, hC₂P, he₂C₂⟩ := h2
      have h2_val : swapDisjointCycles φ P e₂ = swapCycle φ C₂ e₂ :=
        swapDisjointCycles_apply_of_mem φ hdisj hC₂P he₂C₂
      rcases (hcycles C₂ hC₂P).exists_rooted_of_mem hw₂ he₂C₂ with
        ⟨z₂, t₂, -, -, -, -, -, -, hvz₂, hzt₂, htu₂, hC₂_eq, hc1₂, hc2₂, hne₂⟩
      have hswap₂ := swapCycle_rooted_first_eq hC₂_eq hc1₂ hc2₂ hne₂
      have hw_eq : w₁ = t₂ := by
        have hφ_eq : φ e₁ = φ ⟨s(x, t₂), htu₂.symm⟩ :=
          h1_val.symm.trans (heq.trans (h2_val.trans hswap₂))
        rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj] at hprop
        exact hprop x w₁ t₂ hw₁ htu₂.symm hφ_eq
      subst hw_eq
      apply h1
      refine ⟨C₂, hC₂P, ?_⟩
      rw [hC₂_eq]; simp [e₁, Sym2.eq_swap]
    · have h2_val : swapDisjointCycles φ P e₂ = φ e₂ :=
        swapDisjointCycles_apply_of_notMem φ (fun C hCP hm ↦ h2 ⟨C, hCP, hm⟩)
      rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj] at hprop
      exact hprop x w₁ w₂ hw₁ hw₂ (h1_val.symm.trans (heq.trans h2_val))

/-- If $P$ is a family of pairwise edge-disjoint allowed cycles under a proper edge coloring
$\varphi$ covering every conflict edge of $\varphi$, then `swapDisjointCycles φ P` avoids $L$. -/
theorem avoidsList_swapDisjointCycles {G : SimpleGraph V} {L : G.edgeSet → Finset K}
    {φ : G.EdgeLabeling K} (hprop : G.IsProperEdgeColoring φ) {P : Set (Set (Sym2 V))}
    (hdisj : P.PairwiseDisjoint id) (hallowed : ∀ C ∈ P, IsAllowedCycle G L φ C)
    (hcover : ∀ e : G.edgeSet, IsConflictEdge L φ e → ∃ C ∈ P, (e : Sym2 V) ∈ C) :
    AvoidsList G L (swapDisjointCycles φ P) := by
  refine ⟨isProperEdgeColoring_swapDisjointCycles hprop hdisj (fun C hC ↦ (hallowed C hC).1), ?_⟩
  intro e
  by_cases hex : ∃ C ∈ P, (e : Sym2 V) ∈ C
  · obtain ⟨C, hCP, heC⟩ := hex
    rw [swapDisjointCycles_apply_of_mem φ hdisj hCP heC]
    exact (hallowed C hCP).2.2 e heC
  · rw [swapDisjointCycles_apply_of_notMem φ (fun C hCP hm ↦ hex ⟨C, hCP, hm⟩)]
    intro hconf
    exact hex (hcover e hconf)

/-- Output conditions $(a), (b)$ and sharp repaired $(c)$ (`> (1 - τ) * s - 1` allowed cycles per
edge, matching `s - 1` total $2$-colored $4$-cycles minus `< τ * s` disallowed cycles) for a
permuted proper $d$-edge coloring $h'$ with respect to standard coloring $h$. -/
def SatisfiesPermutedConditions (G : SimpleGraph V) {d : ℕ} (s : ℕ)
    (h : G.EdgeLabeling (Fin d)) (γ τ : ℝ) (L : G.edgeSet → Finset (Fin d))
    (h' : G.EdgeLabeling (Fin d)) : Prop :=
  G.IsProperEdgeColoring h' ∧
    (∀ (e₀ : G.edgeSet) (M : Set (Sym2 V)), IsStandardMatching h M →
      (Set.ncard {e : G.edgeSet |
        (e : Sym2 V) ∈ M ∩ (edgeNeighborhood G 6 e₀).edgeSet ∧
          IsConflictEdge L h' e} : ℝ) ≤ γ * s) ∧
    (∀ u : V,
      (Set.ncard {e : G.edgeSet | u ∈ (e : Sym2 V) ∧ IsConflictEdge L h' e} : ℝ) ≤ γ * s) ∧
    (∀ e : G.edgeSet,
      (1 - τ) * (s : ℝ) - 1 < (allowedCyclesContaining G L h' e).ncard)

lemma satisfiesPermutedConditions_def (G : SimpleGraph V) {d : ℕ} (s : ℕ)
    (h : G.EdgeLabeling (Fin d)) (γ τ : ℝ) (L : G.edgeSet → Finset (Fin d))
    (h' : G.EdgeLabeling (Fin d)) :
    SatisfiesPermutedConditions G s h γ τ L h' =
      (G.IsProperEdgeColoring h' ∧
        (∀ (e₀ : G.edgeSet) (M : Set (Sym2 V)), IsStandardMatching h M →
          (Set.ncard {e : G.edgeSet |
            (e : Sym2 V) ∈ M ∩ (edgeNeighborhood G 6 e₀).edgeSet ∧
              IsConflictEdge L h' e} : ℝ) ≤ γ * s) ∧
        (∀ u : V,
          (Set.ncard {e : G.edgeSet | u ∈ (e : Sym2 V) ∧ IsConflictEdge L h' e} : ℝ) ≤ γ * s) ∧
        (∀ e : G.edgeSet,
          (1 - τ) * (s : ℝ) - 1 < (allowedCyclesContaining G L h' e).ncard)) := by
  rfl

@[simp, grind =]
theorem satisfiesPermutedConditions_iff {G : SimpleGraph V} {d s : ℕ}
    {h : G.EdgeLabeling (Fin d)} {γ τ : ℝ} {L : G.edgeSet → Finset (Fin d)}
    {h' : G.EdgeLabeling (Fin d)} :
    SatisfiesPermutedConditions G s h γ τ L h' ↔
      G.IsProperEdgeColoring h' ∧
        (∀ (e₀ : G.edgeSet) (M : Set (Sym2 V)), IsStandardMatching h M →
          (Set.ncard {e : G.edgeSet |
            (e : Sym2 V) ∈ M ∩ (edgeNeighborhood G 6 e₀).edgeSet ∧
              IsConflictEdge L h' e} : ℝ) ≤ γ * s) ∧
        (∀ u : V,
          (Set.ncard {e : G.edgeSet | u ∈ (e : Sym2 V) ∧ IsConflictEdge L h' e} : ℝ) ≤ γ * s) ∧
        (∀ e : G.edgeSet,
          (1 - τ) * (s : ℝ) - 1 < (allowedCyclesContaining G L h' e).ncard) :=
  Iff.rfl

/-- Literal permuted-coloring conditions $(a), (b), (c)$ with unshifted bound
$(1 - \tau) s \le |\mathcal{A}(e)|$ in $(c)$ (which fails on `hypercubeGraph 11` for $L = \emptyset$
when $\tau s < 1$, and implies `SatisfiesPermutedConditions`). -/
def SatisfiesPermutedConditionsLiteral (G : SimpleGraph V) {d : ℕ} (s : ℕ)
    (h : G.EdgeLabeling (Fin d)) (γ τ : ℝ) (L : G.edgeSet → Finset (Fin d))
    (h' : G.EdgeLabeling (Fin d)) : Prop :=
  G.IsProperEdgeColoring h' ∧
    (∀ (e₀ : G.edgeSet) (M : Set (Sym2 V)), IsStandardMatching h M →
      (Set.ncard {e : G.edgeSet |
        (e : Sym2 V) ∈ M ∩ (edgeNeighborhood G 6 e₀).edgeSet ∧
          IsConflictEdge L h' e} : ℝ) ≤ γ * s) ∧
    (∀ u : V,
      (Set.ncard {e : G.edgeSet | u ∈ (e : Sym2 V) ∧ IsConflictEdge L h' e} : ℝ) ≤ γ * s) ∧
    (∀ e : G.edgeSet,
      (1 - τ) * (s : ℝ) ≤ (allowedCyclesContaining G L h' e).ncard)

lemma satisfiesPermutedConditionsLiteral_def (G : SimpleGraph V) {d : ℕ} (s : ℕ)
    (h : G.EdgeLabeling (Fin d)) (γ τ : ℝ) (L : G.edgeSet → Finset (Fin d))
    (h' : G.EdgeLabeling (Fin d)) :
    SatisfiesPermutedConditionsLiteral G s h γ τ L h' =
      (G.IsProperEdgeColoring h' ∧
        (∀ (e₀ : G.edgeSet) (M : Set (Sym2 V)), IsStandardMatching h M →
          (Set.ncard {e : G.edgeSet |
            (e : Sym2 V) ∈ M ∩ (edgeNeighborhood G 6 e₀).edgeSet ∧
              IsConflictEdge L h' e} : ℝ) ≤ γ * s) ∧
        (∀ u : V,
          (Set.ncard {e : G.edgeSet | u ∈ (e : Sym2 V) ∧ IsConflictEdge L h' e} : ℝ) ≤ γ * s) ∧
        (∀ e : G.edgeSet,
          (1 - τ) * (s : ℝ) ≤ (allowedCyclesContaining G L h' e).ncard)) := by
  rfl

@[simp, grind =]
theorem satisfiesPermutedConditionsLiteral_iff {G : SimpleGraph V} {d s : ℕ}
    {h : G.EdgeLabeling (Fin d)} {γ τ : ℝ} {L : G.edgeSet → Finset (Fin d)}
    {h' : G.EdgeLabeling (Fin d)} :
    SatisfiesPermutedConditionsLiteral G s h γ τ L h' ↔
      G.IsProperEdgeColoring h' ∧
        (∀ (e₀ : G.edgeSet) (M : Set (Sym2 V)), IsStandardMatching h M →
          (Set.ncard {e : G.edgeSet |
            (e : Sym2 V) ∈ M ∩ (edgeNeighborhood G 6 e₀).edgeSet ∧
              IsConflictEdge L h' e} : ℝ) ≤ γ * s) ∧
        (∀ u : V,
          (Set.ncard {e : G.edgeSet | u ∈ (e : Sym2 V) ∧ IsConflictEdge L h' e} : ℝ) ≤ γ * s) ∧
        (∀ e : G.edgeSet,
          (1 - τ) * (s : ℝ) ≤ (allowedCyclesContaining G L h' e).ncard) :=
  Iff.rfl

theorem SatisfiesPermutedConditionsLiteral.toSatisfiesPermutedConditions
    {G : SimpleGraph V} {d s : ℕ} {h : G.EdgeLabeling (Fin d)} {γ τ : ℝ}
    {L : G.edgeSet → Finset (Fin d)} {h' : G.EdgeLabeling (Fin d)}
    (hLit : SatisfiesPermutedConditionsLiteral G s h γ τ L h') :
    SatisfiesPermutedConditions G s h γ τ L h' :=
  ⟨hLit.1, hLit.2.1, hLit.2.2.1, fun e ↦ by linarith [hLit.2.2.2 e]⟩

end SparseListsAndSwaps

end Papers.arxiv_1904_07728
