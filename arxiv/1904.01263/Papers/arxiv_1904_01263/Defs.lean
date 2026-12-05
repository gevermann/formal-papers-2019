module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Kazimirow, "On some estimates for
   Erd\"os-R\`enyi random graph", arXiv:1904.01263, https://arxiv.org/abs/1904.01263. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RandomGraph
public import PaperLib.Probability.Moments.Central
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp

import PaperLib.Combinatorics.LabeledTree.Cayley
import PaperLib.Combinatorics.SimpleGraph.CycleSpace
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Definitions, Graph Counts, Erdős–Rényi Moments, and Special Generating Functions

Formalizes Section 1 (*Notations*) and the Convolution Formula of
Nikolay Kazimirow, *On some estimates for Erdős–Rényi random graph* (`arXiv:1904.01263v1`):

1. **Labeled graph counts on `SimpleGraph (Fin n)`**:
   - `componentCount g` ($C(g)$), `edgeCount g` ($E(g)$), `forestCount s n` ($F_{s,n}$).
   - `graphCount n k s` ($A_{n,k,s}$), `edgeGraphCount n k` ($A_{n,k}$),
     `connectedGraphCount n k` ($B_{n,k}$), base agreements (`main.tex:100-102`),
     binomial edge counts (`main.tex:202`), and forest minimality (`main.tex:580`).
2. **Erdős–Rényi random graph $G(n, p)$ via `ProbabilityTheory.erdosRenyiMeasure`**:
   - Point mass formula (`main.tex:108`), component-count random variable `nu n` ($\nu_n$),
     `componentProb n s p` ($\mathsf{P}\{\nu_n = s\}$, Eq. (1)),
     `connectedProb n p` ($p_n = \mathsf{P}\{\nu_n = 1\}$),
     `isolatedProb n p` ($pi_n$), and factorial moments `compFactorialMoment n s p`
     ($\mathsf{E}(\nu_n)^{\underline{s}}$) and `compSubOneFactorialMoment n s p`
     ($\mathsf{E}(\nu_n - 1)^{\underline{s}}$) via `ProbabilityTheory.factorialMoment`.
   - Polynomial-in-$q$ extensions (`componentProbPoly`, `connectedProbPoly`, `isolatedProbPoly`,
     `compFactorialMomentPoly`, `compSubOneFactorialMomentPoly`) for $q = 1 - p \in \mathbb{R}$.
3. **Special generating functions (SG-functions) in `PowerSeries ℝ`**:
   - `sgSeries`, `sgCoeff`, `sgConv`, `sgHat` ($\widehat{R}$), `sgDerivQ` ($R'_q$),
     `sgA` ($A$), `sgB` ($B$), `sgBs` ($B_s$), `sgE` ($E$), `sgM` ($M_s$),
     `sgCalM` ($\mathcal{M}_s$), `sgPI` ($PI$), `bivarA` ($A(x,y)$), `bivarB` ($B(x,y)$),
     `bivarAs`, coefficient dominance `sgDom` ($\gg$), tree generating function `treeBeta`
     ($\beta(x)$), and the Convolution Formula.

## Main declarations

- `Papers.arxiv_1904_01263.componentCount`, `Papers.arxiv_1904_01263.edgeCount`,
  `Papers.arxiv_1904_01263.forestCount`, `Papers.arxiv_1904_01263.graphCount`,
  `Papers.arxiv_1904_01263.edgeGraphCount`, `Papers.arxiv_1904_01263.connectedGraphCount`
- `Papers.arxiv_1904_01263.nu`, `Papers.arxiv_1904_01263.componentProb`,
  `Papers.arxiv_1904_01263.connectedProb`, `Papers.arxiv_1904_01263.isolatedProb`,
  `Papers.arxiv_1904_01263.compFactorialMoment`,
  `Papers.arxiv_1904_01263.compSubOneFactorialMoment`
- `Papers.arxiv_1904_01263.componentProbPoly`, `Papers.arxiv_1904_01263.connectedProbPoly`,
  `Papers.arxiv_1904_01263.isolatedProbPoly`,
  `Papers.arxiv_1904_01263.compFactorialMomentPoly`,
  `Papers.arxiv_1904_01263.compSubOneFactorialMomentPoly`
- `Papers.arxiv_1904_01263.sgSeries`, `Papers.arxiv_1904_01263.sgCoeff`,
  `Papers.arxiv_1904_01263.sgConv`, `Papers.arxiv_1904_01263.sgSeries_mul`,
  `Papers.arxiv_1904_01263.sgCoeff_mul`, `Papers.arxiv_1904_01263.sgHat`,
  `Papers.arxiv_1904_01263.sgDerivQ`, `Papers.arxiv_1904_01263.sgA`,
  `Papers.arxiv_1904_01263.sgB`, `Papers.arxiv_1904_01263.sgBs`,
  `Papers.arxiv_1904_01263.sgE`, `Papers.arxiv_1904_01263.sgM`,
  `Papers.arxiv_1904_01263.sgCalM`, `Papers.arxiv_1904_01263.sgPI`,
  `Papers.arxiv_1904_01263.bivarA`, `Papers.arxiv_1904_01263.bivarB`,
  `Papers.arxiv_1904_01263.bivarAs`, `Papers.arxiv_1904_01263.sgDom`,
  `Papers.arxiv_1904_01263.treeBeta`

## Source correspondence

`main.tex` (`arXiv:1904.01263v1`):
- Section 1 (*Notations*, lines 89–148), Eq. (1) (line 115), line 202,
- Lemma 4 (*Convolution Formula*, lines 256–260),
- Section 4 (`\gg` notation, lines 422–427), Section 5.2 ($\beta(x)$, lines 595–599).
-/

public section

namespace Papers.arxiv_1904_01263

open MeasureTheory ProbabilityTheory SimpleGraph Polynomial
open scoped BigOperators Nat

local instance instMeasurableSingletonClassSimpleGraph (n : ℕ) :
    MeasurableSingletonClass (SimpleGraph (Fin n)) := by
  refine ⟨fun x ↦ ?_⟩
  change @MeasurableSet (SimpleGraph (Fin n))
    (inferInstance : MeasurableSpace (SimpleGraph (Fin n))) {x}
  rw [SimpleGraph.measurableSpace_simpleGraph_eq_top (Fin n)]
  trivial

/-! ### 1. Labeled Graph Statistics and Combinatorial Counts -/

/-- Number of connected components $C(g)$ of a simple graph $g$ on `Fin n`. -/
noncomputable def componentCount {n : ℕ} (g : SimpleGraph (Fin n)) : ℕ :=
  Nat.card g.ConnectedComponent

theorem componentCount_def {n : ℕ} (g : SimpleGraph (Fin n)) :
    componentCount g = Nat.card g.ConnectedComponent := by
  rfl

/-- Number of edges $E(g)$ of a simple graph $g$ on `Fin n`. -/
noncomputable def edgeCount {n : ℕ} (g : SimpleGraph (Fin n)) : ℕ :=
  Nat.card g.edgeSet

theorem edgeCount_def {n : ℕ} (g : SimpleGraph (Fin n)) :
    edgeCount g = Nat.card g.edgeSet := by
  rfl

theorem edgeCount_eq_card_edgeFinset {n : ℕ} (g : SimpleGraph (Fin n)) [Fintype g.edgeSet] :
    edgeCount g = g.edgeFinset.card := by
  rw [edgeCount_def, Nat.card_eq_fintype_card, ← edgeFinset_card]

theorem edgeCount_le_choose_two {n : ℕ} (g : SimpleGraph (Fin n)) :
    edgeCount g ≤ n.choose 2 := by
  classical
  have htop : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n.choose 2 := by
    convert @card_edgeFinset_top_eq_card_choose_two (Fin n) _ _
    exact (Fintype.card_fin n).symm
  rw [edgeCount_eq_card_edgeFinset, ← htop]
  exact Finset.card_le_card (edgeFinset_mono le_top)

theorem componentCount_le {n : ℕ} (g : SimpleGraph (Fin n)) :
    componentCount g ≤ n := by
  classical
  rw [componentCount_def, Nat.card_eq_fintype_card]
  have hsurj : Function.Surjective g.connectedComponentMk := Quot.exists_rep
  simpa using Fintype.card_le_of_surjective g.connectedComponentMk hsurj

@[simp]
theorem componentCount_zero (g : SimpleGraph (Fin 0)) : componentCount g = 0 := by
  have : IsEmpty g.ConnectedComponent :=
    ⟨fun c ↦ by obtain ⟨v, _⟩ := c.exists_rep; exact IsEmpty.false v⟩
  rw [componentCount_def, Nat.card_eq_zero]
  exact Or.inl this

@[simp]
theorem edgeCount_zero (g : SimpleGraph (Fin 0)) : edgeCount g = 0 := by
  have hle := edgeCount_le_choose_two g
  simpa using hle

theorem componentCount_pos {n : ℕ} (hn : 1 ≤ n) (g : SimpleGraph (Fin n)) :
    0 < componentCount g := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty g.ConnectedComponent := ⟨g.connectedComponentMk ⟨0, hn⟩⟩
  rw [componentCount_def]
  exact Nat.card_pos

theorem componentCount_eq_one_iff_connected {n : ℕ} (g : SimpleGraph (Fin n)) :
    componentCount g = 1 ↔ g.Connected := by
  rw [componentCount_def, Nat.card_eq_one_iff_exists,
    connected_iff_exists_forall_reachable]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨v, rfl⟩ := c.exists_rep
    exact ⟨v, fun w ↦ ConnectedComponent.exact (hc (g.connectedComponentMk w)).symm⟩
  · rintro ⟨v, hv⟩
    refine ⟨g.connectedComponentMk v, fun c ↦ ?_⟩
    obtain ⟨w, rfl⟩ := c.exists_rep
    exact ConnectedComponent.sound (hv w).symm

/-- Number $F_{s,n}$ of forests in $G_n$ that contain exactly $s$ trees (`main.tex:93-94`). -/
noncomputable def forestCount (s n : ℕ) : ℕ :=
  Nat.card {g : SimpleGraph (Fin n) // g.IsAcyclic ∧ componentCount g = s}

theorem forestCount_def (s n : ℕ) :
    forestCount s n = Nat.card {g : SimpleGraph (Fin n) // g.IsAcyclic ∧ componentCount g = s} := by
  rfl

/-- Number $A_{n,k,s}$ of graphs in $G_n$ with $n$ vertices, $k$ edges, and $s$ connected
components (`main.tex:96-97`). -/
noncomputable def graphCount (n k s : ℕ) : ℕ :=
  Nat.card {g : SimpleGraph (Fin n) // edgeCount g = k ∧ componentCount g = s}

theorem graphCount_def (n k s : ℕ) :
    graphCount n k s =
      Nat.card {g : SimpleGraph (Fin n) // edgeCount g = k ∧ componentCount g = s} := by
  rfl

/-- Number $A_{n,k}$ of graphs in $G_n$ with $n$ vertices and $k$ edges (`main.tex:97-98`). -/
noncomputable def edgeGraphCount (n k : ℕ) : ℕ :=
  Nat.card {g : SimpleGraph (Fin n) // edgeCount g = k}

theorem edgeGraphCount_def (n k : ℕ) :
    edgeGraphCount n k = Nat.card {g : SimpleGraph (Fin n) // edgeCount g = k} := by
  rfl

/-- Number $B_{n,k}$ of connected graphs in $G_n$ with $n$ vertices and $k$ edges
(`main.tex:98-99`). -/
noncomputable def connectedGraphCount (n k : ℕ) : ℕ :=
  Nat.card {g : SimpleGraph (Fin n) // g.Connected ∧ edgeCount g = k}

theorem connectedGraphCount_def (n k : ℕ) :
    connectedGraphCount n k =
      Nat.card {g : SimpleGraph (Fin n) // g.Connected ∧ edgeCount g = k} := by
  rfl

@[simp]
theorem graphCount_zero_zero_zero : graphCount 0 0 0 = 1 := by
  rw [graphCount_def]
  have : Unique {g : SimpleGraph (Fin 0) // edgeCount g = 0 ∧ componentCount g = 0} :=
    { default := ⟨⊥, edgeCount_zero ⊥, componentCount_zero ⊥⟩
      uniq := fun g ↦ Subtype.ext (Subsingleton.elim _ _) }
  exact Nat.card_unique

theorem graphCount_zero_of_ne {k s : ℕ} (h : k ≠ 0 ∨ s ≠ 0) : graphCount 0 k s = 0 := by
  rw [graphCount_def, Nat.card_eq_zero]
  refine Or.inl ⟨fun ⟨g, hk, hs⟩ ↦ ?_⟩
  rw [edgeCount_zero] at hk
  rw [componentCount_zero] at hs
  rcases h with h | h
  · exact h hk.symm
  · exact h hs.symm

theorem graphCount_zero_right_of_ne {n k : ℕ} (hn : n ≠ 0) : graphCount n k 0 = 0 := by
  rw [graphCount_def, Nat.card_eq_zero]
  refine Or.inl ⟨fun ⟨g, _, hs⟩ ↦ ?_⟩
  have hpos := componentCount_pos (Nat.one_le_iff_ne_zero.mpr hn) g
  omega

theorem graphCount_of_gt_components {n k s : ℕ} (hs : n < s) : graphCount n k s = 0 := by
  rw [graphCount_def, Nat.card_eq_zero]
  refine Or.inl ⟨fun ⟨g, _, hgs⟩ ↦ ?_⟩
  have hle := componentCount_le g
  omega

theorem graphCount_of_gt_edges {n k s : ℕ} (hk : n.choose 2 < k) : graphCount n k s = 0 := by
  rw [graphCount_def, Nat.card_eq_zero]
  refine Or.inl ⟨fun ⟨g, hgk, _⟩ ↦ ?_⟩
  have hle := edgeCount_le_choose_two g
  omega

@[simp]
theorem edgeGraphCount_zero_zero : edgeGraphCount 0 0 = 1 := by
  rw [edgeGraphCount_def]
  have : Unique {g : SimpleGraph (Fin 0) // edgeCount g = 0} :=
    { default := ⟨⊥, edgeCount_zero ⊥⟩
      uniq := fun g ↦ Subtype.ext (Subsingleton.elim _ _) }
  exact Nat.card_unique

theorem edgeGraphCount_zero_of_ne {k : ℕ} (hk : k ≠ 0) : edgeGraphCount 0 k = 0 := by
  rw [edgeGraphCount_def, Nat.card_eq_zero]
  refine Or.inl ⟨fun ⟨g, hgk⟩ ↦ hk (by simpa using hgk.symm)⟩

@[simp]
theorem connectedGraphCount_zero (k : ℕ) : connectedGraphCount 0 k = 0 := by
  rw [connectedGraphCount_def, Nat.card_eq_zero]
  exact Or.inl ⟨fun ⟨g, hconn, _⟩ ↦ IsEmpty.false hconn.nonempty.some⟩

theorem connectedGraphCount_of_gt_edges {n k : ℕ} (hk : n.choose 2 < k) :
    connectedGraphCount n k = 0 := by
  rw [connectedGraphCount_def, Nat.card_eq_zero]
  refine Or.inl ⟨fun ⟨g, _, hgk⟩ ↦ ?_⟩
  have hle := edgeCount_le_choose_two g
  omega

/-- $B_{n,k} = A_{n,k,1}$ for all $n, k \ge 0$. -/
theorem connectedGraphCount_eq_graphCount_one (n k : ℕ) :
    connectedGraphCount n k = graphCount n k 1 := by
  rw [connectedGraphCount_def, graphCount_def]
  refine Nat.card_congr
    { toFun := fun ⟨g, hc, he⟩ ↦ ⟨g, he, (componentCount_eq_one_iff_connected g).mpr hc⟩
      invFun := fun ⟨g, he, hc⟩ ↦ ⟨g, (componentCount_eq_one_iff_connected g).mp hc, he⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- $A_{n,k} = \sum_{s=0}^n A_{n,k,s}$ (`main.tex:101-102`). -/
theorem edgeGraphCount_eq_sum_graphCount (n k : ℕ) :
    edgeGraphCount n k = ∑ s ∈ Finset.range (n + 1), graphCount n k s := by
  classical
  rw [edgeGraphCount_def, Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_eq_sum_ones]
  have hmaps : ∀ x ∈ (Finset.univ : Finset {g : SimpleGraph (Fin n) // edgeCount g = k}),
      componentCount x.1 ∈ Finset.range (n + 1) := fun x _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (componentCount_le x.1))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_const, smul_eq_mul, mul_one, graphCount_def, Nat.card_eq_fintype_card,
    ← Finset.card_univ]
  refine Finset.card_bij (fun x hx ↦ ⟨x.1, x.2, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg
      (fun z : {g : SimpleGraph (Fin n) // edgeCount g = k ∧ componentCount g = s} ↦ z.1) h))
    (fun y _ ↦ ⟨⟨y.1, y.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2.2⟩, rfl⟩)

/-- $A_{n,k} = \binom{n(n-1)/2}{k}$ (`main.tex:202`). -/
theorem edgeGraphCount_eq_choose (n k : ℕ) :
    edgeGraphCount n k = (n.choose 2).choose k := by
  classical
  rw [edgeGraphCount_def]
  let E := (⊤ : SimpleGraph (Fin n)).edgeFinset
  have hcardE : E.card = n.choose 2 := by
    convert @card_edgeFinset_top_eq_card_choose_two (Fin n) _ _
    exact (Fintype.card_fin n).symm
  have hmem_fromEdgeSet : ∀ {s : Finset (Sym2 (Fin n))}, s ⊆ E →
      ∀ e : Sym2 (Fin n), e ∈ (fromEdgeSet (s : Set (Sym2 (Fin n)))).edgeSet ↔ e ∈ s := by
    intro s hs e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeSet, fromEdgeSet_adj, Finset.mem_coe]
      refine ⟨fun h ↦ h.1, fun he ↦ ⟨he, ?_⟩⟩
      have htop : (⊤ : SimpleGraph (Fin n)).Adj u v := mem_edgeFinset.mp (hs he)
      exact htop.ne
  have hfin_fromEdgeSet : ∀ {s : Finset (Sym2 (Fin n))}, s ⊆ E →
      (fromEdgeSet (s : Set (Sym2 (Fin n)))).edgeFinset = s := by
    intro s hs
    ext e
    rw [mem_edgeFinset, hmem_fromEdgeSet hs]
  rw [← hcardE, ← Finset.card_powersetCard k E, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun ⟨g, hg⟩ ↦
        ⟨g.edgeFinset, Finset.mem_powersetCard.mpr ⟨edgeFinset_mono le_top, by
          rwa [← edgeCount_eq_card_edgeFinset]⟩⟩
      invFun := fun ⟨s, hs⟩ ↦
        ⟨fromEdgeSet (s : Set (Sym2 (Fin n))), by
          rw [edgeCount_eq_card_edgeFinset, hfin_fromEdgeSet (Finset.mem_powersetCard.mp hs).1,
            (Finset.mem_powersetCard.mp hs).2]⟩
      left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (by simp)
      right_inv := fun ⟨s, hs⟩ ↦ Subtype.ext (by
        ext e
        simp only [mem_edgeFinset]
        exact hmem_fromEdgeSet (Finset.mem_powersetCard.mp hs).1 e) }

/-- A graph on $n$ vertices with $s$ components has at least $n - s$ edges, so $A_{n,k,s} = 0$
whenever $k + s < n$ (`main.tex:580`). -/
theorem graphCount_eq_zero_of_lt {n k s : ℕ} (h : k + s < n) :
    graphCount n k s = 0 := by
  classical
  rw [graphCount_def, Nat.card_eq_zero]
  refine Or.inl ⟨fun ⟨g, hk, hs⟩ ↦ ?_⟩
  have hle := card_verts_le_card_edgeFinset_add_card_connectedComponent g
  rw [Fintype.card_fin, ← edgeCount_eq_card_edgeFinset, ← componentCount_def, hk, hs] at hle
  omega

/-- Minimal-edge graphs on $n$ vertices with $s \le n$ components are precisely forests with $s$
trees: $A_{n, n - s, s} = F_{s, n}$ (`main.tex:580`). -/
theorem graphCount_sub_eq_forestCount {n s : ℕ} (hs : s ≤ n) :
    graphCount n (n - s) s = forestCount s n := by
  rw [graphCount_def, forestCount_def]
  refine Nat.card_congr
    { toFun := fun ⟨g, hk, hcomp⟩ ↦ ⟨g, ?_, hcomp⟩
      invFun := fun ⟨g, hacyc, hcomp⟩ ↦ ⟨g, ?_, hcomp⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  · classical
    rw [← cyclomaticNumber_eq_zero_iff_isAcyclic]
    have hcyc := cyclomaticNumber_add_card_verts g
    rw [Fintype.card_fin, ← edgeCount_eq_card_edgeFinset, ← componentCount_def, hk, hcomp] at hcyc
    omega
  · classical
    have hcyc := cyclomaticNumber_add_card_verts g
    rw [cyclomaticNumber_eq_zero_iff_isAcyclic.mpr hacyc, zero_add, Fintype.card_fin,
      ← edgeCount_eq_card_edgeFinset, ← componentCount_def, hcomp] at hcyc
    omega

/-- Cayley's formula for $F_{1, n}$: the number of forests on $n \ge 1$ vertices with $1$ component
(i.e. labeled trees on `Fin n`) is $n^{n-2}$ (`main.tex:583`). -/
theorem forestCount_one (n : ℕ) (hn : 1 ≤ n) :
    forestCount 1 n = n ^ (n - 2) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have htree := natCard_isTree (Fin n)
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at htree
  rw [← htree, forestCount_def]
  refine Nat.card_congr
    { toFun := fun ⟨g, hacyc, hcomp⟩ ↦
        ⟨g, ⟨(componentCount_eq_one_iff_connected g).mp hcomp, hacyc⟩⟩
      invFun := fun ⟨g, htree⟩ ↦
        ⟨g, htree.isAcyclic, (componentCount_eq_one_iff_connected g).mpr htree.connected⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

private lemma bot_reachable_iff_eq {n : ℕ} (u v : Fin n) :
    (⊥ : SimpleGraph (Fin n)).Reachable u v ↔ u = v := by
  refine ⟨fun ⟨p⟩ ↦ ?_, fun h ↦ h ▸ Reachable.refl u⟩
  cases p with
  | nil => rfl
  | cons hadj _ => exact False.elim hadj

@[simp]
theorem forestCount_self (n : ℕ) : forestCount n n = 1 := by
  rw [← graphCount_sub_eq_forestCount le_rfl, Nat.sub_self, graphCount_def]
  have hbot : edgeCount (⊥ : SimpleGraph (Fin n)) = 0 ∧
      componentCount (⊥ : SimpleGraph (Fin n)) = n := by
    refine ⟨by simp [edgeCount_def], ?_⟩
    rw [componentCount_def]
    exact (Nat.card_congr
      { toFun := Quot.lift id fun u v h ↦ (bot_reachable_iff_eq u v).mp h
        invFun := (⊥ : SimpleGraph (Fin n)).connectedComponentMk
        left_inv := ConnectedComponent.ind fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }).trans (by simp)
  have huniq : Unique {g : SimpleGraph (Fin n) // edgeCount g = 0 ∧ componentCount g = n} :=
    { default := ⟨⊥, hbot⟩
      uniq := fun ⟨g, he, _⟩ ↦ Subtype.ext (by
        ext u v
        simp only [bot_adj, iff_false]
        intro huv
        have hpos : 0 < edgeCount g := by
          rw [edgeCount_def]
          have : Nonempty g.edgeSet := ⟨⟨s(u, v), huv⟩⟩
          exact Nat.card_pos
        omega) }
  exact Nat.card_unique

/-! ### 2. Erdős–Rényi Random Graph $G(n, p)$, Component Distribution, and Moments -/

/-- Point probability of a fixed graph $g \in G_n$ under $G(n, p)$:
$\mathsf{P}\{G(n, p) = g\} = p^{E(g)} (1 - p)^{\binom{n}{2} - E(g)}$ (`main.tex:108`). -/
theorem erdosRenyi_real_singleton {n : ℕ} (p : unitInterval) (g : SimpleGraph (Fin n)) :
    (erdosRenyiMeasure (Fin n) p).real {g} =
      (p : ℝ) ^ edgeCount g * (1 - (p : ℝ)) ^ (n.choose 2 - edgeCount g) := by
  classical
  let ι := {e : Sym2 (Fin n) // ¬ e.IsDiag}
  let ω₀ : ι → Bool := (edgeBoolEquiv (Fin n)).symm g
  have hpre : edgeBoolEquiv (Fin n) ⁻¹' ({g} : Set (SimpleGraph (Fin n))) = {ω₀} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, ω₀]
    exact ⟨fun h ↦ by rw [← h, Equiv.symm_apply_apply],
      fun h ↦ by rw [h, Equiv.apply_symm_apply]⟩
  rw [erdosRenyiMeasure_real_apply, hpre, bernoulliHomMeasure_def,
    bernoulliProdMeasure_real_singleton]
  let S : Finset ι := Finset.univ.filter fun e ↦ ω₀ e = true
  have hcardι : Fintype.card ι = n.choose 2 := by
    simpa [ι, Fintype.card_fin] using Sym2.card_subtype_not_diag (α := Fin n)
  have hcardS : S.card = edgeCount g := by
    rw [edgeCount_eq_card_edgeFinset]
    refine Finset.card_bij (fun e _ ↦ e.1)
      (fun e he ↦ mem_edgeFinset.mpr ((edgeBoolEquiv_symm_apply_eq_true (Fin n) g e).mp
        (Finset.mem_filter.mp he).2))
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun e he ↦ ⟨⟨e, not_isDiag_of_mem_edgeSet g (mem_edgeFinset.mp he)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (edgeBoolEquiv_symm_apply_eq_true (Fin n) g _).mpr (mem_edgeFinset.mp he)⟩, rfl⟩)
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e : ι ↦ ω₀ e = true)]
  have h1 : ∏ x ∈ S, (if ω₀ x = true then (p : ℝ) else 1 - (p : ℝ)) =
      (p : ℝ) ^ edgeCount g := by
    have hcongr : ∏ x ∈ S, (if ω₀ x = true then (p : ℝ) else 1 - (p : ℝ)) =
        ∏ _x ∈ S, (p : ℝ) :=
      Finset.prod_congr rfl fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
    rw [hcongr, Finset.prod_const, hcardS]
  have h2 : ∏ x ∈ Finset.univ.filter (fun e : ι ↦ ¬ ω₀ e = true),
        (if ω₀ x = true then (p : ℝ) else 1 - (p : ℝ)) =
      (1 - (p : ℝ)) ^ (n.choose 2 - edgeCount g) := by
    have hcongr : ∏ x ∈ Finset.univ.filter (fun e : ι ↦ ¬ ω₀ e = true),
          (if ω₀ x = true then (p : ℝ) else 1 - (p : ℝ)) =
        ∏ _x ∈ Finset.univ.filter (fun e : ι ↦ ¬ ω₀ e = true), (1 - (p : ℝ)) :=
      Finset.prod_congr rfl fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
    have hcard_compl : (Finset.univ.filter (fun e : ι ↦ ¬ ω₀ e = true)).card =
        n.choose 2 - edgeCount g := by
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
        (p := fun e : ι ↦ ω₀ e = true)
      rw [Finset.card_univ, hcardι] at hsum
      change S.card + _ = _ at hsum
      rw [hcardS] at hsum
      omega
    rw [hcongr, Finset.prod_const, hcard_compl]
  exact congrArg₂ (· * ·) h1 h2

/-- Quotient form of the point probability (`main.tex:108`):
$\mathsf{P}\{G(n, p) = g\} = (p / q)^{E(g)} q^{n(n-1)/2}$ for $q = 1 - p \ne 0$. -/
theorem erdosRenyi_real_singleton_div {n : ℕ} (p : unitInterval) (hq : 1 - (p : ℝ) ≠ 0)
    (g : SimpleGraph (Fin n)) :
    (erdosRenyiMeasure (Fin n) p).real {g} =
      ((p : ℝ) / (1 - (p : ℝ))) ^ edgeCount g * (1 - (p : ℝ)) ^ n.choose 2 := by
  have hpow : (1 - (p : ℝ)) ^ n.choose 2 =
      (1 - (p : ℝ)) ^ (n.choose 2 - edgeCount g) * (1 - (p : ℝ)) ^ edgeCount g := by
    rw [← pow_add, Nat.sub_add_cancel (edgeCount_le_choose_two g)]
  rw [erdosRenyi_real_singleton, div_pow, hpow]
  have hqk : (1 - (p : ℝ)) ^ edgeCount g ≠ 0 := pow_ne_zero _ hq
  field_simp [hqk]

/-- Real-valued component-count random variable $\nu_n(g) = C(g)$ on $G(n, p)$ (`main.tex:112`). -/
noncomputable def nu (n : ℕ) (g : SimpleGraph (Fin n)) : ℝ :=
  (componentCount g : ℝ)

theorem nu_def (n : ℕ) (g : SimpleGraph (Fin n)) :
    nu n g = (componentCount g : ℝ) := by
  rfl

@[simp]
theorem nu_apply (n : ℕ) (g : SimpleGraph (Fin n)) :
    nu n g = (componentCount g : ℝ) := by
  rfl

/-- Probability $\mathsf{P}\{\nu_n = s\}$ that $G(n, p)$ has $s$ connected components
(`main.tex:115`). -/
noncomputable def componentProb (n s : ℕ) (p : unitInterval) : ℝ :=
  (erdosRenyiMeasure (Fin n) p).real {g : SimpleGraph (Fin n) | componentCount g = s}

theorem componentProb_def (n s : ℕ) (p : unitInterval) :
    componentProb n s p =
      (erdosRenyiMeasure (Fin n) p).real {g : SimpleGraph (Fin n) | componentCount g = s} := by
  rfl

/-- Probability $p_n = \mathsf{P}\{G(n, p) \text{ is connected}\}$ (`main.tex:112-113`). -/
noncomputable def connectedProb (n : ℕ) (p : unitInterval) : ℝ :=
  (erdosRenyiMeasure (Fin n) p).real {g : SimpleGraph (Fin n) | g.Connected}

theorem connectedProb_def (n : ℕ) (p : unitInterval) :
    connectedProb n p =
      (erdosRenyiMeasure (Fin n) p).real {g : SimpleGraph (Fin n) | g.Connected} := by
  rfl

/-- $p_n = \mathsf{P}\{\nu_n = 1\}$ (`main.tex:113`). -/
theorem connectedProb_eq_componentProb_one (n : ℕ) (p : unitInterval) :
    connectedProb n p = componentProb n 1 p := by
  rw [connectedProb_def, componentProb_def]
  congr 1
  ext g
  exact (componentCount_eq_one_iff_connected g).symm

/-- Probability $pi_n$ that $G(n, p)$ has at least one isolated vertex (`main.tex:788`). -/
noncomputable def isolatedProb (n : ℕ) (p : unitInterval) : ℝ :=
  (erdosRenyiMeasure (Fin n) p).real {g : SimpleGraph (Fin n) | ∃ v : Fin n, g.neighborSet v = ∅}

theorem isolatedProb_def (n : ℕ) (p : unitInterval) :
    isolatedProb n p =
      (erdosRenyiMeasure (Fin n) p).real
        {g : SimpleGraph (Fin n) | ∃ v : Fin n, g.neighborSet v = ∅} := by
  rfl

/-- $s$-th factorial moment $\mathsf{E}(\nu_n)^{\underline{s}}$ of $\nu_n$ under $G(n, p)$
(`main.tex:143`), defined via `ProbabilityTheory.factorialMoment`. -/
noncomputable def compFactorialMoment (n s : ℕ) (p : unitInterval) : ℝ :=
  factorialMoment (nu n) s (erdosRenyiMeasure (Fin n) p)

theorem compFactorialMoment_def (n s : ℕ) (p : unitInterval) :
    compFactorialMoment n s p = factorialMoment (nu n) s (erdosRenyiMeasure (Fin n) p) := by
  rfl

/-- $s$-th factorial moment $\mathsf{E}(\nu_n - 1)^{\underline{s}}$ of $\nu_n - 1$ under $G(n, p)$
(`main.tex:144`), defined via `ProbabilityTheory.factorialMoment`. -/
noncomputable def compSubOneFactorialMoment (n s : ℕ) (p : unitInterval) : ℝ :=
  factorialMoment (fun g ↦ nu n g - 1) s (erdosRenyiMeasure (Fin n) p)

theorem compSubOneFactorialMoment_def (n s : ℕ) (p : unitInterval) :
    compSubOneFactorialMoment n s p =
      factorialMoment (fun g ↦ nu n g - 1) s (erdosRenyiMeasure (Fin n) p) := by
  rfl

/-! ### 3. Polynomial-in-$q$ Extensions of Probabilities and Factorial Moments -/

/-- Polynomial-in-$q$ expression for $\mathsf{P}\{\nu_n = s\}$ (Eq. (1), `main.tex:115`) with
$q = 1 - p \in \mathbb{R}$. -/
noncomputable def componentProbPoly (n s : ℕ) (q : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n.choose 2 + 1),
    (graphCount n k s : ℝ) * (1 - q) ^ k * q ^ (n.choose 2 - k)

theorem componentProbPoly_def (n s : ℕ) (q : ℝ) :
    componentProbPoly n s q =
      ∑ k ∈ Finset.range (n.choose 2 + 1),
        (graphCount n k s : ℝ) * (1 - q) ^ k * q ^ (n.choose 2 - k) := by
  rfl

/-- Polynomial-in-$q$ expression for $p_n = \mathsf{P}\{\nu_n = 1\}$ (`main.tex:119`) with
$q = 1 - p \in \mathbb{R}$. -/
noncomputable def connectedProbPoly (n : ℕ) (q : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n.choose 2 + 1),
    (connectedGraphCount n k : ℝ) * (1 - q) ^ k * q ^ (n.choose 2 - k)

theorem connectedProbPoly_def (n : ℕ) (q : ℝ) :
    connectedProbPoly n q =
      ∑ k ∈ Finset.range (n.choose 2 + 1),
        (connectedGraphCount n k : ℝ) * (1 - q) ^ k * q ^ (n.choose 2 - k) := by
  rfl

theorem connectedProbPoly_eq_componentProbPoly_one (n : ℕ) (q : ℝ) :
    connectedProbPoly n q = componentProbPoly n 1 q := by
  simp only [connectedProbPoly_def, componentProbPoly_def, connectedGraphCount_eq_graphCount_one]

/-- Polynomial-in-$q$ expression for $pi_n$ via inclusion-exclusion (`main.tex:795`). -/
noncomputable def isolatedProbPoly (n : ℕ) (q : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) * q ^ (k * (n - k) + k.choose 2)

theorem isolatedProbPoly_def (n : ℕ) (q : ℝ) :
    isolatedProbPoly n q =
      ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) * q ^ (k * (n - k) + k.choose 2) := by
  rfl

/-- Polynomial-in-$q$ expression for $\mathsf{E}(\nu_n)^{\underline{s}}$ (`main.tex:347`). -/
noncomputable def compFactorialMomentPoly (n s : ℕ) (q : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (descPochhammer ℝ s).eval (k : ℝ) * componentProbPoly n k q

theorem compFactorialMomentPoly_def (n s : ℕ) (q : ℝ) :
    compFactorialMomentPoly n s q =
      ∑ k ∈ Finset.range (n + 1), (descPochhammer ℝ s).eval (k : ℝ) * componentProbPoly n k q := by
  rfl

/-- Polynomial-in-$q$ expression for $\mathsf{E}(\nu_n - 1)^{\underline{s}}$. -/
noncomputable def compSubOneFactorialMomentPoly (n s : ℕ) (q : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (descPochhammer ℝ s).eval ((k : ℝ) - 1) * componentProbPoly n k q

theorem compSubOneFactorialMomentPoly_def (n s : ℕ) (q : ℝ) :
    compSubOneFactorialMomentPoly n s q =
      ∑ k ∈ Finset.range (n + 1),
        (descPochhammer ℝ s).eval ((k : ℝ) - 1) * componentProbPoly n k q := by
  rfl

private lemma measureReal_coe_finset {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsFiniteMeasure μ] (S : Finset α) :
    μ.real (S : Set α) = ∑ x ∈ S, μ.real {x} := by
  rw [measureReal_def, ← sum_measure_singleton,
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  rfl

/-- Eq. (1) (`main.tex:115`):
$\mathsf{P}\{\nu_n = s\} = \sum_{k=0}^{\binom{n}{2}} A_{n,k,s} p^k (1 - p)^{\binom{n}{2} - k}$. -/
theorem componentProb_eq_componentProbPoly (n s : ℕ) (p : unitInterval) :
    componentProb n s p = componentProbPoly n s (1 - (p : ℝ)) := by
  classical
  rw [componentProb_def, componentProbPoly_def]
  let S : Finset (SimpleGraph (Fin n)) := Finset.univ.filter fun g ↦ componentCount g = s
  have hset :
      {g : SimpleGraph (Fin n) | componentCount g = s} = (S : Set (SimpleGraph (Fin n))) := by
    ext g; simp [S]
  rw [hset, measureReal_coe_finset]
  simp_rw [erdosRenyi_real_singleton]
  have hmaps : ∀ g ∈ S, edgeCount g ∈ Finset.range (n.choose 2 + 1) := fun g _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (edgeCount_le_choose_two g))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst : ∑ g ∈ S.filter (fun g ↦ edgeCount g = k),
        (p : ℝ) ^ edgeCount g * (1 - (p : ℝ)) ^ (n.choose 2 - edgeCount g) =
      ∑ _g ∈ S.filter (fun g ↦ edgeCount g = k),
        (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n.choose 2 - k) :=
    Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2]
  have hcard : (S.filter (fun g ↦ edgeCount g = k)).card = graphCount n k s := by
    rw [graphCount_def, Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine Finset.card_bij (fun g hg ↦ ⟨g, (Finset.mem_filter.mp hg).2,
      (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun ⟨g, hk, hs⟩ _ ↦ ⟨g, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, hk⟩, rfl⟩)
  rw [hconst, Finset.sum_const, nsmul_eq_mul, hcard, sub_sub_cancel, mul_assoc]

/-- Quotient series form of Eq. (1) (`main.tex:115`) for $q = 1 - p \ne 0$. -/
theorem componentProb_eq_sum_graphCount_div (n s : ℕ) (p : unitInterval)
    (hq : 1 - (p : ℝ) ≠ 0) :
    componentProb n s p =
      ∑ k ∈ Finset.range (n.choose 2 + 1),
        (graphCount n k s : ℝ) * ((p : ℝ) / (1 - (p : ℝ))) ^ k * (1 - (p : ℝ)) ^ n.choose 2 := by
  rw [componentProb_eq_componentProbPoly, componentProbPoly_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n.choose 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow : (1 - (p : ℝ)) ^ n.choose 2 =
      (1 - (p : ℝ)) ^ (n.choose 2 - k) * (1 - (p : ℝ)) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [sub_sub_cancel, div_pow, hpow]
  have hqk : (1 - (p : ℝ)) ^ k ≠ 0 := pow_ne_zero k hq
  field_simp [hqk]

/-- Expansion of $p_n$ in terms of $B_{n,k}$ (`main.tex:119`). -/
theorem connectedProb_eq_connectedProbPoly (n : ℕ) (p : unitInterval) :
    connectedProb n p = connectedProbPoly n (1 - (p : ℝ)) := by
  rw [connectedProb_eq_componentProb_one, connectedProbPoly_eq_componentProbPoly_one,
    componentProb_eq_componentProbPoly]

/-- Quotient series form of $p_n$ (`main.tex:119`) for $q = 1 - p \ne 0$. -/
theorem connectedProb_eq_sum_connectedGraphCount_div (n : ℕ) (p : unitInterval)
    (hq : 1 - (p : ℝ) ≠ 0) :
    connectedProb n p =
      ∑ k ∈ Finset.range (n.choose 2 + 1),
        (connectedGraphCount n k : ℝ) * ((p : ℝ) / (1 - (p : ℝ))) ^ k *
          (1 - (p : ℝ)) ^ n.choose 2 := by
  rw [connectedProb_eq_componentProb_one, componentProb_eq_sum_graphCount_div n 1 p hq]
  refine Finset.sum_congr rfl fun k _ ↦ by rw [connectedGraphCount_eq_graphCount_one]

@[simp]
theorem componentProbPoly_zero_zero (q : ℝ) : componentProbPoly 0 0 q = 1 := by
  simp [componentProbPoly_def]

theorem componentProbPoly_zero_of_ne {s : ℕ} (hs : s ≠ 0) (q : ℝ) :
    componentProbPoly 0 s q = 0 := by
  simp [componentProbPoly_def, graphCount_zero_of_ne (Or.inr hs)]

theorem componentProbPoly_zero_right_of_ne {n : ℕ} (hn : n ≠ 0) (q : ℝ) :
    componentProbPoly n 0 q = 0 := by
  rw [componentProbPoly_def]
  exact Finset.sum_eq_zero fun k _ ↦ by simp [graphCount_zero_right_of_ne hn]

theorem componentProbPoly_of_gt {n s : ℕ} (hs : n < s) (q : ℝ) :
    componentProbPoly n s q = 0 := by
  rw [componentProbPoly_def]
  exact Finset.sum_eq_zero fun k _ ↦ by simp [graphCount_of_gt_components hs]

theorem componentProb_of_gt {n s : ℕ} (hs : n < s) (p : unitInterval) :
    componentProb n s p = 0 := by
  rw [componentProb_eq_componentProbPoly, componentProbPoly_of_gt hs]

/-- $p_0 = 0$ (`main.tex:121`). -/
@[simp]
theorem connectedProbPoly_zero (q : ℝ) : connectedProbPoly 0 q = 0 := by
  simp [connectedProbPoly_def]

@[simp]
theorem connectedProb_zero (p : unitInterval) : connectedProb 0 p = 0 := by
  rw [connectedProb_eq_connectedProbPoly, connectedProbPoly_zero]

/-- $p_1 = 1$ (`main.tex:121`). -/
@[simp]
theorem connectedProbPoly_one (q : ℝ) : connectedProbPoly 1 q = 1 := by
  have h1 : connectedGraphCount 1 0 = 1 := by
    rw [connectedGraphCount_def]
    have hconn1 : (⊥ : SimpleGraph (Fin 1)).Connected :=
      { preconnected := fun u v ↦ by rw [Subsingleton.elim u v]
        nonempty := ⟨0⟩ }
    have hedge1 : edgeCount (⊥ : SimpleGraph (Fin 1)) = 0 := by
      have hle := edgeCount_le_choose_two (⊥ : SimpleGraph (Fin 1))
      simpa using hle
    have : Unique {g : SimpleGraph (Fin 1) // g.Connected ∧ edgeCount g = 0} :=
      { default := ⟨⊥, hconn1, hedge1⟩
        uniq := fun ⟨g, _, _⟩ ↦ Subtype.ext (Subsingleton.elim _ _) }
    exact Nat.card_unique
  simp [connectedProbPoly_def, h1]

@[simp]
theorem connectedProb_one (p : unitInterval) : connectedProb 1 p = 1 := by
  rw [connectedProb_eq_connectedProbPoly, connectedProbPoly_one]

theorem sum_componentProbPoly (n : ℕ) (q : ℝ) :
    ∑ s ∈ Finset.range (n + 1), componentProbPoly n s q = 1 := by
  simp only [componentProbPoly_def]
  rw [Finset.sum_comm]
  have hsum : ∑ x ∈ Finset.range (n.choose 2 + 1),
        ∑ y ∈ Finset.range (n + 1),
          (graphCount n x y : ℝ) * (1 - q) ^ x * q ^ (n.choose 2 - x) =
      ∑ x ∈ Finset.range (n.choose 2 + 1),
        ((n.choose 2).choose x : ℝ) * (1 - q) ^ x * q ^ (n.choose 2 - x) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, ← edgeGraphCount_eq_sum_graphCount,
        edgeGraphCount_eq_choose]
  rw [hsum]
  have hbin := (add_pow (1 - q) q (n.choose 2)).symm
  rw [sub_add_cancel, one_pow] at hbin
  exact (Finset.sum_congr rfl fun k _ ↦ by ring).trans hbin

theorem compFactorialMoment_eq_compFactorialMomentPoly (n s : ℕ) (p : unitInterval) :
    compFactorialMoment n s p = compFactorialMomentPoly n s (1 - (p : ℝ)) := by
  classical
  rw [compFactorialMoment_def, factorialMoment_def, compFactorialMomentPoly_def]
  simp_rw [← componentProb_eq_componentProbPoly, componentProb_def]
  rw [integral_fintype (Integrable.of_finite)]
  have hmaps : ∀ g ∈ (Finset.univ : Finset (SimpleGraph (Fin n))),
      componentCount g ∈ Finset.range (n + 1) := fun g _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (componentCount_le g))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst : ∑ x ∈ Finset.univ.filter (fun g : SimpleGraph (Fin n) ↦ componentCount g = k),
        (erdosRenyiMeasure (Fin n) p).real {x} • (descPochhammer ℝ s).eval (nu n x) =
      ∑ x ∈ Finset.univ.filter (fun g : SimpleGraph (Fin n) ↦ componentCount g = k),
        (descPochhammer ℝ s).eval (k : ℝ) * (erdosRenyiMeasure (Fin n) p).real {x} :=
    Finset.sum_congr rfl fun g hg ↦ by
      rw [nu_apply, (Finset.mem_filter.mp hg).2, smul_eq_mul, mul_comm]
  rw [hconst, ← Finset.mul_sum]
  congr 1
  have hset : {g : SimpleGraph (Fin n) | componentCount g = k} =
      ↑(Finset.univ.filter fun g : SimpleGraph (Fin n) ↦ componentCount g = k) := by
    ext g; simp
  rw [hset, measureReal_coe_finset]

theorem compSubOneFactorialMoment_eq_compSubOneFactorialMomentPoly (n s : ℕ) (p : unitInterval) :
    compSubOneFactorialMoment n s p = compSubOneFactorialMomentPoly n s (1 - (p : ℝ)) := by
  classical
  rw [compSubOneFactorialMoment_def, factorialMoment_def, compSubOneFactorialMomentPoly_def]
  simp_rw [← componentProb_eq_componentProbPoly, componentProb_def]
  rw [integral_fintype (Integrable.of_finite)]
  have hmaps : ∀ g ∈ (Finset.univ : Finset (SimpleGraph (Fin n))),
      componentCount g ∈ Finset.range (n + 1) := fun g _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (componentCount_le g))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst : ∑ x ∈ Finset.univ.filter (fun g : SimpleGraph (Fin n) ↦ componentCount g = k),
        (erdosRenyiMeasure (Fin n) p).real {x} • (descPochhammer ℝ s).eval (nu n x - 1) =
      ∑ x ∈ Finset.univ.filter (fun g : SimpleGraph (Fin n) ↦ componentCount g = k),
        (descPochhammer ℝ s).eval ((k : ℝ) - 1) * (erdosRenyiMeasure (Fin n) p).real {x} :=
    Finset.sum_congr rfl fun g hg ↦ by
      rw [nu_apply, (Finset.mem_filter.mp hg).2, smul_eq_mul, mul_comm]
  rw [hconst, ← Finset.mul_sum]
  congr 1
  have hset : {g : SimpleGraph (Fin n) | componentCount g = k} =
      ↑(Finset.univ.filter fun g : SimpleGraph (Fin n) ↦ componentCount g = k) := by
    ext g; simp
  rw [hset, measureReal_coe_finset]

@[simp]
theorem compFactorialMomentPoly_zero_right (n : ℕ) (q : ℝ) :
    compFactorialMomentPoly n 0 q = 1 := by
  simp [compFactorialMomentPoly_def, sum_componentProbPoly]

@[simp]
theorem compSubOneFactorialMomentPoly_zero_right (n : ℕ) (q : ℝ) :
    compSubOneFactorialMomentPoly n 0 q = 1 := by
  simp [compSubOneFactorialMomentPoly_def, sum_componentProbPoly]

@[simp]
theorem compFactorialMoment_zero_right (n : ℕ) (p : unitInterval) :
    compFactorialMoment n 0 p = 1 := by
  rw [compFactorialMoment_eq_compFactorialMomentPoly, compFactorialMomentPoly_zero_right]

@[simp]
theorem compSubOneFactorialMoment_zero_right (n : ℕ) (p : unitInterval) :
    compSubOneFactorialMoment n 0 p = 1 := by
  rw [compSubOneFactorialMoment_eq_compSubOneFactorialMomentPoly,
    compSubOneFactorialMomentPoly_zero_right]

/-! ### 4. Special Generating Functions (SG-Functions) and the Convolution Formula -/

/-- Special generating function (SG-function, `main.tex:125`):
$R(x, q) = \sum_{n=0}^\infty \frac{x^n}{n! q^{n(n-1)/2}} r_n$. -/
noncomputable def sgSeries (q : ℝ) (r : ℕ → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ r n / ((n.factorial : ℝ) * q ^ n.choose 2)

theorem sgSeries_def (q : ℝ) (r : ℕ → ℝ) :
    sgSeries q r = PowerSeries.mk fun n ↦ r n / ((n.factorial : ℝ) * q ^ n.choose 2) := by
  rfl

@[simp]
theorem coeff_sgSeries (q : ℝ) (r : ℕ → ℝ) (n : ℕ) :
    PowerSeries.coeff n (sgSeries q r) = r n / ((n.factorial : ℝ) * q ^ n.choose 2) :=
  PowerSeries.coeff_mk n _

@[simp]
theorem constantCoeff_sgSeries (q : ℝ) (r : ℕ → ℝ) :
    PowerSeries.constantCoeff (sgSeries q r) = r 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_sgSeries]
  simp

/-- Inverse coefficient extraction for SG-functions:
recovers $r_n = n! q^{\binom{n}{2}} [x^n] F$. -/
noncomputable def sgCoeff (q : ℝ) (F : PowerSeries ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * q ^ n.choose 2 * PowerSeries.coeff n F

theorem sgCoeff_def (q : ℝ) (F : PowerSeries ℝ) (n : ℕ) :
    sgCoeff q F n = (n.factorial : ℝ) * q ^ n.choose 2 * PowerSeries.coeff n F := by
  rfl

@[simp]
theorem sgCoeff_sgSeries {q : ℝ} (hq : q ≠ 0) (r : ℕ → ℝ) (n : ℕ) :
    sgCoeff q (sgSeries q r) n = r n := by
  rw [sgCoeff_def, coeff_sgSeries]
  have h1 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2 : q ^ n.choose 2 ≠ 0 := pow_ne_zero _ hq
  exact mul_div_cancel₀ (r n) (mul_ne_zero h1 h2)

theorem sgSeries_ext {q : ℝ} (hq : q ≠ 0) {F G : PowerSeries ℝ}
    (h : ∀ n : ℕ, sgCoeff q F n = sgCoeff q G n) : F = G := by
  ext n
  have hn := h n
  simp only [sgCoeff_def] at hn
  have h1 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2 : q ^ n.choose 2 ≠ 0 := pow_ne_zero _ hq
  exact mul_left_cancel₀ (mul_ne_zero h1 h2) hn

@[simp]
theorem sgSeries_add (q : ℝ) (r t : ℕ → ℝ) :
    sgSeries q (fun n ↦ r n + t n) = sgSeries q r + sgSeries q t := by
  ext n; simp [add_div]

@[simp]
theorem sgSeries_sub (q : ℝ) (r t : ℕ → ℝ) :
    sgSeries q (fun n ↦ r n - t n) = sgSeries q r - sgSeries q t := by
  ext n; simp [sub_div]

@[simp]
theorem sgSeries_const_mul (q : ℝ) (c : ℝ) (r : ℕ → ℝ) :
    sgSeries q (fun n ↦ c * r n) = PowerSeries.C c * sgSeries q r := by
  ext n; simp [mul_div_assoc]

/-- SG-convolution of two sequences $r, t : \mathbb{N} \to \mathbb{R}$ (`main.tex:258`):
$z_n = \sum_{k=0}^n \binom{n}{k} q^{k(n-k)} r_k t_{n-k}$. -/
noncomputable def sgConv (q : ℝ) (r t : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * q ^ (k * (n - k)) * r k * t (n - k)

theorem sgConv_def (q : ℝ) (r t : ℕ → ℝ) (n : ℕ) :
    sgConv q r t n =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * q ^ (k * (n - k)) * r k * t (n - k) := by
  rfl

private lemma two_mul_choose_two_add (m : ℕ) : 2 * m.choose 2 + m = m * m := by
  have h2 : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right, mul_comm]
    exact Nat.div_mul_cancel (Nat.even_mul_pred_self m).two_dvd
  rw [h2]
  cases m with
  | zero => rfl
  | succ d =>
    simp only [Nat.add_sub_cancel]
    ring

private lemma choose_two_split {n k : ℕ} (hk : k ≤ n) :
    n.choose 2 = k.choose 2 + (n - k).choose 2 + k * (n - k) := by
  set b := n - k
  have hnk : n = k + b := (Nat.add_sub_of_le hk).symm
  rw [hnk]
  have h1 := two_mul_choose_two_add (k + b)
  have h2 := two_mul_choose_two_add k
  have h3 := two_mul_choose_two_add b
  have hsq : (k + b) * (k + b) = k * k + b * b + 2 * (k * b) := by ring
  omega

/-- **Lemma 4 (Convolution Formula)** (`main.tex:256-260`), series form:
multiplying two SG-functions $R$ and $T$ yields the SG-function of their SG-convolution
$z_n = \sum_{k=0}^n \binom{n}{k} q^{k(n-k)} r_k t_{n-k}$. -/
theorem sgSeries_mul {q : ℝ} (hq : q ≠ 0) (r t : ℕ → ℝ) :
    sgSeries q r * sgSeries q t = sgSeries q (sgConv q r t) := by
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_sgSeries,
    sgConv_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coeff_sgSeries, coeff_sgSeries]
  have hch :
      (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hq_split : q ^ n.choose 2 =
      q ^ k.choose 2 * q ^ (n - k).choose 2 * q ^ (k * (n - k)) := by
    rw [choose_two_split hle, pow_add, pow_add]
  have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfnk : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hchk : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne'
  have hqk : q ^ k.choose 2 ≠ 0 := pow_ne_zero _ hq
  have hqnk : q ^ (n - k).choose 2 ≠ 0 := pow_ne_zero _ hq
  have hqknk : q ^ (k * (n - k)) ≠ 0 := pow_ne_zero _ hq
  rw [hq_split, ← hch]
  field_simp [hfk, hfnk, hchk, hqk, hqnk, hqknk]

/-- **Lemma 4 (Convolution Formula)** (`main.tex:256-260`), coefficient form:
for the product $R T$ of two SG-functions $R$ and $T$, the $n$-th SG-coefficient is
$z_n = \sum_{k=0}^n \binom{n}{k} q^{k(n-k)} r_k t_{n-k}$. -/
theorem sgCoeff_mul {q : ℝ} (hq : q ≠ 0) (r t : ℕ → ℝ) (n : ℕ) :
    sgCoeff q (sgSeries q r * sgSeries q t) n =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * q ^ (k * (n - k)) * r k * t (n - k) := by
  rw [sgSeries_mul hq, sgCoeff_sgSeries hq, sgConv_def]

/-- Formal $x$-derivative of an SG-function:
$(\text{sgSeries } q\ r)' = \text{sgSeries } q\ (n \mapsto r_{n+1} / q^n)$. -/
theorem derivative_sgSeries {q : ℝ} (hq : q ≠ 0) (r : ℕ → ℝ) :
    PowerSeries.derivative (sgSeries q r) = sgSeries q (fun n ↦ r (n + 1) / q ^ n) := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_sgSeries, coeff_sgSeries]
  have hch : (n + 1).choose 2 = n.choose 2 + n := by
    rw [Nat.choose_succ_succ n 1, Nat.choose_one_right, add_comm]
  have hfac : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; rfl
  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hqn : q ^ n ≠ 0 := pow_ne_zero _ hq
  have hqc : q ^ n.choose 2 ≠ 0 := pow_ne_zero _ hq
  rw [hch, pow_add, hfac]
  field_simp [hfn, hn1, hqn, hqc]

/-- Euler operator $x \frac{d}{dx}$ on an SG-function:
$x (\text{sgSeries } q\ r)' = \text{sgSeries } q\ (n \mapsto n r_n)$. -/
theorem X_mul_derivative_sgSeries (q : ℝ) (r : ℕ → ℝ) :
    PowerSeries.X * PowerSeries.derivative (sgSeries q r) =
      sgSeries q (fun n ↦ (n : ℝ) * r n) := by
  ext (_ | n)
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, coeff_sgSeries, coeff_sgSeries]
    push_cast
    ring

/-- Operator $\widehat{R}$ (`main.tex:134`): SG-function of the $q$-derivatives $dr_n(q)/dq$. -/
noncomputable def sgHat (r : ℕ → ℝ → ℝ) (q : ℝ) : PowerSeries ℝ :=
  sgSeries q (fun n ↦ deriv (r n) q)

theorem sgHat_def (r : ℕ → ℝ → ℝ) (q : ℝ) :
    sgHat r q = sgSeries q (fun n ↦ deriv (r n) q) := by
  rfl

/-- Termwise $q$-derivative $R'_q$ of the power series $R(x, q)$ (`main.tex:383, 386`). -/
noncomputable def sgDerivQ (r : ℕ → ℝ → ℝ) (q : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ deriv (fun q' ↦ PowerSeries.coeff n (sgSeries q' (fun m ↦ r m q'))) q

theorem sgDerivQ_def (r : ℕ → ℝ → ℝ) (q : ℝ) :
    sgDerivQ r q =
      PowerSeries.mk fun n ↦
        deriv (fun q' ↦ PowerSeries.coeff n (sgSeries q' (fun m ↦ r m q'))) q := by
  rfl

@[simp]
theorem coeff_sgDerivQ (r : ℕ → ℝ → ℝ) (q : ℝ) (n : ℕ) :
    PowerSeries.coeff n (sgDerivQ r q) =
      deriv (fun q' ↦ r n q' / ((n.factorial : ℝ) * q' ^ n.choose 2)) q := by
  simp only [sgDerivQ_def, PowerSeries.coeff_mk, coeff_sgSeries]

/-- Canonical SG-function $A = \sum_{n=0}^\infty \frac{x^n}{n! q^{n(n-1)/2}}$ (`main.tex:140`). -/
noncomputable def sgA (q : ℝ) : PowerSeries ℝ :=
  sgSeries q (fun _ ↦ 1)

theorem sgA_def (q : ℝ) : sgA q = sgSeries q (fun _ ↦ 1) := by
  rfl

/-- Canonical SG-function $B = \sum_{n=0}^\infty \frac{x^n}{n! q^{n(n-1)/2}} p_n$
(`main.tex:141`). -/
noncomputable def sgB (q : ℝ) : PowerSeries ℝ :=
  sgSeries q (fun n ↦ connectedProbPoly n q)

theorem sgB_def (q : ℝ) : sgB q = sgSeries q (fun n ↦ connectedProbPoly n q) := by
  rfl

@[simp]
theorem constantCoeff_sgB (q : ℝ) : PowerSeries.constantCoeff (sgB q) = 0 := by
  simp [sgB_def]

theorem hasSubst_sgB (q : ℝ) : PowerSeries.HasSubst (sgB q) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_sgB q)

/-- SG-function $B_s = \sum_{n=0}^\infty \frac{x^n}{n! q^{n(n-1)/2}} \mathsf{P}\{\nu_n = s\}$
(`main.tex:292`). -/
noncomputable def sgBs (s : ℕ) (q : ℝ) : PowerSeries ℝ :=
  sgSeries q (fun n ↦ componentProbPoly n s q)

theorem sgBs_def (s : ℕ) (q : ℝ) : sgBs s q = sgSeries q (fun n ↦ componentProbPoly n s q) := by
  rfl

/-- Canonical SG-function $E = \sum_{n=0}^\infty \frac{x^n}{n! q^{n(n-1)/2}} \mathsf{E}\nu_n$
(`main.tex:142`). -/
noncomputable def sgE (q : ℝ) : PowerSeries ℝ :=
  sgSeries q (fun n ↦ compFactorialMomentPoly n 1 q)

theorem sgE_def (q : ℝ) : sgE q = sgSeries q (fun n ↦ compFactorialMomentPoly n 1 q) := by
  rfl

/-- Canonical SG-function $M_s = \sum_{n=0}^\infty \frac{x^n}{n! q^{n(n-1)/2}}
\mathsf{E}(\nu_n)^{\underline{s}}$ (`main.tex:143`). -/
noncomputable def sgM (s : ℕ) (q : ℝ) : PowerSeries ℝ :=
  sgSeries q (fun n ↦ compFactorialMomentPoly n s q)

theorem sgM_def (s : ℕ) (q : ℝ) : sgM s q = sgSeries q (fun n ↦ compFactorialMomentPoly n s q) := by
  rfl

/-- Canonical SG-function $\mathcal{M}_s = \sum_{n=0}^\infty \frac{x^n}{n! q^{n(n-1)/2}}
\mathsf{E}(\nu_n - 1)^{\underline{s}}$ (`main.tex:144`). -/
noncomputable def sgCalM (s : ℕ) (q : ℝ) : PowerSeries ℝ :=
  sgSeries q (fun n ↦ compSubOneFactorialMomentPoly n s q)

theorem sgCalM_def (s : ℕ) (q : ℝ) :
    sgCalM s q = sgSeries q (fun n ↦ compSubOneFactorialMomentPoly n s q) := by
  rfl

/-- SG-function $PI = \sum_{n=0}^\infty \frac{x^n}{n! q^{n(n-1)/2}} pi_n$ (`main.tex:797`). -/
noncomputable def sgPI (q : ℝ) : PowerSeries ℝ :=
  sgSeries q (fun n ↦ isolatedProbPoly n q)

theorem sgPI_def (q : ℝ) : sgPI q = sgSeries q (fun n ↦ isolatedProbPoly n q) := by
  rfl

@[simp]
theorem sgM_zero (q : ℝ) : sgM 0 q = sgA q := by
  ext n; simp [sgM_def, sgA_def]

@[simp]
theorem sgCalM_zero (q : ℝ) : sgCalM 0 q = sgA q := by
  ext n; simp [sgCalM_def, sgA_def]

@[simp]
theorem sgM_one (q : ℝ) : sgM 1 q = sgE q := by
  rfl

/-- Bivariate generating function $A(x, y) = \sum_{n,k} \frac{A_{n,k}}{n!} x^n y^k$ viewed as a
formal power series in $x$ for any $y \in \mathbb{R}$ (`main.tex:173`). -/
noncomputable def bivarA (y : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦
    (∑ k ∈ Finset.range (n.choose 2 + 1), (edgeGraphCount n k : ℝ) * y ^ k) / (n.factorial : ℝ)

theorem bivarA_def (y : ℝ) :
    bivarA y =
      PowerSeries.mk fun n ↦
        (∑ k ∈ Finset.range (n.choose 2 + 1), (edgeGraphCount n k : ℝ) * y ^ k) /
          (n.factorial : ℝ) := by
  rfl

/-- Bivariate generating function $B(x, y) = \sum_{n,k} \frac{B_{n,k}}{n!} x^n y^k$ viewed as a
formal power series in $x$ for any $y \in \mathbb{R}$ (`main.tex:173`). -/
noncomputable def bivarB (y : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦
    (∑ k ∈ Finset.range (n.choose 2 + 1), (connectedGraphCount n k : ℝ) * y ^ k) /
      (n.factorial : ℝ)

theorem bivarB_def (y : ℝ) :
    bivarB y =
      PowerSeries.mk fun n ↦
        (∑ k ∈ Finset.range (n.choose 2 + 1), (connectedGraphCount n k : ℝ) * y ^ k) /
          (n.factorial : ℝ) := by
  rfl

@[simp]
theorem constantCoeff_bivarB (y : ℝ) : PowerSeries.constantCoeff (bivarB y) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, bivarB_def, PowerSeries.coeff_mk]
  simp

theorem hasSubst_bivarB (y : ℝ) : PowerSeries.HasSubst (bivarB y) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_bivarB y)

/-- Component-stratified bivariate series $\sum_{n,k} \frac{A_{n,k,s}}{n!} x^n y^k$ (Eq. (4),
`main.tex:190`). -/
noncomputable def bivarAs (s : ℕ) (y : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦
    (∑ k ∈ Finset.range (n.choose 2 + 1), (graphCount n k s : ℝ) * y ^ k) / (n.factorial : ℝ)

theorem bivarAs_def (s : ℕ) (y : ℝ) :
    bivarAs s y =
      PowerSeries.mk fun n ↦
        (∑ k ∈ Finset.range (n.choose 2 + 1), (graphCount n k s : ℝ) * y ^ k) /
          (n.factorial : ℝ) := by
  rfl

/-- Coefficientwise domination $X \gg Y$ on formal power series (`main.tex:422-427`):
$\sum a_n x^n \gg \sum b_n x^n$ iff $a_n \ge b_n$ for all $n \ge 0$. -/
def sgDom (F G : PowerSeries ℝ) : Prop :=
  ∀ n : ℕ, PowerSeries.coeff n G ≤ PowerSeries.coeff n F

theorem sgDom_def (F G : PowerSeries ℝ) :
    sgDom F G = ∀ n : ℕ, PowerSeries.coeff n G ≤ PowerSeries.coeff n F := by
  rfl

@[simp]
theorem sgDom_iff {F G : PowerSeries ℝ} :
    sgDom F G ↔ ∀ n : ℕ, PowerSeries.coeff n G ≤ PowerSeries.coeff n F := by
  rfl

theorem sgDom_refl (F : PowerSeries ℝ) : sgDom F F :=
  fun _ ↦ le_rfl

theorem sgDom.trans {F G H : PowerSeries ℝ} (hFG : sgDom F G) (hGH : sgDom G H) :
    sgDom F H :=
  fun n ↦ (hGH n).trans (hFG n)

/-- If $X \gg Y$ and $V \gg W$, then $X + V \gg Y + W$ (`main.tex:427`). -/
theorem sgDom.add {X Y V W : PowerSeries ℝ} (hXY : sgDom X Y) (hVW : sgDom V W) :
    sgDom (X + V) (Y + W) := fun n ↦ by
  simp only [map_add]
  exact add_le_add (hXY n) (hVW n)

/-- If $X \gg Y$ and $Z \gg 0$, then $X Z \gg Y Z$ (`main.tex:425`). -/
theorem sgDom.mul_right {X Y Z : PowerSeries ℝ} (hXY : sgDom X Y) (hZ : sgDom Z 0) :
    sgDom (X * Z) (Y * Z) := fun n ↦ by
  simp only [PowerSeries.coeff_mul]
  exact Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right (hXY p.1) (by simpa using hZ p.2)

/-- If $Z \gg 0$ and $X \gg Y$, then $Z X \gg Z Y$. -/
theorem sgDom.mul_left {X Y Z : PowerSeries ℝ} (hZ : sgDom Z 0) (hXY : sgDom X Y) :
    sgDom (Z * X) (Z * Y) := by
  rw [mul_comm Z X, mul_comm Z Y]
  exact hXY.mul_right hZ

/-- On SG-functions with $q > 0$, $R \gg T$ iff $r_n \ge t_n$ for all $n \ge 0$. -/
theorem sgDom_sgSeries_iff {q : ℝ} (hq : 0 < q) {r t : ℕ → ℝ} :
    sgDom (sgSeries q r) (sgSeries q t) ↔ ∀ n : ℕ, t n ≤ r n := by
  rw [sgDom_iff]
  refine forall_congr' fun n ↦ ?_
  rw [coeff_sgSeries, coeff_sgSeries, div_le_div_iff_of_pos_right (by positivity)]

/-- Exponential generating function $\beta(x) = \sum_{k=1}^\infty \frac{k^{k-2}}{k!} x^k$ for
labeled trees (`main.tex:597`). -/
noncomputable def treeBeta (x : ℝ) : ℝ :=
  ∑' k : ℕ, if k = 0 then 0 else ((k ^ (k - 2) : ℕ) : ℝ) / (k.factorial : ℝ) * x ^ k

theorem treeBeta_def (x : ℝ) :
    treeBeta x =
      ∑' k : ℕ, if k = 0 then 0 else ((k ^ (k - 2) : ℕ) : ℝ) / (k.factorial : ℝ) * x ^ k := by
  rfl

end Papers.arxiv_1904_01263
