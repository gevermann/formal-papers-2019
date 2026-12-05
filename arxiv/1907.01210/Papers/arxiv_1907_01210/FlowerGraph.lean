module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanveer Iqbal, Syed Ahtsham Ul Haq Bokhary,
   "Paired domination and 2- distance Paired domination of the flower graph $f_{n\times m}$",
   arXiv:1907.01210 (v1), https://arxiv.org/abs/1907.01210. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Structure and Graph Metric of the Flower Graph $f_{n \times m}$

Formalizes the flower graph $f_{n \times m}$ under standard Lean axioms on canonical `Mathlib`
`SimpleGraph` carriers, establishing its vertex and edge counts, vertex degrees, connectedness,
absence of isolated vertices, edge partition into inner-cycle and petal-incident edges, and exact
extended graph-distance (`SimpleGraph.edist`) formulas and bounds.

## Main declarations

- **Vertex carrier and cyclic index arithmetic**:
  - `Papers.arxiv_1907_01210.FlowerVert`, `Papers.arxiv_1907_01210.flowerVertEquiv`,
    `Papers.arxiv_1907_01210.instFintypeFlowerVert`, `Papers.arxiv_1907_01210.card_flowerVert`
  - `Papers.arxiv_1907_01210.nextCenter`, `Papers.arxiv_1907_01210.prevCenter`,
    `Papers.arxiv_1907_01210.cycleDist` and cyclic metric lemmas
- **Flower graph definition and adjacency API**:
  - `Papers.arxiv_1907_01210.flowerGraph`,
    `Papers.arxiv_1907_01210.instDecidableRelFlowerGraphAdj`
  - `Papers.arxiv_1907_01210.adj_center_center_iff`,
    `Papers.arxiv_1907_01210.adj_center_center_iff_of_two_le`,
    `Papers.arxiv_1907_01210.adj_center_petal_iff`,
    `Papers.arxiv_1907_01210.adj_petal_center_iff`,
    `Papers.arxiv_1907_01210.adj_petal_petal_iff`
- **Vertex partitions, degrees, edge count, and connectivity**:
  - `Papers.arxiv_1907_01210.centerSet`, `Papers.arxiv_1907_01210.centerFinset`,
    `Papers.arxiv_1907_01210.petalSet`, `Papers.arxiv_1907_01210.petalFinset`,
    `Papers.arxiv_1907_01210.outerCycleVerts`
  - `Papers.arxiv_1907_01210.degree_center`, `Papers.arxiv_1907_01210.degree_petal`,
    `Papers.arxiv_1907_01210.centerSet_eq_degree_four`,
    `Papers.arxiv_1907_01210.mem_petalSet_iff_degree_two`,
    `Papers.arxiv_1907_01210.card_edgeFinset_flowerGraph`,
    `Papers.arxiv_1907_01210.connected_flowerGraph`,
    `Papers.arxiv_1907_01210.hasNoIsolatedVertices_flowerGraph`
- **Edge classification**:
  - `Papers.arxiv_1907_01210.centerEdge`, `Papers.arxiv_1907_01210.centerEdge_mem_edgeSet`,
    `Papers.arxiv_1907_01210.centerEdge_injective`,
    `Papers.arxiv_1907_01210.IsPetalIncidentEdge`,
    `Papers.arxiv_1907_01210.existsUnique_petal_of_mem_edgeSet_of_not_center`,
    `Papers.arxiv_1907_01210.isPetalIncidentEdge_iff_cases`
- **Graph distance (`SimpleGraph.edist`) toolkit**:
  - `Papers.arxiv_1907_01210.edist_center_center_le`,
    `Papers.arxiv_1907_01210.edist_center_petal_le_left`,
    `Papers.arxiv_1907_01210.edist_center_petal_le_right`,
    `Papers.arxiv_1907_01210.edist_petal_petal_le`
  - `Papers.arxiv_1907_01210.projCenter`, `Papers.arxiv_1907_01210.edist_center_center_eq`,
    `Papers.arxiv_1907_01210.projOuterCycle`, `Papers.arxiv_1907_01210.edist_petal_petal_ge`,
    `Papers.arxiv_1907_01210.edist_petal_petal_eq`,
    `Papers.arxiv_1907_01210.edist_petal_of_notMem_petalSet`,
    `Papers.arxiv_1907_01210.edist_petal_eq_of_notMem_petalSet`

## Source correspondence

Corresponds to `arXiv:1907.01210v1`
(`Paired_domination_and_2_paired_domination_of_flower_graph.tex`, Section 2, lines 102–140):
definition of $f_{n \times m}$, its vertex set $V(f_{n \times m})$ of cardinality $n(m - 1)$, edge
set $E(f_{n \times m}) = E_1 \cup E_2 \cup E_3$ of cardinality $nm$, inner cycle $U$ of degree-$4$
vertices, outer petals $V_i$ of $m - 2$ degree-$2$ vertices, and the metric structure underlying
$k$-distance paired domination.
-/

@[expose] public section

namespace Papers.arxiv_1907_01210

/-! ### 1. Vertex Carrier and Cyclic Index Arithmetic -/

/-- Vertex type of the flower graph $f_{n \times m}$, consisting of `n` inner-cycle vertices
(`center i`) and `n` petals of `m - 2` outer-cycle vertices (`petal i j`). -/
inductive FlowerVert (n m : ℕ) : Type
  | center (i : Fin n)
  | petal (i : Fin n) (j : Fin (m - 2))
  deriving DecidableEq

/-- Canonical equivalence between `FlowerVert n m` and `Fin n ⊕ Fin n × Fin (m - 2)`. -/
def flowerVertEquiv (n m : ℕ) : FlowerVert n m ≃ Fin n ⊕ Fin n × Fin (m - 2) where
  toFun
    | .center i => .inl i
    | .petal i j => .inr (i, j)
  invFun
    | .inl i => .center i
    | .inr (i, j) => .petal i j
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | ⟨_, _⟩) <;> rfl

@[simp, grind =]
lemma flowerVertEquiv_center (n m : ℕ) (i : Fin n) :
    flowerVertEquiv n m (.center i) = .inl i := rfl

@[simp, grind =]
lemma flowerVertEquiv_petal (n m : ℕ) (i : Fin n) (j : Fin (m - 2)) :
    flowerVertEquiv n m (.petal i j) = .inr (i, j) := rfl

@[simp, grind =]
lemma flowerVertEquiv_symm_inl (n m : ℕ) (i : Fin n) :
    (flowerVertEquiv n m).symm (.inl i) = .center i := rfl

@[simp, grind =]
lemma flowerVertEquiv_symm_inr (n m : ℕ) (i : Fin n) (j : Fin (m - 2)) :
    (flowerVertEquiv n m).symm (.inr (i, j)) = .petal i j := rfl

instance instFintypeFlowerVert (n m : ℕ) : Fintype (FlowerVert n m) :=
  Fintype.ofEquiv (Fin n ⊕ Fin n × Fin (m - 2)) (flowerVertEquiv n m).symm

/-- For `2 ≤ m`, the flower graph $f_{n \times m}$ has `n * (m - 1)` vertices. -/
theorem card_flowerVert {n m : ℕ} (hm : 2 ≤ m) :
    Fintype.card (FlowerVert n m) = n * (m - 1) := by
  rw [Fintype.card_congr (flowerVertEquiv n m)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  rw [show m - 1 = (m - 2) + 1 by omega, Nat.mul_add, Nat.mul_one, Nat.add_comm]

/-- Cyclic successor on `Fin n`, mapping `i` to `(i + 1) mod n`. -/
def nextCenter {n : ℕ} (i : Fin n) : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩

lemma nextCenter_def {n : ℕ} (i : Fin n) :
    nextCenter i = ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩ := rfl

/-- Cyclic predecessor on `Fin n`, mapping `i` to `(i + n - 1) mod n`. -/
def prevCenter {n : ℕ} (i : Fin n) : Fin n := ⟨(i.val + n - 1) % n, Nat.mod_lt _ i.pos⟩

lemma prevCenter_def {n : ℕ} (i : Fin n) :
    prevCenter i = ⟨(i.val + n - 1) % n, Nat.mod_lt _ i.pos⟩ := rfl

lemma val_nextCenter {n : ℕ} (i : Fin n) :
    (nextCenter i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  dsimp [nextCenter]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show i.val + 1 = n by omega, Nat.mod_self]

lemma val_prevCenter {n : ℕ} (i : Fin n) :
    (prevCenter i).val = if i.val = 0 then n - 1 else i.val - 1 := by
  dsimp [prevCenter]
  have := i.isLt
  split_ifs with h
  · rw [h, Nat.zero_add]
    exact Nat.mod_eq_of_lt (Nat.sub_lt i.pos Nat.one_pos)
  · rw [show i.val + n - 1 = (i.val - 1) + n by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

@[simp]
theorem prevCenter_nextCenter {n : ℕ} (i : Fin n) : prevCenter (nextCenter i) = i := by
  apply Fin.ext
  have := i.isLt
  by_cases h : i.val + 1 < n <;> simp [val_prevCenter, val_nextCenter, h]; omega

@[simp]
theorem nextCenter_prevCenter {n : ℕ} (i : Fin n) : nextCenter (prevCenter i) = i := by
  apply Fin.ext; rw [val_nextCenter, val_prevCenter]; have := i.isLt; split_ifs <;> omega

theorem nextCenter_injective {n : ℕ} : Function.Injective (@nextCenter n) :=
  Function.LeftInverse.injective prevCenter_nextCenter

theorem prevCenter_injective {n : ℕ} : Function.Injective (@prevCenter n) :=
  Function.LeftInverse.injective nextCenter_prevCenter

@[simp]
lemma nextCenter_inj {n : ℕ} {a b : Fin n} : nextCenter a = nextCenter b ↔ a = b :=
  nextCenter_injective.eq_iff

@[simp]
lemma prevCenter_inj {n : ℕ} {a b : Fin n} : prevCenter a = prevCenter b ↔ a = b :=
  prevCenter_injective.eq_iff

lemma eq_prevCenter_iff_nextCenter_eq {n : ℕ} {a b : Fin n} :
    a = prevCenter b ↔ nextCenter a = b :=
  ⟨fun h ↦ h ▸ nextCenter_prevCenter b, fun h ↦ h ▸ (prevCenter_nextCenter a).symm⟩

@[simp]
theorem nextCenter_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : nextCenter i ≠ i := by
  intro h; have hv := congrArg Fin.val h; rw [val_nextCenter] at hv; split_ifs at hv <;> omega

@[simp]
theorem prevCenter_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : prevCenter i ≠ i := by
  intro h; have hv := congrArg Fin.val h; rw [val_prevCenter] at hv
  have := i.isLt; split_ifs at hv <;> omega

@[simp]
theorem prevCenter_ne_nextCenter {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    prevCenter i ≠ nextCenter i := by
  intro h; have hv := congrArg Fin.val h; rw [val_prevCenter, val_nextCenter] at hv
  have := i.isLt; split_ifs at hv <;> omega

/-- Cyclic distance between `a` and `b` along the `n`-cycle on `Fin n`. -/
def cycleDist {n : ℕ} (a b : Fin n) : ℕ :=
  min (if a.val ≤ b.val then b.val - a.val else b.val + n - a.val)
    (if b.val ≤ a.val then a.val - b.val else a.val + n - b.val)

lemma cycleDist_def {n : ℕ} (a b : Fin n) :
    cycleDist a b =
      min (if a.val ≤ b.val then b.val - a.val else b.val + n - a.val)
        (if b.val ≤ a.val then a.val - b.val else a.val + n - b.val) := rfl

@[simp]
theorem cycleDist_self {n : ℕ} (a : Fin n) : cycleDist a a = 0 := by simp [cycleDist]

theorem cycleDist_comm {n : ℕ} (a b : Fin n) : cycleDist a b = cycleDist b a :=
  Nat.min_comm _ _

theorem cycleDist_triangle {n : ℕ} (a b c : Fin n) :
    cycleDist a c ≤ cycleDist a b + cycleDist b c := by
  unfold cycleDist
  have := a.isLt; have := b.isLt; have := c.isLt
  split_ifs <;> omega

@[simp]
theorem cycleDist_eq_zero_iff {n : ℕ} {a b : Fin n} : cycleDist a b = 0 ↔ a = b := by
  refine ⟨fun h ↦ Fin.ext ?_, fun h ↦ h ▸ cycleDist_self a⟩
  unfold cycleDist at h
  have := a.isLt; have := b.isLt
  split_ifs at h <;> omega

theorem cycleDist_nextCenter_le_one {n : ℕ} (a : Fin n) : cycleDist a (nextCenter a) ≤ 1 := by
  unfold cycleDist
  have := a.isLt; have := val_nextCenter a
  split_ifs at * <;> omega

theorem cycleDist_eq_one_iff {n : ℕ} (hn : 3 ≤ n) {a b : Fin n} :
    cycleDist a b = 1 ↔ b = nextCenter a ∨ a = nextCenter b := by
  simp only [Fin.ext_iff, val_nextCenter]
  unfold cycleDist
  have := a.isLt; have := b.isLt
  split_ifs <;> omega

lemma cycleDist_eq_min_natAbs {n : ℕ} (a b : Fin n) :
    cycleDist a b =
      min (Int.natAbs ((a.val : ℤ) - b.val)) (n - Int.natAbs ((a.val : ℤ) - b.val)) := by
  unfold cycleDist
  have := a.isLt; have := b.isLt
  split_ifs <;> omega

/-! ### 2. Flower Graph Definition and Adjacency Characterizations -/

/-- The flower graph $f_{n \times m}$ on `FlowerVert n m`, with edge set partitioned into the
inner `n`-cycle $E_1$, petal paths $E_2$, and center-to-petal attachments $E_3$. -/
def flowerGraph (n m : ℕ) : SimpleGraph (FlowerVert n m) where
  Adj u v :=
    match u, v with
    | .center a, .center b => a ≠ b ∧ (b = nextCenter a ∨ a = nextCenter b)
    | .center a, .petal i j => (a = i ∧ j.val = 0) ∨ (a = nextCenter i ∧ j.val + 1 = m - 2)
    | .petal i j, .center a => (a = i ∧ j.val = 0) ∨ (a = nextCenter i ∧ j.val + 1 = m - 2)
    | .petal i₁ j₁, .petal i₂ j₂ => i₁ = i₂ ∧ (j₂.val = j₁.val + 1 ∨ j₁.val = j₂.val + 1)
  symm := by
    refine ⟨fun u v h ↦ ?_⟩
    cases u <;> cases v
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩
  loopless := by
    refine ⟨fun v h ↦ ?_⟩
    cases v
    · exact h.1 rfl
    · omega

instance instDecidableRelFlowerGraphAdj (n m : ℕ) : DecidableRel (flowerGraph n m).Adj
  | .center a, .center b =>
    inferInstanceAs (Decidable (a ≠ b ∧ (b = nextCenter a ∨ a = nextCenter b)))
  | .center a, .petal i j =>
    inferInstanceAs (Decidable ((a = i ∧ j.val = 0) ∨ (a = nextCenter i ∧ j.val + 1 = m - 2)))
  | .petal i j, .center a =>
    inferInstanceAs (Decidable ((a = i ∧ j.val = 0) ∨ (a = nextCenter i ∧ j.val + 1 = m - 2)))
  | .petal i₁ j₁, .petal i₂ j₂ =>
    inferInstanceAs (Decidable (i₁ = i₂ ∧ (j₂.val = j₁.val + 1 ∨ j₁.val = j₂.val + 1)))

@[simp, grind =]
theorem adj_center_center_iff {n m : ℕ} {a b : Fin n} :
    (flowerGraph n m).Adj (.center a) (.center b) ↔
      a ≠ b ∧ (b = nextCenter a ∨ a = nextCenter b) := Iff.rfl

theorem adj_center_center_iff_of_two_le {n m : ℕ} (hn : 2 ≤ n) {a b : Fin n} :
    (flowerGraph n m).Adj (.center a) (.center b) ↔
      b = nextCenter a ∨ a = nextCenter b := by
  rw [adj_center_center_iff]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  rcases h with rfl | rfl
  · exact (nextCenter_ne_self hn a).symm
  · exact nextCenter_ne_self hn b

@[simp, grind =]
theorem adj_center_petal_iff {n m : ℕ} {a i : Fin n} {j : Fin (m - 2)} :
    (flowerGraph n m).Adj (.center a) (.petal i j) ↔
      (a = i ∧ j.val = 0) ∨ (a = nextCenter i ∧ j.val + 1 = m - 2) := Iff.rfl

@[simp, grind =]
theorem adj_petal_center_iff {n m : ℕ} {i a : Fin n} {j : Fin (m - 2)} :
    (flowerGraph n m).Adj (.petal i j) (.center a) ↔
      (a = i ∧ j.val = 0) ∨ (a = nextCenter i ∧ j.val + 1 = m - 2) := Iff.rfl

@[simp, grind =]
theorem adj_petal_petal_iff {n m : ℕ} {i₁ i₂ : Fin n} {j₁ j₂ : Fin (m - 2)} :
    (flowerGraph n m).Adj (.petal i₁ j₁) (.petal i₂ j₂) ↔
      i₁ = i₂ ∧ (j₂.val = j₁.val + 1 ∨ j₁.val = j₂.val + 1) := Iff.rfl

/-! ### 3. Vertex Sets, Degrees, Edge Count, and Connectivity -/

/-- Set of inner-cycle (`center`) vertices of $f_{n \times m}$. -/
def centerSet (n m : ℕ) : Set (FlowerVert n m) :=
  Set.range FlowerVert.center

lemma centerSet_def (n m : ℕ) :
    centerSet n m = Set.range FlowerVert.center := rfl

/-- Finset of inner-cycle (`center`) vertices of $f_{n \times m}$. -/
def centerFinset (n m : ℕ) : Finset (FlowerVert n m) :=
  Finset.univ.map ⟨FlowerVert.center, fun _ _ h ↦ FlowerVert.center.inj h⟩

/-- Set of degree-two outer-cycle vertices belonging to the `i`-th petal of $f_{n \times m}$. -/
def petalSet (n m : ℕ) (i : Fin n) : Set (FlowerVert n m) :=
  Set.range (FlowerVert.petal i)

lemma petalSet_def (n m : ℕ) (i : Fin n) :
    petalSet n m i = Set.range (FlowerVert.petal i) := rfl

/-- Finset of degree-two outer-cycle vertices belonging to the `i`-th petal of $f_{n \times m}$. -/
def petalFinset (n m : ℕ) (i : Fin n) : Finset (FlowerVert n m) :=
  Finset.univ.map ⟨FlowerVert.petal i, fun _ _ h ↦ (FlowerVert.petal.inj h).2⟩

/-- Vertex set of the `i`-th outer `m`-cycle $C_{i, m}$, consisting of `.center i`,
`.center (nextCenter i)`, and `petalSet n m i`. -/
def outerCycleVerts (n m : ℕ) (i : Fin n) : Set (FlowerVert n m) :=
  {.center i, .center (nextCenter i)} ∪ petalSet n m i

lemma outerCycleVerts_def (n m : ℕ) (i : Fin n) :
    outerCycleVerts n m i = {.center i, .center (nextCenter i)} ∪ petalSet n m i := rfl

@[simp] lemma mem_centerSet_center {n m : ℕ} (i : Fin n) :
    FlowerVert.center i ∈ centerSet n m := ⟨i, rfl⟩

@[simp] lemma notMem_centerSet_petal {n m : ℕ} (i : Fin n) (j : Fin (m - 2)) :
    FlowerVert.petal i j ∉ centerSet n m := by rintro ⟨_, h⟩; cases h

lemma mem_centerSet_iff {n m : ℕ} {v : FlowerVert n m} :
    v ∈ centerSet n m ↔ ∃ i : Fin n, v = .center i := by simp [centerSet, eq_comm]

@[simp, norm_cast] lemma coe_centerFinset (n m : ℕ) :
    (centerFinset n m : Set (FlowerVert n m)) = centerSet n m := by
  ext v
  simp only [Finset.mem_coe, centerFinset, centerSet, Finset.mem_map, Finset.mem_univ, true_and,
    Set.mem_range]
  rfl

@[simp] lemma mem_centerFinset_center {n m : ℕ} (i : Fin n) :
    FlowerVert.center i ∈ centerFinset n m := by
  rw [← Finset.mem_coe, coe_centerFinset]; exact mem_centerSet_center i

@[simp] lemma notMem_centerFinset_petal {n m : ℕ} (i : Fin n) (j : Fin (m - 2)) :
    FlowerVert.petal i j ∉ centerFinset n m := by
  rw [← Finset.mem_coe, coe_centerFinset]; exact notMem_centerSet_petal i j

@[simp] theorem card_centerFinset (n m : ℕ) : (centerFinset n m).card = n := by simp [centerFinset]

@[simp] lemma notMem_petalSet_center {n m : ℕ} (i a : Fin n) :
    FlowerVert.center a ∉ petalSet n m i := by rintro ⟨_, h⟩; cases h

@[simp, grind =] lemma mem_petalSet_petal_iff {n m : ℕ} {i i' : Fin n} {j : Fin (m - 2)} :
    FlowerVert.petal i' j ∈ petalSet n m i ↔ i' = i := by
  refine ⟨?_, fun h ↦ h ▸ ⟨j, rfl⟩⟩
  rintro ⟨_, h⟩; exact (FlowerVert.petal.inj h).1.symm

lemma mem_petalSet_iff {n m : ℕ} {i : Fin n} {v : FlowerVert n m} :
    v ∈ petalSet n m i ↔ ∃ j : Fin (m - 2), v = .petal i j := by simp [petalSet, eq_comm]

@[simp, norm_cast] lemma coe_petalFinset (n m : ℕ) (i : Fin n) :
    (petalFinset n m i : Set (FlowerVert n m)) = petalSet n m i := by
  ext v
  simp only [Finset.mem_coe, petalFinset, petalSet, Finset.mem_map, Finset.mem_univ, true_and,
    Set.mem_range]
  rfl

@[simp] lemma notMem_petalFinset_center {n m : ℕ} (i a : Fin n) :
    FlowerVert.center a ∉ petalFinset n m i := by
  rw [← Finset.mem_coe, coe_petalFinset]; exact notMem_petalSet_center i a

@[simp, grind =] lemma mem_petalFinset_petal_iff {n m : ℕ} {i i' : Fin n} {j : Fin (m - 2)} :
    FlowerVert.petal i' j ∈ petalFinset n m i ↔ i' = i := by
  rw [← Finset.mem_coe, coe_petalFinset, mem_petalSet_petal_iff]

@[simp] theorem card_petalFinset (n m : ℕ) (i : Fin n) : (petalFinset n m i).card = m - 2 := by
  simp [petalFinset]

theorem disjoint_petalSet {n m : ℕ} {i i' : Fin n} (h : i ≠ i') :
    Disjoint (petalSet n m i) (petalSet n m i') := by
  refine Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
  rcases mem_petalSet_iff.mp hv₁ with ⟨j, rfl⟩
  exact h (mem_petalSet_petal_iff.mp hv₂)

theorem disjoint_petalFinset {n m : ℕ} {i i' : Fin n} (h : i ≠ i') :
    Disjoint (petalFinset n m i) (petalFinset n m i') := by
  rw [← Finset.disjoint_coe, coe_petalFinset, coe_petalFinset]; exact disjoint_petalSet h

theorem disjoint_centerSet_petalSet (n m : ℕ) (i : Fin n) :
    Disjoint (centerSet n m) (petalSet n m i) := by
  refine Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
  rcases mem_centerSet_iff.mp hv₁ with ⟨a, rfl⟩
  exact notMem_petalSet_center i a hv₂

theorem disjoint_centerFinset_petalFinset (n m : ℕ) (i : Fin n) :
    Disjoint (centerFinset n m) (petalFinset n m i) := by
  rw [← Finset.disjoint_coe, coe_centerFinset, coe_petalFinset]
  exact disjoint_centerSet_petalSet n m i

@[simp, grind =] lemma mem_outerCycleVerts_center_iff {n m : ℕ} {i a : Fin n} :
    FlowerVert.center a ∈ outerCycleVerts n m i ↔ a = i ∨ a = nextCenter i := by
  simp [outerCycleVerts]

@[simp, grind =] lemma mem_outerCycleVerts_petal_iff {n m : ℕ} {i i' : Fin n} {j : Fin (m - 2)} :
    FlowerVert.petal i' j ∈ outerCycleVerts n m i ↔ i' = i := by simp [outerCycleVerts]

/-- Every inner-cycle vertex of $f_{n \times m}$ has degree `4` when `3 ≤ n` and `3 ≤ m`. -/
theorem degree_center {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) (i : Fin n) :
    (flowerGraph n m).degree (.center i) = 4 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let u₁ : FlowerVert n m := .center (prevCenter i)
  let u₂ : FlowerVert n m := .center (nextCenter i)
  let p₁ : FlowerVert n m := .petal i ⟨0, by omega⟩
  let p₂ : FlowerVert n m := .petal (prevCenter i) ⟨m - 3, by omega⟩
  have hset : (flowerGraph n m).neighborFinset (.center i) = {u₁, u₂, p₁, p₂} := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    cases v with
    | center b =>
      rw [adj_center_center_iff_of_two_le (Nat.le_of_succ_le hn)]
      simp only [u₁, u₂, p₁, p₂, Finset.mem_insert, Finset.mem_singleton,
        FlowerVert.center.injEq, reduceCtorEq, or_false]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inr rfl
        · exact Or.inl (prevCenter_nextCenter b).symm
      · rintro (rfl | rfl)
        · exact Or.inr (nextCenter_prevCenter i).symm
        · exact Or.inl rfl
    | petal a j =>
      rw [adj_center_petal_iff]
      simp only [u₁, u₂, p₁, p₂, Finset.mem_insert, Finset.mem_singleton,
        FlowerVert.petal.injEq, reduceCtorEq, false_or]
      constructor
      · rintro (⟨rfl, hj⟩ | ⟨ha, hj⟩)
        · exact Or.inl ⟨rfl, Fin.ext hj⟩
        · exact Or.inr ⟨eq_prevCenter_iff_nextCenter_eq.mpr ha.symm, Fin.ext (by dsimp; omega)⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨(nextCenter_prevCenter i).symm, by dsimp; omega⟩
  rw [hset]
  have h12 : u₁ ≠ u₂ := by simp [u₁, u₂, prevCenter_ne_nextCenter hn i]
  have h34 : p₁ ≠ p₂ := by simp [p₁, p₂, (prevCenter_ne_self (Nat.le_of_succ_le hn) i).symm]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h34]
  · simp [u₂, p₁, p₂]
  · simp [u₁, p₁, p₂, h12]

/-- Every outer-petal vertex of $f_{n \times m}$ has degree `2` when `3 ≤ n` and `3 ≤ m`. -/
theorem degree_petal {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) (i : Fin n) (j : Fin (m - 2)) :
    (flowerGraph n m).degree (.petal i j) = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rcases Nat.eq_or_lt_of_le hm with hm3 | hm4
  · subst hm3
    have hj0 : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hj0
    have hset : (flowerGraph n 3).neighborFinset (.petal i ⟨0, Nat.zero_lt_one⟩) =
        {.center i, .center (nextCenter i)} := by
      ext v; rw [SimpleGraph.mem_neighborFinset]; cases v <;> simp
    rw [hset, Finset.card_pair]
    simp [(nextCenter_ne_self (Nat.le_of_succ_le hn) i).symm]
  · let leftNbr : FlowerVert n m :=
      if h0 : j.val = 0 then .center i else .petal i ⟨j.val - 1, by omega⟩
    let rightNbr : FlowerVert n m :=
      if h1 : j.val + 1 = m - 2 then .center (nextCenter i)
      else .petal i ⟨j.val + 1, by have := j.isLt; omega⟩
    have hset : (flowerGraph n m).neighborFinset (.petal i j) = {leftNbr, rightNbr} := by
      ext v; rw [SimpleGraph.mem_neighborFinset]
      cases v with
      | center a =>
        rw [adj_petal_center_iff]; dsimp [leftNbr, rightNbr]
        split_ifs with h0 h1
        · omega
        · simp only [Finset.mem_insert, Finset.mem_singleton, FlowerVert.center.injEq,
            reduceCtorEq, or_false]; grind
        · simp only [Finset.mem_insert, Finset.mem_singleton, FlowerVert.center.injEq,
            reduceCtorEq, false_or]; grind
        · simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self]; grind
      | petal a k =>
        rw [adj_petal_petal_iff]; dsimp [leftNbr, rightNbr]
        have := j.isLt; have := k.isLt
        split_ifs with h0 h1
        · omega
        · simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
            FlowerVert.petal.injEq, false_or, Fin.ext_iff]; omega
        · simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
            FlowerVert.petal.injEq, or_false, Fin.ext_iff]; omega
        · simp only [Finset.mem_insert, Finset.mem_singleton, FlowerVert.petal.injEq, Fin.ext_iff]
          omega
    rw [hset, Finset.card_pair]; dsimp [leftNbr, rightNbr]
    split_ifs <;> simp; omega

/-- For `3 ≤ n` and `3 ≤ m`, `centerSet n m` is precisely the set of degree-`4` vertices. -/
theorem centerSet_eq_degree_four {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) :
    centerSet n m = {v | (flowerGraph n m).degree v = 4} := by
  ext v
  cases v with
  | center i => simp [degree_center hn hm]
  | petal i j => simp [degree_petal hn hm]

/-- For `3 ≤ n` and `3 ≤ m`, a vertex belongs to some petal iff it has degree `2`. -/
theorem mem_petalSet_iff_degree_two {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (v : FlowerVert n m) :
    (∃ i, v ∈ petalSet n m i) ↔ (flowerGraph n m).degree v = 2 := by
  cases v with
  | center a => simp [degree_center hn hm]
  | petal a j => simp [degree_petal hn hm]

/-- For `3 ≤ n` and `3 ≤ m`, the flower graph $f_{n \times m}$ has `n * m` edges. -/
theorem card_edgeFinset_flowerGraph {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) :
    (flowerGraph n m).edgeFinset.card = n * m := by
  have hsum := (flowerGraph n m).sum_degrees_eq_twice_card_edges
  have heq : ∑ v : FlowerVert n m, (flowerGraph n m).degree v =
      ∑ s : Fin n ⊕ Fin n × Fin (m - 2), Sum.elim (fun _ ↦ 4) (fun _ ↦ 2) s :=
    Fintype.sum_equiv (flowerVertEquiv n m) _ _ fun v ↦ by
      cases v <;> simp [degree_center hn hm, degree_petal hn hm]
  rw [heq, Fintype.sum_sum_type] at hsum
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_prod, smul_eq_mul] at hsum
  have harith : n * 4 + n * (m - 2) * 2 = 2 * (n * m) := by
    have hm' : 4 + (m - 2) * 2 = 2 * m := by omega
    calc n * 4 + n * (m - 2) * 2
        = n * (4 + (m - 2) * 2) := by rw [Nat.mul_assoc, ← Nat.mul_add]
      _ = n * (2 * m) := by rw [hm']
      _ = 2 * (n * m) := by rw [← Nat.mul_assoc, Nat.mul_comm n 2, Nat.mul_assoc]
  omega

private lemma reachable_center_zero_center {n m : ℕ} (hn : 2 ≤ n) :
    ∀ (k : ℕ) (hk : k < n),
      (flowerGraph n m).Reachable (.center ⟨0, by omega⟩) (.center ⟨k, hk⟩)
  | 0, _ => SimpleGraph.Reachable.refl _
  | k + 1, hk => by
    refine (reachable_center_zero_center hn k (Nat.lt_of_succ_lt hk)).trans
      (SimpleGraph.Adj.reachable ?_)
    rw [adj_center_center_iff_of_two_le hn]
    exact Or.inl (Fin.ext (by rw [val_nextCenter]; simp [hk]))

private lemma reachable_center_petal {n m : ℕ} (i : Fin n) :
    ∀ (k : ℕ) (hk : k < m - 2),
      (flowerGraph n m).Reachable (.center i) (.petal i ⟨k, hk⟩)
  | 0, hk => SimpleGraph.Adj.reachable (by simp)
  | k + 1, hk =>
    (reachable_center_petal i k (Nat.lt_of_succ_lt hk)).trans
      (SimpleGraph.Adj.reachable (by simp))

private lemma reachable_from_center_zero {n m : ℕ} (hn : 2 ≤ n) (v : FlowerVert n m) :
    (flowerGraph n m).Reachable (.center ⟨0, by omega⟩) v := by
  cases v with
  | center a => exact reachable_center_zero_center hn a.val a.isLt
  | petal a j =>
    exact (reachable_center_zero_center hn a.val a.isLt).trans
      (reachable_center_petal a j.val j.isLt)

/-- For `3 ≤ n` and `3 ≤ m`, the flower graph $f_{n \times m}$ is connected. -/
theorem connected_flowerGraph {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) :
    (flowerGraph n m).Connected where
  preconnected u v :=
    (reachable_from_center_zero (Nat.le_of_succ_le hn) u).symm.trans
      (reachable_from_center_zero (Nat.le_of_succ_le hn) v)
  nonempty := ⟨.petal ⟨0, by omega⟩ ⟨0, by omega⟩⟩

/-- For `3 ≤ n` and `3 ≤ m`, the flower graph $f_{n \times m}$ has no isolated vertices. -/
theorem hasNoIsolatedVertices_flowerGraph {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) :
    ∀ v : FlowerVert n m, ∃ w : FlowerVert n m, (flowerGraph n m).Adj v w := fun v ↦ by
  rw [← SimpleGraph.degree_pos_iff_exists_adj]
  cases v with
  | center i => simp [degree_center hn hm]
  | petal i j => simp [degree_petal hn hm]

/-! ### 4. Edge Classification (Inner-Cycle Edges vs. Petal-Incident Edges) -/

/-- The `i`-th inner-cycle edge `s(.center i, .center (nextCenter i))` of $f_{n \times m}$. -/
def centerEdge (n m : ℕ) (i : Fin n) : Sym2 (FlowerVert n m) :=
  s(.center i, .center (nextCenter i))

lemma centerEdge_def (n m : ℕ) (i : Fin n) :
    centerEdge n m i = s(.center i, .center (nextCenter i)) := rfl

theorem centerEdge_mem_edgeSet {n m : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    centerEdge n m i ∈ (flowerGraph n m).edgeSet := by
  simp [centerEdge, SimpleGraph.mem_edgeSet, (nextCenter_ne_self hn i).symm]

theorem centerEdge_injective {n m : ℕ} (hn : 3 ≤ n) :
    Function.Injective (centerEdge n m) := by
  intro i j hij
  simp only [centerEdge, Sym2.eq_iff, FlowerVert.center.injEq] at hij
  rcases hij with ⟨h, _⟩ | ⟨h₁, h₂⟩
  · exact h
  · exfalso
    apply prevCenter_ne_nextCenter hn j
    rw [← h₁, ← h₂, prevCenter_nextCenter]

theorem centerEdge_subset_centerSet (n m : ℕ) (i : Fin n) :
    (centerEdge n m i : Set (FlowerVert n m)) ⊆ centerSet n m := by
  intro v hv
  simp only [SetLike.mem_coe, centerEdge, Sym2.mem_iff] at hv
  rcases hv with rfl | rfl <;> simp

/-- Predicate that `e` is an edge of $f_{n \times m}$ incident to at least one vertex of the
`i`-th petal `petalSet n m i`. -/
def IsPetalIncidentEdge {n m : ℕ} (i : Fin n) (e : Sym2 (FlowerVert n m)) : Prop :=
  e ∈ (flowerGraph n m).edgeSet ∧ ∃ v ∈ petalSet n m i, v ∈ e

lemma isPetalIncidentEdge_def {n m : ℕ} (i : Fin n) (e : Sym2 (FlowerVert n m)) :
    IsPetalIncidentEdge i e =
      (e ∈ (flowerGraph n m).edgeSet ∧ ∃ v ∈ petalSet n m i, v ∈ e) := rfl

@[grind =]
lemma isPetalIncidentEdge_iff {n m : ℕ} (i : Fin n) (e : Sym2 (FlowerVert n m)) :
    IsPetalIncidentEdge i e ↔
      e ∈ (flowerGraph n m).edgeSet ∧ ∃ v ∈ petalSet n m i, v ∈ e := Iff.rfl

theorem not_isPetalIncidentEdge_centerEdge {n m : ℕ} (i k : Fin n) :
    ¬ IsPetalIncidentEdge i (centerEdge n m k) := by
  rintro ⟨_, v, hv, hve⟩
  exact Set.disjoint_left.mp (disjoint_centerSet_petalSet n m i)
    (centerEdge_subset_centerSet n m k hve) hv

theorem mem_edgeSet_center_iff {n m : ℕ} {e : Sym2 (FlowerVert n m)}
    (he : e ∈ (flowerGraph n m).edgeSet) :
    (e : Set (FlowerVert n m)) ⊆ centerSet n m ↔ ∃ i : Fin n, e = centerEdge n m i := by
  refine ⟨fun hsub ↦ ?_, ?_⟩
  · induction e using Sym2.ind with | _ u w =>
    have hu := hsub (Sym2.mem_mk_left u w)
    have hw := hsub (Sym2.mem_mk_right u w)
    rcases mem_centerSet_iff.mp hu with ⟨a, rfl⟩
    rcases mem_centerSet_iff.mp hw with ⟨b, rfl⟩
    rw [SimpleGraph.mem_edgeSet, adj_center_center_iff] at he
    rcases he.2 with rfl | rfl
    · exact ⟨a, rfl⟩
    · exact ⟨b, Sym2.eq_swap⟩
  · rintro ⟨i, rfl⟩
    exact centerEdge_subset_centerSet n m i

theorem isPetalIncidentEdge_unique {n m : ℕ} {i i' : Fin n} {e : Sym2 (FlowerVert n m)}
    (hi : IsPetalIncidentEdge i e) (hi' : IsPetalIncidentEdge i' e) : i = i' := by
  rcases hi with ⟨he, v, hv, hve⟩
  rcases hi' with ⟨_, v', hv', hv'e⟩
  rcases mem_petalSet_iff.mp hv with ⟨j, rfl⟩
  rcases mem_petalSet_iff.mp hv' with ⟨j', rfl⟩
  induction e using Sym2.ind with | _ x y =>
  rw [SimpleGraph.mem_edgeSet] at he
  simp only [Sym2.mem_iff] at hve hv'e
  rcases hve with h₁ | h₁ <;> rcases hv'e with h₂ | h₂
  · exact (FlowerVert.petal.inj (h₁.trans h₂.symm)).1
  · subst h₁; subst h₂; exact (adj_petal_petal_iff.mp he).1
  · subst h₁; subst h₂; exact (adj_petal_petal_iff.mp he.symm).1
  · exact (FlowerVert.petal.inj (h₁.trans h₂.symm)).1

theorem existsUnique_petal_of_mem_edgeSet_of_not_center {n m : ℕ} {e : Sym2 (FlowerVert n m)}
    (he : e ∈ (flowerGraph n m).edgeSet) (hc : ¬ ∃ i : Fin n, e = centerEdge n m i) :
    ∃! i : Fin n, IsPetalIncidentEdge i e := by
  have hnot_sub : ¬ ((e : Set (FlowerVert n m)) ⊆ centerSet n m) :=
    fun hsub ↦ hc ((mem_edgeSet_center_iff he).mp hsub)
  obtain ⟨v, hve, hvc⟩ := Set.not_subset.mp hnot_sub
  cases v with
  | center a => exact False.elim (hvc (mem_centerSet_center a))
  | petal i j =>
    exact ⟨i, ⟨he, .petal i j, ⟨j, rfl⟩, hve⟩,
      fun _ hi' ↦ isPetalIncidentEdge_unique hi' ⟨he, .petal i j, ⟨j, rfl⟩, hve⟩⟩

theorem mem_edgeSet_iff_centerEdge_or_isPetalIncidentEdge {n m : ℕ} (hn : 2 ≤ n)
    (e : Sym2 (FlowerVert n m)) :
    e ∈ (flowerGraph n m).edgeSet ↔
      (∃ i : Fin n, e = centerEdge n m i) ∨ ∃ i : Fin n, IsPetalIncidentEdge i e := by
  refine ⟨fun he ↦ ?_, ?_⟩
  · by_cases hc : ∃ i : Fin n, e = centerEdge n m i
    · exact Or.inl hc
    · obtain ⟨i, hi, _⟩ := existsUnique_petal_of_mem_edgeSet_of_not_center he hc
      exact Or.inr ⟨i, hi⟩
  · rintro (⟨i, rfl⟩ | ⟨i, hi⟩)
    · exact centerEdge_mem_edgeSet hn i
    · exact hi.1

theorem isPetalIncidentEdge_iff_cases {n m : ℕ} (hm : 3 ≤ m) (i : Fin n)
    (e : Sym2 (FlowerVert n m)) :
    IsPetalIncidentEdge i e ↔
      e = s(.center i, .petal i ⟨0, by omega⟩) ∨
      (∃ j₁ j₂ : Fin (m - 2), j₂.val = j₁.val + 1 ∧ e = s(.petal i j₁, .petal i j₂)) ∨
      e = s(.petal i ⟨m - 3, by omega⟩, .center (nextCenter i)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨he, v, hv, hve⟩
    rcases mem_petalSet_iff.mp hv with ⟨j, rfl⟩
    induction e using Sym2.ind with | _ x y =>
    have hw : ∃ w, s(x, y) = s(.petal i j, w) ∧ (flowerGraph n m).Adj (.petal i j) w := by
      rw [SimpleGraph.mem_edgeSet] at he
      simp only [Sym2.mem_iff] at hve
      rcases hve with rfl | rfl
      · exact ⟨y, rfl, he⟩
      · exact ⟨x, Sym2.eq_swap, he.symm⟩
    rcases hw with ⟨w, heq, hadj⟩
    rw [heq]
    cases w with
    | center a =>
      rw [adj_petal_center_iff] at hadj
      rcases hadj with ⟨rfl, hj0⟩ | ⟨rfl, hjm⟩
      · exact Or.inl (by rw [show j = ⟨0, by omega⟩ from Fin.ext hj0, Sym2.eq_swap])
      · exact Or.inr (Or.inr (by rw [show j = ⟨m - 3, by omega⟩ from Fin.ext (by dsimp; omega)]))
    | petal i' j' =>
      rw [adj_petal_petal_iff] at hadj
      rcases hadj with ⟨rfl, hj' | hj'⟩
      · exact Or.inr (Or.inl ⟨j, j', hj', rfl⟩)
      · exact Or.inr (Or.inl ⟨j', j, hj', Sym2.eq_swap⟩)
  · rintro (rfl | ⟨j₁, j₂, hj, rfl⟩ | rfl)
    · exact ⟨by simp [SimpleGraph.mem_edgeSet], .petal i ⟨0, _⟩, ⟨_, rfl⟩,
        Sym2.mem_mk_right _ _⟩
    · exact ⟨by simp [SimpleGraph.mem_edgeSet, hj], .petal i j₁, ⟨j₁, rfl⟩,
        Sym2.mem_mk_left _ _⟩
    · refine ⟨?_, .petal i ⟨m - 3, _⟩, ⟨_, rfl⟩, Sym2.mem_mk_left _ _⟩
      rw [SimpleGraph.mem_edgeSet, adj_petal_center_iff]
      exact Or.inr ⟨rfl, by dsimp; omega⟩

/-! ### 5. Graph Distance (`SimpleGraph.edist`) Toolkit -/

private lemma natCast_min_enat (a b : ℕ) : ((min a b : ℕ) : ℕ∞) = min (a : ℕ∞) (b : ℕ∞) := by
  cases le_total a b <;> simp [*]

private lemma edist_le_one_of_adj {n m : ℕ} {u v : FlowerVert n m}
    (h : (flowerGraph n m).Adj u v) : (flowerGraph n m).edist u v ≤ 1 :=
  (SimpleGraph.edist_eq_one_iff_adj.mpr h).le

private lemma val_iterate_nextCenter {n : ℕ} (a : Fin n) :
    ∀ k : ℕ, (nextCenter^[k] a).val = (a.val + k) % n
  | 0 => (Nat.mod_eq_of_lt a.isLt).symm
  | k + 1 => by
    rw [Function.iterate_succ_apply', nextCenter_def, val_iterate_nextCenter a k]
    dsimp; rw [Nat.mod_add_mod, Nat.add_assoc]

private lemma edist_center_iterate_nextCenter_le {n m : ℕ} (hn : 2 ≤ n) (a : Fin n) :
    ∀ k : ℕ, (flowerGraph n m).edist (.center a) (.center (nextCenter^[k] a)) ≤ k
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    calc (flowerGraph n m).edist (.center a) (.center (nextCenter (nextCenter^[k] a)))
        ≤ (flowerGraph n m).edist (.center a) (.center (nextCenter^[k] a)) +
            (flowerGraph n m).edist (.center (nextCenter^[k] a))
              (.center (nextCenter (nextCenter^[k] a))) := SimpleGraph.edist_triangle
      _ ≤ (k : ℕ∞) + 1 := add_le_add (edist_center_iterate_nextCenter_le hn a k)
          (edist_le_one_of_adj ((adj_center_center_iff_of_two_le hn).mpr (Or.inl rfl)))
      _ = ((k + 1 : ℕ) : ℕ∞) := by push_cast; rfl

private lemma edist_center_center_le_forward {n m : ℕ} (hn : 2 ≤ n) (a b : Fin n) :
    (flowerGraph n m).edist (.center a) (.center b) ≤
      (if a.val ≤ b.val then b.val - a.val else b.val + n - a.val : ℕ) := by
  let k : ℕ := if a.val ≤ b.val then b.val - a.val else b.val + n - a.val
  have hk : nextCenter^[k] a = b := by
    apply Fin.ext
    rw [val_iterate_nextCenter]
    dsimp [k]
    have ha := a.isLt; have hb := b.isLt
    split_ifs with hab
    · rw [Nat.add_sub_of_le hab, Nat.mod_eq_of_lt hb]
    · rw [show a.val + (b.val + n - a.val) = b.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  have h := edist_center_iterate_nextCenter_le (m := m) hn a k
  rwa [hk] at h

theorem edist_center_center_le {n m : ℕ} (hn : 3 ≤ n) (a b : Fin n) :
    (flowerGraph n m).edist (.center a) (.center b) ≤ cycleDist a b := by
  have hn2 : 2 ≤ n := Nat.le_of_succ_le hn
  rw [cycleDist_def, natCast_min_enat]
  refine le_min (edist_center_center_le_forward hn2 a b) ?_
  rw [SimpleGraph.edist_comm]
  exact edist_center_center_le_forward hn2 b a

private lemma edist_petal_petal_le_of_add {n m : ℕ} (i : Fin n) :
    ∀ (d : ℕ) (j₁ j₂ : Fin (m - 2)),
      j₂.val = j₁.val + d → (flowerGraph n m).edist (.petal i j₁) (.petal i j₂) ≤ d
  | 0, j₁, j₂, h => by obtain rfl : j₁ = j₂ := Fin.ext (by omega); simp
  | d + 1, j₁, j₂, h => by
    let j' : Fin (m - 2) := ⟨j₁.val + 1, by omega⟩
    calc (flowerGraph n m).edist (.petal i j₁) (.petal i j₂)
        ≤ (flowerGraph n m).edist (.petal i j₁) (.petal i j') +
            (flowerGraph n m).edist (.petal i j') (.petal i j₂) := SimpleGraph.edist_triangle
      _ ≤ 1 + (d : ℕ∞) := add_le_add (edist_le_one_of_adj ⟨rfl, Or.inl rfl⟩)
          (edist_petal_petal_le_of_add i d j' j₂ (by dsimp [j']; omega))
      _ = ((d + 1 : ℕ) : ℕ∞) := by push_cast; exact add_comm _ _

theorem edist_petal_petal_le {n m : ℕ} (i : Fin n) (j₁ j₂ : Fin (m - 2)) :
    (flowerGraph n m).edist (.petal i j₁) (.petal i j₂) ≤
      Int.natAbs ((j₁.val : ℤ) - j₂.val) := by
  by_cases hle : j₁.val ≤ j₂.val
  · rw [show Int.natAbs ((j₁.val : ℤ) - j₂.val) = j₂.val - j₁.val by omega]
    exact edist_petal_petal_le_of_add i (j₂.val - j₁.val) j₁ j₂ (by omega)
  · rw [show Int.natAbs ((j₁.val : ℤ) - j₂.val) = j₁.val - j₂.val by omega, SimpleGraph.edist_comm]
    exact edist_petal_petal_le_of_add i (j₁.val - j₂.val) j₂ j₁ (by omega)

theorem edist_center_petal_le_left {n m : ℕ} (i : Fin n) (j : Fin (m - 2)) :
    (flowerGraph n m).edist (.center i) (.petal i j) ≤ j.val + 1 := by
  let j₀ : Fin (m - 2) := ⟨0, Nat.zero_lt_of_lt j.isLt⟩
  calc (flowerGraph n m).edist (.center i) (.petal i j)
      ≤ (flowerGraph n m).edist (.center i) (.petal i j₀) +
          (flowerGraph n m).edist (.petal i j₀) (.petal i j) := SimpleGraph.edist_triangle
    _ ≤ 1 + (j.val : ℕ∞) := by
        refine add_le_add (edist_le_one_of_adj (Or.inl ⟨rfl, rfl⟩)) ?_
        have habs : Int.natAbs ((j₀.val : ℤ) - j.val) = j.val := by dsimp [j₀]; omega
        simpa [habs] using edist_petal_petal_le i j₀ j
    _ = j.val + 1 := add_comm _ _

theorem edist_center_petal_le_right {n m : ℕ} (hm : 3 ≤ m) (i : Fin n) (j : Fin (m - 2)) :
    (flowerGraph n m).edist (.center (nextCenter i)) (.petal i j) ≤ m - 2 - j.val := by
  have hm3 : m - 3 < m - 2 := by clear i j; omega
  let jₘ : Fin (m - 2) := ⟨m - 3, hm3⟩
  calc (flowerGraph n m).edist (.center (nextCenter i)) (.petal i j)
      ≤ (flowerGraph n m).edist (.center (nextCenter i)) (.petal i jₘ) +
          (flowerGraph n m).edist (.petal i jₘ) (.petal i j) := SimpleGraph.edist_triangle
    _ ≤ 1 + ((m - 3 - j.val : ℕ) : ℕ∞) := by
        refine add_le_add (edist_le_one_of_adj (Or.inr ⟨rfl, by dsimp [jₘ]; omega⟩)) ?_
        have habs : Int.natAbs ((jₘ.val : ℤ) - j.val) = m - 3 - j.val := by
          dsimp [jₘ]; have := j.isLt; omega
        simpa [habs] using edist_petal_petal_le i jₘ j
    _ = m - 2 - j.val := by
        have hnat : 1 + (m - 3 - j.val) = m - 2 - j.val := by have := j.isLt; omega
        exact_mod_cast hnat

private lemma walk_length_ge_cycleDist {n m k : ℕ} (f : FlowerVert n m → Fin k)
    (hf : ∀ {x y : FlowerVert n m}, (flowerGraph n m).Adj x y → cycleDist (f x) (f y) ≤ 1)
    {x y : FlowerVert n m} (p : (flowerGraph n m).Walk x y) :
    cycleDist (f x) (f y) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons u v w hadj q ih =>
    calc cycleDist (f u) (f w)
        ≤ cycleDist (f u) (f v) + cycleDist (f v) (f w) := cycleDist_triangle _ _ _
      _ ≤ 1 + q.length := Nat.add_le_add (hf hadj) ih
      _ = (SimpleGraph.Walk.cons hadj q).length := by simp [Nat.add_comm]

private lemma edist_ge_cycleDist_of_adj_le_one {n m k : ℕ} (f : FlowerVert n m → Fin k)
    (hf : ∀ {x y : FlowerVert n m}, (flowerGraph n m).Adj x y → cycleDist (f x) (f y) ≤ 1)
    (x y : FlowerVert n m) :
    (cycleDist (f x) (f y) : ℕ∞) ≤ (flowerGraph n m).edist x y :=
  le_iInf fun p ↦ Nat.cast_le.mpr (walk_length_ge_cycleDist f hf p)

/-- Projection mapping both `.center a` and `.petal a j` to the inner-cycle index `a : Fin n`. -/
def projCenter {n m : ℕ} : FlowerVert n m → Fin n
  | .center a => a
  | .petal a _ => a

@[simp, grind =]
lemma projCenter_center {n m : ℕ} (a : Fin n) :
    projCenter (FlowerVert.center a : FlowerVert n m) = a := rfl

@[simp, grind =]
lemma projCenter_petal {n m : ℕ} (a : Fin n) (j : Fin (m - 2)) :
    projCenter (FlowerVert.petal a j) = a := rfl

theorem cycleDist_projCenter_le_one_of_adj {n m : ℕ} {x y : FlowerVert n m}
    (h : (flowerGraph n m).Adj x y) :
    cycleDist (projCenter x) (projCenter y) ≤ 1 := by
  cases x with
  | center a =>
    cases y with
    | center b =>
      rw [adj_center_center_iff] at h
      rcases h.2 with rfl | rfl
      · exact cycleDist_nextCenter_le_one a
      · rw [cycleDist_comm]; exact cycleDist_nextCenter_le_one b
    | petal i j =>
      rw [adj_center_petal_iff] at h
      rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · simp
      · rw [projCenter_center, projCenter_petal, cycleDist_comm]
        exact cycleDist_nextCenter_le_one i
  | petal i j =>
    cases y with
    | center a =>
      rw [adj_petal_center_iff] at h
      rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · simp
      · exact cycleDist_nextCenter_le_one i
    | petal i' j' =>
      rw [adj_petal_petal_iff] at h; rcases h with ⟨rfl, _⟩; simp

theorem cycleDist_projCenter_le_edist {n m : ℕ} (x y : FlowerVert n m) :
    (cycleDist (projCenter x) (projCenter y) : ℕ∞) ≤ (flowerGraph n m).edist x y :=
  edist_ge_cycleDist_of_adj_le_one projCenter cycleDist_projCenter_le_one_of_adj x y

@[simp]
theorem edist_center_center_eq {n m : ℕ} (hn : 3 ≤ n) (a b : Fin n) :
    (flowerGraph n m).edist (.center a) (.center b) = cycleDist a b :=
  le_antisymm (edist_center_center_le hn a b)
    (cycleDist_projCenter_le_edist (.center a) (.center b))

/-- Retraction onto the `i`-th outer `m`-cycle (`Fin m`), mapping `.center i` to `0`,
`.petal i j` to `j.val + 1`, and all remaining vertices to `m - 1`. -/
def projOuterCycle {n m : ℕ} (hm : 3 ≤ m) (i : Fin n) : FlowerVert n m → Fin m
  | .center a => if a = i then ⟨0, by omega⟩ else ⟨m - 1, by omega⟩
  | .petal a j => if a = i then ⟨j.val + 1, by omega⟩ else ⟨m - 1, by omega⟩

private lemma val_projOuterCycle_center {n m : ℕ} (hm : 3 ≤ m) (i a : Fin n) :
    (projOuterCycle (m := m) hm i (.center a)).val = if a = i then 0 else m - 1 := by
  dsimp [projOuterCycle]; split_ifs <;> rfl

private lemma val_projOuterCycle_petal {n m : ℕ} (hm : 3 ≤ m) (i a : Fin n) (j : Fin (m - 2)) :
    (projOuterCycle hm i (.petal a j)).val = if a = i then j.val + 1 else m - 1 := by
  dsimp [projOuterCycle]; split_ifs <;> rfl

private lemma cycleDist_projOuterCycle_center_petal {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (i a a' : Fin n) (j : Fin (m - 2))
    (h : (flowerGraph n m).Adj (.center a) (.petal a' j)) :
    cycleDist (projOuterCycle hm i (.center a)) (projOuterCycle hm i (.petal a' j)) ≤ 1 := by
  have hni : nextCenter i ≠ i := nextCenter_ne_self (Nat.le_of_succ_le hn) i
  rw [adj_center_petal_iff] at h
  rw [cycleDist_def, val_projOuterCycle_center, val_projOuterCycle_petal]
  have := j.isLt
  rcases h with ⟨rfl, hj0⟩ | ⟨rfl, hjm⟩
  · split_ifs <;> omega
  · by_cases hai : a' = i
    · subst hai; simp only [hni, ↓reduceIte]; split_ifs <;> omega
    · split_ifs <;> omega

theorem cycleDist_projOuterCycle_le_one_of_adj {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) (i : Fin n)
    {x y : FlowerVert n m} (h : (flowerGraph n m).Adj x y) :
    cycleDist (projOuterCycle hm i x) (projOuterCycle hm i y) ≤ 1 := by
  cases x with
  | center a =>
    cases y with
    | center b =>
      rw [cycleDist_def, val_projOuterCycle_center, val_projOuterCycle_center]
      split_ifs <;> omega
    | petal a' j => exact cycleDist_projOuterCycle_center_petal hn hm i a a' j h
  | petal a' j =>
    cases y with
    | center a =>
      rw [cycleDist_comm]; exact cycleDist_projOuterCycle_center_petal hn hm i a a' j h.symm
    | petal a'' j' =>
      rw [adj_petal_petal_iff] at h; rcases h with ⟨rfl, hj⟩
      rw [cycleDist_def, val_projOuterCycle_petal, val_projOuterCycle_petal]
      have := j.isLt; have := j'.isLt; split_ifs <;> omega

theorem cycleDist_projOuterCycle_le_edist {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) (i : Fin n)
    (x y : FlowerVert n m) :
    (cycleDist (projOuterCycle hm i x) (projOuterCycle hm i y) : ℕ∞) ≤
      (flowerGraph n m).edist x y :=
  edist_ge_cycleDist_of_adj_le_one (projOuterCycle hm i)
    (cycleDist_projOuterCycle_le_one_of_adj hn hm i) x y

theorem edist_petal_petal_ge {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (i : Fin n) (j₁ j₂ : Fin (m - 2)) :
    (min (Int.natAbs ((j₁.val : ℤ) - j₂.val)) (m - Int.natAbs ((j₁.val : ℤ) - j₂.val)) : ℕ∞) ≤
      (flowerGraph n m).edist (.petal i j₁) (.petal i j₂) := by
  have hle := cycleDist_projOuterCycle_le_edist hn hm i (.petal i j₁) (.petal i j₂)
  have hcd : cycleDist (projOuterCycle hm i (.petal i j₁)) (projOuterCycle hm i (.petal i j₂)) =
      min (Int.natAbs ((j₁.val : ℤ) - j₂.val)) (m - Int.natAbs ((j₁.val : ℤ) - j₂.val)) := by
    rw [cycleDist_eq_min_natAbs, val_projOuterCycle_petal, val_projOuterCycle_petal]
    simp only [↓reduceIte]
    rw [show ((j₁.val + 1 : ℕ) : ℤ) - (j₂.val + 1 : ℕ) = (j₁.val : ℤ) - j₂.val by omega]
  rwa [hcd, natCast_min_enat] at hle

private lemma edist_petal_petal_le_wrap_of_le {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (i : Fin n) {j₁ j₂ : Fin (m - 2)} (hle : j₁.val ≤ j₂.val) :
    (flowerGraph n m).edist (.petal i j₁) (.petal i j₂) ≤
      (m - (j₂.val - j₁.val) : ℕ) := by
  calc (flowerGraph n m).edist (.petal i j₁) (.petal i j₂)
      ≤ (flowerGraph n m).edist (.petal i j₁) (.center i) +
          ((flowerGraph n m).edist (.center i) (.center (nextCenter i)) +
            (flowerGraph n m).edist (.center (nextCenter i)) (.petal i j₂)) :=
        SimpleGraph.edist_triangle.trans (add_le_add le_rfl SimpleGraph.edist_triangle)
    _ ≤ ((j₁.val + 1 : ℕ) : ℕ∞) + (1 + (m - 2 - j₂.val : ℕ)) := by
        refine add_le_add ?_ (add_le_add ?_ ?_)
        · rw [SimpleGraph.edist_comm]
          simpa [Nat.cast_add] using edist_center_petal_le_left i j₁
        · exact edist_le_one_of_adj
            ((adj_center_center_iff_of_two_le (Nat.le_of_succ_le hn)).mpr (Or.inl rfl))
        · exact_mod_cast edist_center_petal_le_right hm i j₂
    _ = ((m - (j₂.val - j₁.val) : ℕ) : ℕ∞) := by
        have hnat : (j₁.val + 1) + (1 + (m - 2 - j₂.val)) = m - (j₂.val - j₁.val) := by
          have := j₁.isLt; have := j₂.isLt; omega
        exact_mod_cast hnat

theorem edist_petal_petal_eq {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (i : Fin n) (j₁ j₂ : Fin (m - 2)) :
    (flowerGraph n m).edist (.petal i j₁) (.petal i j₂) =
      (min (Int.natAbs ((j₁.val : ℤ) - j₂.val))
        (m - Int.natAbs ((j₁.val : ℤ) - j₂.val)) : ℕ∞) := by
  refine le_antisymm (le_min (edist_petal_petal_le i j₁ j₂) ?_)
    (edist_petal_petal_ge hn hm i j₁ j₂)
  by_cases hle : j₁.val ≤ j₂.val
  · rw [show Int.natAbs ((j₁.val : ℤ) - j₂.val) = j₂.val - j₁.val by omega]
    exact_mod_cast edist_petal_petal_le_wrap_of_le hn hm i hle
  · rw [show Int.natAbs ((j₁.val : ℤ) - j₂.val) = j₁.val - j₂.val by omega, SimpleGraph.edist_comm]
    exact_mod_cast edist_petal_petal_le_wrap_of_le hn hm i (Nat.le_of_not_ge hle)

private lemma walk_exit_petalSet_le {n m : ℕ} (i : Fin n) {v w : FlowerVert n m}
    (p : (flowerGraph n m).Walk v w) (hw : w ∉ petalSet n m i) :
    ∀ (j : Fin (m - 2)), v = .petal i j →
      min ((flowerGraph n m).edist (.center i) w + (j.val + 1 : ℕ))
        ((flowerGraph n m).edist (.center (nextCenter i)) w + (m - 2 - j.val : ℕ)) ≤ p.length := by
  induction p with
  | nil => intro j hv; exact False.elim (hw (hv ▸ ⟨j, rfl⟩))
  | @cons u u' z hadj q ih =>
    intro j hv; subst hv
    cases u' with
    | center a =>
      rw [adj_petal_center_iff] at hadj
      rcases hadj with ⟨ha, hj0⟩ | ⟨ha, hjm⟩ <;> subst a
      · calc min ((flowerGraph n m).edist (.center i) z + (j.val + 1 : ℕ))
              ((flowerGraph n m).edist (.center (nextCenter i)) z + (m - 2 - j.val : ℕ))
            ≤ (flowerGraph n m).edist (.center i) z + (j.val + 1 : ℕ) := min_le_left _ _
          _ ≤ (q.length : ℕ∞) + 1 := by rw [hj0]; exact add_le_add q.edist_le (by simp)
          _ = ((q.length + 1 : ℕ) : ℕ∞) := by push_cast; rfl
      · calc min ((flowerGraph n m).edist (.center i) z + (j.val + 1 : ℕ))
              ((flowerGraph n m).edist (.center (nextCenter i)) z + (m - 2 - j.val : ℕ))
            ≤ (flowerGraph n m).edist (.center (nextCenter i)) z + (m - 2 - j.val : ℕ) :=
              min_le_right _ _
          _ ≤ (q.length : ℕ∞) + 1 := by
              rw [show m - 2 - j.val = 1 by omega]; exact add_le_add q.edist_le (by simp)
          _ = ((q.length + 1 : ℕ) : ℕ∞) := by push_cast; rfl
    | petal i' j' =>
      rw [adj_petal_petal_iff] at hadj
      rcases hadj with ⟨hi', hj⟩; subst i'
      have h1 : (j.val + 1 : ℕ) ≤ (j'.val + 1) + 1 := by omega
      have h2 : (m - 2 - j.val : ℕ) ≤ (m - 2 - j'.val) + 1 := by
        have := j.isLt; have := j'.isLt; omega
      calc min ((flowerGraph n m).edist (.center i) z + (j.val + 1 : ℕ))
            ((flowerGraph n m).edist (.center (nextCenter i)) z + (m - 2 - j.val : ℕ))
          ≤ min (((flowerGraph n m).edist (.center i) z + (j'.val + 1 : ℕ)) + 1)
              (((flowerGraph n m).edist (.center (nextCenter i)) z +
                (m - 2 - j'.val : ℕ)) + 1) := by
            refine min_le_min ?_ ?_
            · rw [add_assoc, ← Nat.cast_add_one]
              exact add_le_add le_rfl (Nat.cast_le.mpr h1)
            · rw [add_assoc, ← Nat.cast_add_one]
              exact add_le_add le_rfl (Nat.cast_le.mpr h2)
        _ = min ((flowerGraph n m).edist (.center i) z + (j'.val + 1 : ℕ))
              ((flowerGraph n m).edist (.center (nextCenter i)) z + (m - 2 - j'.val : ℕ)) + 1 :=
            min_add_add_right _ _ _
        _ ≤ (q.length : ℕ∞) + 1 := add_le_add (ih hw j' rfl) le_rfl
        _ = ((SimpleGraph.Walk.cons hadj q).length : ℕ∞) := by simp

theorem edist_petal_of_notMem_petalSet {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (i : Fin n) (j : Fin (m - 2)) {w : FlowerVert n m} (hw : w ∉ petalSet n m i) :
    min ((flowerGraph n m).edist (.center i) w + (j.val + 1 : ℕ))
      ((flowerGraph n m).edist (.center (nextCenter i)) w + (m - 2 - j.val : ℕ)) ≤
      (flowerGraph n m).edist (.petal i j) w := by
  obtain ⟨p, hp⟩ := (connected_flowerGraph hn hm).exists_walk_length_eq_edist (.petal i j) w
  rw [← hp]
  exact walk_exit_petalSet_le i p hw j rfl

theorem edist_petal_eq_of_notMem_petalSet {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (i : Fin n) (j : Fin (m - 2)) {w : FlowerVert n m} (hw : w ∉ petalSet n m i) :
    (flowerGraph n m).edist (.petal i j) w =
      min ((flowerGraph n m).edist (.center i) w + (j.val + 1 : ℕ))
        ((flowerGraph n m).edist (.center (nextCenter i)) w + (m - 2 - j.val : ℕ)) := by
  refine le_antisymm (le_min ?_ ?_) (edist_petal_of_notMem_petalSet hn hm i j hw)
  · calc (flowerGraph n m).edist (.petal i j) w
        ≤ (flowerGraph n m).edist (.petal i j) (.center i) +
            (flowerGraph n m).edist (.center i) w := SimpleGraph.edist_triangle
      _ ≤ (j.val + 1 : ℕ) + (flowerGraph n m).edist (.center i) w := by
          rw [SimpleGraph.edist_comm]
          exact add_le_add (by simpa [Nat.cast_add] using edist_center_petal_le_left i j) le_rfl
      _ = (flowerGraph n m).edist (.center i) w + (j.val + 1 : ℕ) := add_comm _ _
  · calc (flowerGraph n m).edist (.petal i j) w
        ≤ (flowerGraph n m).edist (.petal i j) (.center (nextCenter i)) +
            (flowerGraph n m).edist (.center (nextCenter i)) w := SimpleGraph.edist_triangle
      _ ≤ (m - 2 - j.val : ℕ) + (flowerGraph n m).edist (.center (nextCenter i)) w := by
          rw [SimpleGraph.edist_comm]
          exact add_le_add (by exact_mod_cast edist_center_petal_le_right hm i j) le_rfl
      _ = (flowerGraph n m).edist (.center (nextCenter i)) w + (m - 2 - j.val : ℕ) := add_comm _ _

end Papers.arxiv_1907_01210
