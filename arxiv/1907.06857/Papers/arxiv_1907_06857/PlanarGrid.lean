module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnold Filtser, Lee-Ad Gottlieb, Robert
   Krauthgamer, "Labelings vs. Embeddings: On Distributed Representations of Distances",
   arXiv:1907.06857, https://arxiv.org/abs/1907.06857. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.2 (Part 1): Subdivided Planar Grid Family and Topological Planarity

Constructs the unweighted subdivided `(n + 1) × (n + 1)` grid family `planarGridGraph hasShort`
on `PlanarGridVert n` used to prove Theorem 5.2 of
`arXiv:1907.06857`, and proves that every graph in the family is connected and topologically
planar (`SimpleGraph.IsTopologicallyPlanar`) via an explicit straight-line drawing in `ℂ`.

## Main definitions

* `Papers.arxiv_1907_06857.gridM`, `gridB`, `hLen`, `vLen`: subdivision block lengths.
* `Papers.arxiv_1907_06857.PlanarGridVert`: vertex type of the subdivided grid.
* `Papers.arxiv_1907_06857.planarGridDirAdj`, `planarGridGraph`, `matrixToShort`,
  `planarGridGraphOfMatrix`: undirected subdivided grid graphs with optional shortcuts.

## Main results

* `Papers.arxiv_1907_06857.planarGridGraph_connected`: every `planarGridGraph` is connected.
* `Papers.arxiv_1907_06857.planarGridGraph_isTopologicallyPlanar`: every `planarGridGraph` is
  topologically planar (`SimpleGraph.IsTopologicallyPlanar`).
-/

public section

namespace Papers.arxiv_1907_06857

/-! ### 1. Subdivided planar grid family `PlanarGridVert` and `planarGridGraph` -/

/-- Base subdivision parameter `M(n) = 4 n³ + 6 n² + 10`. -/
@[expose] def gridM (n : ℕ) : ℕ := 4 * n ^ 3 + 6 * n ^ 2 + 10

/-- Coarse grid cell spacing `B(n) = M(n) + 2` in the planar drawing. -/
@[expose] def gridB (n : ℕ) : ℕ := gridM n + 2

/-- Base edge count `H_r = M(n) - 2 n r` of a horizontal block in row `r`. -/
@[expose] def hLen (n r : ℕ) : ℕ := gridM n - 2 * n * r

/-- Edge count `V_c = M(n) - 2 c` of a vertical block in column `c`. -/
@[expose] def vLen (n c : ℕ) : ℕ := gridM n - 2 * c

theorem hLen_ge_ten {n r : ℕ} (hr : r ≤ n) : 10 ≤ hLen n r := by
  unfold hLen gridM
  have h1 : 2 * n * r ≤ 2 * n ^ 2 := by nlinarith
  omega

theorem vLen_ge_ten {n c : ℕ} (hc : c ≤ n) : 10 ≤ vLen n c := by
  unfold vLen gridM
  have h1 : 2 * c ≤ 2 * n ^ 2 := by nlinarith
  omega

theorem hLen_le_gridM (n r : ℕ) : hLen n r ≤ gridM n := Nat.sub_le _ _

theorem vLen_le_gridM (n c : ℕ) : vLen n c ≤ gridM n := Nat.sub_le _ _

theorem vLen_anti {n c₁ c₂ : ℕ} (h : c₁ ≤ c₂) : vLen n c₂ ≤ vLen n c₁ :=
  Nat.sub_le_sub_left (by omega) _

theorem two_mul_le_gridM (n : ℕ) : 2 * n ≤ gridM n := by
  unfold gridM; nlinarith

theorem two_mul_sq_add_one_le_gridM (n : ℕ) : 2 * n ^ 2 + 1 ≤ gridM n := by
  unfold gridM; omega

theorem gridM_cast_int (n : ℕ) :
    (gridM n : ℤ) = 4 * (n : ℤ) ^ 3 + 6 * (n : ℤ) ^ 2 + 10 := by
  unfold gridM; push_cast; ring

theorem vLen_succ_add_two {n c : ℕ} (hc : c < n) :
    vLen n (c + 1) + 2 = vLen n c := by
  unfold vLen gridM
  have : 2 * (c + 1) ≤ 2 * n := by omega
  have : 2 * n ≤ 4 * n ^ 3 + 6 * n ^ 2 + 10 := by nlinarith
  omega

theorem one_le_gridM_sub_two_mul (n : ℕ) : 1 ≤ gridM n - 2 * n := by
  have : 2 * n + 1 ≤ 6 * n ^ 2 + 10 := by
    cases n with | zero => omega | succ k => nlinarith
  unfold gridM; omega

theorem one_le_gridM_sub_two_sq_sub_one (n : ℕ) : 1 ≤ gridM n - 2 * n ^ 2 - 1 := by
  unfold gridM; omega

theorem gridM_sub_two_sq_sub_one_le_hLen_sub_one {n r : ℕ} (hr : r ≤ n) :
    gridM n - 2 * n ^ 2 - 1 ≤ hLen n r - 1 := by
  unfold hLen gridM
  have : 2 * n * r ≤ 2 * n ^ 2 := by nlinarith
  omega

theorem gridM_sub_two_mul_le_vLen {n c : ℕ} (hc : c ≤ n) :
    gridM n - 2 * n ≤ vLen n c := by
  unfold vLen gridM; omega

theorem hLen_add_two_le_of_lt {n r₁ r₂ : ℕ} (hn : 1 ≤ n) (hlt : r₁ < r₂) (hr₂ : r₂ ≤ n) :
    hLen n r₂ + 2 ≤ hLen n r₁ := by
  unfold hLen gridM
  have hmul : 2 * n * r₁ + 2 * n ≤ 2 * n * r₂ := by nlinarith
  have hbd : 2 * n * r₂ ≤ 2 * n ^ 2 := by nlinarith
  omega

/-- Vertices of the subdivided `(n + 1) × (n + 1)` grid:
- `grid r c`: coarse grid intersections `(r, c)`,
- `hInt r c s`: the `hLen n r - 1` interior vertices on horizontal edge `(r, c)–(r, c + 1)`,
- `vInt r c s`: the `vLen n c - 1` interior vertices on vertical edge `(r, c)–(r + 1, c)`. -/
inductive PlanarGridVert (n : ℕ) : Type
  | grid (r c : Fin (n + 1))
  | hInt (r : Fin (n + 1)) (c : Fin n) (s : Fin (hLen n r.val - 1))
  | vInt (r : Fin n) (c : Fin (n + 1)) (s : Fin (vLen n c.val - 1))
  deriving DecidableEq

/-- Equivalence between `PlanarGridVert n` and an explicit finite sum of finite types. -/
def planarGridVertEquiv (n : ℕ) :
    PlanarGridVert n ≃
      (Fin (n + 1) × Fin (n + 1)) ⊕
      ((r : Fin (n + 1)) × Fin n × Fin (hLen n r.val - 1)) ⊕
      ((c : Fin (n + 1)) × Fin n × Fin (vLen n c.val - 1)) where
  toFun
    | .grid r c => .inl (r, c)
    | .hInt r c s => .inr (.inl ⟨r, c, s⟩)
    | .vInt r c s => .inr (.inr ⟨c, r, s⟩)
  invFun
    | .inl (r, c) => .grid r c
    | .inr (.inl ⟨r, c, s⟩) => .hInt r c s
    | .inr (.inr ⟨c, r, s⟩) => .vInt r c s
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨r, c⟩ | ⟨r, c, s⟩ | ⟨c, r, s⟩ <;> rfl

/-- Finite cardinality instance for `PlanarGridVert n`. -/
noncomputable instance instFintypePlanarGridVert (n : ℕ) : Fintype (PlanarGridVert n) :=
  Fintype.ofEquiv _ (planarGridVertEquiv n).symm

/-- Oriented (forward) adjacency relation of the subdivided grid with shortcut mask `hasShort`. -/
@[expose] def planarGridDirAdj {n : ℕ} (hasShort : Fin (n + 1) → Fin n → Bool) :
    PlanarGridVert n → PlanarGridVert n → Prop
  | .grid r c, .hInt r' c' s =>
      r = r' ∧ c.val = c'.val ∧ s.val = 0
  | .hInt r c s₁, .hInt r' c' s₂ =>
      r = r' ∧ c = c' ∧
        (s₁.val + 1 = s₂.val ∨ (hasShort r c = true ∧ s₁.val = 0 ∧ s₂.val = 2))
  | .hInt r c s, .grid r' c' =>
      r = r' ∧ c.val + 1 = c'.val ∧ s.val + 2 = hLen n r.val
  | .grid r c, .vInt r' c' s =>
      r.val = r'.val ∧ c = c' ∧ s.val = 0
  | .vInt r c s₁, .vInt r' c' s₂ =>
      r = r' ∧ c = c' ∧ s₁.val + 1 = s₂.val
  | .vInt r c s, .grid r' c' =>
      r.val + 1 = r'.val ∧ c = c' ∧ s.val + 2 = vLen n c.val
  | _, _ => False

/-- `planarGridDirAdj` is irreflexive. -/
theorem planarGridDirAdj_irrefl {n : ℕ} (hasShort : Fin (n + 1) → Fin n → Bool)
    (v : PlanarGridVert n) : ¬ planarGridDirAdj hasShort v v := by
  cases v with
  | grid r c => exact id
  | hInt r c s => rintro ⟨_, _, h1 | ⟨_, h0, h2⟩⟩ <;> omega
  | vInt r c s => rintro ⟨_, _, h1⟩; omega

/-- Unweighted undirected subdivided planar grid graph with shortcut mask `hasShort`. -/
@[expose] def planarGridGraph {n : ℕ} (hasShort : Fin (n + 1) → Fin n → Bool) :
    SimpleGraph (PlanarGridVert n) where
  Adj u v := planarGridDirAdj hasShort u v ∨ planarGridDirAdj hasShort v u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun v h ↦ h.elim (planarGridDirAdj_irrefl hasShort v)
    (planarGridDirAdj_irrefl hasShort v)⟩

/-- Convert an `n × n` Boolean matrix `A` to a shortcut mask on rows `1, ..., n` (row `0` has no
shortcuts). -/
@[expose] def matrixToShort {n : ℕ} (A : Fin n → Fin n → Bool) (r : Fin (n + 1)) (c : Fin n) :
    Bool :=
  if h : 1 ≤ r.val then A ⟨r.val - 1, by omega⟩ c else false

theorem matrixToShort_of_pos {n : ℕ} (A : Fin n → Fin n → Bool) {r : Fin (n + 1)}
    (hr : 1 ≤ r.val) (c : Fin n) :
    matrixToShort A r c = A ⟨r.val - 1, by omega⟩ c := by
  unfold matrixToShort
  simp only [hr, ↓reduceDIte]

/-- Any step along `planarGridGraph hasShort` exiting the coordinate box `row ≤ R ∧ col ≤ C`
lands on a coarse vertex `.grid r' c'` with `r' = R + 1` or `c' = C + 1`. -/
theorem planarGridGraph_box_exit {n : ℕ} (hasShort : Fin (n + 1) → Fin n → Bool)
    (R C : ℕ) {u v : PlanarGridVert n}
    (hu : match u with
      | .grid r' c' => r'.val ≤ R ∧ c'.val ≤ C
      | .hInt r' c' _ => r'.val ≤ R ∧ c'.val ≤ C
      | .vInt r' c' _ => r'.val ≤ R ∧ c'.val ≤ C)
    (hv : ¬ match v with
      | .grid r' c' => r'.val ≤ R ∧ c'.val ≤ C
      | .hInt r' c' _ => r'.val ≤ R ∧ c'.val ≤ C
      | .vInt r' c' _ => r'.val ≤ R ∧ c'.val ≤ C)
    (hadj : (planarGridGraph hasShort).Adj u v) :
    ∃ r' c', v = .grid r' c' ∧ (r'.val = R + 1 ∨ c'.val = C + 1) := by
  rcases hadj with h | h
  · cases u <;> cases v <;> simp only [planarGridDirAdj] at h hu hv
    · exact absurd ⟨h.1 ▸ hu.1, h.2.1 ▸ hu.2⟩ hv
    · exact absurd ⟨h.1 ▸ hu.1, h.2.1 ▸ hu.2⟩ hv
    · refine ⟨_, _, rfl, Or.inr ?_⟩; omega
    · exact absurd ⟨h.1 ▸ hu.1, h.2.1 ▸ hu.2⟩ hv
    · refine ⟨_, _, rfl, Or.inl ?_⟩; omega
    · exact absurd ⟨h.1 ▸ hu.1, h.2.1 ▸ hu.2⟩ hv
  · cases v <;> cases u <;> simp only [planarGridDirAdj] at h hu hv
    · exact absurd ⟨h.1 ▸ hu.1, h.2.1 ▸ hu.2⟩ hv
    · exact absurd ⟨h.1 ▸ hu.1, h.2.1 ▸ hu.2⟩ hv
    · exact absurd ⟨h.1 ▸ hu.1, by omega⟩ hv
    · exact absurd ⟨h.1 ▸ hu.1, h.2.1 ▸ hu.2⟩ hv
    · exact absurd ⟨by omega, h.2.1 ▸ hu.2⟩ hv
    · exact absurd ⟨h.1 ▸ hu.1, h.2.1 ▸ hu.2⟩ hv

/-- The unweighted planar graph `G_A` encoding `A : Fin n → Fin n → Bool`. -/
abbrev planarGridGraphOfMatrix {n : ℕ} (A : Fin n → Fin n → Bool) :
    SimpleGraph (PlanarGridVert n) :=
  planarGridGraph (matrixToShort A)

private lemma planarGridGraph_mono {n : ℕ} {s₁ s₂ : Fin (n + 1) → Fin n → Bool}
    (hle : ∀ r c, s₁ r c = true → s₂ r c = true) :
    planarGridGraph s₁ ≤ planarGridGraph s₂ := by
  have hdir : ∀ u v, planarGridDirAdj s₁ u v → planarGridDirAdj s₂ u v := by
    intro u v h
    cases u <;> cases v <;> simp only [planarGridDirAdj] at h ⊢
    · exact h
    · exact h
    · exact h
    · rcases h with ⟨rfl, rfl, h1 | ⟨hs, h0, h2⟩⟩
      · exact ⟨rfl, rfl, Or.inl h1⟩
      · exact ⟨rfl, rfl, Or.inr ⟨hle _ _ hs, h0, h2⟩⟩
    · exact h
    · exact h
  intro u v h
  exact h.elim (fun h1 ↦ Or.inl (hdir u v h1)) (fun h2 ↦ Or.inr (hdir v u h2))

/-! ### 2. Block walks and connectivity -/

private lemma hInt_walk_chain {n : ℕ} (hasShort : Fin (n + 1) → Fin n → Bool)
    (r : Fin (n + 1)) (c : Fin n) :
    ∀ (k : ℕ) (a b : Fin (hLen n r.val - 1)), a.val + k = b.val →
      ∃ p : (planarGridGraph hasShort).Walk (.hInt r c a) (.hInt r c b), p.length = k := by
  intro k
  induction k with
  | zero =>
    intro a b h
    have hab : a = b := Fin.ext (by omega)
    subst hab
    exact ⟨.nil, rfl⟩
  | succ k ih =>
    intro a b h
    let a' : Fin (hLen n r.val - 1) := ⟨a.val + 1, by omega⟩
    have hadj : (planarGridGraph hasShort).Adj (.hInt r c a) (.hInt r c a') :=
      Or.inl ⟨rfl, rfl, Or.inl rfl⟩
    obtain ⟨q, hq⟩ := ih a' b (by dsimp [a']; omega)
    exact ⟨SimpleGraph.Walk.cons hadj q, by simp [hq]⟩

private lemma vInt_walk_chain {n : ℕ} (hasShort : Fin (n + 1) → Fin n → Bool)
    (r : Fin n) (c : Fin (n + 1)) :
    ∀ (k : ℕ) (a b : Fin (vLen n c.val - 1)), a.val + k = b.val →
      ∃ p : (planarGridGraph hasShort).Walk (.vInt r c a) (.vInt r c b), p.length = k := by
  intro k
  induction k with
  | zero =>
    intro a b h
    have hab : a = b := Fin.ext (by omega)
    subst hab
    exact ⟨.nil, rfl⟩
  | succ k ih =>
    intro a b h
    let a' : Fin (vLen n c.val - 1) := ⟨a.val + 1, by omega⟩
    have hadj : (planarGridGraph hasShort).Adj (.vInt r c a) (.vInt r c a') :=
      Or.inl ⟨rfl, rfl, rfl⟩
    obtain ⟨q, hq⟩ := ih a' b (by dsimp [a']; omega)
    exact ⟨SimpleGraph.Walk.cons hadj q, by simp [hq]⟩

/-- Base walk of length `hLen n r` across horizontal block `(r, c)`. -/
theorem hBlock_walk_base {n : ℕ} (hasShort : Fin (n + 1) → Fin n → Bool)
    (r : Fin (n + 1)) (c : Fin n) :
    ∃ p : (planarGridGraph hasShort).Walk (.grid r ⟨c.val, by omega⟩)
      (.grid r ⟨c.val + 1, by omega⟩), p.length = hLen n r.val := by
  have hH : 10 ≤ hLen n r.val := hLen_ge_ten (Nat.le_of_lt_succ r.isLt)
  let s0 : Fin (hLen n r.val - 1) := ⟨0, by omega⟩
  let sLast : Fin (hLen n r.val - 1) := ⟨hLen n r.val - 2, by omega⟩
  have h1 : (planarGridGraph hasShort).Adj (.grid r ⟨c.val, by omega⟩) (.hInt r c s0) :=
    Or.inl ⟨rfl, rfl, rfl⟩
  obtain ⟨q, hq⟩ := hInt_walk_chain hasShort r c (hLen n r.val - 2) s0 sLast
    (by dsimp [s0, sLast]; omega)
  have h2 : (planarGridGraph hasShort).Adj (.hInt r c sLast) (.grid r ⟨c.val + 1, by omega⟩) :=
    Or.inl ⟨rfl, rfl, by dsimp [sLast]; omega⟩
  refine ⟨SimpleGraph.Walk.cons h1 (q.append (SimpleGraph.Walk.cons h2 .nil)), ?_⟩
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_append,
    SimpleGraph.Walk.length_nil, hq]
  omega

/-- Shortcut walk of length `hLen n r - 1` across horizontal block `(r, c)` when
`hasShort r c = true`. -/
theorem hBlock_walk_short {n : ℕ} (hasShort : Fin (n + 1) → Fin n → Bool)
    (r : Fin (n + 1)) (c : Fin n) (hs : hasShort r c = true) :
    ∃ p : (planarGridGraph hasShort).Walk (.grid r ⟨c.val, by omega⟩)
      (.grid r ⟨c.val + 1, by omega⟩), p.length = hLen n r.val - 1 := by
  have hH : 10 ≤ hLen n r.val := hLen_ge_ten (Nat.le_of_lt_succ r.isLt)
  let s0 : Fin (hLen n r.val - 1) := ⟨0, by omega⟩
  let s2 : Fin (hLen n r.val - 1) := ⟨2, by omega⟩
  let sLast : Fin (hLen n r.val - 1) := ⟨hLen n r.val - 2, by omega⟩
  have h1 : (planarGridGraph hasShort).Adj (.grid r ⟨c.val, by omega⟩) (.hInt r c s0) :=
    Or.inl ⟨rfl, rfl, rfl⟩
  have hjump : (planarGridGraph hasShort).Adj (.hInt r c s0) (.hInt r c s2) :=
    Or.inl ⟨rfl, rfl, Or.inr ⟨hs, rfl, rfl⟩⟩
  obtain ⟨q, hq⟩ := hInt_walk_chain hasShort r c (hLen n r.val - 4) s2 sLast
    (by dsimp [s2, sLast]; omega)
  have h2 : (planarGridGraph hasShort).Adj (.hInt r c sLast) (.grid r ⟨c.val + 1, by omega⟩) :=
    Or.inl ⟨rfl, rfl, by dsimp [sLast]; omega⟩
  refine ⟨SimpleGraph.Walk.cons h1
      (SimpleGraph.Walk.cons hjump (q.append (SimpleGraph.Walk.cons h2 .nil))), ?_⟩
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_append,
    SimpleGraph.Walk.length_nil, hq]
  omega

/-- Walk of length `vLen n c` across vertical block `(r, c)`. -/
theorem vBlock_walk {n : ℕ} (hasShort : Fin (n + 1) → Fin n → Bool)
    (r : Fin n) (c : Fin (n + 1)) :
    ∃ p : (planarGridGraph hasShort).Walk (.grid ⟨r.val, by omega⟩ c)
      (.grid ⟨r.val + 1, by omega⟩ c), p.length = vLen n c.val := by
  have hV : 10 ≤ vLen n c.val := vLen_ge_ten (Nat.le_of_lt_succ c.isLt)
  let s0 : Fin (vLen n c.val - 1) := ⟨0, by omega⟩
  let sLast : Fin (vLen n c.val - 1) := ⟨vLen n c.val - 2, by omega⟩
  have h1 : (planarGridGraph hasShort).Adj (.grid ⟨r.val, by omega⟩ c) (.vInt r c s0) :=
    Or.inl ⟨rfl, rfl, rfl⟩
  obtain ⟨q, hq⟩ := vInt_walk_chain hasShort r c (vLen n c.val - 2) s0 sLast
    (by dsimp [s0, sLast]; omega)
  have h2 : (planarGridGraph hasShort).Adj (.vInt r c sLast) (.grid ⟨r.val + 1, by omega⟩ c) :=
    Or.inl ⟨rfl, rfl, by dsimp [sLast]; omega⟩
  refine ⟨SimpleGraph.Walk.cons h1 (q.append (SimpleGraph.Walk.cons h2 .nil)), ?_⟩
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_append,
    SimpleGraph.Walk.length_nil, hq]
  omega

/-- Every subdivided planar grid graph `planarGridGraph hasShort` is connected. -/
theorem planarGridGraph_connected {n : ℕ} (hasShort : Fin (n + 1) → Fin n → Bool) :
    (planarGridGraph hasShort).Connected := by
  have : Nonempty (PlanarGridVert n) := ⟨.grid ⟨0, Nat.succ_pos n⟩ ⟨0, Nat.succ_pos n⟩⟩
  have hgrid_to_0 : ∀ (r c : Fin (n + 1)),
      (planarGridGraph hasShort).Reachable (.grid r c) (.grid ⟨0, by omega⟩ ⟨0, by omega⟩) := by
    intro r c
    have hrow : ∀ (k : ℕ) (hk : k ≤ n),
        (planarGridGraph hasShort).Reachable (.grid ⟨k, by omega⟩ c) (.grid ⟨0, by omega⟩ c) := by
      intro k
      induction k with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ k ih =>
        intro hk
        obtain ⟨p, _⟩ := vBlock_walk hasShort ⟨k, by omega⟩ c
        have hr : (planarGridGraph hasShort).Reachable
            (.grid ⟨k + 1, by omega⟩ c) (.grid ⟨k, by omega⟩ c) := ⟨p.reverse⟩
        exact hr.trans (ih (by omega))
    have hcol : ∀ (k : ℕ) (hk : k ≤ n),
        (planarGridGraph hasShort).Reachable
          (.grid ⟨0, by omega⟩ ⟨k, by omega⟩) (.grid ⟨0, by omega⟩ ⟨0, by omega⟩) := by
      intro k
      induction k with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ k ih =>
        intro hk
        obtain ⟨p, _⟩ := hBlock_walk_base hasShort ⟨0, by omega⟩ ⟨k, by omega⟩
        have hr : (planarGridGraph hasShort).Reachable
            (.grid ⟨0, by omega⟩ ⟨k + 1, by omega⟩) (.grid ⟨0, by omega⟩ ⟨k, by omega⟩) :=
          ⟨p.reverse⟩
        exact hr.trans (ih (by omega))
    exact (hrow r.val (Nat.le_of_lt_succ r.isLt)).trans (hcol c.val (Nat.le_of_lt_succ c.isLt))
  have hto_0 : ∀ v : PlanarGridVert n,
      (planarGridGraph hasShort).Reachable v (.grid ⟨0, by omega⟩ ⟨0, by omega⟩) := by
    intro v
    cases v with
    | grid r c => exact hgrid_to_0 r c
    | hInt r c s =>
      have hH : 10 ≤ hLen n r.val := hLen_ge_ten (Nat.le_of_lt_succ r.isLt)
      let s0 : Fin (hLen n r.val - 1) := ⟨0, by omega⟩
      obtain ⟨q, _⟩ := hInt_walk_chain hasShort r c s.val s0 s (by dsimp [s0]; omega)
      have h1 : (planarGridGraph hasShort).Adj (.grid r ⟨c.val, by omega⟩) (.hInt r c s0) :=
        Or.inl ⟨rfl, rfl, rfl⟩
      have hr : (planarGridGraph hasShort).Reachable (.hInt r c s) (.hInt r c s0) := ⟨q.reverse⟩
      exact hr.trans (h1.symm.reachable.trans (hgrid_to_0 r ⟨c.val, by omega⟩))
    | vInt r c s =>
      have hV : 10 ≤ vLen n c.val := vLen_ge_ten (Nat.le_of_lt_succ c.isLt)
      let s0 : Fin (vLen n c.val - 1) := ⟨0, by omega⟩
      obtain ⟨q, _⟩ := vInt_walk_chain hasShort r c s.val s0 s (by dsimp [s0]; omega)
      have h1 : (planarGridGraph hasShort).Adj (.grid ⟨r.val, by omega⟩ c) (.vInt r c s0) :=
        Or.inl ⟨rfl, rfl, rfl⟩
      have hr : (planarGridGraph hasShort).Reachable (.vInt r c s) (.vInt r c s0) := ⟨q.reverse⟩
      exact hr.trans (h1.symm.reachable.trans (hgrid_to_0 ⟨r.val, by omega⟩ c))
  exact SimpleGraph.Connected.mk fun u v ↦ (hto_0 u).trans (hto_0 v).symm

/-! ### 3. Topological planarity of `planarGridGraph` -/

/-- Explicit vertex placement of `PlanarGridVert n` in `ℂ` with nudged middle vertex `hInt _ _ 1`
at vertical offset `+ 1 / 2` so the shortcut edge `hInt _ _ 0 — hInt _ _ 2` runs strictly below
the tent edges. -/
private noncomputable def gridPos (n : ℕ) : PlanarGridVert n → ℂ
  | .grid r c => ⟨((c.val * gridB n : ℕ) : ℝ), ((r.val * gridB n : ℕ) : ℝ)⟩
  | .hInt r c s =>
      ⟨((c.val * gridB n + (s.val + 1) : ℕ) : ℝ),
        ((r.val * gridB n : ℕ) : ℝ) + if s.val = 1 then (1 / 2 : ℝ) else 0⟩
  | .vInt r c s =>
      ⟨((c.val * gridB n : ℕ) : ℝ), ((r.val * gridB n + (s.val + 1) : ℕ) : ℝ)⟩

private lemma gridB_pos (n : ℕ) : 12 ≤ gridB n := by
  unfold gridB gridM; omega

private lemma nat_mul_add_inj {B a₁ b₁ a₂ b₂ : ℕ} (hb1 : b₁ < B) (hb2 : b₂ < B)
    (heq : a₁ * B + b₁ = a₂ * B + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have h1 : a₁ ≤ a₂ := by nlinarith
  have h2 : a₂ ≤ a₁ := by nlinarith
  have ha : a₁ = a₂ := by omega
  subst ha
  exact ⟨rfl, by omega⟩

private lemma real_eq_nat_mul_add_ne {B a₁ a₂ k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < B) :
    ((a₁ * B : ℕ) : ℝ) ≠ ((a₂ * B + k : ℕ) : ℝ) := by
  intro heq
  have hnat : a₁ * B + 0 = a₂ * B + k := by
    have : a₁ * B = a₂ * B + k := Nat.cast_injective heq
    omega
  have := (nat_mul_add_inj (by omega : 0 < B) hk2 hnat).2
  omega

private lemma real_int_ne_add_half (m k : ℕ) : ((m : ℕ) : ℝ) ≠ ((k : ℕ) : ℝ) + 1 / 2 := by
  intro heq
  have h2 : (2 * m : ℕ) = 2 * k + 1 := by
    have h2r : ((2 * m : ℕ) : ℝ) = ((2 * k + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.cast_injective h2r
  omega

private lemma gridPos_injective (n : ℕ) : Function.Injective (gridPos n) := by
  intro u v huv
  have hre := congrArg Complex.re huv
  have him := congrArg Complex.im huv
  have hB : 12 ≤ gridB n := gridB_pos n
  cases u with
  | grid r₁ c₁ =>
    cases v with
    | grid r₂ c₂ =>
      simp only [gridPos] at hre him
      have hc : c₁.val * gridB n + 0 = c₂.val * gridB n + 0 := by
        have := Nat.cast_injective hre; omega
      have hr : r₁.val * gridB n + 0 = r₂.val * gridB n + 0 := by
        have := Nat.cast_injective him; omega
      exact congrArg₂ PlanarGridVert.grid
        (Fin.ext (nat_mul_add_inj (by omega) (by omega) hr).1)
        (Fin.ext (nat_mul_add_inj (by omega) (by omega) hc).1)
    | hInt r₂ c₂ s₂ =>
      simp only [gridPos] at hre
      have hs2 : s₂.val + 1 < gridB n := by
        have := s₂.isLt; have := hLen_le_gridM n r₂.val; unfold gridB; omega
      exact absurd hre (real_eq_nat_mul_add_ne (by omega) hs2)
    | vInt r₂ c₂ s₂ =>
      simp only [gridPos] at him
      have hs2 : s₂.val + 1 < gridB n := by
        have := s₂.isLt; have := vLen_le_gridM n c₂.val; unfold gridB; omega
      exact absurd him (real_eq_nat_mul_add_ne (by omega) hs2)
  | hInt r₁ c₁ s₁ =>
    have hs1 : s₁.val + 1 < gridB n := by
      have := s₁.isLt; have := hLen_le_gridM n r₁.val; unfold gridB; omega
    cases v with
    | grid r₂ c₂ =>
      simp only [gridPos] at hre
      exact absurd hre.symm (real_eq_nat_mul_add_ne (by omega) hs1)
    | hInt r₂ c₂ s₂ =>
      have hs2 : s₂.val + 1 < gridB n := by
        have := s₂.isLt; have := hLen_le_gridM n r₂.val; unfold gridB; omega
      simp only [gridPos] at hre him
      have hre_nat : c₁.val * gridB n + (s₁.val + 1) = c₂.val * gridB n + (s₂.val + 1) :=
        Nat.cast_injective hre
      obtain ⟨hc, hs⟩ := nat_mul_add_inj hs1 hs2 hre_nat
      have hs_eq : s₁.val = s₂.val := by omega
      rw [hs_eq] at him
      have him_eq : ((r₁.val * gridB n : ℕ) : ℝ) = ((r₂.val * gridB n : ℕ) : ℝ) := by linarith
      have hr_nat : r₁.val * gridB n + 0 = r₂.val * gridB n + 0 := by
        have := Nat.cast_injective him_eq; omega
      have hr : r₁ = r₂ := Fin.ext (nat_mul_add_inj (by omega) (by omega) hr_nat).1
      subst hr
      have hc' : c₁ = c₂ := Fin.ext hc
      subst hc'
      exact congrArg (PlanarGridVert.hInt r₁ c₁) (Fin.ext hs_eq)
    | vInt r₂ c₂ s₂ =>
      simp only [gridPos] at hre
      exact absurd hre.symm (real_eq_nat_mul_add_ne (by omega) hs1)
  | vInt r₁ c₁ s₁ =>
    have hs1 : s₁.val + 1 < gridB n := by
      have := s₁.isLt; have := vLen_le_gridM n c₁.val; unfold gridB; omega
    cases v with
    | grid r₂ c₂ =>
      simp only [gridPos] at him
      exact absurd him.symm (real_eq_nat_mul_add_ne (by omega) hs1)
    | hInt r₂ c₂ s₂ =>
      have hs2 : s₂.val + 1 < gridB n := by
        have := s₂.isLt; have := hLen_le_gridM n r₂.val; unfold gridB; omega
      simp only [gridPos] at hre
      exact absurd hre (real_eq_nat_mul_add_ne (by omega) hs2)
    | vInt r₂ c₂ s₂ =>
      have hs2 : s₂.val + 1 < gridB n := by
        have := s₂.isLt; have := vLen_le_gridM n c₂.val; unfold gridB; omega
      simp only [gridPos] at hre him
      have him_nat : r₁.val * gridB n + (s₁.val + 1) = r₂.val * gridB n + (s₂.val + 1) :=
        Nat.cast_injective him
      obtain ⟨hr, hs⟩ := nat_mul_add_inj hs1 hs2 him_nat
      have hre_nat : c₁.val * gridB n + 0 = c₂.val * gridB n + 0 := by
        have := Nat.cast_injective hre; omega
      have hc : c₁ = c₂ := Fin.ext (nat_mul_add_inj (by omega) (by omega) hre_nat).1
      subst hc
      have hr' : r₁ = r₂ := Fin.ext hr
      subst hr'
      exact congrArg (PlanarGridVert.vInt r₁ c₁) (Fin.ext (by omega))

private lemma segment_image_Ioo_symm (a b : ℂ) :
    _root_.Path.segment a b '' Set.Ioo (0 : unitInterval) 1 =
      _root_.Path.segment b a '' Set.Ioo (0 : unitInterval) 1 := by
  have hsub : ∀ x y : ℂ,
      _root_.Path.segment x y '' Set.Ioo (0 : unitInterval) 1 ⊆
        _root_.Path.segment y x '' Set.Ioo (0 : unitInterval) 1 := by
    intro x y z ⟨t, ht, htz⟩
    have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
    have ht1 : (t : ℝ) < 1 := ht.2
    refine ⟨⟨1 - (t : ℝ), by linarith, by linarith⟩,
      ⟨by change (0 : ℝ) < 1 - (t : ℝ); linarith,
       by change 1 - (t : ℝ) < 1; linarith⟩, ?_⟩
    rw [← htz]
    simp [_root_.Path.segment, AffineMap.lineMap_apply_module, add_comm]
  exact Set.Subset.antisymm (hsub a b) (hsub b a)

private lemma seg_re_im_grid (a b : ℂ) (t : unitInterval) :
    (_root_.Path.segment a b t).re = (1 - (t : ℝ)) * a.re + (t : ℝ) * b.re ∧
    (_root_.Path.segment a b t).im = (1 - (t : ℝ)) * a.im + (t : ℝ) * b.im := by
  have h : _root_.Path.segment a b t = (1 - (t : ℝ)) • a + (t : ℝ) • b := by
    simp [_root_.Path.segment, AffineMap.lineMap_apply_module]
  rw [h]
  simp [Complex.add_re, Complex.add_im, Complex.real_smul]

private lemma open_seg_const (x : ℝ) (t : unitInterval) :
    (1 - (t : ℝ)) * x + (t : ℝ) * x = x := by ring

private lemma open_seg_lt {a b : ℝ} (hab : a < b) {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
    a < (1 - (t : ℝ)) * a + (t : ℝ) * b ∧ (1 - (t : ℝ)) * a + (t : ℝ) * b < b := by
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  constructor <;> nlinarith

private lemma open_seg_gt {a b : ℝ} (hab : b < a) {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
    b < (1 - (t : ℝ)) * a + (t : ℝ) * b ∧ (1 - (t : ℝ)) * a + (t : ℝ) * b < a := by
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  constructor <;> nlinarith

/-- Geometric tag classifying the open interior of every directed edge in `G_all`. -/
private inductive EdgeGeom (n : ℕ) : Type
  | flatH (r : Fin (n + 1)) (c : Fin n) (a b : ℕ)
  | tent (r : Fin (n + 1)) (c : Fin n) (isRight : Bool)
  | vert (r : Fin n) (c : Fin (n + 1)) (a b : ℕ)

/-- Geometric membership predicate for a point `z : ℂ` in an open edge interior. -/
private def EdgeGeom.Contains {n : ℕ} : EdgeGeom n → ℂ → Prop
  | .flatH r c a b, z =>
      z.im = ((r.val * gridB n : ℕ) : ℝ) ∧
      ((c.val * gridB n + a : ℕ) : ℝ) < z.re ∧ z.re < ((c.val * gridB n + b : ℕ) : ℝ) ∧
      b ≤ gridB n ∧
      ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 3) ∨ (3 ≤ a ∧ b = a + 1 ∧ b < hLen n r.val) ∨
        (a + 1 = hLen n r.val ∧ b = gridB n))
  | .tent r c isRight, z =>
      ((r.val * gridB n : ℕ) : ℝ) < z.im ∧ z.im < ((r.val * gridB n : ℕ) : ℝ) + 1 / 2 ∧
      ((c.val * gridB n + (if isRight then 2 else 1) : ℕ) : ℝ) < z.re ∧
      z.re < ((c.val * gridB n + (if isRight then 3 else 2) : ℕ) : ℝ)
  | .vert r c a b, z =>
      z.re = ((c.val * gridB n : ℕ) : ℝ) ∧
      ((r.val * gridB n + a : ℕ) : ℝ) < z.im ∧ z.im < ((r.val * gridB n + b : ℕ) : ℝ) ∧
      b ≤ gridB n ∧
      ((a + 1 = b ∧ b < vLen n c.val) ∨ (a + 1 = vLen n c.val ∧ b = gridB n))

private lemma edgeGeom_unique_of_contains {n : ℕ} {g₁ g₂ : EdgeGeom n} {z : ℂ}
    (h1 : g₁.Contains z) (h2 : g₂.Contains z) : g₁ = g₂ := by
  have hB : 12 ≤ gridB n := gridB_pos n
  have hno_mult : ∀ (k r a b : ℕ) (x : ℝ),
      x = ((k * gridB n : ℕ) : ℝ) →
      ((r * gridB n + a : ℕ) : ℝ) < x → x < ((r * gridB n + b : ℕ) : ℝ) →
      b ≤ gridB n → False := by
    intro k r a b x hx hlo hhi hb
    rw [hx] at hlo hhi
    have hlo' : r * gridB n + a < k * gridB n := by exact_mod_cast hlo
    have hhi' : k * gridB n < r * gridB n + b := by exact_mod_cast hhi
    have hlt1 : r < k := by nlinarith
    have hlt2 : k < r + 1 := by nlinarith
    omega
  have hsame_cell : ∀ (c₁ c₂ a₁ b₁ a₂ b₂ : ℕ) (x : ℝ),
      ((c₁ * gridB n + a₁ : ℕ) : ℝ) < x → x < ((c₁ * gridB n + b₁ : ℕ) : ℝ) → b₁ ≤ gridB n →
      ((c₂ * gridB n + a₂ : ℕ) : ℝ) < x → x < ((c₂ * gridB n + b₂ : ℕ) : ℝ) → b₂ ≤ gridB n →
      c₁ = c₂ ∧ a₁ < b₂ ∧ a₂ < b₁ := by
    intro c₁ c₂ a₁ b₁ a₂ b₂ x h1lo h1hi hb1 h2lo h2hi hb2
    have hlt12 : c₁ * gridB n + a₁ < c₂ * gridB n + b₂ := by exact_mod_cast h1lo.trans h2hi
    have hlt21 : c₂ * gridB n + a₂ < c₁ * gridB n + b₁ := by exact_mod_cast h2lo.trans h1hi
    have hc1 : c₁ ≤ c₂ := by nlinarith
    have hc2 : c₂ ≤ c₁ := by nlinarith
    have hc : c₁ = c₂ := by omega
    subst hc
    exact ⟨rfl, by omega, by omega⟩
  cases g₁ with
  | flatH r₁ c₁ a₁ b₁ =>
    rcases h1 with ⟨him1, hlo1, hhi1, hb1, hcases1⟩
    cases g₂ with
    | flatH r₂ c₂ a₂ b₂ =>
      rcases h2 with ⟨him2, hlo2, hhi2, hb2, hcases2⟩
      have hr_nat : r₁.val * gridB n + 0 = r₂.val * gridB n + 0 := by
        have := Nat.cast_injective (him1.symm.trans him2); omega
      have hr : r₁ = r₂ := Fin.ext (nat_mul_add_inj (by omega) (by omega) hr_nat).1
      subst hr
      obtain ⟨hc, hab12, hab21⟩ :=
        hsame_cell c₁.val c₂.val a₁ b₁ a₂ b₂ z.re hlo1 hhi1 hb1 hlo2 hhi2 hb2
      have hc' : c₁ = c₂ := Fin.ext hc
      subst hc'
      have hHltB : hLen n r₁.val < gridB n := by
        have := hLen_le_gridM n r₁.val; unfold gridB; omega
      have hHge : 10 ≤ hLen n r₁.val := hLen_ge_ten (Nat.le_of_lt_succ r₁.isLt)
      have hab : a₁ = a₂ ∧ b₁ = b₂ := by
        rcases hcases1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;>
          rcases hcases2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega
      rw [hab.1, hab.2]
    | tent r₂ c₂ ir₂ =>
      rcases h2 with ⟨hlo2, hhi2, _, _⟩
      rw [him1] at hlo2 hhi2
      have h1' : r₂.val * gridB n < r₁.val * gridB n := by exact_mod_cast hlo2
      have h2' : ((r₁.val * gridB n : ℕ) : ℝ) < ((r₂.val * gridB n + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]; linarith
      have h2'' : r₁.val * gridB n < r₂.val * gridB n + 1 := by exact_mod_cast h2'
      omega
    | vert r₂ c₂ a₂ b₂ =>
      rcases h2 with ⟨hre2, _, _, _, _⟩
      exact False.elim (hno_mult c₂.val c₁.val a₁ b₁ z.re hre2 hlo1 hhi1 hb1)
  | tent r₁ c₁ ir₁ =>
    rcases h1 with ⟨hy1lo, hy1hi, hx1lo, hx1hi⟩
    cases g₂ with
    | flatH r₂ c₂ a₂ b₂ =>
      rcases h2 with ⟨him2, _, _, _, _⟩
      rw [him2] at hy1lo hy1hi
      have h1' : r₁.val * gridB n < r₂.val * gridB n := by exact_mod_cast hy1lo
      have h2' : ((r₂.val * gridB n : ℕ) : ℝ) < ((r₁.val * gridB n + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]; linarith
      have h2'' : r₂.val * gridB n < r₁.val * gridB n + 1 := by exact_mod_cast h2'
      omega
    | tent r₂ c₂ ir₂ =>
      rcases h2 with ⟨hy2lo, hy2hi, hx2lo, hx2hi⟩
      have hy1hi' : z.im < ((r₁.val * gridB n + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]; linarith
      have hy2hi' : z.im < ((r₂.val * gridB n + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]; linarith
      have hy1lo' : ((r₁.val * gridB n + 0 : ℕ) : ℝ) < z.im := by simpa using hy1lo
      have hy2lo' : ((r₂.val * gridB n + 0 : ℕ) : ℝ) < z.im := by simpa using hy2lo
      have hr : r₁ = r₂ := Fin.ext
        (hsame_cell r₁.val r₂.val 0 1 0 1 z.im hy1lo' hy1hi' (by omega)
          hy2lo' hy2hi' (by omega)).1
      subst hr
      obtain ⟨hc, hab12, hab21⟩ := hsame_cell c₁.val c₂.val
        (if ir₁ then 2 else 1) (if ir₁ then 3 else 2)
        (if ir₂ then 2 else 1) (if ir₂ then 3 else 2) z.re
        hx1lo hx1hi (by split_ifs <;> omega) hx2lo hx2hi (by split_ifs <;> omega)
      have hc' : c₁ = c₂ := Fin.ext hc
      subst hc'
      cases ir₁ <;> cases ir₂ <;> simp at hab12 hab21 ⊢
    | vert r₂ c₂ a₂ b₂ =>
      rcases h2 with ⟨hre2, _, _, _, _⟩
      exact False.elim (hno_mult c₂.val c₁.val (if ir₁ then 2 else 1) (if ir₁ then 3 else 2)
        z.re hre2 hx1lo hx1hi (by split_ifs <;> omega))
  | vert r₁ c₁ a₁ b₁ =>
    rcases h1 with ⟨hre1, hlo1, hhi1, hb1, hcases1⟩
    cases g₂ with
    | flatH r₂ c₂ a₂ b₂ =>
      rcases h2 with ⟨_, hlo2, hhi2, hb2, _⟩
      exact False.elim (hno_mult c₁.val c₂.val a₂ b₂ z.re hre1 hlo2 hhi2 hb2)
    | tent r₂ c₂ ir₂ =>
      rcases h2 with ⟨_, _, hx2lo, hx2hi⟩
      exact False.elim (hno_mult c₁.val c₂.val (if ir₂ then 2 else 1) (if ir₂ then 3 else 2)
        z.re hre1 hx2lo hx2hi (by split_ifs <;> omega))
    | vert r₂ c₂ a₂ b₂ =>
      rcases h2 with ⟨hre2, hlo2, hhi2, hb2, hcases2⟩
      have hc_nat : c₁.val * gridB n + 0 = c₂.val * gridB n + 0 := by
        have := Nat.cast_injective (hre1.symm.trans hre2); omega
      have hc : c₁ = c₂ := Fin.ext (nat_mul_add_inj (by omega) (by omega) hc_nat).1
      subst hc
      obtain ⟨hr, hab12, hab21⟩ :=
        hsame_cell r₁.val r₂.val a₁ b₁ a₂ b₂ z.im hlo1 hhi1 hb1 hlo2 hhi2 hb2
      have hr' : r₁ = r₂ := Fin.ext hr
      subst hr'
      have hab : a₁ = a₂ ∧ b₁ = b₂ := by
        rcases hcases1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hcases2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      rw [hab.1, hab.2]

private lemma dirAdj_to_edgeGeom {n : ℕ} {u v : PlanarGridVert n}
    (h : planarGridDirAdj (fun _ _ ↦ true) u v) :
    ∃ g : EdgeGeom n,
      (∀ z ∈ _root_.Path.segment (gridPos n u) (gridPos n v) '' Set.Ioo (0 : unitInterval) 1,
        g.Contains z) ∧
      (∀ u' v', planarGridDirAdj (fun _ _ ↦ true) u' v' →
        (∃ z ∈ _root_.Path.segment (gridPos n u') (gridPos n v') '' Set.Ioo (0 : unitInterval) 1,
          g.Contains z) → u = u' ∧ v = v') := by
  have hB : 12 ≤ gridB n := gridB_pos n
  have hclassify : ∀ {x y : PlanarGridVert n} (hxy : planarGridDirAdj (fun _ _ ↦ true) x y),
      ∃ g : EdgeGeom n,
        (∀ z ∈ _root_.Path.segment (gridPos n x) (gridPos n y) '' Set.Ioo (0 : unitInterval) 1,
          g.Contains z) ∧
        (match g with
          | .flatH r c a b =>
              (a = 0 ∧ b = 1 ∧ x = .grid r ⟨c.val, by omega⟩ ∧
                y = .hInt r c ⟨0, by have := hLen_ge_ten (Nat.le_of_lt_succ r.isLt); omega⟩) ∨
              (a = 1 ∧ b = 3 ∧
                x = .hInt r c ⟨0, by have := hLen_ge_ten (Nat.le_of_lt_succ r.isLt); omega⟩ ∧
                y = .hInt r c ⟨2, by have := hLen_ge_ten (Nat.le_of_lt_succ r.isLt); omega⟩) ∨
              (3 ≤ a ∧ b = a + 1 ∧ b < hLen n r.val ∧
                ∃ s₁ s₂, x = .hInt r c s₁ ∧ y = .hInt r c s₂ ∧ s₁.val + 1 = a ∧ s₂.val + 1 = b) ∨
              (a + 1 = hLen n r.val ∧ b = gridB n ∧
                x = .hInt r c ⟨hLen n r.val - 2,
                  by have := hLen_ge_ten (Nat.le_of_lt_succ r.isLt); omega⟩ ∧
                y = .grid r ⟨c.val + 1, by omega⟩)
          | .tent r c false =>
              x = .hInt r c ⟨0, by have := hLen_ge_ten (Nat.le_of_lt_succ r.isLt); omega⟩ ∧
              y = .hInt r c ⟨1, by have := hLen_ge_ten (Nat.le_of_lt_succ r.isLt); omega⟩
          | .tent r c true =>
              x = .hInt r c ⟨1, by have := hLen_ge_ten (Nat.le_of_lt_succ r.isLt); omega⟩ ∧
              y = .hInt r c ⟨2, by have := hLen_ge_ten (Nat.le_of_lt_succ r.isLt); omega⟩
          | .vert r c a b =>
              (a = 0 ∧ b = 1 ∧ x = .grid ⟨r.val, by omega⟩ c ∧
                y = .vInt r c ⟨0, by have := vLen_ge_ten (Nat.le_of_lt_succ c.isLt); omega⟩) ∨
              (1 ≤ a ∧ b = a + 1 ∧ b < vLen n c.val ∧
                ∃ s₁ s₂, x = .vInt r c s₁ ∧ y = .vInt r c s₂ ∧ s₁.val + 1 = a ∧ s₂.val + 1 = b) ∨
              (a + 1 = vLen n c.val ∧ b = gridB n ∧
                x = .vInt r c ⟨vLen n c.val - 2,
                  by have := vLen_ge_ten (Nat.le_of_lt_succ c.isLt); omega⟩ ∧
                y = .grid ⟨r.val + 1, by omega⟩ c)) := by
    intro x y hxy
    cases x with
    | grid r c =>
      cases y with
      | grid _ _ => exact False.elim hxy
      | hInt r' c' s =>
        rcases hxy with ⟨rfl, hc, hs0⟩
        have hH : 10 ≤ hLen n r.val := hLen_ge_ten (Nat.le_of_lt_succ r.isLt)
        refine ⟨.flatH r c' 0 1, ?_,
          Or.inl ⟨rfl, rfl, congrArg _ (Fin.ext hc), congrArg _ (Fin.ext hs0)⟩⟩
        rintro z ⟨t, ht, rfl⟩
        dsimp only [EdgeGeom.Contains]
        rw [(seg_re_im_grid _ _ t).1, (seg_re_im_grid _ _ t).2]
        simp only [gridPos, hs0, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, add_zero, hc]
        have hlt : ((c'.val * gridB n : ℕ) : ℝ) < ((c'.val * gridB n + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show c'.val * gridB n < c'.val * gridB n + 1 by omega)
        have hseg := open_seg_lt hlt ht
        exact ⟨open_seg_const _ t, hseg.1, hseg.2, by omega, by simp⟩
      | vInt r' c' s =>
        rcases hxy with ⟨hr, rfl, hs0⟩
        have hV : 10 ≤ vLen n c.val := vLen_ge_ten (Nat.le_of_lt_succ c.isLt)
        refine ⟨.vert r' c 0 1, ?_,
          Or.inl ⟨rfl, rfl, congrArg (fun k ↦ PlanarGridVert.grid k c) (Fin.ext hr),
            congrArg _ (Fin.ext hs0)⟩⟩
        rintro z ⟨t, ht, rfl⟩
        dsimp only [EdgeGeom.Contains]
        rw [(seg_re_im_grid _ _ t).1, (seg_re_im_grid _ _ t).2]
        simp only [gridPos, hs0, hr]
        have hlt : ((r'.val * gridB n : ℕ) : ℝ) < ((r'.val * gridB n + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show r'.val * gridB n < r'.val * gridB n + 1 by omega)
        have hseg := open_seg_lt hlt ht
        exact ⟨open_seg_const _ t, by simpa using hseg.1, by simpa using hseg.2,
          by omega, Or.inl ⟨trivial, by omega⟩⟩
    | hInt r c s₁ =>
      have hH : 10 ≤ hLen n r.val := hLen_ge_ten (Nat.le_of_lt_succ r.isLt)
      have hHM : hLen n r.val ≤ gridM n := hLen_le_gridM n r.val
      cases y with
      | grid r' c' =>
        rcases hxy with ⟨rfl, hc, hs⟩
        refine ⟨.flatH r c (hLen n r.val - 1) (gridB n), ?_,
          Or.inr (Or.inr (Or.inr ⟨by omega, rfl, congrArg _ (Fin.ext (by dsimp only; omega)),
            congrArg _ (Fin.ext hc.symm)⟩))⟩
        rintro z ⟨t, ht, rfl⟩
        have hs_ne1 : s₁.val ≠ 1 := by omega
        have hs_eq : s₁.val + 1 = hLen n r.val - 1 := by omega
        have hc_mul : c'.val * gridB n = c.val * gridB n + gridB n := by
          rw [← hc, Nat.add_mul, one_mul]
        dsimp only [EdgeGeom.Contains]
        rw [(seg_re_im_grid _ _ t).1, (seg_re_im_grid _ _ t).2]
        simp only [gridPos, hs_ne1, ↓reduceIte, add_zero, hs_eq, hc_mul]
        have hlt : ((c.val * gridB n + (hLen n r.val - 1) : ℕ) : ℝ) <
            ((c.val * gridB n + gridB n : ℕ) : ℝ) := by
          have : hLen n r.val - 1 < gridB n := by unfold gridB; omega
          exact_mod_cast (show c.val * gridB n + (hLen n r.val - 1) <
            c.val * gridB n + gridB n by omega)
        have hseg := open_seg_lt hlt ht
        exact ⟨open_seg_const _ t, hseg.1, hseg.2, le_rfl,
          Or.inr (Or.inr (Or.inr ⟨by omega, trivial⟩))⟩
      | hInt r' c' s₂ =>
        rcases hxy with ⟨rfl, rfl, hstep | ⟨_, hs1, hs2⟩⟩
        · by_cases hs1_0 : s₁.val = 0
          · have hs2_1 : s₂.val = 1 := by omega
            refine ⟨.tent r c false, ?_, ⟨congrArg _ (Fin.ext hs1_0), congrArg _ (Fin.ext hs2_1)⟩⟩
            rintro z ⟨t, ht, rfl⟩
            dsimp only [EdgeGeom.Contains]
            rw [(seg_re_im_grid _ _ t).1, (seg_re_im_grid _ _ t).2]
            simp only [gridPos, hs1_0, hs2_1, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, add_zero]
            have hlt_x : ((c.val * gridB n + 1 : ℕ) : ℝ) < ((c.val * gridB n + 2 : ℕ) : ℝ) := by
              exact_mod_cast (show c.val * gridB n + 1 < c.val * gridB n + 2 by omega)
            have hlt_y : ((r.val * gridB n : ℕ) : ℝ) < ((r.val * gridB n : ℕ) : ℝ) + 1 / 2 := by
              linarith
            have hseg_x := open_seg_lt hlt_x ht
            have hseg_y := open_seg_lt hlt_y ht
            exact ⟨hseg_y.1, hseg_y.2, hseg_x.1, hseg_x.2⟩
          · by_cases hs1_1 : s₁.val = 1
            · have hs2_2 : s₂.val = 2 := by omega
              refine ⟨.tent r c true, ?_, ⟨congrArg _ (Fin.ext hs1_1), congrArg _ (Fin.ext hs2_2)⟩⟩
              rintro z ⟨t, ht, rfl⟩
              dsimp only [EdgeGeom.Contains]
              rw [(seg_re_im_grid _ _ t).1, (seg_re_im_grid _ _ t).2]
              simp only [gridPos, hs1_1, hs2_2, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, add_zero]
              have hlt_x : ((c.val * gridB n + 2 : ℕ) : ℝ) < ((c.val * gridB n + 3 : ℕ) : ℝ) := by
                exact_mod_cast (show c.val * gridB n + 2 < c.val * gridB n + 3 by omega)
              have hlt_y : ((r.val * gridB n : ℕ) : ℝ) < ((r.val * gridB n : ℕ) : ℝ) + 1 / 2 := by
                linarith
              have hseg_x := open_seg_lt hlt_x ht
              have hseg_y := open_seg_gt hlt_y ht
              exact ⟨hseg_y.1, hseg_y.2, hseg_x.1, hseg_x.2⟩
            · have hs2_ne1 : s₂.val ≠ 1 := by omega
              have hs2_lt : s₂.val + 1 < hLen n r.val := by have := s₂.isLt; omega
              refine ⟨.flatH r c (s₁.val + 1) (s₂.val + 1), ?_,
                Or.inr (Or.inr (Or.inl ⟨by omega, by omega, hs2_lt, s₁, s₂, rfl, rfl, rfl, rfl⟩))⟩
              rintro z ⟨t, ht, rfl⟩
              dsimp only [EdgeGeom.Contains]
              rw [(seg_re_im_grid _ _ t).1, (seg_re_im_grid _ _ t).2]
              simp only [gridPos, hs1_1, hs2_ne1, ↓reduceIte, add_zero]
              have hlt : ((c.val * gridB n + (s₁.val + 1) : ℕ) : ℝ) <
                  ((c.val * gridB n + (s₂.val + 1) : ℕ) : ℝ) := by
                exact_mod_cast (show c.val * gridB n + (s₁.val + 1) <
                  c.val * gridB n + (s₂.val + 1) by omega)
              have hseg := open_seg_lt hlt ht
              exact ⟨open_seg_const _ t, hseg.1, hseg.2, by unfold gridB; omega,
                Or.inr (Or.inr (Or.inl ⟨by omega, by omega, hs2_lt⟩))⟩
        · refine ⟨.flatH r c 1 3, ?_,
            Or.inr (Or.inl ⟨rfl, rfl, congrArg _ (Fin.ext hs1), congrArg _ (Fin.ext hs2)⟩)⟩
          rintro z ⟨t, ht, rfl⟩
          dsimp only [EdgeGeom.Contains]
          rw [(seg_re_im_grid _ _ t).1, (seg_re_im_grid _ _ t).2]
          simp only [gridPos, hs1, hs2, show (0 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 1 by decide,
            ↓reduceIte, add_zero]
          have hlt : ((c.val * gridB n + 1 : ℕ) : ℝ) < ((c.val * gridB n + 3 : ℕ) : ℝ) := by
            exact_mod_cast (show c.val * gridB n + 1 < c.val * gridB n + 3 by omega)
          have hseg := open_seg_lt hlt ht
          exact ⟨open_seg_const _ t, hseg.1, hseg.2, by omega, by simp⟩
      | vInt _ _ _ => exact False.elim hxy
    | vInt r c s₁ =>
      have hV : 10 ≤ vLen n c.val := vLen_ge_ten (Nat.le_of_lt_succ c.isLt)
      have hVM : vLen n c.val ≤ gridM n := vLen_le_gridM n c.val
      cases y with
      | grid r' c' =>
        rcases hxy with ⟨hr, rfl, hs⟩
        refine ⟨.vert r c (vLen n c.val - 1) (gridB n), ?_,
          Or.inr (Or.inr ⟨by omega, rfl, congrArg _ (Fin.ext (by dsimp only; omega)),
            congrArg (fun k ↦ PlanarGridVert.grid k c) (Fin.ext hr.symm)⟩)⟩
        rintro z ⟨t, ht, rfl⟩
        have hs_eq : s₁.val + 1 = vLen n c.val - 1 := by omega
        have hr_mul : r'.val * gridB n = r.val * gridB n + gridB n := by
          rw [← hr, Nat.add_mul, one_mul]
        dsimp only [EdgeGeom.Contains]
        rw [(seg_re_im_grid _ _ t).1, (seg_re_im_grid _ _ t).2]
        simp only [gridPos, hs_eq, hr_mul]
        have hlt : ((r.val * gridB n + (vLen n c.val - 1) : ℕ) : ℝ) <
            ((r.val * gridB n + gridB n : ℕ) : ℝ) := by
          have : vLen n c.val - 1 < gridB n := by unfold gridB; omega
          exact_mod_cast (show r.val * gridB n + (vLen n c.val - 1) <
            r.val * gridB n + gridB n by omega)
        have hseg := open_seg_lt hlt ht
        exact ⟨open_seg_const _ t, hseg.1, hseg.2, le_rfl, Or.inr ⟨by omega, trivial⟩⟩
      | hInt _ _ _ => exact False.elim hxy
      | vInt r' c' s₂ =>
        rcases hxy with ⟨rfl, rfl, hstep⟩
        have hs2_lt : s₂.val + 1 < vLen n c.val := by have := s₂.isLt; omega
        refine ⟨.vert r c (s₁.val + 1) (s₂.val + 1), ?_,
          Or.inr (Or.inl ⟨by omega, by omega, hs2_lt, s₁, s₂, rfl, rfl, rfl, rfl⟩)⟩
        rintro z ⟨t, ht, rfl⟩
        dsimp only [EdgeGeom.Contains]
        rw [(seg_re_im_grid _ _ t).1, (seg_re_im_grid _ _ t).2]
        simp only [gridPos]
        have hlt : ((r.val * gridB n + (s₁.val + 1) : ℕ) : ℝ) <
            ((r.val * gridB n + (s₂.val + 1) : ℕ) : ℝ) := by
          exact_mod_cast (show r.val * gridB n + (s₁.val + 1) <
            r.val * gridB n + (s₂.val + 1) by omega)
        have hseg := open_seg_lt hlt ht
        exact ⟨open_seg_const _ t, hseg.1, hseg.2, by unfold gridB; omega,
          Or.inl ⟨by omega, hs2_lt⟩⟩
  obtain ⟨g, hg_mem, hg_id⟩ := hclassify h
  refine ⟨g, hg_mem, fun u' v' h' ⟨z, hz, hgz⟩ ↦ ?_⟩
  obtain ⟨g', hg'_mem, hg'_id⟩ := hclassify h'
  have hgg' : g = g' := edgeGeom_unique_of_contains hgz (hg'_mem z hz)
  subst hgg'
  cases g with
  | flatH r c a b =>
    have hHltB : hLen n r.val < gridB n := by have := hLen_le_gridM n r.val; unfold gridB; omega
    rcases hg_id with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨_, _, _, s₁, s₂, rfl, rfl, hs1, hs2⟩ | ⟨_, _, rfl, rfl⟩ <;>
      rcases hg'_id with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ |
        ⟨_, _, _, t₁, t₂, rfl, rfl, ht1, ht2⟩ | ⟨_, _, rfl, rfl⟩ <;>
      first
      | exact ⟨rfl, rfl⟩
      | exact ⟨congrArg _ (Fin.ext (by omega)), congrArg _ (Fin.ext (by omega))⟩
      | omega
  | tent r c ir =>
    cases ir
    · rcases hg_id with ⟨rfl, rfl⟩; rcases hg'_id with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rcases hg_id with ⟨rfl, rfl⟩; rcases hg'_id with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | vert r c a b =>
    have hVltB : vLen n c.val < gridB n := by have := vLen_le_gridM n c.val; unfold gridB; omega
    rcases hg_id with ⟨rfl, rfl, rfl, rfl⟩ | ⟨_, _, _, s₁, s₂, rfl, rfl, hs1, hs2⟩ |
        ⟨_, _, rfl, rfl⟩ <;>
      rcases hg'_id with ⟨_, _, rfl, rfl⟩ | ⟨_, _, _, t₁, t₂, rfl, rfl, ht1, ht2⟩ |
        ⟨_, _, rfl, rfl⟩ <;>
      first
      | exact ⟨rfl, rfl⟩
      | exact ⟨congrArg _ (Fin.ext (by omega)), congrArg _ (Fin.ext (by omega))⟩
      | omega

private lemma edgeGeom_not_gridPos {n : ℕ} (g : EdgeGeom n) (w : PlanarGridVert n) :
    ¬ g.Contains (gridPos n w) := by
  have hB : 12 ≤ gridB n := gridB_pos n
  cases g with
  | flatH r c a b =>
    rintro ⟨him, hlo, hhi, hb, hcases⟩
    cases w with
    | grid r' c' =>
      simp only [gridPos] at hlo hhi
      have h1 : c.val * gridB n + a < c'.val * gridB n := by exact_mod_cast hlo
      have h2 : c'.val * gridB n < c.val * gridB n + b := by exact_mod_cast hhi
      have : c.val < c'.val := by nlinarith
      have : c'.val < c.val + 1 := by nlinarith
      omega
    | hInt r' c' s' =>
      simp only [gridPos] at him hlo hhi
      by_cases hs1 : s'.val = 1
      · simp only [hs1, ↓reduceIte] at him
        exact real_int_ne_add_half (r.val * gridB n) (r'.val * gridB n) him.symm
      · simp only [hs1, ↓reduceIte, add_zero] at him
        have hr_nat : r'.val * gridB n + 0 = r.val * gridB n + 0 := by
          have := Nat.cast_injective him; omega
        have hr : r' = r := Fin.ext (nat_mul_add_inj (by omega) (by omega) hr_nat).1
        subst hr
        have h1 : c.val * gridB n + a < c'.val * gridB n + (s'.val + 1) := by exact_mod_cast hlo
        have h2 : c'.val * gridB n + (s'.val + 1) < c.val * gridB n + b := by exact_mod_cast hhi
        have hs'_lt : s'.val + 1 < hLen n r'.val := by have := s'.isLt; omega
        have hs'_B : s'.val + 1 < gridB n := by
          have := hLen_le_gridM n r'.val; unfold gridB; omega
        have hc1 : c.val ≤ c'.val := by nlinarith
        have hc2 : c'.val ≤ c.val := by nlinarith
        have hc : c.val = c'.val := by omega
        rw [hc] at h1 h2
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega
    | vInt r' c' s' =>
      simp only [gridPos] at hlo hhi
      have h1 : c.val * gridB n + a < c'.val * gridB n := by exact_mod_cast hlo
      have h2 : c'.val * gridB n < c.val * gridB n + b := by exact_mod_cast hhi
      have : c.val < c'.val := by nlinarith
      have : c'.val < c.val + 1 := by nlinarith
      omega
  | tent r c isRight =>
    rintro ⟨hylo, hyhi, _, _⟩
    cases w with
    | grid r' c' =>
      simp only [gridPos] at hylo hyhi
      have h1 : r.val * gridB n < r'.val * gridB n := by exact_mod_cast hylo
      have h2 : r'.val * gridB n < r.val * gridB n + 1 := by
        have : ((r'.val * gridB n : ℕ) : ℝ) < ((r.val * gridB n + 1 : ℕ) : ℝ) := by
          rw [Nat.cast_add, Nat.cast_one]; linarith
        exact_mod_cast this
      omega
    | hInt r' c' s' =>
      simp only [gridPos] at hylo hyhi
      by_cases hs1 : s'.val = 1
      · simp only [hs1, ↓reduceIte] at hylo hyhi
        have h1' : r.val * gridB n < r'.val * gridB n + 1 := by
          have : ((r.val * gridB n : ℕ) : ℝ) < ((r'.val * gridB n + 1 : ℕ) : ℝ) := by
            rw [Nat.cast_add, Nat.cast_one]; linarith
          exact_mod_cast this
        have h2' : r'.val * gridB n < r.val * gridB n := by
          have : ((r'.val * gridB n : ℕ) : ℝ) < ((r.val * gridB n : ℕ) : ℝ) := by linarith
          exact_mod_cast this
        omega
      · simp only [hs1, ↓reduceIte, add_zero] at hylo hyhi
        have h1 : r.val * gridB n < r'.val * gridB n := by exact_mod_cast hylo
        have h2 : r'.val * gridB n < r.val * gridB n + 1 := by
          have : ((r'.val * gridB n : ℕ) : ℝ) < ((r.val * gridB n + 1 : ℕ) : ℝ) := by
            rw [Nat.cast_add, Nat.cast_one]; linarith
          exact_mod_cast this
        omega
    | vInt r' c' s' =>
      simp only [gridPos] at hylo hyhi
      have h1 : r.val * gridB n < r'.val * gridB n + (s'.val + 1) := by exact_mod_cast hylo
      have h2 : r'.val * gridB n + (s'.val + 1) < r.val * gridB n + 1 := by
        have : ((r'.val * gridB n + (s'.val + 1) : ℕ) : ℝ) <
            ((r.val * gridB n + 1 : ℕ) : ℝ) := by
          rw [Nat.cast_add (r.val * gridB n) 1, Nat.cast_one]; linarith
        exact_mod_cast this
      omega
  | vert r c a b =>
    rintro ⟨hre, hlo, hhi, hb, hcases⟩
    cases w with
    | grid r' c' =>
      simp only [gridPos] at hlo hhi
      have h1 : r.val * gridB n + a < r'.val * gridB n := by exact_mod_cast hlo
      have h2 : r'.val * gridB n < r.val * gridB n + b := by exact_mod_cast hhi
      have : r.val < r'.val := by nlinarith
      have : r'.val < r.val + 1 := by nlinarith
      omega
    | hInt r' c' s' =>
      simp only [gridPos] at hre
      have hs'_B : s'.val + 1 < gridB n := by
        have := s'.isLt; have := hLen_le_gridM n r'.val; unfold gridB; omega
      exact real_eq_nat_mul_add_ne (by omega) hs'_B hre.symm
    | vInt r' c' s' =>
      simp only [gridPos] at hre hlo hhi
      have hc_nat : c'.val * gridB n + 0 = c.val * gridB n + 0 := by
        have := Nat.cast_injective hre; omega
      have hc : c' = c := Fin.ext (nat_mul_add_inj (by omega) (by omega) hc_nat).1
      subst hc
      have h1 : r.val * gridB n + a < r'.val * gridB n + (s'.val + 1) := by exact_mod_cast hlo
      have h2 : r'.val * gridB n + (s'.val + 1) < r.val * gridB n + b := by exact_mod_cast hhi
      have hs'_lt : s'.val + 1 < vLen n c'.val := by have := s'.isLt; omega
      have hs'_B : s'.val + 1 < gridB n := by
        have := vLen_le_gridM n c'.val; unfold gridB; omega
      have hr1 : r.val ≤ r'.val := by nlinarith
      have hr2 : r'.val ≤ r.val := by nlinarith
      have hr : r.val = r'.val := by omega
      rw [hr] at h1 h2
      rcases hcases with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

private lemma planarGridGraph_all_isTopologicallyPlanar (n : ℕ) :
    (planarGridGraph (fun _ _ ↦ true) : SimpleGraph (PlanarGridVert n)).IsTopologicallyPlanar := by
  let ν := gridPos n
  have hν : Function.Injective ν := gridPos_injective n
  refine SimpleGraph.IsPlanarDrawing.of_unsymmetrized hν
    (fun u v _ ↦ _root_.Path.segment (ν u) (ν v))
    (fun _ _ hadj ↦ _root_.Path.segment_injective_of_ne (hν.ne hadj.ne)) ?_ ?_
  · intro u v hadj w hw
    rcases hadj with h | h
    · obtain ⟨g, hg, _⟩ := dirAdj_to_edgeGeom h
      exact edgeGeom_not_gridPos g w (hg _ hw)
    · rw [segment_image_Ioo_symm] at hw
      obtain ⟨g, hg, _⟩ := dirAdj_to_edgeGeom h
      exact edgeGeom_not_gridPos g w (hg _ hw)
  · intro u v u' v' hadj hadj' hne
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have horient : ∀ {a b : PlanarGridVert n},
        (planarGridGraph (fun _ _ ↦ true)).Adj a b →
        z ∈ _root_.Path.segment (ν a) (ν b) '' Set.Ioo (0 : unitInterval) 1 →
        ∃ a₀ b₀, s(a, b) = s(a₀, b₀) ∧
          planarGridDirAdj (fun _ _ ↦ true) a₀ b₀ ∧
          z ∈ _root_.Path.segment (ν a₀) (ν b₀) '' Set.Ioo (0 : unitInterval) 1 := by
      intro a b h hz
      rcases h with h1 | h2
      · exact ⟨a, b, rfl, h1, hz⟩
      · exact ⟨b, a, Sym2.eq_swap, h2, (segment_image_Ioo_symm (ν a) (ν b)) ▸ hz⟩
    obtain ⟨a₁, b₁, hs1, hd1, hz1'⟩ := horient hadj hz1
    obtain ⟨a₂, b₂, hs2, hd2, hz2'⟩ := horient hadj' hz2
    obtain ⟨g, hg, huniq⟩ := dirAdj_to_edgeGeom hd1
    have hgz : g.Contains z := hg z hz1'
    obtain ⟨rfl, rfl⟩ := huniq a₂ b₂ hd2 ⟨z, hz2', hgz⟩
    exact hne (hs1.trans hs2.symm)

/-- Every subdivided planar grid graph `planarGridGraph hasShort` is topologically planar. -/
theorem planarGridGraph_isTopologicallyPlanar {n : ℕ} (hasShort : Fin (n + 1) → Fin n → Bool) :
    (planarGridGraph hasShort).IsTopologicallyPlanar :=
  (planarGridGraph_all_isTopologicallyPlanar n).mono
    (planarGridGraph_mono fun _ _ _ ↦ rfl)

end Papers.arxiv_1907_06857
