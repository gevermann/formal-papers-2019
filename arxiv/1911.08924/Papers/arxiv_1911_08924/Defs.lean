module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, Aritra Banik, Sujoy
   Bhore, Martin Nöllenburg, "Geometric Planar Networks on Bichromatic Points",
   arXiv:1911.08924, https://arxiv.org/abs/1911.08924, DOI:
   https://doi.org/10.1016/j.tcs.2021.09.035. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Geometric and Graph Definitions for Bichromatic Planar Networks

This module defines the shared Euclidean and graph-theoretic carriers for our Lean 4 formalization
of *Geometric Planar Networks on Bichromatic Points* (`arXiv:1911.08924`, Sections 1–4):

- `CollinearBichromatic N`: `N` distinct red/blue points embedded on the horizontal line `y = 0`
  in `EuclideanSpace ℝ (Fin 2)` in strictly increasing `x`-order, together with the induced
  complete bipartite graph `bipartiteGraph` and Euclidean edge weights `edgeWeight`.
- `openSemicircle` and `CollinearBichromatic.arcSet`: genuine circular arcs (open semicircles in
  the upper or lower halfplane of `EuclideanSpace ℝ (Fin 2)`) joining collinear points on `y = 0`,
  together with the geometric equivalence characterizing disjointness of same-side open semicircles
  by interval non-interleaving (`arcSet_disjoint_iff_not_interleaves`).
- `chunkId`: monochromatic run numbering along the sorted collinear point set.
- `walkOfChain`: canonical bridge from `List.IsChain` vertex lists to Mathlib
  `SimpleGraph.Walk.IsHamiltonian` proofs.
-/

namespace Papers.arxiv_1911_08924

public section

/-- The two point colors in a bichromatic point set. -/
inductive PointColor : Type
  /-- Red color class. -/
  | red
  /-- Blue color class. -/
  | blue
  deriving DecidableEq, Repr

instance : Fintype PointColor where
  elems := {.red, .blue}
  complete c := by cases c <;> simp

/-- Swap `red` and `blue`. -/
@[expose] def PointColor.flip : PointColor → PointColor
  | .red => .blue
  | .blue => .red

@[simp] theorem PointColor.flip_red : PointColor.red.flip = .blue := rfl

@[simp] theorem PointColor.flip_blue : PointColor.blue.flip = .red := rfl

@[simp] theorem PointColor.flip_flip (c : PointColor) : c.flip.flip = c := by
  cases c <;> rfl

theorem PointColor.flip_ne_self (c : PointColor) : c.flip ≠ c := by
  cases c <;> decide

theorem PointColor.self_ne_flip (c : PointColor) : c ≠ c.flip := by
  cases c <;> decide

theorem PointColor.eq_flip_of_ne {c₁ c₂ : PointColor} (h : c₁ ≠ c₂) : c₁ = c₂.flip := by
  cases c₁ <;> cases c₂ <;> simp_all

theorem PointColor.ne_iff_eq_flip {c₁ c₂ : PointColor} : c₁ ≠ c₂ ↔ c₁ = c₂.flip := by
  cases c₁ <;> cases c₂ <;> simp

theorem PointColor.eq_or_eq_of_ne {c₁ c₂ c₃ : PointColor} (h : c₁ ≠ c₂) :
    c₃ = c₁ ∨ c₃ = c₂ := by
  cases c₁ <;> cases c₂ <;> cases c₃ <;> simp_all

/-- Halfplane side relative to the spine `H : y = 0` for circular-arc drawings. -/
inductive ArcSide : Type
  /-- Upper halfplane `y > 0`. -/
  | above
  /-- Lower halfplane `y < 0`. -/
  | below
  deriving DecidableEq, Repr

/-- Reflect an arc across the spine `y = 0`. -/
@[expose] def ArcSide.flip : ArcSide → ArcSide
  | .above => .below
  | .below => .above

@[simp] theorem ArcSide.flip_above : ArcSide.above.flip = .below := rfl

@[simp] theorem ArcSide.flip_below : ArcSide.below.flip = .above := rfl

@[simp] theorem ArcSide.flip_flip (s : ArcSide) : s.flip.flip = s := by
  cases s <;> rfl

theorem ArcSide.flip_ne_self (s : ArcSide) : s.flip ≠ s := by
  cases s <;> decide

theorem ArcSide.eq_flip_of_ne {s₁ s₂ : ArcSide} (h : s₁ ≠ s₂) : s₁ = s₂.flip := by
  cases s₁ <;> cases s₂ <;> simp_all

/-- A finite configuration of `N` distinct bichromatic points on the line `H : y = 0` in the
Euclidean plane, ordered strictly from left to right by their `x`-coordinates. -/
@[ext]
structure CollinearBichromatic (N : ℕ) where
  /-- Strictly increasing `x`-coordinates of the points along `y = 0`. -/
  coord : Fin N → ℝ
  /-- Strict monotonicity (no collocated points, sorted left-to-right). -/
  coord_strictMono : StrictMono coord
  /-- Bichromatic coloring of the points. -/
  color : Fin N → PointColor

namespace CollinearBichromatic

variable {N : ℕ} (P : CollinearBichromatic N)

/-- Planar embedding of the `i`-th collinear point as `(P.coord i, 0)` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def point (i : Fin N) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![P.coord i, 0]

@[simp] theorem point_zero (i : Fin N) : P.point i 0 = P.coord i := by
  simp [point]

@[simp] theorem point_one (i : Fin N) : P.point i 1 = 0 := by
  simp [point]

theorem point_injective : Function.Injective P.point := by
  intro i j hij
  have h0 : P.point i 0 = P.point j 0 := congrArg (fun p => p 0) hij
  exact P.coord_strictMono.injective h0

/-- The Euclidean distance between two collinear points on `y = 0` equals the absolute
difference of their `x`-coordinates. -/
theorem dist_point (i j : Fin N) : dist (P.point i) (P.point j) = |P.coord i - P.coord j| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [point_zero, point_one, Real.dist_eq, sub_self, abs_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, sq_abs]
  exact Real.sqrt_sq_eq_abs (P.coord i - P.coord j)

theorem dist_point_of_le {i j : Fin N} (hij : i ≤ j) :
    dist (P.point i) (P.point j) = P.coord j - P.coord i := by
  rw [P.dist_point, abs_sub_comm, abs_of_nonneg]
  linarith [P.coord_strictMono.monotone hij]

theorem dist_point_pos_of_ne {i j : Fin N} (hij : i ≠ j) :
    0 < dist (P.point i) (P.point j) :=
  dist_pos.mpr (fun h => hij (P.point_injective h))

/-- The finite set of indices of red points. -/
def redFinset : Finset (Fin N) :=
  Finset.univ.filter fun i => P.color i = .red

/-- The finite set of indices of blue points. -/
def blueFinset : Finset (Fin N) :=
  Finset.univ.filter fun i => P.color i = .blue

theorem mem_redFinset {i : Fin N} : i ∈ P.redFinset ↔ P.color i = .red := by
  simp [redFinset]

theorem mem_blueFinset {i : Fin N} : i ∈ P.blueFinset ↔ P.color i = .blue := by
  simp [blueFinset]

theorem redFinset_eq_filter : P.redFinset = Finset.univ.filter (fun i => P.color i = .red) := by
  ext i; exact P.mem_redFinset.trans (by simp)

theorem blueFinset_eq_filter : P.blueFinset = Finset.univ.filter (fun i => P.color i = .blue) := by
  ext i; exact P.mem_blueFinset.trans (by simp)

theorem disjoint_redFinset_blueFinset : Disjoint P.redFinset P.blueFinset := by
  rw [Finset.disjoint_left]
  intro i hR hB
  rw [P.mem_redFinset] at hR
  rw [P.mem_blueFinset] at hB
  rw [hR] at hB
  exact PointColor.noConfusion hB

theorem redFinset_card_add_blueFinset_card : P.redFinset.card + P.blueFinset.card = N := by
  have hunion : P.redFinset ∪ P.blueFinset = Finset.univ := by
    ext i
    simp only [Finset.mem_union, P.mem_redFinset, P.mem_blueFinset, Finset.mem_univ, iff_true]
    cases P.color i <;> simp
  rw [← Finset.card_union_of_disjoint P.disjoint_redFinset_blueFinset, hunion,
    Finset.card_univ, Fintype.card_fin]

/-- A bichromatic point set is balanced when `|R| = |B|`. -/
def IsBalanced : Prop :=
  P.redFinset.card = P.blueFinset.card

theorem isBalanced_iff : P.IsBalanced ↔ P.redFinset.card = P.blueFinset.card := Iff.rfl

theorem IsBalanced.card_eq (h : P.IsBalanced) : P.redFinset.card = P.blueFinset.card := h

theorem IsBalanced.two_mul_red_eq (h : P.IsBalanced) : 2 * P.redFinset.card = N := by
  have hsum := P.redFinset_card_add_blueFinset_card
  rw [← h.card_eq] at hsum
  omega

theorem IsBalanced.even_card (h : P.IsBalanced) : Even N :=
  ⟨P.redFinset.card, by linarith [h.two_mul_red_eq]⟩

/-- Both color classes are nonempty. -/
def HasBothColors : Prop :=
  P.redFinset.Nonempty ∧ P.blueFinset.Nonempty

theorem hasBothColors_iff :
    P.HasBothColors ↔ P.redFinset.Nonempty ∧ P.blueFinset.Nonempty := Iff.rfl

theorem IsBalanced.hasBothColors (h : P.IsBalanced) (hN : 0 < N) : P.HasBothColors := by
  have hred : 0 < P.redFinset.card := by
    have := h.two_mul_red_eq
    omega
  refine ⟨Finset.card_pos.mp hred, Finset.card_pos.mp ?_⟩
  rw [← h]
  exact hred

/-- The complete bipartite graph `G(R, B, E)` on `Fin N` connecting every red point to every blue
point. -/
def bipartiteGraph : SimpleGraph (Fin N) where
  Adj i j := P.color i ≠ P.color j
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

@[simp] theorem bipartiteGraph_adj (i j : Fin N) :
    P.bipartiteGraph.Adj i j ↔ P.color i ≠ P.color j := by
  simp [bipartiteGraph]

instance instDecidableRelBipartiteGraphAdj : DecidableRel P.bipartiteGraph.Adj :=
  fun i j => by
    rw [bipartiteGraph_adj]
    infer_instance

/-- Euclidean edge weight of an undirected edge `s(i, j)` between collinear points. -/
noncomputable def edgeWeight : Sym2 (Fin N) → ℝ :=
  Sym2.lift ⟨fun i j => dist (P.point i) (P.point j), fun _ _ => dist_comm _ _⟩

@[simp] theorem edgeWeight_mk (i j : Fin N) :
    P.edgeWeight s(i, j) = dist (P.point i) (P.point j) := by
  simp [edgeWeight]

theorem edgeWeight_eq_abs (i j : Fin N) :
    P.edgeWeight s(i, j) = |P.coord i - P.coord j| := by
  rw [P.edgeWeight_mk, P.dist_point]

theorem edgeWeight_of_le {i j : Fin N} (hij : i ≤ j) :
    P.edgeWeight s(i, j) = P.coord j - P.coord i := by
  rw [P.edgeWeight_mk, P.dist_point_of_le hij]

theorem edgeWeight_nonneg (e : Sym2 (Fin N)) : 0 ≤ P.edgeWeight e := by
  induction e using Sym2.ind with
  | _ i j =>
    rw [P.edgeWeight_mk]
    exact dist_nonneg

/-- Total Euclidean weight of a finite simple graph on `Fin N`. -/
noncomputable def graphWeight (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] : ℝ :=
  ∑ e ∈ G.edgeFinset, P.edgeWeight e

theorem graphWeight_eq_of_eq {G₁ G₂ : SimpleGraph (Fin N)}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) :
    P.graphWeight G₁ = P.graphWeight G₂ := by
  subst h
  simp only [graphWeight]
  congr 1
  ext e
  simp

end CollinearBichromatic

/-- Open semicircle in `EuclideanSpace ℝ (Fin 2)` above (`y > 0`) or below (`y < 0`) the line
`y = 0`, whose closure has endpoints `(x, 0)` and `(y, 0)` on `y = 0`. -/
def openSemicircle (x y : ℝ) (s : ArcSide) : Set (EuclideanSpace ℝ (Fin 2)) :=
  { p | (match s with | .above => 0 < p 1 | .below => p 1 < 0) ∧
    (p 0 - (min x y + max x y) / 2) ^ 2 + (p 1) ^ 2 = ((max x y - min x y) / 2) ^ 2 }

theorem openSemicircle_comm (x y : ℝ) (s : ArcSide) :
    openSemicircle x y s = openSemicircle y x s := by
  simp only [openSemicircle, min_comm, max_comm]

theorem openSemicircle_disjoint_of_ne_side {x₁ y₁ x₂ y₂ : ℝ} {s₁ s₂ : ArcSide} (hs : s₁ ≠ s₂) :
    Disjoint (openSemicircle x₁ y₁ s₁) (openSemicircle x₂ y₂ s₂) := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  cases s₁ <;> cases s₂
  · exact hs rfl
  · linarith [hp₁.1, hp₂.1]
  · linarith [hp₁.1, hp₂.1]
  · exact hs rfl

private theorem semicircle_eq_iff (a b t y : ℝ) :
    (t - (a + b) / 2) ^ 2 + y ^ 2 = ((b - a) / 2) ^ 2 ↔ y ^ 2 = (t - a) * (b - t) := by
  constructor <;> intro h <;> linarith

private theorem openSemicircle_mem_interval {a b : ℝ} (hab : a < b) {s : ArcSide}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ openSemicircle a b s) :
    a < p 0 ∧ p 0 < b := by
  have hy2 : 0 < (p 1) ^ 2 := by
    cases s
    · exact sq_pos_of_pos hp.1
    · exact sq_pos_of_neg hp.1
  have hprod : (p 1) ^ 2 = (p 0 - a) * (b - p 0) := by
    have h := hp.2
    rw [min_eq_left hab.le, max_eq_right hab.le] at h
    exact (semicircle_eq_iff a b (p 0) (p 1)).mp h
  have hpos : 0 < (p 0 - a) * (b - p 0) := hprod ▸ hy2
  rcases mul_pos_iff.mp hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨by linarith, by linarith⟩
  · linarith

/-- Geometric characterization of intersecting open semicircles on the same side of `y = 0`:
for distinct intervals `[a, b]` and `[c, d]` with `a < b` and `c < d`, their open semicircles
on the same halfplane side `s` are disjoint if and only if the intervals do not strictly
interleave. -/
theorem openSemicircle_disjoint_iff {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hne : a ≠ c ∨ b ≠ d) (s : ArcSide) :
    Disjoint (openSemicircle a b s) (openSemicircle c d s) ↔
      ¬ ((a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b)) := by
  constructor
  · intro hdisj hinter
    have hmk : ∀ u v w x : ℝ, u < w → w < v → v < x →
        ∃ p, p ∈ openSemicircle u v s ∧ p ∈ openSemicircle w x s := by
      intro u v w x huw hwv hvx
      have hden : 0 < (w + x) - (u + v) := by linarith
      set t : ℝ := (w * x - u * v) / ((w + x) - (u + v))
      have htu : w < t := by
        rw [lt_div_iff₀ hden]
        nlinarith
      have htv : t < v := by
        rw [div_lt_iff₀ hden]
        nlinarith
      have hfpos : 0 < (t - u) * (v - t) := mul_pos (by linarith) (by linarith)
      have hfg : (t - u) * (v - t) = (t - w) * (x - t) := by
        have ht : t * ((w + x) - (u + v)) = w * x - u * v := div_mul_cancel₀ _ hden.ne'
        nlinarith
      set yabs : ℝ := Real.sqrt ((t - u) * (v - t))
      have hyabs_pos : 0 < yabs := Real.sqrt_pos.mpr hfpos
      have hyabs_sq : yabs ^ 2 = (t - u) * (v - t) := Real.sq_sqrt hfpos.le
      let y : ℝ := match s with | .above => yabs | .below => -yabs
      let p : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![t, y]
      have hp0 : p 0 = t := rfl
      have hp1 : p 1 = y := rfl
      have hysq : (p 1) ^ 2 = (t - u) * (v - t) := by
        cases s
        · exact hyabs_sq
        · simpa [p, y] using hyabs_sq
      refine ⟨p, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · cases s
        · exact hyabs_pos
        · exact neg_lt_zero.mpr hyabs_pos
      · rw [min_eq_left (by linarith), max_eq_right (by linarith),
          semicircle_eq_iff, hp0, hysq]
      · cases s
        · exact hyabs_pos
        · exact neg_lt_zero.mpr hyabs_pos
      · rw [min_eq_left (by linarith), max_eq_right (by linarith),
          semicircle_eq_iff, hp0, hysq, hfg]
    rcases hinter with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rcases hmk a b c d h1 h2 h3 with ⟨p, hp1, hp2⟩
      exact Set.disjoint_left.mp hdisj hp1 hp2
    · rcases hmk c d a b h1 h2 h3 with ⟨p, hp2, hp1⟩
      exact Set.disjoint_left.mp hdisj hp1 hp2
  · intro hnot
    rw [Set.disjoint_left]
    intro p hp1 hp2
    obtain ⟨ha, hb⟩ := openSemicircle_mem_interval hab hp1
    obtain ⟨hc, hd⟩ := openSemicircle_mem_interval hcd hp2
    have h1 : (p 1) ^ 2 = (p 0 - a) * (b - p 0) := by
      have h := hp1.2
      rw [min_eq_left hab.le, max_eq_right hab.le] at h
      exact (semicircle_eq_iff a b (p 0) (p 1)).mp h
    have h2 : (p 1) ^ 2 = (p 0 - c) * (d - p 0) := by
      have h := hp2.2
      rw [min_eq_left hcd.le, max_eq_right hcd.le] at h
      exact (semicircle_eq_iff c d (p 0) (p 1)).mp h
    have heq : (p 0 - a) * (b - p 0) = (p 0 - c) * (d - p 0) := h1.symm.trans h2
    -- Analyze the relative order of `a, b, c, d` using `a < p 0 < b` and `c < p 0 < d`.
    rcases lt_trichotomy a c with hac | rfl | hca
    · rcases lt_trichotomy b d with hbd | rfl | hdb
      · exact hnot (Or.inl ⟨hac, by linarith, hbd⟩)
      · nlinarith
      · -- `a < c < p 0 < d < b`, so `(p 0 - a)(b - p 0) > (p 0 - c)(d - p 0)`
        nlinarith
    · rcases lt_trichotomy b d with hbd | rfl | hdb
      · nlinarith
      · exact hne.elim (fun h => h rfl) (fun h => h rfl)
      · nlinarith
    · rcases lt_trichotomy b d with hbd | rfl | hdb
      · -- `c < a < p 0 < b < d`, so `(p 0 - c)(d - p 0) > (p 0 - a)(b - p 0)`
        nlinarith
      · nlinarith
      · exact hnot (Or.inr ⟨hca, by linarith, hdb⟩)

/-- Two pairs of collinear point indices strictly interleave along the sorted order. -/
@[expose] def Interleaves {N : ℕ} (u v w x : Fin N) : Prop :=
  (min u v < min w x ∧ min w x < max u v ∧ max u v < max w x) ∨
  (min w x < min u v ∧ min u v < max w x ∧ max w x < max u v)

instance instDecidableInterleaves {N : ℕ} (u v w x : Fin N) : Decidable (Interleaves u v w x) :=
  inferInstanceAs (Decidable (_ ∨ _))

theorem interleaves_iff {N : ℕ} {u v w x : Fin N} :
    Interleaves u v w x ↔
      (min u v < min w x ∧ min w x < max u v ∧ max u v < max w x) ∨
      (min w x < min u v ∧ min u v < max w x ∧ max w x < max u v) :=
  Iff.rfl

theorem not_interleaves_self {N : ℕ} (u v : Fin N) : ¬ Interleaves u v u v := by
  simp [Interleaves]

theorem interleaves_symm {N : ℕ} {u v w x : Fin N} :
    Interleaves u v w x ↔ Interleaves w x u v := by
  simp only [Interleaves, or_comm]

theorem interleaves_comm_left {N : ℕ} {u v w x : Fin N} :
    Interleaves u v w x ↔ Interleaves v u w x := by
  simp only [Interleaves, min_comm u v, max_comm u v]

theorem interleaves_comm_right {N : ℕ} {u v w x : Fin N} :
    Interleaves u v w x ↔ Interleaves u v x w := by
  simp only [Interleaves, min_comm w x, max_comm w x]

/-- Open semicircular arc in `EuclideanSpace ℝ (Fin 2)` joining `P.point u` and `P.point v`
on halfplane side `s`. -/
def CollinearBichromatic.arcSet {N : ℕ} (P : CollinearBichromatic N)
    (u v : Fin N) (s : ArcSide) : Set (EuclideanSpace ℝ (Fin 2)) :=
  openSemicircle (P.coord u) (P.coord v) s

theorem CollinearBichromatic.arcSet_comm {N : ℕ} (P : CollinearBichromatic N)
    (u v : Fin N) (s : ArcSide) : P.arcSet u v s = P.arcSet v u s :=
  openSemicircle_comm _ _ _

theorem CollinearBichromatic.arcSet_disjoint_of_ne_side {N : ℕ} (P : CollinearBichromatic N)
    {u v w x : Fin N} {s₁ s₂ : ArcSide} (hs : s₁ ≠ s₂) :
    Disjoint (P.arcSet u v s₁) (P.arcSet w x s₂) :=
  openSemicircle_disjoint_of_ne_side hs

/-- Exact geometric-combinatorial bridge: two distinct open semicircular arcs on the same side
of `y = 0` are disjoint in `EuclideanSpace ℝ (Fin 2)` iff their endpoint intervals do not
interleave. -/
theorem CollinearBichromatic.arcSet_disjoint_iff_not_interleaves {N : ℕ}
    (P : CollinearBichromatic N) {u v w x : Fin N} (huv : u ≠ v) (hwx : w ≠ x)
    (hne : s(u, v) ≠ s(w, x)) (s : ArcSide) :
    Disjoint (P.arcSet u v s) (P.arcSet w x s) ↔ ¬ Interleaves u v w x := by
  have h1 : min u v < max u v := lt_of_le_of_ne (min_le_max) (by
    rcases le_total u v with h | h
    · simpa [min_eq_left h, max_eq_right h] using huv
    · simpa [min_eq_right h, max_eq_left h] using huv.symm)
  have h2 : min w x < max w x := lt_of_le_of_ne (min_le_max) (by
    rcases le_total w x with h | h
    · simpa [min_eq_left h, max_eq_right h] using hwx
    · simpa [min_eq_right h, max_eq_left h] using hwx.symm)
  have hmin1 : P.coord (min u v) = min (P.coord u) (P.coord v) :=
    P.coord_strictMono.monotone.map_min
  have hmax1 : P.coord (max u v) = max (P.coord u) (P.coord v) :=
    P.coord_strictMono.monotone.map_max
  have hmin2 : P.coord (min w x) = min (P.coord w) (P.coord x) :=
    P.coord_strictMono.monotone.map_min
  have hmax2 : P.coord (max w x) = max (P.coord w) (P.coord x) :=
    P.coord_strictMono.monotone.map_max
  have harc1 : P.arcSet u v s = openSemicircle (P.coord (min u v)) (P.coord (max u v)) s := by
    simp only [CollinearBichromatic.arcSet, openSemicircle, hmin1, hmax1,
      min_eq_left (min_le_max), max_eq_right (min_le_max)]
  have harc2 : P.arcSet w x s = openSemicircle (P.coord (min w x)) (P.coord (max w x)) s := by
    simp only [CollinearBichromatic.arcSet, openSemicircle, hmin2, hmax2,
      min_eq_left (min_le_max), max_eq_right (min_le_max)]
  have hne_coord : P.coord (min u v) ≠ P.coord (min w x) ∨
      P.coord (max u v) ≠ P.coord (max w x) := by
    by_contra h
    push Not at h
    have hm := P.coord_strictMono.injective h.1
    have hM := P.coord_strictMono.injective h.2
    apply hne
    rcases le_total u v with hle1 | hle1 <;> rcases le_total w x with hle2 | hle2
    · rw [min_eq_left hle1, min_eq_left hle2] at hm
      rw [max_eq_right hle1, max_eq_right hle2] at hM
      rw [hm, hM]
    · rw [min_eq_left hle1, min_eq_right hle2] at hm
      rw [max_eq_right hle1, max_eq_left hle2] at hM
      rw [hm, hM, Sym2.eq_swap]
    · rw [min_eq_right hle1, min_eq_left hle2] at hm
      rw [max_eq_left hle1, max_eq_right hle2] at hM
      rw [hm, hM, Sym2.eq_swap]
    · rw [min_eq_right hle1, min_eq_right hle2] at hm
      rw [max_eq_left hle1, max_eq_left hle2] at hM
      rw [hm, hM]
  rw [harc1, harc2, openSemicircle_disjoint_iff (P.coord_strictMono h1)
    (P.coord_strictMono h2) hne_coord s]
  simp only [Interleaves, P.coord_strictMono.lt_iff_lt]

/-- A circular-arc edge connecting two collinear points on a chosen side of `y = 0`. -/
@[ext]
structure ArcEdge (N : ℕ) where
  /-- First endpoint index. -/
  u : Fin N
  /-- Second endpoint index. -/
  v : Fin N
  /-- Side (`above` or `below`) of the spine `y = 0`. -/
  side : ArcSide
  deriving DecidableEq, Repr

/-- Underlying undirected edge of an `ArcEdge`. -/
@[expose] def ArcEdge.toSym2 {N : ℕ} (e : ArcEdge N) : Sym2 (Fin N) := s(e.u, e.v)

theorem ArcEdge.toSym2_eq {N : ℕ} (e : ArcEdge N) : e.toSym2 = s(e.u, e.v) := rfl

/-- Geometric open semicircular arc of an `ArcEdge` in `EuclideanSpace ℝ (Fin 2)`. -/
def ArcEdge.arcSet {N : ℕ} (e : ArcEdge N) (P : CollinearBichromatic N) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  P.arcSet e.u e.v e.side

/-- An `ArcEdge` is bichromatic if its endpoints have opposite colors. -/
def ArcEdge.IsBichromatic {N : ℕ} (e : ArcEdge N) (P : CollinearBichromatic N) : Prop :=
  P.color e.u ≠ P.color e.v

/-- Reflect an `ArcEdge` across `y = 0`. -/
@[expose] def ArcEdge.flipSide {N : ℕ} (e : ArcEdge N) : ArcEdge N :=
  ⟨e.u, e.v, e.side.flip⟩

@[simp] theorem ArcEdge.flipSide_toSym2 {N : ℕ} (e : ArcEdge N) :
    e.flipSide.toSym2 = e.toSym2 := rfl

@[simp] theorem ArcEdge.flipSide_side {N : ℕ} (e : ArcEdge N) :
    e.flipSide.side = e.side.flip := rfl

/-- A list of circular-arc edges is geometrically non-crossing if every pair of distinct
undirected edges has disjoint open semicircular arcs in `EuclideanSpace ℝ (Fin 2)`. -/
def IsNonCrossingArcList {N : ℕ} (P : CollinearBichromatic N) (es : List (ArcEdge N)) : Prop :=
  ∀ e₁ ∈ es, ∀ e₂ ∈ es, e₁.toSym2 ≠ e₂.toSym2 → Disjoint (e₁.arcSet P) (e₂.arcSet P)

theorem isNonCrossingArcList_nil {N : ℕ} (P : CollinearBichromatic N) :
    IsNonCrossingArcList P [] := by
  intro _ h; cases h

theorem isNonCrossingArcList_iff_not_interleaves {N : ℕ} {P : CollinearBichromatic N}
    {es : List (ArcEdge N)} (hloopless : ∀ e ∈ es, e.u ≠ e.v) :
    IsNonCrossingArcList P es ↔
      ∀ e₁ ∈ es, ∀ e₂ ∈ es, e₁.toSym2 ≠ e₂.toSym2 → e₁.side = e₂.side →
        ¬ Interleaves e₁.u e₁.v e₂.u e₂.v := by
  constructor
  · intro hnc e₁ h₁ e₂ h₂ hne hs
    have hdisj := hnc e₁ h₁ e₂ h₂ hne
    rw [ArcEdge.arcSet, ArcEdge.arcSet, hs] at hdisj
    exact (P.arcSet_disjoint_iff_not_interleaves (hloopless e₁ h₁) (hloopless e₂ h₂) hne
      e₂.side).mp hdisj
  · intro h e₁ h₁ e₂ h₂ hne
    by_cases hs : e₁.side = e₂.side
    · rw [ArcEdge.arcSet, ArcEdge.arcSet, hs]
      exact (P.arcSet_disjoint_iff_not_interleaves (hloopless e₁ h₁) (hloopless e₂ h₂) hne
        e₂.side).mpr (h e₁ h₁ e₂ h₂ hne hs)
    · exact P.arcSet_disjoint_of_ne_side hs

/-- A simple graph on `Fin N` is 1-page non-crossing above `y = 0` if every pair of distinct edges
has disjoint open upper semicircular arcs in `EuclideanSpace ℝ (Fin 2)`. -/
def IsOnePageNonCrossing {N : ℕ} (P : CollinearBichromatic N) (G : SimpleGraph (Fin N)) : Prop :=
  ∀ ⦃u v w x : Fin N⦄, G.Adj u v → G.Adj w x → s(u, v) ≠ s(w, x) →
    Disjoint (P.arcSet u v .above) (P.arcSet w x .above)

theorem isOnePageNonCrossing_iff_not_interleaves {N : ℕ} {P : CollinearBichromatic N}
    {G : SimpleGraph (Fin N)} :
    IsOnePageNonCrossing P G ↔
      ∀ ⦃u v w x : Fin N⦄, G.Adj u v → G.Adj w x → ¬ Interleaves u v w x := by
  constructor
  · intro h u v w x huv hwx hinter
    have hne : s(u, v) ≠ s(w, x) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [Interleaves] at hinter
      · simp [Interleaves, min_comm, max_comm] at hinter
    exact (P.arcSet_disjoint_iff_not_interleaves huv.ne hwx.ne hne .above).mp
      (h huv hwx hne) hinter
  · intro h u v w x huv hwx hne
    exact (P.arcSet_disjoint_iff_not_interleaves huv.ne hwx.ne hne .above).mpr (h huv hwx)

theorem isOnePageNonCrossing_iff_ordered {N : ℕ} {P : CollinearBichromatic N}
    {G : SimpleGraph (Fin N)} :
    IsOnePageNonCrossing P G ↔
      ∀ ⦃u v w x : Fin N⦄, G.Adj u v → G.Adj w x → u < w → w < v → v < x → False := by
  rw [isOnePageNonCrossing_iff_not_interleaves]
  constructor
  · intro h u v w x huv hwx huw hwv hvx
    apply h huv hwx
    left
    have h1 : u < v := lt_trans huw hwv
    have h2 : w < x := lt_trans hwv hvx
    simp [min_eq_left h1.le, max_eq_right h1.le, min_eq_left h2.le, max_eq_right h2.le,
      huw, hwv, hvx]
  · intro h u v w x huv hwx hinter
    have hadj_mm : ∀ {a b : Fin N}, G.Adj a b → G.Adj (min a b) (max a b) := by
      intro a b hab
      rcases le_total a b with hle | hle
      · simpa [min_eq_left hle, max_eq_right hle] using hab
      · simpa [min_eq_right hle, max_eq_left hle] using hab.symm
    rcases hinter with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact h (hadj_mm huv) (hadj_mm hwx) h1 h2 h3
    · exact h (hadj_mm hwx) (hadj_mm huv) h1 h2 h3

/-- Simple graph generated by a list of `ArcEdge`s (forgetting halfplane sides). -/
def graphOfArcList {N : ℕ} (es : List (ArcEdge N)) : SimpleGraph (Fin N) where
  Adj u v := u ≠ v ∧ ∃ e ∈ es, e.toSym2 = s(u, v)
  symm := ⟨fun _ _ => by
    rintro ⟨hne, e, he, hsym⟩
    exact ⟨hne.symm, e, he, hsym.trans Sym2.eq_swap⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Recursive helper defining monochromatic chunk indices along `0, ..., N - 1`. -/
def chunkIdAux {N : ℕ} (P : CollinearBichromatic N) : (k : ℕ) → k < N → ℕ
  | 0, _ => 0
  | k + 1, hk =>
      chunkIdAux P k (Nat.lt_of_succ_lt hk) +
        if P.color ⟨k, Nat.lt_of_succ_lt hk⟩ = P.color ⟨k + 1, hk⟩ then 0 else 1

/-- Index of the alternating monochromatic chunk `P_i` (0-indexed from left to right) containing
vertex `i`. -/
def CollinearBichromatic.chunkId {N : ℕ} (P : CollinearBichromatic N) (i : Fin N) : ℕ :=
  chunkIdAux P i.val i.isLt

theorem CollinearBichromatic.chunkId_zero {N : ℕ} (P : CollinearBichromatic N) (h : 0 < N) :
    P.chunkId ⟨0, h⟩ = 0 := by
  simp [CollinearBichromatic.chunkId, chunkIdAux]

theorem CollinearBichromatic.chunkId_succ {N : ℕ} (P : CollinearBichromatic N) {k : ℕ}
    (hk : k + 1 < N) :
    P.chunkId ⟨k + 1, hk⟩ = P.chunkId ⟨k, Nat.lt_of_succ_lt hk⟩ +
      if P.color ⟨k, Nat.lt_of_succ_lt hk⟩ = P.color ⟨k + 1, hk⟩ then 0 else 1 := by
  simp [CollinearBichromatic.chunkId, chunkIdAux]

theorem CollinearBichromatic.chunkId_mono {N : ℕ} (P : CollinearBichromatic N) :
    Monotone P.chunkId := by
  intro i j hij
  rcases i with ⟨a, ha⟩
  rcases j with ⟨b, hb⟩
  change a ≤ b at hij
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hij
    subst ha0
    exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hab : a ≤ b := Nat.lt_succ_iff.mp hlt
      calc
        P.chunkId ⟨a, ha⟩ ≤ P.chunkId ⟨b, Nat.lt_of_succ_lt hb⟩ := ih (Nat.lt_of_succ_lt hb) hab
        _ ≤ P.chunkId ⟨b + 1, hb⟩ := by
          rw [P.chunkId_succ hb]
          exact Nat.le_add_right _ _

theorem CollinearBichromatic.chunkId_mod_two {N : ℕ} (P : CollinearBichromatic N)
    (hN : 0 < N) (i : Fin N) :
    P.chunkId i % 2 = 0 ↔ P.color i = P.color ⟨0, hN⟩ := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => simp [CollinearBichromatic.chunkId, chunkIdAux]
  | succ k ih =>
    have hk' := Nat.lt_of_succ_lt hk
    rw [P.chunkId_succ hk]
    have hprev := ih hk'
    by_cases hc : P.color ⟨k, hk'⟩ = P.color ⟨k + 1, hk⟩
    · simp only [hc, ↓reduceIte, add_zero]
      rw [← hc]
      exact hprev
    · simp only [hc, ↓reduceIte]
      have hflip : P.color ⟨k + 1, hk⟩ = (P.color ⟨k, hk'⟩).flip :=
        PointColor.eq_flip_of_ne (Ne.symm hc)
      rw [hflip]
      cases hck : P.color ⟨k, hk'⟩ <;> cases hc0 : P.color ⟨0, hN⟩ <;>
        simp_all <;> omega

theorem CollinearBichromatic.color_eq_iff_chunkId_mod_two {N : ℕ} (P : CollinearBichromatic N)
    (i j : Fin N) : P.color i = P.color j ↔ P.chunkId i % 2 = P.chunkId j % 2 := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hi := P.chunkId_mod_two hN i
  have hj := P.chunkId_mod_two hN j
  have hmod : ∀ m : ℕ, m % 2 = 0 ∨ m % 2 = 1 := fun m => by omega
  rcases hmod (P.chunkId i) with hi0 | hi1 <;> rcases hmod (P.chunkId j) with hj0 | hj1
  · have hci := hi.mp hi0
    have hcj := hj.mp hj0
    simp [hi0, hj0, hci, hcj]
  · have hci := hi.mp hi0
    have hcj : P.color j ≠ P.color ⟨0, hN⟩ := fun h => by have := hj.mpr h; omega
    simp [hi0, hj1, hci, Ne.symm hcj]
  · have hci : P.color i ≠ P.color ⟨0, hN⟩ := fun h => by have := hi.mpr h; omega
    have hcj := hj.mp hj0
    simp [hi1, hj0, hcj, hci]
  · have hci : P.color i = (P.color ⟨0, hN⟩).flip :=
      PointColor.eq_flip_of_ne (fun h => by have := hi.mpr h; omega)
    have hcj : P.color j = (P.color ⟨0, hN⟩).flip :=
      PointColor.eq_flip_of_ne (fun h => by have := hj.mpr h; omega)
    simp [hi1, hj1, hci, hcj]

theorem CollinearBichromatic.color_eq_of_chunkId_eq {N : ℕ} (P : CollinearBichromatic N)
    {i j : Fin N} (h : P.chunkId i = P.chunkId j) : P.color i = P.color j :=
  (P.color_eq_iff_chunkId_mod_two i j).mpr (by rw [h])

theorem CollinearBichromatic.chunkId_le_of_le {N : ℕ} (P : CollinearBichromatic N)
    {i j : Fin N} (h : i ≤ j) : P.chunkId i ≤ P.chunkId j :=
  P.chunkId_mono h

/-- Build a `SimpleGraph.Walk` from a nonempty chain of adjacent vertices. -/
def walkOfChain {V : Type*} {G : SimpleGraph V} :
    (l : List V) → (hl : l ≠ []) → l.IsChain G.Adj → G.Walk (l.head hl) (l.getLast hl)
  | [_], _, _ => SimpleGraph.Walk.nil
  | _ :: b :: rest, _, hchain =>
      SimpleGraph.Walk.cons (List.isChain_cons_cons.mp hchain).1
        (walkOfChain (b :: rest) (List.cons_ne_nil _ _) (List.isChain_cons_cons.mp hchain).2)

theorem walkOfChain_support {V : Type*} {G : SimpleGraph V} :
    ∀ (l : List V) (hl : l ≠ []) (hchain : l.IsChain G.Adj),
      (walkOfChain l hl hchain).support = l
  | [_], _, _ => by simp [walkOfChain]
  | a :: b :: rest, _, hchain => by
      simp only [walkOfChain]
      exact congrArg (a :: ·) (walkOfChain_support (b :: rest) _ _)

theorem walkOfChain_isHamiltonian {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (l : List V) (hl : l ≠ []) (hchain : l.IsChain G.Adj)
    (hnodup : l.Nodup) (hcov : ∀ v : V, v ∈ l) :
    (walkOfChain l hl hchain).IsHamiltonian := by
  rw [SimpleGraph.Walk.isHamiltonian_iff_isPath_and_forall_mem_support]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def, walkOfChain_support]
    exact hnodup
  · intro v
    rw [walkOfChain_support]
    exact hcov v

end

end Papers.arxiv_1911_08924
