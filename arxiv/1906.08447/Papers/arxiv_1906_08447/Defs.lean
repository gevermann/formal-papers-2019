module

public import PaperLib.Combinatorics.Grid.Polyiamond
public import PaperLib.Combinatorics.Grid.PolyiamondHoles
public import PaperLib.Combinatorics.Grid.PolyiamondHararyHarborth

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Malen, Érika Roldán, "Polyiamonds
   Attaining Extremal Topological Properties, Part II", arXiv:1906.08447,
   https://arxiv.org/abs/1906.08447. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Extremal Polyiamond Sequences and Upper-Bound Function

This module defines the extremal sequences $f_\triangle(n)$ (Definition 1.1) and $g_\triangle(h)$
(Definition 1.2), the benchmark sequences $h_k = 3\binom{k}{2}$ and
$n_k = \frac{1}{2}(9k^2 + 3k - 4)$ (Equation (3)), and the topological isoperimetric upper-bound
function $M(n, h) = (3n - 2b_{\min}(n) - p_{\min}(n+h))/3$ (Equation (10)) from Greg Malen and
Érika Roldán, *Polyiamonds Attaining Extremal Topological Properties, Part I* (`arXiv:1906.08447`).

## Main declarations
- `Papers.arxiv_1906_08447.maxHoles`: $f_\triangle(n) = \max_{A \in \mathcal{T}_n} h(A)$,
  with `isGreatest_maxHoles` showing attainment for all $n \ge 1$.
- `Papers.arxiv_1906_08447.minTiles`: $g_\triangle(h) = \min_{h(A) = h} |A|$,
  with `exists_polyiamond_numHoles` and `isLeast_minTiles` showing attainment for all $h$.
- `Papers.arxiv_1906_08447.holeSeq`, `Papers.arxiv_1906_08447.tileSeq`: the benchmark
  sequences $h_k$ and $n_k$ and their exact recurrence and sum identities.
- `Papers.arxiv_1906_08447.minInternalEdges`, `Papers.arxiv_1906_08447.upperBoundM`:
  $b_{\min}(n) = n - 1$ and $M(n, h) = (n + 2 - p_{\min}(n + h))/3$.
-/

@[expose] public section

namespace Papers.arxiv_1906_08447

open Combinatorics.Grid

section ExtremalSequences

/-- **Definition 1.1** (`def:f`): for $n \ge 1$, the maximum number of holes $f_\triangle(n)$
that a polyiamond with $n$ tiles can enclose. -/
noncomputable def maxHoles (n : ℕ) : ℕ :=
  sSup (polyiamondNumHoles '' {A : Finset TriTile | IsNiamond n A})

/-- Definitional unfolding of `maxHoles`. -/
lemma maxHoles_def (n : ℕ) :
    maxHoles n = sSup (polyiamondNumHoles '' {A : Finset TriTile | IsNiamond n A}) := rfl

/-- Every polyiamond $A$ satisfies $3\,h(A) \le p_h(A)$. -/
lemma three_mul_polyiamondNumHoles_le_holePerimeter (A : Finset TriTile) :
    3 * polyiamondNumHoles A ≤ polyiamondHolePerimeter A := by
  rw [polyiamondHolePerimeter_eq_sum, polyiamondNumHoles_def]
  calc 3 * (polyiamondHoles A).card
      = ∑ _H ∈ polyiamondHoles A, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ H ∈ polyiamondHoles A, polyiamondPerimeter H := by
        refine Finset.sum_le_sum fun H hH ↦ ?_
        exact three_le_polyiamondPerimeter (isPolyiamond_of_mem_polyiamondHoles hH).nonempty

/-- Every tile configuration $A$ satisfies $h(A) \le |A|$. -/
lemma polyiamondNumHoles_le_card (A : Finset TriTile) : polyiamondNumHoles A ≤ A.card := by
  have h1 := three_mul_polyiamondNumHoles_le_holePerimeter A
  have h2 := polyiamondPerimeter_eq_outer_add_hole A
  have h3 := two_mul_polyiamondInternalEdges_add_polyiamondPerimeter A
  omega

/-- For $n \ge 1$, `maxHoles n` is attained as the greatest hole count among all $n$-iamonds. -/
theorem isGreatest_maxHoles {n : ℕ} (hn : 1 ≤ n) :
    IsGreatest (polyiamondNumHoles '' {A : Finset TriTile | IsNiamond n A}) (maxHoles n) := by
  have hne : (polyiamondNumHoles '' {A : Finset TriTile | IsNiamond n A}).Nonempty :=
    ⟨polyiamondNumHoles (rowPolyiamond n), rowPolyiamond n, isNiamond_rowPolyiamond hn, rfl⟩
  have hbdd : BddAbove (polyiamondNumHoles '' {A : Finset TriTile | IsNiamond n A}) := by
    refine ⟨n, ?_⟩
    rintro _ ⟨A, hA, rfl⟩
    rw [← hA.card_eq]
    exact polyiamondNumHoles_le_card A
  exact Nat.sSup_mem hne hbdd |> fun hmem ↦ ⟨hmem, fun x hx ↦ le_csSup hbdd hx⟩

/-- **Definition 1.2**: for $h \ge 1$, the minimum number of tiles $g_\triangle(h)$ needed to
construct a polyiamond with $h$ holes. -/
noncomputable def minTiles (h : ℕ) : ℕ :=
  sInf (Finset.card '' {A : Finset TriTile | IsPolyiamond A ∧ polyiamondNumHoles A = h})

/-- Definitional unfolding of `minTiles`. -/
lemma minTiles_def (h : ℕ) :
    minTiles h =
      sInf (Finset.card '' {A : Finset TriTile | IsPolyiamond A ∧ polyiamondNumHoles A = h}) := rfl

/-- Witness set of $h$ isolated up-triangle holes inside $\mathrm{Hex}_{2h+1}$. -/
private def rowHoleSet (h : ℕ) : Finset TriTile :=
  (Finset.range h).image fun (i : ℕ) ↦ ⟨0, 2 * (i : ℤ), true⟩

/-- A polyiamond with exactly $h$ holes, obtained by removing $h$ spaced up-triangles from
$\mathrm{Hex}_{2h+1}$. -/
private def rowHoledPolyiamond (h : ℕ) : Finset TriTile :=
  hexPolyiamond (2 * h + 1) \ rowHoleSet h

private lemma rowHoleSet_subset_hex (h : ℕ) :
    rowHoleSet h ⊆ hexPolyiamond (2 * h + 1) := by
  intro t ht
  simp only [rowHoleSet, Finset.mem_image, Finset.mem_range] at ht
  rcases ht with ⟨i, hi, rfl⟩
  simp only [mem_hexPolyiamond, TriTile.s3_up]
  omega

private lemma card_rowHoleSet (h : ℕ) : (rowHoleSet h).card = h := by
  rw [rowHoleSet, Finset.card_image_of_injective]
  · exact Finset.card_range h
  · intro i j hij
    simp only [TriTile.mk.injEq] at hij
    omega

private lemma neighbors_rowHoleSet_subset (h : ℕ) {q : TriTile} (hq : q ∈ rowHoleSet h) :
    triTileNeighbors q ⊆ rowHoledPolyiamond h := by
  simp only [rowHoleSet, Finset.mem_image, Finset.mem_range] at hq
  rcases hq with ⟨i, hi, rfl⟩
  intro w hw
  rw [rowHoledPolyiamond, Finset.mem_sdiff]
  simp only [triTileNeighbors_up, Finset.mem_insert, Finset.mem_singleton] at hw
  refine ⟨?_, ?_⟩
  · rcases hw with rfl | rfl | rfl <;>
      (simp only [mem_hexPolyiamond, TriTile.s3_down]; omega)
  · simp only [rowHoleSet, Finset.mem_image, Finset.mem_range, not_exists, not_and]
    intro j _ heq
    rcases hw with rfl | rfl | rfl <;> simp at heq

private lemma isPolyiamond_rowHoledPolyiamond (h : ℕ) :
    IsPolyiamond (rowHoledPolyiamond h) := by
  have hR : 1 ≤ 2 * h + 1 := by omega
  have hhex := isPolyiamond_hexPolyiamond hR
  have hbase : (⟨-1, -1, false⟩ : TriTile) ∈ rowHoledPolyiamond h := by
    rw [rowHoledPolyiamond, Finset.mem_sdiff]
    refine ⟨by simp only [mem_hexPolyiamond, TriTile.s3_down]; omega, ?_⟩
    simp [rowHoleSet]
  have : Nonempty {t // t ∈ rowHoledPolyiamond h} := ⟨⟨⟨-1, -1, false⟩, hbase⟩⟩
  -- Any two neighbors of a removed hole ⟨0, 2*i, true⟩ are connected inside rowHoledPolyiamond h
  -- by walking along odd s2 or s1 = -1.
  have hdetour : ∀ (q : TriTile) (hq : q ∈ rowHoleSet h) (u v : TriTile)
      (hu : u ∈ triTileNeighbors q) (hv : v ∈ triTileNeighbors q),
      (polyiamondGraph (rowHoledPolyiamond h)).Reachable
        ⟨u, neighbors_rowHoleSet_subset h hq hu⟩
        ⟨v, neighbors_rowHoleSet_subset h hq hv⟩ := by
    intro q hq u v hu hv
    simp only [rowHoleSet, Finset.mem_image, Finset.mem_range] at hq
    rcases hq with ⟨i, hi, rfl⟩
    -- All 3 neighbors of ⟨0, 2*i, true⟩ are n1 = ⟨-1, 2*i, false⟩, n2 = ⟨0, 2*i + 1, false⟩,
    -- n3 = ⟨0, 2*i, false⟩. Connect n3 → n1 and n1 → n2 via intermediate tiles in P.
    have memP : ∀ t : TriTile, t ∈ hexPolyiamond (2 * h + 1) → t ∉ rowHoleSet h →
        t ∈ rowHoledPolyiamond h := fun _ h1 h2 ↦ Finset.mem_sdiff.mpr ⟨h1, h2⟩
    have not_in_Q_odd : ∀ (k : ℤ), (⟨0, 2 * k - 1, true⟩ : TriTile) ∉ rowHoleSet h := by
      intro k hk; simp only [rowHoleSet, Finset.mem_image, Finset.mem_range] at hk
      rcases hk with ⟨j, _, heq⟩; simp only [TriTile.mk.injEq] at heq; omega
    have not_in_Q_odd' : ∀ (k : ℤ), (⟨0, 2 * k + 1, true⟩ : TriTile) ∉ rowHoleSet h := by
      intro k hk; simp only [rowHoleSet, Finset.mem_image, Finset.mem_range] at hk
      rcases hk with ⟨j, _, heq⟩; simp only [TriTile.mk.injEq] at heq; omega
    have not_in_Q_neg1 : ∀ (k : ℤ) (b : Bool), (⟨-1, k, b⟩ : TriTile) ∉ rowHoleSet h := by
      intro k b hk; simp only [rowHoleSet, Finset.mem_image, Finset.mem_range] at hk
      rcases hk with ⟨j, _, heq⟩; simp only [TriTile.mk.injEq] at heq; omega
    let n1 : TriTile := ⟨-1, 2 * (i : ℤ), false⟩
    let n2 : TriTile := ⟨0, 2 * (i : ℤ) + 1, false⟩
    let n3 : TriTile := ⟨0, 2 * (i : ℤ), false⟩
    have hn1 : n1 ∈ rowHoledPolyiamond h :=
      memP n1 (by simp only [n1, mem_hexPolyiamond, TriTile.s3_down]; omega) (not_in_Q_neg1 _ _)
    have hn2 : n2 ∈ rowHoledPolyiamond h :=
      memP n2 (by simp only [n2, mem_hexPolyiamond, TriTile.s3_down]; omega)
        (by simp [n2, rowHoleSet])
    have hn3 : n3 ∈ rowHoledPolyiamond h :=
      memP n3 (by simp only [n3, mem_hexPolyiamond, TriTile.s3_down]; omega)
        (by simp [n3, rowHoleSet])
    -- Path n3 → n1: n3 ~ ⟨0, 2i-1, true⟩ ~ ⟨-1, 2i-1, false⟩ ~ ⟨-1, 2i-1, true⟩ ~ n1
    let a1 : TriTile := ⟨0, 2 * (i : ℤ) - 1, true⟩
    let a2 : TriTile := ⟨-1, 2 * (i : ℤ) - 1, false⟩
    let a3 : TriTile := ⟨-1, 2 * (i : ℤ) - 1, true⟩
    have ha1 : a1 ∈ rowHoledPolyiamond h :=
      memP a1 (by simp only [a1, mem_hexPolyiamond, TriTile.s3_up]; omega) (not_in_Q_odd _)
    have ha2 : a2 ∈ rowHoledPolyiamond h :=
      memP a2 (by simp only [a2, mem_hexPolyiamond, TriTile.s3_down]; omega) (not_in_Q_neg1 _ _)
    have ha3 : a3 ∈ rowHoledPolyiamond h :=
      memP a3 (by simp only [a3, mem_hexPolyiamond, TriTile.s3_up]; omega) (not_in_Q_neg1 _ _)
    have r31 : (polyiamondGraph (rowHoledPolyiamond h)).Reachable ⟨n3, hn3⟩ ⟨n1, hn1⟩ := by
      have e1 : (polyiamondGraph (rowHoledPolyiamond h)).Adj ⟨n3, hn3⟩ ⟨a1, ha1⟩ := by
        simp [n3, a1]
      have e2 : (polyiamondGraph (rowHoledPolyiamond h)).Adj ⟨a1, ha1⟩ ⟨a2, ha2⟩ := by
        simp [a1, a2]
      have e3 : (polyiamondGraph (rowHoledPolyiamond h)).Adj ⟨a2, ha2⟩ ⟨a3, ha3⟩ := by
        simp [a2, a3]
      have e4 : (polyiamondGraph (rowHoledPolyiamond h)).Adj ⟨a3, ha3⟩ ⟨n1, hn1⟩ := by
        simp [a3, n1]
      exact ((e1.reachable.trans e2.reachable).trans e3.reachable).trans e4.reachable
    -- Path n1 → n2: n1 ~ ⟨-1, 2i, true⟩ ~ ⟨-1, 2i+1, false⟩ ~ ⟨0, 2i+1, true⟩ ~ n2
    let b1 : TriTile := ⟨-1, 2 * (i : ℤ), true⟩
    let b2 : TriTile := ⟨-1, 2 * (i : ℤ) + 1, false⟩
    let b3 : TriTile := ⟨0, 2 * (i : ℤ) + 1, true⟩
    have hb1 : b1 ∈ rowHoledPolyiamond h :=
      memP b1 (by simp only [b1, mem_hexPolyiamond, TriTile.s3_up]; omega) (not_in_Q_neg1 _ _)
    have hb2 : b2 ∈ rowHoledPolyiamond h :=
      memP b2 (by simp only [b2, mem_hexPolyiamond, TriTile.s3_down]; omega) (not_in_Q_neg1 _ _)
    have hb3 : b3 ∈ rowHoledPolyiamond h :=
      memP b3 (by simp only [b3, mem_hexPolyiamond, TriTile.s3_up]; omega) (not_in_Q_odd' _)
    have r12 : (polyiamondGraph (rowHoledPolyiamond h)).Reachable ⟨n1, hn1⟩ ⟨n2, hn2⟩ := by
      have e1 : (polyiamondGraph (rowHoledPolyiamond h)).Adj ⟨n1, hn1⟩ ⟨b1, hb1⟩ := by
        simp [n1, b1]
      have e2 : (polyiamondGraph (rowHoledPolyiamond h)).Adj ⟨b1, hb1⟩ ⟨b2, hb2⟩ := by
        simp [b1, b2]
      have e3 : (polyiamondGraph (rowHoledPolyiamond h)).Adj ⟨b2, hb2⟩ ⟨b3, hb3⟩ := by
        simp [b2, b3]
      have e4 : (polyiamondGraph (rowHoledPolyiamond h)).Adj ⟨b3, hb3⟩ ⟨n2, hn2⟩ := by
        simp [b3, n2]
      exact ((e1.reachable.trans e2.reachable).trans e3.reachable).trans e4.reachable
    have reach_n1 : ∀ w (hw : w ∈ triTileNeighbors ⟨0, 2 * (i : ℤ), true⟩),
        (polyiamondGraph (rowHoledPolyiamond h)).Reachable
          ⟨w, neighbors_rowHoleSet_subset h (by
            simp only [rowHoleSet, Finset.mem_image, Finset.mem_range]
            exact ⟨i, hi, rfl⟩) hw⟩ ⟨n1, hn1⟩ := by
      intro w hw
      simp only [triTileNeighbors_up, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact SimpleGraph.Reachable.refl _
      · exact r12.symm
      · exact r31
    exact (reach_n1 u hu).trans (reach_n1 v hv).symm
  -- Lift any walk in Hex_{2h+1} whose endpoints lie in rowHoledPolyiamond h by detouring around Q.
  refine ⟨fun u v ↦ ?_⟩
  have huH : u.1 ∈ hexPolyiamond (2 * h + 1) := (Finset.mem_sdiff.mp u.2).1
  have hvH : v.1 ∈ hexPolyiamond (2 * h + 1) := (Finset.mem_sdiff.mp v.2).1
  obtain ⟨w⟩ := hhex.preconnected ⟨u.1, huH⟩ ⟨v.1, hvH⟩
  suffices hwalk : ∀ (L : ℕ) {a b : hexPolyiamond (2 * h + 1)}
      (p : (polyiamondGraph (hexPolyiamond (2 * h + 1))).Walk a b),
      p.length ≤ L →
      ∀ (ha : a.1 ∈ rowHoledPolyiamond h) (hb : b.1 ∈ rowHoledPolyiamond h),
      (polyiamondGraph (rowHoledPolyiamond h)).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ from
    hwalk w.length w le_rfl u.2 v.2
  intro L
  induction L with
  | zero =>
    intro a b p hp ha hb
    cases p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons _ _ => simp at hp
  | succ n ih =>
    intro a b p hp ha hb
    cases p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons _ y _ hxy p₁ =>
      by_cases hy : y.1 ∈ rowHoledPolyiamond h
      · have hlen : p₁.length ≤ n := by simp at hp; omega
        have he : (polyiamondGraph (rowHoledPolyiamond h)).Adj ⟨a.1, ha⟩ ⟨y.1, hy⟩ := hxy
        exact he.reachable.trans (ih p₁ hlen hy hb)
      · have hyQ : y.1 ∈ rowHoleSet h := by
          have hyH := y.2
          rw [rowHoledPolyiamond, Finset.mem_sdiff] at hy
          tauto
        cases p₁ with
        | nil => exact absurd hb hy
        | @cons _ w' _ hyw p₂ =>
          have hwP : w'.1 ∈ rowHoledPolyiamond h := neighbors_rowHoleSet_subset h hyQ hyw
          have hlen : p₂.length ≤ n := by simp at hp; omega
          have hdet := hdetour y.1 hyQ a.1 w'.1 hxy.symm hyw
          exact hdet.trans (ih p₂ hlen hwP hb)

/-- For every $h \in \mathbb{N}$, there exists a polyiamond with exactly $h$ holes. -/
theorem exists_polyiamond_numHoles (h : ℕ) :
    ∃ A : Finset TriTile, IsPolyiamond A ∧ polyiamondNumHoles A = h := by
  refine ⟨rowHoledPolyiamond h, isPolyiamond_rowHoledPolyiamond h, ?_⟩
  have hdisj : Disjoint (rowHoledPolyiamond h) (rowHoleSet h) := Finset.sdiff_disjoint
  have hunion : rowHoledPolyiamond h ∪ rowHoleSet h = hexPolyiamond (2 * h + 1) :=
    Finset.sdiff_union_of_subset (rowHoleSet_subset_hex h)
  have hconn : (polyiamondComplGraph (rowHoledPolyiamond h ∪ rowHoleSet h)).Connected := by
    rw [hunion]; exact hexCompl_connected (2 * h + 1)
  have hiso := polyiamondHoles_of_surrounded_isolated hdisj hconn
    (fun q hq ↦ neighbors_rowHoleSet_subset h hq)
  rw [hiso.2.2.2.1, card_rowHoleSet]

/-- For every $h \in \mathbb{N}$, `minTiles h` is attained as the least tile count among all
polyiamonds with $h$ holes. -/
theorem isLeast_minTiles (h : ℕ) :
    IsLeast (Finset.card '' {A : Finset TriTile | IsPolyiamond A ∧ polyiamondNumHoles A = h})
      (minTiles h) := by
  obtain ⟨A, hA, hh⟩ := exists_polyiamond_numHoles h
  have hne :
      (Finset.card '' {A : Finset TriTile | IsPolyiamond A ∧ polyiamondNumHoles A = h}).Nonempty :=
    ⟨A.card, A, ⟨hA, hh⟩, rfl⟩
  exact ⟨Nat.sInf_mem hne, fun _ hx ↦ Nat.sInf_le hx⟩

end ExtremalSequences

section BenchmarkSequences

/-- The benchmark hole-count sequence $h_k = 3\binom{k}{2} = \frac{3}{2}k^2 - \frac{3}{2}k$
(Equation (3)). -/
def holeSeq (k : ℕ) : ℕ :=
  3 * k.choose 2

/-- Definitional unfolding of `holeSeq`. -/
lemma holeSeq_def (k : ℕ) : holeSeq k = 3 * k.choose 2 := rfl

/-- Exact doubled formula for `holeSeq`: $2 h_k = 3 k (k - 1)$. -/
lemma two_mul_holeSeq (k : ℕ) : 2 * holeSeq k = 3 * (k * (k - 1)) := by
  rw [holeSeq_def, Nat.choose_two_right]
  have heven : 2 ∣ k * (k - 1) := Nat.even_mul_pred_self k |>.two_dvd
  obtain ⟨m, hm⟩ := heven
  rw [hm]
  omega

/-- Concrete values of `holeSeq`. -/
@[simp] lemma holeSeq_two : holeSeq 2 = 3 := by decide
@[simp] lemma holeSeq_three : holeSeq 3 = 9 := by decide

/-- The benchmark tile-count sequence $n_k = \frac{1}{2}(9k^2 + 3k - 4)$ (Equation (3)). -/
def tileSeq (k : ℕ) : ℕ :=
  (9 * k ^ 2 + 3 * k - 4) / 2

/-- Definitional unfolding of `tileSeq`. -/
lemma tileSeq_def (k : ℕ) : tileSeq k = (9 * k ^ 2 + 3 * k - 4) / 2 := rfl

/-- Exact doubled formula for `tileSeq`: $2 n_k = 9k^2 + 3k - 4$ for $k \ge 1$. -/
lemma two_mul_tileSeq {k : ℕ} (hk : 1 ≤ k) : 2 * tileSeq k = 9 * k ^ 2 + 3 * k - 4 := by
  rw [tileSeq_def]
  have hge : 4 ≤ 9 * k ^ 2 + 3 * k := by nlinarith
  have hdvd : 2 ∣ 9 * k ^ 2 + 3 * k - 4 := by
    have h1 : Even (k ^ 2 + k) := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨2 * m ^ 2 + m, by ring⟩
      · exact ⟨2 * m ^ 2 + 3 * m + 1, by ring⟩
    obtain ⟨t, ht⟩ := h1
    refine ⟨4 * k ^ 2 + t + k - 2, ?_⟩
    have h2 : 9 * k ^ 2 + 3 * k = 2 * (4 * k ^ 2 + t + k) := by omega
    omega
  exact Nat.mul_div_cancel' hdvd

/-- Concrete values of `tileSeq`. -/
@[simp] lemma tileSeq_two : tileSeq 2 = 19 := by decide
@[simp] lemma tileSeq_three : tileSeq 3 = 43 := by decide

/-- Equation (12) / Section 2.2: $n_k + h_k = 6k^2 - 2$ for $k \ge 1$. -/
theorem tileSeq_add_holeSeq {k : ℕ} (hk : 1 ≤ k) : tileSeq k + holeSeq k = 6 * k ^ 2 - 2 := by
  have h1 := two_mul_tileSeq hk
  have h2 := two_mul_holeSeq k
  rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
  simp only [Nat.add_sub_cancel] at h2
  have hge1 : 4 ≤ 9 * (m + 1) ^ 2 + 3 * (m + 1) := by nlinarith
  have hge2 : 2 ≤ 6 * (m + 1) ^ 2 := by nlinarith
  have h3 : 2 * (tileSeq (m + 1) + holeSeq (m + 1)) = 2 * (6 * (m + 1) ^ 2 - 2) := by
    zify [hge1, hge2] at h1 h2 ⊢
    linarith
  omega

/-- Equation (13): $h_{k+1} - h_k = 3k$. -/
theorem holeSeq_succ_sub (k : ℕ) : holeSeq (k + 1) - holeSeq k = 3 * k := by
  have h1 := two_mul_holeSeq (k + 1)
  have h2 := two_mul_holeSeq k
  simp only [Nat.add_sub_cancel] at h1
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [holeSeq]
  · rcases Nat.exists_eq_add_of_le' (Nat.one_le_iff_ne_zero.mpr hk0) with ⟨m, rfl⟩
    simp only [Nat.add_sub_cancel] at h2
    have hmul : 2 * holeSeq (m + 1 + 1) = 2 * holeSeq (m + 1) + 2 * (3 * (m + 1)) := by
      rw [h1, h2]; ring
    omega

/-- Equation (14): $n_{k+1} - n_k = 9k + 6$ for $k \ge 1$. -/
theorem tileSeq_succ_sub {k : ℕ} (hk : 1 ≤ k) : tileSeq (k + 1) - tileSeq k = 9 * k + 6 := by
  have h1 := two_mul_tileSeq (show 1 ≤ k + 1 by omega)
  have h2 := two_mul_tileSeq hk
  have hge1 : 4 ≤ 9 * (k + 1) ^ 2 + 3 * (k + 1) := by nlinarith
  have hge2 : 4 ≤ 9 * k ^ 2 + 3 * k := by nlinarith
  have hmul : 2 * tileSeq (k + 1) = 2 * tileSeq k + 2 * (9 * k + 6) := by
    zify [hge1, hge2] at h1 h2 ⊢
    linarith
  omega

/-- Two-step hole recurrence used in the proof of Lemma 3.1:
$h_k = h_{k-2} + 6k - 9$ for $k \ge 2$. -/
theorem holeSeq_add_two (k : ℕ) : holeSeq (k + 2) = holeSeq k + 6 * (k + 2) - 9 := by
  have h1 := holeSeq_succ_sub k
  have h2 := holeSeq_succ_sub (k + 1)
  have hmono1 : holeSeq k ≤ holeSeq (k + 1) := by
    rw [holeSeq_def, holeSeq_def]
    exact Nat.mul_le_mul_left 3 (Nat.choose_le_choose 2 (Nat.le_succ k))
  have hmono2 : holeSeq (k + 1) ≤ holeSeq (k + 2) := by
    rw [holeSeq_def, holeSeq_def]
    exact Nat.mul_le_mul_left 3 (Nat.choose_le_choose 2 (Nat.le_succ (k + 1)))
  rw [show k + 1 + 1 = k + 2 by omega] at h2
  omega

end BenchmarkSequences

section UpperBoundFunction

/-- The minimum number of internal edges $b_{\min}(n)$ over all $n$-iamonds. -/
noncomputable def minInternalEdges (n : ℕ) : ℕ :=
  sInf (polyiamondInternalEdges '' {A : Finset TriTile | IsNiamond n A})

/-- Definitional unfolding of `minInternalEdges`. -/
lemma minInternalEdges_def (n : ℕ) :
    minInternalEdges n =
      sInf (polyiamondInternalEdges '' {A : Finset TriTile | IsNiamond n A}) := rfl

/-- For every $n \ge 1$, $b_{\min}(n) = n - 1$ (Section 2). -/
@[simp] theorem minInternalEdges_eq {n : ℕ} (hn : 1 ≤ n) : minInternalEdges n = n - 1 :=
  sInf_polyiamondInternalEdges_isNiamond hn

/-- Equation (10): the topological isoperimetric upper-bound function
$M(n, h) = \frac{3n - 2b_{\min}(n) - p_{\min}(n + h)}{3}$. -/
noncomputable def upperBoundM (n h : ℕ) : ℚ :=
  (3 * (n : ℚ) - 2 * (minInternalEdges n : ℚ) - (polyiamondMinPerimeter (n + h) : ℚ)) / 3

/-- Definitional unfolding of `upperBoundM`. -/
lemma upperBoundM_def (n h : ℕ) :
    upperBoundM n h =
      (3 * (n : ℚ) - 2 * (minInternalEdges n : ℚ) - (polyiamondMinPerimeter (n + h) : ℚ)) / 3 :=
  rfl

/-- Equation (10) simplified form: for $n \ge 1$,
$M(n, h) = \frac{n + 2 - p_{\min}(n + h)}{3}$. -/
theorem upperBoundM_eq {n : ℕ} (hn : 1 ≤ n) (h : ℕ) :
    upperBoundM n h = ((n : ℚ) + 2 - (polyiamondMinPerimeter (n + h) : ℚ)) / 3 := by
  rw [upperBoundM_def, minInternalEdges_eq hn, Nat.cast_sub hn, Nat.cast_one]
  ring

end UpperBoundFunction

end Papers.arxiv_1906_08447
