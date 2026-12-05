module

public import Papers.arxiv_1906_08447.Defs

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
# Spiral Polyiamonds $Spir_k$, Hole Structure, and Proof of Lemma 3.1

This module constructs the inductive sequence of spiral polyiamonds `spirPolyiamond k` ($Spir_k$)
for $k \ge 2$ from Section 3 of Greg Malen and Érika Roldán, *Polyiamonds Attaining Extremal
Topological Properties, Part I* (`arXiv:1906.08447`), and proves its cardinality, isolated-hole,
perimeter, and internal-edge invariants (including Lemma 3.1 `L:howmany`). Connectedness of
`spirPolyiamond k` is proved in `Papers.arxiv_1906_08447.SpiralConnectivity`.

## Main declarations
- `Papers.arxiv_1906_08447.br1`, `Papers.arxiv_1906_08447.br2`,
  `Papers.arxiv_1906_08447.pen`, `Papers.arxiv_1906_08447.spirShell`: the bottom-right and
  penultimate tiles of layer $L_m$ and the outer shell $\mathrm{Hex}_k \setminus \{br1_k, br2_k\}$.
- `Papers.arxiv_1906_08447.spirHoles2`, `Papers.arxiv_1906_08447.spirHoles3`,
  `Papers.arxiv_1906_08447.spirHoles`, `Papers.arxiv_1906_08447.spirStep`,
  `Papers.arxiv_1906_08447.spirPolyiamond`: the isolated hole sets and two-step inductive
  construction of $Spir_k$.
- `Papers.arxiv_1906_08447.card_spirHoles`, `Papers.arxiv_1906_08447.card_spirPolyiamond`,
  `Papers.arxiv_1906_08447.polyiamondNumHoles_spirPolyiamond`,
  `Papers.arxiv_1906_08447.lemma_howmany`: exact tile count $|Spir_k| = n_k$ and hole count
  $h(Spir_k) = h_k$ (Lemma 3.1).
- `Papers.arxiv_1906_08447.filledPolyiamond_spirPolyiamond`,
  `Papers.arxiv_1906_08447.polyiamondOuterPerimeter_spirPolyiamond`,
  `Papers.arxiv_1906_08447.card_eq_one_of_mem_polyiamondHoles_spirPolyiamond`,
  `Papers.arxiv_1906_08447.polyiamondHolePerimeter_spirPolyiamond`,
  `Papers.arxiv_1906_08447.polyiamondInternalEdges_spirPolyiamond`: filled shell, outer and hole
  perimeters, unit-area holes, and internal edge count $n_k - 1$.

## Source correspondence
- `main.tex`: Section ,
  Lemma  (`lemma_howmany`), and the hole/perimeter invariants used in
  Theorem .

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_1906_08447

open Combinatorics.Grid

section SpiralShell

/-- The bottom-right up-triangle of hexagonal layer $L_m$. -/
def br1 (m : ℕ) : TriTile := ⟨-(m : ℤ), -1, true⟩

/-- Definitional unfolding of `br1`. -/
lemma br1_def (m : ℕ) : br1 m = ⟨-(m : ℤ), -1, true⟩ := rfl

/-- The bottom-right down-triangle of hexagonal layer $L_m$. -/
def br2 (m : ℕ) : TriTile := ⟨-(m : ℤ), 0, false⟩

/-- Definitional unfolding of `br2`. -/
lemma br2_def (m : ℕ) : br2 m = ⟨-(m : ℤ), 0, false⟩ := rfl

/-- The penultimate up-triangle from left to right in the bottom row of $L_m$. -/
def pen (m : ℕ) : TriTile := ⟨-(m : ℤ), -2, true⟩

/-- Definitional unfolding of `pen`. -/
lemma pen_def (m : ℕ) : pen m = ⟨-(m : ℤ), -2, true⟩ := rfl

/-- The outer shell $\mathrm{Hex}_k \setminus \{br1_k, br2_k\}$ filled by $Spir_k$ and its
holes. -/
def spirShell (k : ℕ) : Finset TriTile :=
  hexPolyiamond k \ {br1 k, br2 k}

/-- Definitional unfolding of `spirShell`. -/
lemma spirShell_def (k : ℕ) : spirShell k = hexPolyiamond k \ {br1 k, br2 k} := rfl

/-- `br1 m` and `br2 m` are distinct tiles. -/
lemma br1_ne_br2 (m : ℕ) : br1 m ≠ br2 m := by
  simp [br1_def, br2_def]

/-- For $m \ge 1$, `br1 m` belongs to hexagonal layer $L_m$. -/
lemma br1_mem_hexLayer {m : ℕ} (hm : 1 ≤ m) : br1 m ∈ hexLayer m := by
  rw [hexLayer_def, Finset.mem_sdiff, mem_hexPolyiamond, mem_hexPolyiamond, br1_def,
    TriTile.s3_up]
  dsimp
  exact ⟨by omega, by omega⟩

/-- For $m \ge 1$, `br2 m` belongs to hexagonal layer $L_m$. -/
lemma br2_mem_hexLayer {m : ℕ} (hm : 1 ≤ m) : br2 m ∈ hexLayer m := by
  rw [hexLayer_def, Finset.mem_sdiff, mem_hexPolyiamond, mem_hexPolyiamond, br2_def,
    TriTile.s3_down]
  dsimp
  exact ⟨by omega, by omega⟩

/-- For $m \ge 2$, `pen m` belongs to hexagonal layer $L_m$. -/
lemma pen_mem_hexLayer {m : ℕ} (hm : 2 ≤ m) : pen m ∈ hexLayer m := by
  rw [hexLayer_def, Finset.mem_sdiff, mem_hexPolyiamond, mem_hexPolyiamond, pen_def,
    TriTile.s3_up]
  dsimp
  exact ⟨by omega, by omega⟩

/-- For $m \ge 1$, `br1 m` belongs to $\mathrm{Hex}_m$. -/
lemma br1_mem_hexPolyiamond {m : ℕ} (hm : 1 ≤ m) : br1 m ∈ hexPolyiamond m :=
  (Finset.mem_sdiff.mp (hexLayer_def m ▸ br1_mem_hexLayer hm)).1

/-- For $m \ge 1$, `br2 m` belongs to $\mathrm{Hex}_m$. -/
lemma br2_mem_hexPolyiamond {m : ℕ} (hm : 1 ≤ m) : br2 m ∈ hexPolyiamond m :=
  (Finset.mem_sdiff.mp (hexLayer_def m ▸ br2_mem_hexLayer hm)).1

/-- For $m \ge 2$, `pen m` belongs to $\mathrm{Hex}_m$. -/
lemma pen_mem_hexPolyiamond {m : ℕ} (hm : 2 ≤ m) : pen m ∈ hexPolyiamond m :=
  (Finset.mem_sdiff.mp (hexLayer_def m ▸ pen_mem_hexLayer hm)).1

/-- For $k \ge 1$, the outer shell `spirShell k` has $6k^2 - 2$ tiles. -/
theorem card_spirShell {k : ℕ} (hk : 1 ≤ k) : (spirShell k).card = 6 * k ^ 2 - 2 := by
  have hsub : ({br1 k, br2 k} : Finset TriTile) ⊆ hexPolyiamond k :=
    Finset.insert_subset_iff.mpr
      ⟨br1_mem_hexPolyiamond hk, Finset.singleton_subset_iff.mpr (br2_mem_hexPolyiamond hk)⟩
  rw [spirShell_def, Finset.card_sdiff_of_subset hsub, Finset.card_pair (br1_ne_br2 k),
    card_hexPolyiamond]

/-- For $k \ge 1$, removing `br1 k` and `br2 k` leaves the perimeter of $\mathrm{Hex}_k$
unchanged: $p(\mathrm{spirShell}_k) = 6k$. -/
theorem polyiamondPerimeter_spirShell {k : ℕ} (hk : 1 ≤ k) :
    polyiamondPerimeter (spirShell k) = 6 * k := by
  let eOut1 : TriTile × TriTile := (br1 k, ⟨-(k : ℤ) - 1, -1, false⟩)
  let eOut2 : TriTile × TriTile := (br2 k, ⟨-(k : ℤ), 0, true⟩)
  let eIn1 : TriTile × TriTile := (⟨-(k : ℤ), -1, false⟩, br1 k)
  let eIn2 : TriTile × TriTile := (⟨-(k : ℤ) + 1, 0, true⟩, br2 k)
  have heOut_ne : eOut1 ≠ eOut2 := by simp [eOut1, eOut2, br1_def, br2_def]
  have heIn_ne : eIn1 ≠ eIn2 := by simp [eIn1, eIn2, br1_def, br2_def]
  have heOut_disj : Disjoint (polyiamondExposedBoundary (spirShell k)) {eOut1, eOut2} := by
    rw [Finset.disjoint_right]
    intro e he hbd
    have h1 := (Finset.mem_sdiff.mp (spirShell_def k ▸ (mem_polyiamondExposedBoundary.mp hbd).1)).2
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact h1 (Finset.mem_insert_self _ _)
    · rw [Finset.mem_singleton.mp he'] at h1; exact h1 (by simp [eOut2])
  have heIn_disj : Disjoint (polyiamondExposedBoundary (hexPolyiamond k)) {eIn1, eIn2} := by
    rw [Finset.disjoint_right]
    intro e he hbd
    have h2 := (mem_polyiamondExposedBoundary.mp hbd).2.1
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact h2 (br1_mem_hexPolyiamond hk)
    · rw [Finset.mem_singleton.mp he'] at h2; exact h2 (br2_mem_hexPolyiamond hk)
  have hpart : polyiamondExposedBoundary (spirShell k) ∪ {eOut1, eOut2} =
      polyiamondExposedBoundary (hexPolyiamond k) ∪ {eIn1, eIn2} := by
    ext ⟨u, v⟩
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      mem_polyiamondExposedBoundary, spirShell_def, Finset.mem_sdiff, not_and, not_not,
      triTileGraph_adj]
    constructor
    · rintro (⟨⟨huH, huB⟩, hvS, huv⟩ | heq | heq)
      · by_cases hvH : v ∈ hexPolyiamond k
        · have hvB : v = br1 k ∨ v = br2 k := hvS hvH
          have huv' : u ∈ triTileNeighbors v :=
            triTileGraph_adj.mp (triTileGraph_adj.mpr huv).symm
          rcases hvB with rfl | rfl
          · right; left
            rw [br1_def, triTileNeighbors_up] at huv'
            simp only [Finset.mem_insert, Finset.mem_singleton] at huv'
            rcases huv' with rfl | rfl | rfl
            · exfalso; rw [mem_hexPolyiamond] at huH; dsimp at huH; omega
            · exfalso; exact huB (Or.inr (by simp [br2_def]))
            · simp [eIn1, br1_def]
          · right; right
            rw [br2_def, triTileNeighbors_down] at huv'
            simp only [Finset.mem_insert, Finset.mem_singleton] at huv'
            rcases huv' with rfl | rfl | rfl
            · simp [eIn2, br2_def]
            · exfalso; exact huB (Or.inl (by simp [br1_def]))
            · exfalso; rw [mem_hexPolyiamond, TriTile.s3_up] at huH; dsimp at huH; omega
        · left; exact ⟨huH, hvH, huv⟩
      · obtain ⟨rfl, rfl⟩ := by simpa [eOut1] using heq
        exact Or.inl ⟨br1_mem_hexPolyiamond hk, by simp [mem_hexPolyiamond], by simp [br1_def]⟩
      · obtain ⟨rfl, rfl⟩ := by simpa [eOut2] using heq
        exact Or.inl ⟨br2_mem_hexPolyiamond hk, by simp [mem_hexPolyiamond, TriTile.s3_up],
          by simp [br2_def]⟩
    · rintro (⟨huH, hvH, huv⟩ | heq | heq)
      · by_cases huB : u = br1 k ∨ u = br2 k
        · rcases huB with rfl | rfl
          · rw [br1_def, triTileNeighbors_up] at huv
            simp only [Finset.mem_insert, Finset.mem_singleton] at huv
            rcases huv with rfl | rfl | rfl
            · right; left; rfl
            · exfalso; exact hvH (br2_mem_hexPolyiamond hk)
            · exfalso; apply hvH; simp only [mem_hexPolyiamond, TriTile.s3_down]; omega
          · rw [br2_def, triTileNeighbors_down] at huv
            simp only [Finset.mem_insert, Finset.mem_singleton] at huv
            rcases huv with rfl | rfl | rfl
            · exfalso; apply hvH; simp only [mem_hexPolyiamond, TriTile.s3_up]; omega
            · exfalso; exact hvH (br1_mem_hexPolyiamond hk)
            · right; right; rfl
        · left; exact ⟨⟨huH, huB⟩, fun h ↦ absurd h hvH, huv⟩
      · obtain ⟨rfl, rfl⟩ := by simpa [eIn1] using heq
        exact Or.inl ⟨⟨by simp only [mem_hexPolyiamond, TriTile.s3_down]; omega,
          by simp [br1_def, br2_def]⟩, fun _ ↦ Or.inl rfl, by simp [br1_def]⟩
      · obtain ⟨rfl, rfl⟩ := by simpa [eIn2] using heq
        exact Or.inl ⟨⟨by simp only [mem_hexPolyiamond, TriTile.s3_up]; omega,
          by simp [br1_def, br2_def]⟩, fun _ ↦ Or.inr rfl, by simp [br2_def]⟩
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint heOut_disj, Finset.card_union_of_disjoint heIn_disj,
    Finset.card_pair heOut_ne, Finset.card_pair heIn_ne,
    ← polyiamondPerimeter_def, ← polyiamondPerimeter_def,
    polyiamondPerimeter_hexPolyiamond k] at hcard
  omega

/-- The complement graph `polyiamondComplGraph (spirShell k)` is connected for every $k$. -/
theorem spirShell_compl_connected (k : ℕ) :
    (polyiamondComplGraph (spirShell k)).Connected := by
  have hsub : spirShell k ⊆ hexPolyiamond k := Finset.sdiff_subset
  let t0 : TriTile := ⟨(k : ℤ), (k : ℤ), true⟩
  have ht0H : t0 ∉ hexPolyiamond k := notMem_hexPolyiamond_base k
  have ht0S : t0 ∉ spirShell k := fun h ↦ ht0H (hsub h)
  let base : {t : TriTile // t ∉ spirShell k} := ⟨t0, ht0S⟩
  let incl : polyiamondComplGraph (hexPolyiamond k) →g polyiamondComplGraph (spirShell k) :=
    ⟨fun x ↦ ⟨x.1, fun h ↦ x.2 (hsub h)⟩, fun h ↦ h⟩
  have hreach_out : ∀ {x : TriTile} (hxH : x ∉ hexPolyiamond k) (hxS : x ∉ spirShell k),
      (polyiamondComplGraph (spirShell k)).Reachable ⟨x, hxS⟩ base := by
    intro x hxH _
    exact ((hexCompl_connected k) ⟨x, hxH⟩ ⟨t0, ht0H⟩).map incl
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨base, fun ⟨x, hxS⟩ ↦ ?_⟩
  symm
  by_cases hxH : x ∈ hexPolyiamond k
  · have hxB : x = br1 k ∨ x = br2 k := by
      rw [spirShell_def, Finset.mem_sdiff, not_and, not_not] at hxS
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hxS hxH
    rcases hxB with rfl | rfl
    · let w : TriTile := ⟨-(k : ℤ) - 1, -1, false⟩
      have hwH : w ∉ hexPolyiamond k := by simp [w, mem_hexPolyiamond]
      have hwS : w ∉ spirShell k := fun h ↦ hwH (hsub h)
      exact SimpleGraph.Adj.reachable (by simp [w, br1_def] :
        (polyiamondComplGraph (spirShell k)).Adj ⟨br1 k, hxS⟩ ⟨w, hwS⟩) |>.trans
          (hreach_out hwH hwS)
    · let w : TriTile := ⟨-(k : ℤ), 0, true⟩
      have hwH : w ∉ hexPolyiamond k := by simp [w, mem_hexPolyiamond, TriTile.s3_up]
      have hwS : w ∉ spirShell k := fun h ↦ hwH (hsub h)
      exact SimpleGraph.Adj.reachable (by simp [w, br2_def] :
        (polyiamondComplGraph (spirShell k)).Adj ⟨br2 k, hxS⟩ ⟨w, hwS⟩) |>.trans
          (hreach_out hwH hwS)
  · exact hreach_out hxH hxS

end SpiralShell

section SpiralDefinitions

/-- Base hole set $Q_2$ inside $\mathrm{Hex}_1$ for $Spir_2$. -/
def spirHoles2 : Finset TriTile :=
  {⟨0, 0, true⟩, ⟨0, -1, true⟩, ⟨-1, -1, true⟩}

/-- Definitional unfolding of `spirHoles2`. -/
lemma spirHoles2_def :
    spirHoles2 = ({⟨0, 0, true⟩, ⟨0, -1, true⟩, ⟨-1, -1, true⟩} : Finset TriTile) := rfl

/-- Base hole set $Q_3$ inside $\mathrm{Hex}_2$ for $Spir_3$. -/
def spirHoles3 : Finset TriTile :=
  ((hexLayer 2).filter (fun t ↦ t.isUp = true) \ {⟨1, 0, true⟩, ⟨1, 1, true⟩}) ∪
    {⟨0, 0, false⟩, ⟨1, 1, false⟩}

/-- Definitional unfolding of `spirHoles3`. -/
lemma spirHoles3_def :
    spirHoles3 =
      ((hexLayer 2).filter (fun t ↦ t.isUp = true) \ {⟨1, 0, true⟩, ⟨1, 1, true⟩}) ∪
        {⟨0, 0, false⟩, ⟨1, 1, false⟩} := rfl

/-- The set of isolated unit-triangle hole locations enclosed by `spirPolyiamond k`
for $k \ge 2$. -/
def spirHoles : ℕ → Finset TriTile
  | 0 => ∅
  | 1 => ∅
  | 2 => spirHoles2
  | 3 => spirHoles3
  | k + 4 =>
      spirHoles (k + 2) ∪
        ((hexLayer (k + 3)).filter (fun t ↦ t.isUp = true) \ {pen (k + 3)}) ∪
        {pen (k + 2)}

/-- Base value `spirHoles 2 = spirHoles2`. -/
lemma spirHoles_two : spirHoles 2 = spirHoles2 := rfl

/-- Base value `spirHoles 3 = spirHoles3`. -/
lemma spirHoles_three : spirHoles 3 = spirHoles3 := rfl

/-- Two-step inductive recurrence for `spirHoles` when $k \ge 2$. -/
lemma spirHoles_add_two {k : ℕ} (hk : 2 ≤ k) :
    spirHoles (k + 2) =
      spirHoles k ∪ ((hexLayer (k + 1)).filter (fun t ↦ t.isUp = true) \ {pen (k + 1)}) ∪
        {pen k} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- One two-step inductive build operation from Section 3: given $Spir_{k-2}$, add
`br1 (k - 2)` and `br2 (k - 2)`, add all down-triangles of $L_{k-1}$ and all of
$L_k \setminus \{br1_k, br2_k\}$, and shift `pen (k - 2)` to `pen (k - 1)`. -/
def spirStep (k : ℕ) (S_prev : Finset TriTile) : Finset TriTile :=
  insert (pen (k - 1))
    ((S_prev ∪ {br1 (k - 2), br2 (k - 2)} ∪
      (hexLayer (k - 1)).filter (fun t ↦ t.isUp = false) ∪
      (hexLayer k \ {br1 k, br2 k})) \ {pen (k - 2)})

/-- Definitional unfolding of `spirStep`. -/
lemma spirStep_def (k : ℕ) (S_prev : Finset TriTile) :
    spirStep k S_prev =
      insert (pen (k - 1))
        ((S_prev ∪ {br1 (k - 2), br2 (k - 2)} ∪
          (hexLayer (k - 1)).filter (fun t ↦ t.isUp = false) ∪
          (hexLayer k \ {br1 k, br2 k})) \ {pen (k - 2)}) := rfl

/-- The spiral polyiamond $Spir_k$ for $k \ge 2$ from Section 3 (and $\emptyset$ for
$k < 2$). -/
def spirPolyiamond : ℕ → Finset TriTile
  | 0 => ∅
  | 1 => ∅
  | 2 => spirShell 2 \ spirHoles2
  | 3 => spirShell 3 \ spirHoles3
  | k + 4 => spirStep (k + 4) (spirPolyiamond (k + 2))

/-- Base value `spirPolyiamond 2`. -/
lemma spirPolyiamond_two : spirPolyiamond 2 = spirShell 2 \ spirHoles2 := rfl

/-- Base value `spirPolyiamond 3`. -/
lemma spirPolyiamond_three : spirPolyiamond 3 = spirShell 3 \ spirHoles3 := rfl

/-- Two-step inductive recurrence for `spirPolyiamond` when $k \ge 2$. -/
lemma spirPolyiamond_add_two {k : ℕ} (hk : 2 ≤ k) :
    spirPolyiamond (k + 2) = spirStep (k + 2) (spirPolyiamond k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

private lemma mem_hexPolyiamond_succ_of_adj {m : ℕ} {u v : TriTile}
    (hu : u ∈ hexPolyiamond m) (hadj : triTileGraph.Adj u v) : v ∈ hexPolyiamond (m + 1) := by
  rw [mem_hexPolyiamond] at hu ⊢
  rw [triTileGraph_adj_iff_coords] at hadj
  rcases hadj with ⟨_, _, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ |
      ⟨_, _, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ <;> omega

/-- For $k \ge 2$, every hole location in `spirHoles k` lies strictly inside $\mathrm{Hex}_{k-1}$.
-/
lemma spirHoles_subset_hexPred {k : ℕ} (hk : 2 ≤ k) :
    spirHoles k ⊆ hexPolyiamond (k - 1) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases (by omega : k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | hk4
    · rw [spirHoles_two, spirHoles2_def]
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> simp [mem_hexPolyiamond]
    · rw [spirHoles_three, spirHoles3_def]
      intro t ht
      rcases Finset.mem_union.mp ht with h1 | h2
      · have hL := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).1
        exact (Finset.mem_sdiff.mp (hexLayer_def 2 ▸ hL)).1
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with rfl | rfl <;> simp [mem_hexPolyiamond]
    · let p := k - 2
      have hkm : p + 2 = k := by omega
      have hp2 : 2 ≤ p := by omega
      rw [← hkm, spirHoles_add_two hp2]
      intro t ht
      have hih : spirHoles p ⊆ hexPolyiamond (p - 1) := ih p (by omega) hp2
      rcases Finset.mem_union.mp ht with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact hexPolyiamond_mono (by omega) (hih h1)
        · have hL := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).1
          have hP := (Finset.mem_sdiff.mp (hexLayer_def (p + 1) ▸ hL)).1
          exact hexPolyiamond_mono (by omega) hP
      · rw [Finset.mem_singleton.mp h3]
        exact hexPolyiamond_mono (by omega) (pen_mem_hexPolyiamond hp2)

/-- For $k \ge 2$, `spirHoles k` is contained in `spirShell k`. -/
lemma spirHoles_subset_spirShell {k : ℕ} (hk : 2 ≤ k) : spirHoles k ⊆ spirShell k := by
  intro t ht
  have htP := spirHoles_subset_hexPred hk ht
  rw [spirShell_def, Finset.mem_sdiff]
  refine ⟨hexPolyiamond_mono (by omega) htP, fun hb ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl
  · exact (Finset.mem_sdiff.mp (hexLayer_def k ▸ br1_mem_hexLayer (by omega))).2 htP
  · exact (Finset.mem_sdiff.mp (hexLayer_def k ▸ br2_mem_hexLayer (by omega))).2 htP

/-- For $k \ge 2$, `spirPolyiamond k = spirShell k \ spirHoles k`. -/
theorem spirPolyiamond_eq_spirShell_sdiff {k : ℕ} (hk : 2 ≤ k) :
    spirPolyiamond k = spirShell k \ spirHoles k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases (by omega : k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | hk4
    · rfl
    · rfl
    · let p := k - 2
      have hkm : p + 2 = k := by omega
      have hp2 : 2 ≤ p := by omega
      have hp21 : p + 2 - 1 = p + 1 := by omega
      rw [← hkm, spirPolyiamond_add_two hp2, spirStep_def, ih p (by omega) hp2,
        spirHoles_add_two hp2, Nat.add_sub_cancel, hp21]
      have hpenp : pen p ∈ hexLayer p := pen_mem_hexLayer hp2
      have hpenp1 : pen (p + 1) ∈ hexLayer (p + 1) := pen_mem_hexLayer (by omega)
      have hHsub : spirHoles p ⊆ hexPolyiamond (p - 1) := spirHoles_subset_hexPred hp2
      have hbr1p : br1 p ∈ hexLayer p := br1_mem_hexLayer (by omega)
      have hbr2p : br2 p ∈ hexLayer p := br2_mem_hexLayer (by omega)
      have hbr1p2 : br1 (p + 2) ∈ hexLayer (p + 2) := br1_mem_hexLayer (by omega)
      have hbr2p2 : br2 (p + 2) ∈ hexLayer (p + 2) := br2_mem_hexLayer (by omega)
      ext t
      simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
        Finset.mem_singleton, spirShell_def]
      have hpenp1_not_p : pen (p + 1) ∉ hexPolyiamond p :=
        (Finset.mem_sdiff.mp (hexLayer_def (p + 1) ▸ hpenp1)).2
      have hpenp1_in_p2 : pen (p + 1) ∈ hexPolyiamond (p + 2) :=
        hexPolyiamond_mono (by omega) (pen_mem_hexPolyiamond (by omega))
      have hpenp1_ne_br1p2 : pen (p + 1) ≠ br1 (p + 2) := by simp [pen_def, br1_def]
      have hpenp1_ne_br2p2 : pen (p + 1) ≠ br2 (p + 2) := by simp [pen_def, br2_def]
      have hpenp1_ne_penp : pen (p + 1) ≠ pen p := by simp [pen_def]
      have hex_part : ∀ x : TriTile, x ∈ hexPolyiamond (p + 2) ↔
          x ∈ hexPolyiamond p ∨ x ∈ hexLayer (p + 1) ∨ x ∈ hexLayer (p + 2) := by
        intro x
        rw [hexPolyiamond_succ_eq_union (p + 1), hexPolyiamond_succ_eq_union p]
        simp [Finset.mem_union]
      have hdisj_p1 : ∀ x ∈ hexLayer (p + 1), x ∉ hexPolyiamond p :=
        fun x hx ↦ (Finset.mem_sdiff.mp (hexLayer_def (p + 1) ▸ hx)).2
      have hdisj_p2 : ∀ x ∈ hexLayer (p + 2), x ∉ hexPolyiamond (p + 1) :=
        fun x hx ↦ (Finset.mem_sdiff.mp (hexLayer_def (p + 2) ▸ hx)).2
      have hp_sub_p1 : hexPolyiamond p ⊆ hexPolyiamond (p + 1) := hexPolyiamond_mono (by omega)
      have hpred_sub_p : hexPolyiamond (p - 1) ⊆ hexPolyiamond p := hexPolyiamond_mono (by omega)
      constructor
      · rintro (rfl | ⟨hunion, hne_penp⟩)
        · refine ⟨⟨hpenp1_in_p2, ?_⟩, ?_⟩
          · rintro (h | h)
            · exact hpenp1_ne_br1p2 h
            · exact hpenp1_ne_br2p2 h
          · rintro ((h | h) | h)
            · exact hpenp1_not_p (hpred_sub_p (hHsub h))
            · exact h.2 rfl
            · exact hpenp1_ne_penp h
        · rcases hunion with ((hleft | hmid) | hright)
          · have hA : t ∈ hexPolyiamond p ∧ t ∉ spirHoles p := by
              rcases hleft with ⟨⟨htp, _⟩, htH⟩ | htb
              · exact ⟨htp, htH⟩
              · rcases htb with rfl | rfl
                · exact ⟨br1_mem_hexPolyiamond (by omega),
                    fun h ↦ (Finset.mem_sdiff.mp (hexLayer_def p ▸ hbr1p)).2 (hHsub h)⟩
                · exact ⟨br2_mem_hexPolyiamond (by omega),
                    fun h ↦ (Finset.mem_sdiff.mp (hexLayer_def p ▸ hbr2p)).2 (hHsub h)⟩
            rcases hA with ⟨htp, htH⟩
            refine ⟨⟨hexPolyiamond_mono (by omega) htp, fun h ↦ ?_⟩, fun hH ↦ ?_⟩
            · rcases h with rfl | rfl
              · exact hdisj_p2 _ hbr1p2 (hp_sub_p1 htp)
              · exact hdisj_p2 _ hbr2p2 (hp_sub_p1 htp)
            · rcases hH with (h | h) | rfl
              · exact htH h
              · exact hdisj_p1 t h.1.1 htp
              · exact hne_penp rfl
          · have ht1 : t ∈ hexPolyiamond (p + 1) :=
              (Finset.mem_sdiff.mp (hexLayer_def (p + 1) ▸ hmid.1)).1
            refine ⟨⟨hexPolyiamond_mono (by omega) ht1, fun h ↦ ?_⟩, fun hH ↦ ?_⟩
            · rcases h with rfl | rfl
              · exact hdisj_p2 _ hbr1p2 ht1
              · exact hdisj_p2 _ hbr2p2 ht1
            · rcases hH with (h | h) | rfl
              · exact hdisj_p1 t hmid.1 (hpred_sub_p (hHsub h))
              · exact Bool.noConfusion (hmid.2.symm.trans h.1.2)
              · exact hdisj_p1 _ hmid.1 (pen_mem_hexPolyiamond hp2)
          · have ht2 : t ∈ hexPolyiamond (p + 2) :=
              (Finset.mem_sdiff.mp (hexLayer_def (p + 2) ▸ hright.1)).1
            refine ⟨⟨ht2, hright.2⟩, fun hH ↦ ?_⟩
            rcases hH with (h | h) | rfl
            · exact hdisj_p2 t hright.1 (hp_sub_p1 (hpred_sub_p (hHsub h)))
            · exact hdisj_p2 t hright.1 ((Finset.mem_sdiff.mp (hexLayer_def (p + 1) ▸ h.1.1)).1)
            · exact hdisj_p2 _ hright.1 (hp_sub_p1 (pen_mem_hexPolyiamond hp2))
      · rintro ⟨⟨htp2, htb2⟩, htH2⟩
        by_cases hpenp1 : t = pen (p + 1)
        · exact Or.inl hpenp1
        · right
          refine ⟨?_, ?_⟩
          · rcases (hex_part t).mp htp2 with htp | hL1 | hL2
            · left; left
              by_cases hbp : t = br1 p ∨ t = br2 p
              · exact Or.inr hbp
              · exact Or.inl ⟨⟨htp, hbp⟩, fun h ↦ htH2 (Or.inl (Or.inl h))⟩
            · left; right
              refine ⟨hL1, ?_⟩
              cases hup : t.isUp
              · rfl
              · exfalso; exact htH2 (Or.inl (Or.inr ⟨⟨hL1, hup⟩, hpenp1⟩))
            · right; exact ⟨hL2, htb2⟩
          · intro h; subst h; exact htH2 (Or.inr rfl)

/-- For $k \ge 2$, `spirPolyiamond k` and `spirHoles k` are disjoint. -/
lemma disjoint_spirPolyiamond_spirHoles {k : ℕ} (hk : 2 ≤ k) :
    Disjoint (spirPolyiamond k) (spirHoles k) := by
  rw [spirPolyiamond_eq_spirShell_sdiff hk]
  exact Finset.sdiff_disjoint

/-- For $k \ge 2$, `spirPolyiamond k ∪ spirHoles k = spirShell k`. -/
lemma spirPolyiamond_union_spirHoles {k : ℕ} (hk : 2 ≤ k) :
    spirPolyiamond k ∪ spirHoles k = spirShell k := by
  rw [spirPolyiamond_eq_spirShell_sdiff hk]
  exact Finset.sdiff_union_of_subset (spirHoles_subset_spirShell hk)

/-- For $k \ge 2$, `(spirHoles k).card = holeSeq k`. -/
theorem card_spirHoles {k : ℕ} (hk : 2 ≤ k) : (spirHoles k).card = holeSeq k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases (by omega : k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | hk4
    · rw [spirHoles_two, spirHoles2_def, holeSeq_two]
      decide
    · rw [spirHoles_three, spirHoles3_def, holeSeq_three]
      have hdisj : Disjoint ((hexLayer 2).filter (fun t ↦ t.isUp = true) \
          {⟨1, 0, true⟩, ⟨1, 1, true⟩}) {⟨0, 0, false⟩, ⟨1, 1, false⟩} := by
        rw [Finset.disjoint_right]
        intro x hx hxL
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        have hup := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxL).1).2
        rcases hx with rfl | rfl <;> simp at hup
      have hsub : ({⟨1, 0, true⟩, ⟨1, 1, true⟩} : Finset TriTile) ⊆
          (hexLayer 2).filter (fun t ↦ t.isUp = true) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [hexLayer_def, mem_hexPolyiamond]
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hsub,
        card_hexLayer_up (by omega), Finset.card_pair (by simp : (⟨1, 0, true⟩ : TriTile) ≠
          ⟨1, 1, true⟩), Finset.card_pair (by simp : (⟨0, 0, false⟩ : TriTile) ≠ ⟨1, 1, false⟩)]
    · let p := k - 2
      have hkm : p + 2 = k := by omega
      have hp2 : 2 ≤ p := by omega
      rw [← hkm, spirHoles_add_two hp2]
      have hsub1 : spirHoles p ⊆ hexPolyiamond (p - 1) := spirHoles_subset_hexPred hp2
      have hdisj12 : Disjoint (spirHoles p)
          ((hexLayer (p + 1)).filter (fun t ↦ t.isUp = true) \ {pen (p + 1)}) := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        exact (Finset.mem_sdiff.mp (hexLayer_def (p + 1) ▸
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht2).1).1)).2
          (hexPolyiamond_mono (by omega : p - 1 ≤ p) (hsub1 ht1))
      have hdisj123 : Disjoint
          (spirHoles p ∪ ((hexLayer (p + 1)).filter (fun t ↦ t.isUp = true) \ {pen (p + 1)}))
          {pen p} := Finset.disjoint_singleton_right.mpr fun hunion ↦ by
        rcases Finset.mem_union.mp hunion with h1 | h2
        · exact (Finset.mem_sdiff.mp (hexLayer_def p ▸ pen_mem_hexLayer hp2)).2 (hsub1 h1)
        · exact (Finset.mem_sdiff.mp (hexLayer_def (p + 1) ▸
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).1)).2 (pen_mem_hexPolyiamond hp2)
      have hpenp1_mem : pen (p + 1) ∈ (hexLayer (p + 1)).filter (fun t ↦ t.isUp = true) :=
        Finset.mem_filter.mpr ⟨pen_mem_hexLayer (by omega), rfl⟩
      rw [Finset.card_union_of_disjoint hdisj123, Finset.card_union_of_disjoint hdisj12,
        Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hpenp1_mem),
        Finset.card_singleton, Finset.card_singleton, card_hexLayer_up (by omega),
        ih p (by omega) hp2, holeSeq_add_two p]
      omega

/-- For $k \ge 2$, `(spirPolyiamond k).card = tileSeq k`. -/
theorem card_spirPolyiamond {k : ℕ} (hk : 2 ≤ k) : (spirPolyiamond k).card = tileSeq k := by
  have hdisj := disjoint_spirPolyiamond_spirHoles hk
  have hunion := spirPolyiamond_union_spirHoles hk
  have hcardU := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, card_spirShell (by omega), card_spirHoles hk] at hcardU
  have hsum := tileSeq_add_holeSeq (by omega : 1 ≤ k)
  omega

private lemma down_mem_spirPolyiamond_add_two {p : ℕ} (hp2 : 2 ≤ p) {w : TriTile}
    (hw_down : w.isUp = false) (hw_p2 : w ∈ hexPolyiamond (p + 2))
    (hw_not_pred : w ∉ hexPolyiamond (p - 1)) (hw_ne_br2 : w ≠ br2 (p + 2)) :
    w ∈ spirPolyiamond (p + 2) := by
  rw [spirPolyiamond_eq_spirShell_sdiff (by omega : 2 ≤ p + 2), Finset.mem_sdiff,
    spirShell_def, Finset.mem_sdiff, spirHoles_add_two hp2]
  refine ⟨⟨hw_p2, fun hb ↦ ?_⟩, fun hH ↦ ?_⟩
  · rcases Finset.mem_insert.mp hb with rfl | hb'
    · simp [br1_def] at hw_down
    · exact hw_ne_br2 (Finset.mem_singleton.mp hb')
  · rcases Finset.mem_union.mp hH with ha | hb
    · rcases Finset.mem_union.mp ha with hHa | hHb
      · exact hw_not_pred (spirHoles_subset_hexPred hp2 hHa)
      · have hwt := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hHb).1).2
        rw [hw_down] at hwt
        exact Bool.noConfusion hwt
    · rw [Finset.mem_singleton.mp hb, pen_def] at hw_down
      simp at hw_down

/-- For $k \ge 2$, every hole location $q \in \mathrm{spirHoles}_k$ has all three lattice
neighbors inside `spirPolyiamond k`. -/
lemma neighbors_spirHoles_subset {k : ℕ} (hk : 2 ≤ k) {q : TriTile} (hq : q ∈ spirHoles k) :
    triTileNeighbors q ⊆ spirPolyiamond k := by
  induction k using Nat.strong_induction_on generalizing q with
  | ind k ih =>
    rcases (by omega : k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | hk4
    · rw [spirHoles_two, spirHoles2_def] at hq
      intro w hw
      rw [spirPolyiamond_two, Finset.mem_sdiff, spirShell_def, Finset.mem_sdiff, spirHoles2_def]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;>
        (rw [triTileNeighbors_up] at hw
         simp only [Finset.mem_insert, Finset.mem_singleton] at hw
         rcases hw with rfl | rfl | rfl <;>
           simp [mem_hexPolyiamond, br1_def, br2_def])
    · rw [spirHoles_three, spirHoles3_def] at hq
      intro w hw
      rw [spirPolyiamond_three, Finset.mem_sdiff, spirShell_def, Finset.mem_sdiff, spirHoles3_def]
      rcases Finset.mem_union.mp hq with h1 | h2
      · obtain ⟨hL, hnot1⟩ := Finset.mem_sdiff.mp h1
        obtain ⟨hL2, hup⟩ := Finset.mem_filter.mp hL
        have hq2 : q ∈ hexPolyiamond 2 := (Finset.mem_sdiff.mp (hexLayer_def 2 ▸ hL2)).1
        have hq1 : q ∉ hexPolyiamond 1 := (Finset.mem_sdiff.mp (hexLayer_def 2 ▸ hL2)).2
        have hw3 : w ∈ hexPolyiamond 3 :=
          mem_hexPolyiamond_succ_of_adj hq2 (triTileGraph_adj.mpr hw)
        have hw_down : w.isUp = false := by
          simp only [triTileNeighbors_def, hup, ↓reduceIte] at hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> rfl
        have hnb_q : ∀ d : TriTile, w = d → q ∈ triTileNeighbors d := fun d hd ↦
          triTileGraph_adj.mp (triTileGraph_adj.mpr (hd ▸ hw)).symm
        refine ⟨⟨hw3, fun hb ↦ ?_⟩, fun hH ↦ ?_⟩
        · rcases Finset.mem_insert.mp hb with rfl | hb'
          · simp [br1_def] at hw_down
          · have hq_nb := hnb_q (br2 3) (Finset.mem_singleton.mp hb')
            rw [br2_def, triTileNeighbors_down] at hq_nb
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq_nb
            rcases hq_nb with rfl | rfl | rfl <;>
              (rw [mem_hexPolyiamond] at hq2; dsimp at hq2; omega)
        · rcases Finset.mem_union.mp hH with ha | hb
          · exact Bool.noConfusion
              (hw_down.symm.trans (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl
            · have hq_nb := hnb_q ⟨0, 0, false⟩ rfl
              rw [triTileNeighbors_down] at hq_nb
              simp only [Finset.mem_insert, Finset.mem_singleton] at hq_nb
              rcases hq_nb with rfl | rfl | rfl
              · exact hnot1 (Finset.mem_insert_self _ _)
              · exact hq1 (by simp [mem_hexPolyiamond])
              · exact hq1 (by simp [mem_hexPolyiamond])
            · have hq_nb := hnb_q ⟨1, 1, false⟩ rfl
              rw [triTileNeighbors_down] at hq_nb
              simp only [Finset.mem_insert, Finset.mem_singleton] at hq_nb
              rcases hq_nb with rfl | rfl | rfl
              · rw [mem_hexPolyiamond] at hq2; dsimp at hq2; omega
              · exact hnot1 (Finset.mem_insert_self _ _)
              · exact hnot1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with rfl | rfl <;>
          (rw [triTileNeighbors_down] at hw
           simp only [Finset.mem_insert, Finset.mem_singleton] at hw
           rcases hw with rfl | rfl | rfl <;>
             simp [mem_hexPolyiamond, hexLayer_def, br1_def, br2_def])
    · let p := k - 2
      have hkm : p + 2 = k := by omega
      have hp2 : 2 ≤ p := by omega
      rw [← hkm] at hq ⊢
      rw [spirHoles_add_two hp2] at hq
      intro w hw
      rcases Finset.mem_union.mp hq with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · have hw_prev : w ∈ spirPolyiamond p := ih p (by omega) hp2 h1 hw
          rw [spirPolyiamond_eq_spirShell_sdiff hp2, Finset.mem_sdiff, spirShell_def,
            Finset.mem_sdiff] at hw_prev
          have hw_p : w ∈ hexPolyiamond p := hw_prev.1.1
          rw [spirPolyiamond_eq_spirShell_sdiff (by omega : 2 ≤ p + 2), Finset.mem_sdiff,
            spirShell_def, Finset.mem_sdiff, spirHoles_add_two hp2]
          refine ⟨⟨hexPolyiamond_mono (by omega) hw_p, fun hb ↦ ?_⟩, fun hH ↦ ?_⟩
          · rcases Finset.mem_insert.mp hb with rfl | hb'
            · exact (Finset.mem_sdiff.mp (hexLayer_def (p + 2) ▸
                br1_mem_hexLayer (by omega))).2 (hexPolyiamond_mono (by omega : p ≤ p + 1) hw_p)
            · rw [Finset.mem_singleton.mp hb'] at hw_p
              exact (Finset.mem_sdiff.mp (hexLayer_def (p + 2) ▸
                br2_mem_hexLayer (by omega))).2 (hexPolyiamond_mono (by omega : p ≤ p + 1) hw_p)
          · rcases Finset.mem_union.mp hH with ha | hb
            · rcases Finset.mem_union.mp ha with hHa | hHb
              · exact hw_prev.2 hHa
              · have hL := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hHb).1).1
                exact (Finset.mem_sdiff.mp (hexLayer_def (p + 1) ▸ hL)).2 hw_p
            · rw [Finset.mem_singleton.mp hb] at hw
              have hq_nb : q ∈ triTileNeighbors (pen p) :=
                triTileGraph_adj.mp (triTileGraph_adj.mpr hw).symm
              have hq_pred := spirHoles_subset_hexPred hp2 h1
              rw [mem_hexPolyiamond] at hq_pred
              rw [pen_def, triTileNeighbors_up] at hq_nb
              simp only [Finset.mem_insert, Finset.mem_singleton] at hq_nb
              rcases hq_nb with rfl | rfl | rfl <;> (dsimp at hq_pred; omega)
        · have hL := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).1
          have hup := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2
          have hq_p1 : q ∈ hexPolyiamond (p + 1) :=
            (Finset.mem_sdiff.mp (hexLayer_def (p + 1) ▸ hL)).1
          have hq_not_p : q ∉ hexPolyiamond p :=
            (Finset.mem_sdiff.mp (hexLayer_def (p + 1) ▸ hL)).2
          have hw_p2 : w ∈ hexPolyiamond (p + 2) :=
            mem_hexPolyiamond_succ_of_adj hq_p1 (triTileGraph_adj.mpr hw)
          have hw_not_pred : w ∉ hexPolyiamond (p - 1) := by
            intro hm
            have := mem_hexPolyiamond_succ_of_adj hm (triTileGraph_adj.mpr hw).symm
            rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at this
            exact hq_not_p this
          have hw_down : w.isUp = false := by
            simp only [triTileNeighbors_def, hup, ↓reduceIte] at hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl <;> rfl
          have hw_ne_br2 : w ≠ br2 (p + 2) := by
            intro hb
            have hq_nb : q ∈ triTileNeighbors (br2 (p + 2)) :=
              triTileGraph_adj.mp (triTileGraph_adj.mpr (hb ▸ hw)).symm
            rw [br2_def, triTileNeighbors_down] at hq_nb
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq_nb
            rcases hq_nb with rfl | rfl | rfl <;>
              (rw [mem_hexPolyiamond, TriTile.s3_up] at hq_p1; dsimp at hq_p1; omega)
          exact down_mem_spirPolyiamond_add_two hp2 hw_down hw_p2 hw_not_pred hw_ne_br2
      · rw [Finset.mem_singleton.mp h3, pen_def, triTileNeighbors_up] at hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        have hw_p1 : w ∈ hexPolyiamond (p + 1) := by
          rcases hw with rfl | rfl | rfl <;>
            (simp only [mem_hexPolyiamond, TriTile.s3_down]; omega)
        have hw_not_pred : w ∉ hexPolyiamond (p - 1) := by
          rcases hw with rfl | rfl | rfl <;>
            (simp only [mem_hexPolyiamond, TriTile.s3_down]; omega)
        have hw_down : w.isUp = false := by
          rcases hw with rfl | rfl | rfl <;> rfl
        have hw_ne_br2 : w ≠ br2 (p + 2) := fun hb ↦
          (Finset.mem_sdiff.mp (hexLayer_def (p + 2) ▸
            br2_mem_hexLayer (by omega))).2 (hb ▸ hw_p1)
        exact down_mem_spirPolyiamond_add_two hp2 hw_down
          (hexPolyiamond_mono (by omega) hw_p1) hw_not_pred hw_ne_br2

end SpiralDefinitions

section IsolatedHoleProperties

private lemma spirPolyiamond_isolated_holes {k : ℕ} (hk : 2 ≤ k) :
    polyiamondOuterRegion (spirPolyiamond k) = ((spirShell k : Finset TriTile) : Set TriTile)ᶜ ∧
    polyiamondHoleTiles (spirPolyiamond k) = spirHoles k ∧
    polyiamondHoles (spirPolyiamond k) = (spirHoles k).image singleton ∧
    polyiamondNumHoles (spirPolyiamond k) = (spirHoles k).card ∧
    (∀ H ∈ polyiamondHoles (spirPolyiamond k), H.card = 1) ∧
    filledPolyiamond (spirPolyiamond k) = spirShell k ∧
    polyiamondOuterPerimeter (spirPolyiamond k) = polyiamondPerimeter (spirShell k) ∧
    polyiamondHolePerimeter (spirPolyiamond k) = 3 * (spirHoles k).card := by
  have hunion := spirPolyiamond_union_spirHoles hk
  have hconn : (polyiamondComplGraph (spirPolyiamond k ∪ spirHoles k)).Connected := by
    rw [hunion]
    exact spirShell_compl_connected k
  have hres := polyiamondHoles_of_surrounded_isolated (disjoint_spirPolyiamond_spirHoles hk)
    hconn (fun q hq ↦ neighbors_spirHoles_subset hk hq)
  simpa only [hunion] using hres

/-- For $k \ge 2$, `spirPolyiamond k` has exactly `holeSeq k` holes. -/
theorem polyiamondNumHoles_spirPolyiamond {k : ℕ} (hk : 2 ≤ k) :
    polyiamondNumHoles (spirPolyiamond k) = holeSeq k := by
  rw [(spirPolyiamond_isolated_holes hk).2.2.2.1, card_spirHoles hk]

/-- **Lemma 3.1** (`L:howmany`): for every $k \ge 2$, `spirPolyiamond k` has $n_k$ tiles and
$h_k$ holes. -/
theorem lemma_howmany {k : ℕ} (hk : 2 ≤ k) :
    (spirPolyiamond k).card = tileSeq k ∧ polyiamondNumHoles (spirPolyiamond k) = holeSeq k :=
  ⟨card_spirPolyiamond hk, polyiamondNumHoles_spirPolyiamond hk⟩

/-- For $k \ge 2$, filling all holes of `spirPolyiamond k` produces `spirShell k`. -/
theorem filledPolyiamond_spirPolyiamond {k : ℕ} (hk : 2 ≤ k) :
    filledPolyiamond (spirPolyiamond k) = spirShell k :=
  (spirPolyiamond_isolated_holes hk).2.2.2.2.2.1

/-- For $k \ge 2$, the outer perimeter of `spirPolyiamond k` is $6k$. -/
theorem polyiamondOuterPerimeter_spirPolyiamond {k : ℕ} (hk : 2 ≤ k) :
    polyiamondOuterPerimeter (spirPolyiamond k) = 6 * k := by
  rw [(spirPolyiamond_isolated_holes hk).2.2.2.2.2.2.1, polyiamondPerimeter_spirShell (by omega)]

/-- For $k \ge 2$, every hole of `spirPolyiamond k` has area $1$. -/
theorem card_eq_one_of_mem_polyiamondHoles_spirPolyiamond {k : ℕ} (hk : 2 ≤ k)
    {H : Finset TriTile} (hH : H ∈ polyiamondHoles (spirPolyiamond k)) : H.card = 1 :=
  (spirPolyiamond_isolated_holes hk).2.2.2.2.1 H hH

/-- For $k \ge 2$, the hole perimeter of `spirPolyiamond k` is $3 h_k$. -/
theorem polyiamondHolePerimeter_spirPolyiamond {k : ℕ} (hk : 2 ≤ k) :
    polyiamondHolePerimeter (spirPolyiamond k) = 3 * holeSeq k := by
  rw [(spirPolyiamond_isolated_holes hk).2.2.2.2.2.2.2, card_spirHoles hk]

/-- For $k \ge 2$, `spirPolyiamond k` has exactly $n_k - 1$ internal shared edges. -/
theorem polyiamondInternalEdges_spirPolyiamond {k : ℕ} (hk : 2 ≤ k) :
    polyiamondInternalEdges (spirPolyiamond k) = tileSeq k - 1 := by
  have hhand := two_mul_polyiamondInternalEdges_add_polyiamondPerimeter (spirPolyiamond k)
  have hper := polyiamondPerimeter_eq_outer_add_hole (spirPolyiamond k)
  rw [card_spirPolyiamond hk] at hhand
  rw [polyiamondOuterPerimeter_spirPolyiamond hk, polyiamondHolePerimeter_spirPolyiamond hk] at hper
  have h1 := two_mul_tileSeq (by omega : 1 ≤ k)
  have h2 := two_mul_holeSeq k
  have hk1 : 1 ≤ k := by omega
  have hge1 : 4 ≤ 9 * k ^ 2 + 3 * k := by nlinarith
  have hge2 : 1 ≤ tileSeq k := by omega
  zify [hk1, hge1, hge2] at hhand hper h1 h2
  have heq : 4 * (polyiamondInternalEdges (spirPolyiamond k) : ℤ) = 4 * ((tileSeq k : ℤ) - 1) := by
    linarith [show (k : ℤ) * ((k : ℤ) - 1) = (k : ℤ) ^ 2 - (k : ℤ) by ring]
  omega

end IsolatedHoleProperties

end Papers.arxiv_1906_08447
