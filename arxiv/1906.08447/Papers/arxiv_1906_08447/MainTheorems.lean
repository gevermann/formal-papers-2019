module

public import Papers.arxiv_1906_08447.Isoperimetric
public import Papers.arxiv_1906_08447.SpiralConnectivity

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
# Main Theorems: Extremal Hole Counts and Spiral Polyiamond Structure

This module proves the two main theorems of Greg Malen and Érika Roldán,
*Polyiamonds Attaining Extremal Topological Properties, Part I* (`arXiv:1906.08447`):

- **Theorem 1.1** (`theorem_minTiles_holeSeq`, `Ttremebundoexactly`):
  For every integer $k > 1$, $g_\triangle(h_k) = n_k$, attained by `spirPolyiamond k`.
- **Theorem 1.2** (`theorem_structure`, `T:structure`):
  For every integer $k > 1$, the dual graph of `spirPolyiamond k` is a tree, its outer perimeter
  equals the minimum perimeter $p_{\min}(|Spir_k| + h(Spir_k))$ (coinciding with the perimeter of
  the filled polyiamond `filledPolyiamond (spirPolyiamond k)`), and every hole in
  `spirPolyiamond k` has area $1$.
- Concrete non-vacuity checks (`nonvacuity_k2`, `nonvacuity_k3`) verifying all structural and
  extremal conclusions on the explicit polyiamonds `spirPolyiamond 2` ($19$ tiles, $3$ holes) and
  `spirPolyiamond 3` ($43$ tiles, $9$ holes).
-/

@[expose] public section

namespace Papers.arxiv_1906_08447

open Combinatorics.Grid

section MainTheorems

/-- **Theorem 1.1** (`Ttremebundoexactly`): for every integer $k > 1$,
$g_\triangle(h_k) = n_k$, where $h_k = 3\binom{k}{2}$ and $n_k = \frac{1}{2}(9k^2 + 3k - 4)$. -/
theorem theorem_minTiles_holeSeq {k : ℕ} (hk : 1 < k) :
    minTiles (holeSeq k) = tileSeq k := by
  have hk2 : 2 ≤ k := hk
  have hn2 : 2 ≤ tileSeq k := by
    have h1 := two_mul_tileSeq (by omega : 1 ≤ k)
    have hge : 36 ≤ 9 * k ^ 2 := by nlinarith
    omega
  exact minTiles_eq_of_upperBoundM_eq_and_pred_lt hn2
    ⟨spirPolyiamond k, isNiamond_spirPolyiamond hk2, polyiamondNumHoles_spirPolyiamond hk2⟩
    (upperBoundM_tileSeq_holeSeq (by omega))
    (upperBoundM_tileSeq_sub_one_lt hk2)

/-- Equivalent form of **Theorem 1.1** stated directly in terms of `spirPolyiamond k`:
for every $k > 1$, $g_\triangle(h(Spir_k)) = |Spir_k|$. -/
theorem minTiles_numHoles_spirPolyiamond {k : ℕ} (hk : 1 < k) :
    minTiles (polyiamondNumHoles (spirPolyiamond k)) = (spirPolyiamond k).card := by
  have hk2 : 2 ≤ k := hk
  rw [polyiamondNumHoles_spirPolyiamond hk2, card_spirPolyiamond hk2]
  exact theorem_minTiles_holeSeq hk

/-- The filled polyiamond of `spirPolyiamond k` is a polyiamond with
$|Spir_k| + h(Spir_k) = 6k^2 - 2$ tiles attaining minimum perimeter $p_{\min}(|Spir_k| + h(Spir_k))$
for all $k > 1$. -/
theorem filledPolyiamond_spirPolyiamond_isMinPerimeter {k : ℕ} (hk : 1 < k) :
    IsNiamond ((spirPolyiamond k).card + polyiamondNumHoles (spirPolyiamond k))
        (filledPolyiamond (spirPolyiamond k)) ∧
      polyiamondPerimeter (filledPolyiamond (spirPolyiamond k)) =
        polyiamondMinPerimeter
          ((spirPolyiamond k).card + polyiamondNumHoles (spirPolyiamond k)) := by
  have hk2 : 2 ≤ k := hk
  have hk1 : 1 ≤ k := by omega
  have hsum :
      (spirPolyiamond k).card + polyiamondNumHoles (spirPolyiamond k) = 6 * k ^ 2 - 2 := by
    rw [card_spirPolyiamond hk2, polyiamondNumHoles_spirPolyiamond hk2]
    exact tileSeq_add_holeSeq hk1
  have hfill := filledPolyiamond_spirPolyiamond hk2
  refine ⟨⟨isPolyiamond_filledPolyiamond (isPolyiamond_spirPolyiamond hk2), ?_⟩, ?_⟩
  · rw [hfill, card_spirShell hk1, hsum]
  · rw [hfill, polyiamondPerimeter_spirShell hk1, hsum,
      polyiamondMinPerimeter_six_mul_sq_sub_two hk1]

/-- **Theorem 1.2** (`T:structure`): for every $k > 1$,
1. the dual graph of `spirPolyiamond k` is a tree,
2. the outer perimeter of `spirPolyiamond k` equals the perimeter of its filled shape
   `filledPolyiamond (spirPolyiamond k)` and attains the minimum perimeter
   $p_{\min}(|Spir_k| + h(Spir_k))$, and
3. every hole in `spirPolyiamond k` has area $1$. -/
theorem theorem_structure {k : ℕ} (hk : 1 < k) :
    (polyiamondGraph (spirPolyiamond k)).IsTree ∧
      polyiamondOuterPerimeter (spirPolyiamond k) =
        polyiamondMinPerimeter
          ((spirPolyiamond k).card + polyiamondNumHoles (spirPolyiamond k)) ∧
      (∀ H ∈ polyiamondHoles (spirPolyiamond k), H.card = 1) := by
  have hk2 : 2 ≤ k := hk
  refine ⟨isTree_polyiamondGraph_spirPolyiamond hk2, ?_,
    fun H hH ↦ card_eq_one_of_mem_polyiamondHoles_spirPolyiamond hk2 hH⟩
  rw [polyiamondOuterPerimeter_eq_filled]
  exact (filledPolyiamond_spirPolyiamond_isMinPerimeter hk).2

/-- Concrete verification of Theorems 1.1 and 1.2 at $k = 2$: `spirPolyiamond 2` is a
19-iamond with 3 unit-area holes, tree dual graph, outer perimeter $12 = p_{\min}(22)$,
and $g_\triangle(3) = 19$. -/
theorem nonvacuity_k2 :
    IsNiamond 19 (spirPolyiamond 2) ∧
      polyiamondNumHoles (spirPolyiamond 2) = 3 ∧
      minTiles 3 = 19 ∧
      (polyiamondGraph (spirPolyiamond 2)).IsTree ∧
      polyiamondOuterPerimeter (spirPolyiamond 2) = 12 ∧
      polyiamondMinPerimeter 22 = 12 ∧
      (∀ H ∈ polyiamondHoles (spirPolyiamond 2), H.card = 1) := by
  have h1 := theorem_minTiles_holeSeq (k := 2) (by decide)
  have h2 := theorem_structure (k := 2) (by decide)
  have hni := isNiamond_spirPolyiamond (k := 2) (by decide)
  have hnum := polyiamondNumHoles_spirPolyiamond (k := 2) (by decide)
  have hout := polyiamondOuterPerimeter_spirPolyiamond (k := 2) (by decide)
  have hp22 : polyiamondMinPerimeter 22 = 12 := by
    simpa using polyiamondMinPerimeter_six_mul_sq_sub_two (k := 2) (by decide)
  simp only [tileSeq_two, holeSeq_two] at h1 hni hnum
  exact ⟨hni, hnum, h1, h2.1, hout, hp22, h2.2.2⟩

/-- Concrete verification of Theorems 1.1 and 1.2 at $k = 3$: `spirPolyiamond 3` is a
43-iamond with 9 unit-area holes, tree dual graph, outer perimeter $18 = p_{\min}(52)$,
and $g_\triangle(9) = 43$. -/
theorem nonvacuity_k3 :
    IsNiamond 43 (spirPolyiamond 3) ∧
      polyiamondNumHoles (spirPolyiamond 3) = 9 ∧
      minTiles 9 = 43 ∧
      (polyiamondGraph (spirPolyiamond 3)).IsTree ∧
      polyiamondOuterPerimeter (spirPolyiamond 3) = 18 ∧
      polyiamondMinPerimeter 52 = 18 ∧
      (∀ H ∈ polyiamondHoles (spirPolyiamond 3), H.card = 1) := by
  have h1 := theorem_minTiles_holeSeq (k := 3) (by decide)
  have h2 := theorem_structure (k := 3) (by decide)
  have hni := isNiamond_spirPolyiamond (k := 3) (by decide)
  have hnum := polyiamondNumHoles_spirPolyiamond (k := 3) (by decide)
  have hout := polyiamondOuterPerimeter_spirPolyiamond (k := 3) (by decide)
  have hp52 : polyiamondMinPerimeter 52 = 18 := by
    simpa using polyiamondMinPerimeter_six_mul_sq_sub_two (k := 3) (by decide)
  simp only [tileSeq_three, holeSeq_three] at h1 hni hnum
  exact ⟨hni, hnum, h1, h2.1, hout, hp52, h2.2.2⟩

end MainTheorems

end Papers.arxiv_1906_08447
