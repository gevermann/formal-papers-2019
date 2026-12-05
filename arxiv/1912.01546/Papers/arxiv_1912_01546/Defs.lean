module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armen R. Davtyan, Gevorg M. Minasyan,
   Petros A. Petrosyan, "On the deficiency of complete multipartite graphs", arXiv:1912.01546v1,
   https://arxiv.org/abs/1912.01546v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.IntervalEdgeColoring.CompleteBipartite
public import PaperLib.Combinatorics.IntervalEdgeColoring.Deficiency
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Shared Definitions and Helpers for `arXiv:1912.01546v1`

This module defines the paper-specific complete multipartite part-size families and structural
helpers for Davtyan–Minasyan–Petrosyan (*On the deficiency of complete multipartite graphs*,
`arXiv:1912.01546v1`) on top of canonical `SimpleGraph`, `SimpleGraph.completeMultipartiteGraphFin`,
`SimpleGraph.completeEquipartiteGraph`, `SimpleGraph.deficiency`, `List.IsContinuousSeq`,
`SimpleGraph.EdgeLabeling.lowerSpectralEdge`, and `SimpleGraph.EdgeLabeling.upperSpectralEdge`:

- `tripartiteSizes`, `fourPartiteSizes`, `almostBalancedSizes`, and `twoExtraSizes`.
- `completeMultipartiteGraphFinPermCongr` and `deficiency_completeMultipartiteGraphFin_perm`:
  permutation invariance of complete multipartite graphs and their deficiency.
- `card_completeMultipartiteGraphFin`, `twice_card_edgeFinset_completeMultipartiteGraphFin`, and
  `maxDegree_completeMultipartiteGraphFin`: vertex, edge, and maximum-degree formulas.
- `exists_perm_of_map_eq`: permutation matching two vertex labelings with identical sorted
  multisets (used to glue `LSE` and `USE + 1` in Theorem 3.8).
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_1912_01546

/-! ### Multiset permutation matching -/

/-- Given two functions `f, g : α → ℕ` on a finite type whose mapped multisets agree, there is
a permutation `σ : Equiv.Perm α` satisfying `g (σ x) = f x` for all `x : α`. -/
theorem exists_perm_of_map_eq {α : Type*} [Fintype α]
    {f g : α → ℕ}
    (h : (Finset.univ : Finset α).val.map f = (Finset.univ : Finset α).val.map g) :
    ∃ σ : Equiv.Perm α, ∀ x : α, g (σ x) = f x := by
  classical
  have hfiber : ∀ k : ℕ,
      (Finset.univ.filter fun x : α ↦ f x = k).card =
      (Finset.univ.filter fun x : α ↦ g x = k).card := by
    intro k
    have hc1 : (Finset.univ.filter fun x : α ↦ f x = k).card =
        Multiset.count k ((Finset.univ : Finset α).val.map f) := by
      rw [Multiset.count_map]
      simp [Finset.card_def, Finset.filter_val, eq_comm]
    have hc2 : (Finset.univ.filter fun x : α ↦ g x = k).card =
        Multiset.count k ((Finset.univ : Finset α).val.map g) := by
      rw [Multiset.count_map]
      simp [Finset.card_def, Finset.filter_val, eq_comm]
    rw [hc1, hc2, h]
  have hequiv : ∀ k : ℕ, Nonempty ({x : α // f x = k} ≃ {x : α // g x = k}) := by
    intro k
    apply Fintype.card_eq.mp
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact hfiber k
  let e : ∀ k : ℕ, {x : α // f x = k} ≃ {x : α // g x = k} :=
    fun k ↦ Classical.choice (hequiv k)
  let σ : Equiv.Perm α :=
    ((Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight e)).trans (Equiv.sigmaFiberEquiv g)
  refine ⟨σ, fun x ↦ ?_⟩
  change g (e (f x) ⟨x, rfl⟩).1 = f x
  exact (e (f x) ⟨x, rfl⟩).2

/-! ### Complete multipartite graph families and basic counts -/

section MultipartiteFamilies

/-- Part-size tuple for the complete tripartite graph `K_{l, m, n}`. -/
def tripartiteSizes (l m n : ℕ) : Fin 3 → ℕ := ![l, m, n]

/-- Part-size tuple for the complete 4-partite graph `K_{l, m, n, k}`. -/
def fourPartiteSizes (l m n k : ℕ) : Fin 4 → ℕ := ![l, m, n, k]

/-- Part-size tuple for the complete `(r + 1)`-partite graph `K_{n, ..., n, m}` with `r` parts
of size `n` and one part of size `m`. -/
def almostBalancedSizes (r n m : ℕ) : Fin (r + 1) → ℕ :=
  Fin.snoc (fun _ : Fin r ↦ n) m

/-- Part-size tuple for the complete `(r + 1)`-partite graph `K_{n, ..., n, n + 1, n + 1}` with
`r - 1` parts of size `n` and two parts of size `n + 1` (for `r ≥ 1`). -/
def twoExtraSizes (r n : ℕ) : Fin (r + 1) → ℕ :=
  fun i ↦ if i.1 < r - 1 then n else n + 1

/-- Definitional expansion of `tripartiteSizes`. -/
theorem tripartiteSizes_def (l m n : ℕ) : tripartiteSizes l m n = ![l, m, n] := by
  unfold tripartiteSizes; rfl

/-- Definitional expansion of `fourPartiteSizes`. -/
theorem fourPartiteSizes_def (l m n k : ℕ) : fourPartiteSizes l m n k = ![l, m, n, k] := by
  unfold fourPartiteSizes; rfl

/-- Evaluation of `almostBalancedSizes` on the first `r` parts. -/
@[simp]
theorem almostBalancedSizes_castSucc (r n m : ℕ) (i : Fin r) :
    almostBalancedSizes r n m i.castSucc = n := by
  unfold almostBalancedSizes; simp

/-- Evaluation of `almostBalancedSizes` on the last part. -/
@[simp]
theorem almostBalancedSizes_last (r n m : ℕ) :
    almostBalancedSizes r n m (Fin.last r) = m := by
  unfold almostBalancedSizes; simp

/-- Evaluation of `twoExtraSizes`. -/
@[simp]
theorem twoExtraSizes_apply (r n : ℕ) (i : Fin (r + 1)) :
    twoExtraSizes r n i = if i.1 < r - 1 then n else n + 1 := by
  unfold twoExtraSizes; rfl

/-- Permuting the part indices of `completeMultipartiteGraphFin` yields an isomorphic graph. -/
def completeMultipartiteGraphFinPermCongr {r : ℕ} (p : Fin r → ℕ) (σ : Equiv.Perm (Fin r)) :
    completeMultipartiteGraphFin (p ∘ σ) ≃g completeMultipartiteGraphFin p where
  toFun u := ⟨σ u.1, u.2⟩
  invFun v := ⟨σ.symm v.1, by simpa using v.2⟩
  left_inv u := by
    rcases u with ⟨i, x⟩
    apply Sigma.ext <;> simp
  right_inv v := by
    rcases v with ⟨j, y⟩
    apply Sigma.ext <;> simp
  map_rel_iff' := by
    intro u v
    change σ u.1 ≠ σ v.1 ↔ u.1 ≠ v.1
    exact σ.injective.ne_iff

/-- Permuting part sizes preserves the deficiency of `completeMultipartiteGraphFin`. -/
theorem deficiency_completeMultipartiteGraphFin_perm {r : ℕ} (p : Fin r → ℕ)
    (σ : Equiv.Perm (Fin r)) :
    (completeMultipartiteGraphFin (p ∘ σ)).deficiency =
      (completeMultipartiteGraphFin p).deficiency :=
  deficiency_congr (completeMultipartiteGraphFinPermCongr p σ)

/-- The number of vertices of `completeMultipartiteGraphFin p` is `∑ i, p i`. -/
theorem card_completeMultipartiteGraphFin {r : ℕ} (p : Fin r → ℕ) :
    Fintype.card (Σ i : Fin r, Fin (p i)) = ∑ i : Fin r, p i := by
  simp

/-- Twice the number of edges of `completeMultipartiteGraphFin p` equals
`∑ i, p i * ((∑ j, p j) - p i)`. -/
theorem twice_card_edgeFinset_completeMultipartiteGraphFin {r : ℕ} (p : Fin r → ℕ) :
    2 * (completeMultipartiteGraphFin p).edgeFinset.card =
      ∑ i : Fin r, p i * ((∑ j : Fin r, p j) - p i) := by
  rw [← (completeMultipartiteGraphFin p).sum_degrees_eq_twice_card_edges, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    ∑ x : Fin (p i), (completeMultipartiteGraphFin p).degree ⟨i, x⟩
      = ∑ _x : Fin (p i), ((∑ j : Fin r, p j) - p i) :=
          Finset.sum_congr rfl fun x _ ↦ degree_completeMultipartiteGraphFin p ⟨i, x⟩
    _ = p i * ((∑ j : Fin r, p j) - p i) := by simp

/-- If every part of `completeMultipartiteGraphFin p` is nonempty and `i₀` attains the minimum
part size, then `maxDegree = (∑ i, p i) - p i₀`. -/
theorem maxDegree_completeMultipartiteGraphFin {r : ℕ} (p : Fin r → ℕ)
    (hpos : ∀ i : Fin r, 0 < p i) (i₀ : Fin r) (hmin : ∀ i : Fin r, p i₀ ≤ p i) :
    (completeMultipartiteGraphFin p).maxDegree = (∑ i : Fin r, p i) - p i₀ := by
  apply le_antisymm
  · exact SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun u ↦ by
      rw [degree_completeMultipartiteGraphFin]
      exact Nat.sub_le_sub_left (hmin u.1) _
  · have hle := (completeMultipartiteGraphFin p).degree_le_maxDegree ⟨i₀, ⟨0, hpos i₀⟩⟩
    rwa [degree_completeMultipartiteGraphFin] at hle

end MultipartiteFamilies

end Papers.arxiv_1912_01546
