module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nati Linial, Toniann Pitassi, and Adi
   Shraibman, "On the Communication Complexity of High-Dimensional Permutations",
   lipics-itcs-2019-54, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2019.54. Original paper copyright
   (c) the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2019_54.RuzsaSzemeredi
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import CslibFrontier.Foundations.Data.Nat.LogStar
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5: Lower Bounds for High-Dimensional Permutations and Linjections

This module formalizes all three parts of Section 5 of *On the Communication Complexity of
High-Dimensional Permutations*:

1. **Section 5.1 (Counting lower bound)**:
   - `theorem28_counting_bound`: the number of `(k - 1)`-dimensional permutations on `[n]^k` with
     `χ(f) ≤ χ` is at most `χ ^ (k * n ^ (k - 1))`.
   - `corollary29_counting_bound`: the number of `(k - 1)`-dimensional permutations with NOF
     complexity `≤ d` is at most `2 ^ (d * k * n ^ (k - 1))`.
   - `theorem28_exists_high_chi`: any lower bound `M` on the total number of `(k - 1)`-dimensional
     permutations exceeding `χ ^ (k * n ^ (k - 1))` guarantees permutations with `χ(f) > χ`.

2. **Section 5.2 (Triangle Removal Lemma bounds)**:
   - `barAlpha3_farFromTriangleFree`: any edge-disjoint, `G`-star-free triangle family `T` of
     cardinality `≥ ε * (2n + N)^2` induces a tripartite graph on `2n + N` vertices that is
     `ε`-far from triangle-free and has exactly `|T|` triangles.
   - `theorem30_mathlib_triangle_removal` & `theorem30_subquadratic_unconditional`: unconditional
     proof from Mathlib's `SimpleGraph.triangle_removal` that `α_3(n, n) = o(n^2)` and
     `χ_3(n, n) → ∞`.
   - `theorem30_from_tower_removal`: quantitative Theorem 30 / `k = 3` Theorem 32 bound deriving
     `ᾱ_3(n, N) ≤ (2n + N)^2 / 2^t` and `χ_3(n, n) ≥ 2^t / 9` for `t = Ω(log* n)` from any
     tower-height triangle removal bound (such as Fox's Lemma 31).

3. **Section 5.3 (Elementary rectangle-shrinking lower bound)**:
   - `section5_3_power_bound`: elementary induction proving
     `n ^ (2 ^ L) ≤ (4 * L * N) ^ (2 ^ L - 1)` whenever `chiMin 2 n N ≤ L` (`1 ≤ n, N, L`).
   - `corollary34`: `n ^ (1 + 1 / (2 ^ L - 1)) / (4 * L) ≤ N`.
   - `lemma33_log_bound` & `lemma33_chi3_nn_lower`: `Nat.clog 2 (Nat.clog 2 n) ≤ 2 * chiMin 2 n n`,
     establishing `χ_3(n, n) = Ω(log log n)`.
   - `nof_lower_bound_all_2d_permutations`: for every 2D permutation `f` on `[n]^3`,
     `Nat.clog 2 (Nat.clog 2 (Nat.clog 2 n)) ≤ (NOF.Protocol.ecomplexityFun f).toNat + 1`,
     establishing `D_3(f) = Ω(log log log n)`.
   - `theorem18_lower_bound`: for `0 < ε ≤ 1/2` and sufficiently large `n`,
     `Real.logb 2 (1 / (2 * ε)) ≤ chiMin 2 n ⌊(n : ℝ) ^ (1 + ε)⌋₊`.
-/

namespace Papers.lipics_itcs_2019_54

open Cslib.Communication

/-! ### Section 5.1: Counting Lower Bound (Theorem 28 & Corollary 29) -/

private lemma isCylinderIntersection_mem_of_views {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    {S : Set (∀ j, X j)} (hS : NOF.IsCylinderIntersection S) (x : ∀ j, X j)
    (hx : ∀ i, ∃ u ∈ S, NOF.view i u = NOF.view i x) : x ∈ S := by
  obtain ⟨φ, rfl⟩ := NOF.isCylinderIntersection_iff.mp hS
  rw [NOF.mem_cylinderIntersection]
  intro i
  obtain ⟨u, hu, heq⟩ := hx i
  rw [NOF.mem_cylinderIntersection] at hu
  simpa [heq] using hu i

/-- Theorem 28 (counting upper bound): for `k ≥ 2`, `n ≥ 1`, `χ ≥ 1`, the number of
`(k - 1)`-dimensional permutations `f : (Fin k → Fin n) → Bool` with `χ(f) ≤ χ` is at most
`χ ^ (k * n ^ (k - 1))`. -/
public theorem theorem28_counting_bound {k n χ : ℕ} (hk : 2 ≤ k) :
    Nat.card {f : (Fin k → Fin n) → Bool // IsPermutation f ∧ chi f ≤ χ} ≤
      χ ^ (k * n ^ (k - 1)) := by
  classical
  have : Nontrivial (Fin k) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  let S := {f : (Fin k → Fin n) → Bool // IsPermutation f ∧ chi f ≤ χ}
  let Target := ∀ i : Fin k, NOF.View (fun _ : Fin k => Fin n) i → Fin χ
  have hcard_target : Fintype.card Target = χ ^ (k * n ^ (k - 1)) := by
    simp only [Target, Fintype.card_pi, Fintype.card_fin]
    have hview : ∀ i : Fin k,
        Fintype.card (NOF.View (fun _ : Fin k => Fin n) i) = n ^ (k - 1) := by
      intro i
      simp only [NOF.View, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
        Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_unique]
    simp only [hview, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
  have hcover_ex : ∀ (f : (Fin k → Fin n) → Bool), IsPermutation f ∧ chi f ≤ χ →
      ∃ (C : Fin χ → Set (Fin k → Fin n)),
        (∀ j, IsOneMonoCylInter f (C j)) ∧
        (∀ x, f x = true → ∃ j, x ∈ C j) := by
    intro f hf
    have hchi : chi f ≤ χ := hf.2
    obtain ⟨C₀, hC₀, hC₀cov⟩ := exists_cover_eq_chi f
    refine ⟨fun j => if h : j.val < chi f then C₀ ⟨j.val, h⟩ else ∅, fun j => ?_, fun x hx => ?_⟩
    · dsimp only
      split_ifs with h
      · exact hC₀ ⟨j.val, h⟩
      · exact ⟨isCylinderIntersection_empty, Set.empty_subset _⟩
    · have hx' : x ∈ ⋃ j : Fin (chi f), C₀ j := by rw [← hC₀cov]; exact hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx'
      refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hchi⟩, ?_⟩
      simpa [j.isLt] using hj
  let enc : S → Target := fun ⟨f, hf⟩ =>
    let C := (hcover_ex f hf).choose
    let hC := (hcover_ex f hf).choose_spec
    let hperm : IsPermutation f := hf.1
    let colOf : (x : Fin k → Fin n) → f x = true → Fin χ := fun x hx => (hC.2 x hx).choose
    fun i a =>
      let x := graphPoint (hperm i) a
      colOf x (graphPoint_eval (hperm i) a)
  have henc_inj : Function.Injective enc := by
    rintro ⟨f, hf⟩ ⟨g, hg⟩ hEq
    apply Subtype.ext
    have hchar : ∀ (h : (Fin k → Fin n) → Bool) (hh : IsPermutation h ∧ chi h ≤ χ)
        (x : Fin k → Fin n),
        h x = true ↔ ∀ i : Fin k, enc ⟨h, hh⟩ i (NOF.view i x) =
          enc ⟨h, hh⟩ ⟨0, by omega⟩ (NOF.view ⟨0, by omega⟩ x) := by
      intro h hh x
      set C := (hcover_ex h hh).choose
      have hC := (hcover_ex h hh).choose_spec
      have hperm : IsPermutation h := hh.1
      constructor
      · intro hx i
        have hgp : ∀ r : Fin k, graphPoint (hperm r) (NOF.view r x) = x := fun r =>
          (eq_graphPoint (hperm r) rfl hx).symm
        change (hC.2 (graphPoint (hperm i) (NOF.view i x))
            (graphPoint_eval (hperm i) (NOF.view i x))).choose =
          (hC.2 (graphPoint (hperm ⟨0, by omega⟩) (NOF.view ⟨0, by omega⟩ x))
            (graphPoint_eval (hperm ⟨0, by omega⟩) (NOF.view ⟨0, by omega⟩ x))).choose
        simp only [hgp]
      · intro hall
        set j₀ := enc ⟨h, hh⟩ ⟨0, by omega⟩ (NOF.view ⟨0, by omega⟩ x)
        have hxC : x ∈ C j₀ := by
          refine isCylinderIntersection_mem_of_views (hC.1 j₀).1 x fun i => ?_
          refine ⟨graphPoint (hperm i) (NOF.view i x), ?_, graphPoint_mem_line (hperm i) _⟩
          have hj : enc ⟨h, hh⟩ i (NOF.view i x) = j₀ := hall i
          rw [← hj]
          exact (hC.2 (graphPoint (hperm i) (NOF.view i x))
            (graphPoint_eval (hperm i) (NOF.view i x))).choose_spec
        exact (hC.1 j₀).2 hxC
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [hchar f hf x, hchar g hg x, hEq]
  have hle : Fintype.card S ≤ Fintype.card Target := Fintype.card_le_of_injective enc henc_inj
  simpa only [Nat.card_eq_fintype_card, hcard_target] using hle

/-- Corollary 29 (counting upper bound for NOF complexity): the number of `(k - 1)`-dimensional
permutations on `[n]^k` with 3-or-more party NOF complexity `≤ d` is at most
`2 ^ (d * k * n ^ (k - 1))`. -/
public theorem corollary29_counting_bound {k n d : ℕ} (hk : 2 ≤ k) :
    Nat.card {f : (Fin k → Fin n) → Bool //
      IsPermutation f ∧ NOF.Protocol.ecomplexityFun f ≤ d} ≤
      2 ^ (d * k * n ^ (k - 1)) := by
  classical
  let inc : {f : (Fin k → Fin n) → Bool // IsPermutation f ∧ NOF.Protocol.ecomplexityFun f ≤ d} →
      {f : (Fin k → Fin n) → Bool // IsPermutation f ∧ chi f ≤ 2 ^ d} :=
    fun ⟨f, hf⟩ => ⟨f, hf.1, by
      have hlo : (Nat.clog 2 (chi f) : ℕ∞) ≤ d := (theorem5_lower f).trans hf.2
      have hclog : Nat.clog 2 (chi f) ≤ d := by exact_mod_cast hlo
      exact (Nat.le_pow_clog (by decide) (chi f)).trans (Nat.pow_le_pow_right (by decide) hclog)⟩
  have hinc_inj : Function.Injective inc := by
    rintro ⟨f₁, _⟩ ⟨f₂, _⟩ h; exact Subtype.ext (Subtype.mk.inj h)
  have hle : Nat.card {f : (Fin k → Fin n) → Bool //
      IsPermutation f ∧ NOF.Protocol.ecomplexityFun f ≤ d} ≤
      Nat.card {f : (Fin k → Fin n) → Bool // IsPermutation f ∧ chi f ≤ 2 ^ d} := by
    simpa only [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective inc hinc_inj
  calc Nat.card {f : (Fin k → Fin n) → Bool //
          IsPermutation f ∧ NOF.Protocol.ecomplexityFun f ≤ d}
      ≤ Nat.card {f : (Fin k → Fin n) → Bool // IsPermutation f ∧ chi f ≤ 2 ^ d} := hle
    _ ≤ (2 ^ d) ^ (k * n ^ (k - 1)) := theorem28_counting_bound hk
    _ = 2 ^ (d * k * n ^ (k - 1)) := by rw [← pow_mul, mul_assoc]

/-- Pigeonhole corollary of Theorem 28: whenever the number of `(k - 1)`-dimensional permutations
exceeds `χ ^ (k * n ^ (k - 1))`, there exists a `(k - 1)`-dimensional permutation `f` with
`χ < chi f`. -/
public theorem theorem28_exists_high_chi {k n χ : ℕ} (hk : 2 ≤ k)
    (hcount : χ ^ (k * n ^ (k - 1)) <
      Nat.card {f : (Fin k → Fin n) → Bool // IsPermutation f}) :
    ∃ f : (Fin k → Fin n) → Bool, IsPermutation f ∧ χ < chi f := by
  classical
  by_contra hno
  push Not at hno
  let inc : {f : (Fin k → Fin n) → Bool // IsPermutation f} →
      {f : (Fin k → Fin n) → Bool // IsPermutation f ∧ chi f ≤ χ} :=
    fun ⟨f, hf⟩ => ⟨f, hf, hno f hf⟩
  have hinc_inj : Function.Injective inc := by
    rintro ⟨f₁, _⟩ ⟨f₂, _⟩ h; exact Subtype.ext (Subtype.mk.inj h)
  have hle1 : Nat.card {f : (Fin k → Fin n) → Bool // IsPermutation f} ≤
      Nat.card {f : (Fin k → Fin n) → Bool // IsPermutation f ∧ chi f ≤ χ} := by
    simpa only [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective inc hinc_inj
  have hle := hle1.trans (theorem28_counting_bound (n := n) (χ := χ) hk)
  omega

/-! ### Section 5.2: Triangle Removal Lemma Bounds (Theorem 30 & Lemma 31) -/

/-- Tripartite simple graph associated to a family `T ⊆ Fin n × Fin n × Fin N` of triangles. -/
@[expose] public def triFamilyGraph {n N : ℕ} (T : Finset (Fin n × Fin n × Fin N)) :
    SimpleGraph (TriVertex n N) where
  Adj u v :=
    match u, v with
    | Sum.inl r, Sum.inr (Sum.inl c) => ∃ b, (r, c, b) ∈ T
    | Sum.inr (Sum.inl c), Sum.inl r => ∃ b, (r, c, b) ∈ T
    | Sum.inl r, Sum.inr (Sum.inr b) => ∃ c, (r, c, b) ∈ T
    | Sum.inr (Sum.inr b), Sum.inl r => ∃ c, (r, c, b) ∈ T
    | Sum.inr (Sum.inl c), Sum.inr (Sum.inr b) => ∃ r, (r, c, b) ∈ T
    | Sum.inr (Sum.inr b), Sum.inr (Sum.inl c) => ∃ r, (r, c, b) ∈ T
    | _, _ => False
  symm := ⟨fun u v h => by
    rcases u with r | (c | b) <;> rcases v with r' | (c' | b') <;> exact h⟩
  loopless := ⟨fun u => by
    rcases u with r | (c | b) <;> simp⟩

/-- Core bridge for Section 5.2: an edge-disjoint, `G`-star-free triangle family `T` on
`TriVertex n N` produces a simple graph `F` with exactly `T.card` triangles such that any
triangle-free subgraph `F' ≤ F` omits at least `T.card` edges. -/
public theorem triFamilyGraph_triangles_and_removal {n N : ℕ}
    (T : Finset (Fin n × Fin n × Fin N)) [DecidableRel (triFamilyGraph T).Adj]
    (hdisj : IsEdgeDisjointTriFamily T) (hstar : IsGStarFree T) :
    ((triFamilyGraph T).cliqueFinset 3).card = T.card ∧
      ∀ (F' : SimpleGraph (TriVertex n N)) [DecidableRel F'.Adj],
        F' ≤ triFamilyGraph T → F'.CliqueFree 3 →
          T.card ≤ (triFamilyGraph T).edgeFinset.card - F'.edgeFinset.card := by
  let F := triFamilyGraph T
  let triOf : Fin n × Fin n × Fin N → Finset (TriVertex n N) :=
    fun t => {Sum.inl t.1, Sum.inr (Sum.inl t.2.1), Sum.inr (Sum.inr t.2.2)}
  have htri_mem : ∀ t ∈ T, triOf t ∈ F.cliqueFinset 3 := by
    intro ⟨r, c, b⟩ ht
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff]
    refine ⟨Sum.inl r, Sum.inr (Sum.inl c), Sum.inr (Sum.inr b), ⟨b, ht⟩, ⟨c, ht⟩, ⟨r, ht⟩, ?_⟩
    simp [triOf]
  have htri_iff : ∀ s : Finset (TriVertex n N),
      s ∈ F.cliqueFinset 3 ↔ ∃ t ∈ T, s = triOf t := by
    intro s
    constructor
    · intro hs
      rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff] at hs
      obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := hs
      match u, v, w with
      | Sum.inl r₁, Sum.inr (Sum.inl c₂), Sum.inr (Sum.inr b₃) =>
        exact ⟨(r₁, c₂, b₃), hstar r₁ c₂ b₃ huv hvw huw, rfl⟩
      | Sum.inl r₁, Sum.inr (Sum.inr b₂), Sum.inr (Sum.inl c₃) =>
        exact ⟨(r₁, c₃, b₂), hstar r₁ c₃ b₂ huw hvw huv,
          by ext x; simp only [triOf, Finset.mem_insert, Finset.mem_singleton]; tauto⟩
      | Sum.inr (Sum.inl c₁), Sum.inl r₂, Sum.inr (Sum.inr b₃) =>
        exact ⟨(r₂, c₁, b₃), hstar r₂ c₁ b₃ huv huw hvw,
          by ext x; simp only [triOf, Finset.mem_insert, Finset.mem_singleton]; tauto⟩
      | Sum.inr (Sum.inl c₁), Sum.inr (Sum.inr b₂), Sum.inl r₃ =>
        exact ⟨(r₃, c₁, b₂), hstar r₃ c₁ b₂ huw huv hvw,
          by ext x; simp only [triOf, Finset.mem_insert, Finset.mem_singleton]; tauto⟩
      | Sum.inr (Sum.inr b₁), Sum.inl r₂, Sum.inr (Sum.inl c₃) =>
        exact ⟨(r₂, c₃, b₁), hstar r₂ c₃ b₁ hvw huw huv,
          by ext x; simp only [triOf, Finset.mem_insert, Finset.mem_singleton]; tauto⟩
      | Sum.inr (Sum.inr b₁), Sum.inr (Sum.inl c₂), Sum.inl r₃ =>
        exact ⟨(r₃, c₂, b₁), hstar r₃ c₂ b₁ hvw huv huw,
          by ext x; simp only [triOf, Finset.mem_insert, Finset.mem_singleton]; tauto⟩
      | Sum.inl _, Sum.inl _, _ => exact False.elim huv
      | Sum.inl _, _, Sum.inl _ => exact False.elim huw
      | _, Sum.inl _, Sum.inl _ => exact False.elim hvw
      | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _), _ => exact False.elim huv
      | Sum.inr (Sum.inl _), _, Sum.inr (Sum.inl _) => exact False.elim huw
      | _, Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => exact False.elim hvw
      | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _), _ => exact False.elim huv
      | Sum.inr (Sum.inr _), _, Sum.inr (Sum.inr _) => exact False.elim huw
      | _, Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => exact False.elim hvw
    · rintro ⟨t, ht, rfl⟩
      exact htri_mem t ht
  have htri_inj : Function.Injective triOf := by
    rintro ⟨r₁, c₁, b₁⟩ ⟨r₂, c₂, b₂⟩ hEq
    have h1 : Sum.inl r₁ ∈ triOf (r₂, c₂, b₂) := by rw [← hEq]; simp [triOf]
    have h2 : Sum.inr (Sum.inl c₁) ∈ triOf (r₂, c₂, b₂) := by rw [← hEq]; simp [triOf]
    have h3 : Sum.inr (Sum.inr b₁) ∈ triOf (r₂, c₂, b₂) := by rw [← hEq]; simp [triOf]
    simp only [triOf, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, or_false, false_or] at h1 h2 h3
    subst h1; subst h2; subst h3; rfl
  constructor
  · have hEqSet : F.cliqueFinset 3 = T.image triOf := by
      ext s; simp only [htri_iff, Finset.mem_image]; tauto
    rw [hEqSet, Finset.card_image_of_injective T htri_inj]
  · intro F' _ hF'le hF'free
    have hsub : F'.edgeFinset ⊆ F.edgeFinset := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact SimpleGraph.edgeSet_mono hF'le he
    let miss : Finset (Sym2 (TriVertex n N)) := F.edgeFinset \ F'.edgeFinset
    have hmiss_card : miss.card = F.edgeFinset.card - F'.edgeFinset.card :=
      Finset.card_sdiff_of_subset hsub
    rw [← hmiss_card]
    let edgesOf : Fin n × Fin n × Fin N → Finset (Sym2 (TriVertex n N)) := fun t =>
      {s(Sum.inl t.1, Sum.inr (Sum.inl t.2.1)),
       s(Sum.inl t.1, Sum.inr (Sum.inr t.2.2)),
       s(Sum.inr (Sum.inl t.2.1), Sum.inr (Sum.inr t.2.2))}
    have hex_miss : ∀ t ∈ T, ∃ e ∈ edgesOf t, e ∈ miss := by
      intro ⟨r, c, b⟩ ht
      by_contra hnone
      push Not at hnone
      have hadj : ∀ e ∈ edgesOf (r, c, b), e ∈ F'.edgeFinset := by
        intro e he
        have heF : e ∈ F.edgeFinset := by
          simp only [edgesOf, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl
          · exact SimpleGraph.mem_edgeFinset.mpr ⟨b, ht⟩
          · exact SimpleGraph.mem_edgeFinset.mpr ⟨c, ht⟩
          · exact SimpleGraph.mem_edgeFinset.mpr ⟨r, ht⟩
        by_contra hnot
        exact hnone e he (Finset.mem_sdiff.mpr ⟨heF, hnot⟩)
      have h1 : F'.Adj (Sum.inl r) (Sum.inr (Sum.inl c)) :=
        SimpleGraph.mem_edgeFinset.mp
          (hadj s(Sum.inl r, Sum.inr (Sum.inl c)) (by simp [edgesOf]))
      have h2 : F'.Adj (Sum.inl r) (Sum.inr (Sum.inr b)) :=
        SimpleGraph.mem_edgeFinset.mp
          (hadj s(Sum.inl r, Sum.inr (Sum.inr b)) (by simp [edgesOf]))
      have h3 : F'.Adj (Sum.inr (Sum.inl c)) (Sum.inr (Sum.inr b)) :=
        SimpleGraph.mem_edgeFinset.mp
          (hadj s(Sum.inr (Sum.inl c), Sum.inr (Sum.inr b)) (by simp [edgesOf]))
      exact hF'free (triOf (r, c, b)) (SimpleGraph.is3Clique_iff.mpr
        ⟨Sum.inl r, Sum.inr (Sum.inl c), Sum.inr (Sum.inr b), h1, h2, h3, by simp [triOf]⟩)
    let pick : (t : Fin n × Fin n × Fin N) → t ∈ T → Sym2 (TriVertex n N) :=
      fun t ht => (hex_miss t ht).choose
    have hpick_inj : ∀ t₁ (ht₁ : t₁ ∈ T) t₂ (ht₂ : t₂ ∈ T),
        pick t₁ ht₁ = pick t₂ ht₂ → t₁ = t₂ := by
      intro ⟨r₁, c₁, b₁⟩ ht₁ ⟨r₂, c₂, b₂⟩ ht₂ hEq
      have hm1 : pick (r₁, c₁, b₁) ht₁ ∈ edgesOf (r₁, c₁, b₁) := (hex_miss _ ht₁).choose_spec.1
      have hm2 : pick (r₂, c₂, b₂) ht₂ ∈ edgesOf (r₂, c₂, b₂) := (hex_miss _ ht₂).choose_spec.1
      rw [hEq] at hm1
      simp only [edgesOf, Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      rcases hm1 with h1 | h1 | h1 <;> rcases hm2 with h2 | h2 | h2
      · have hs := h1.symm.trans h2
        rw [Sym2.eq_iff] at hs
        rcases hs with ⟨ha, hb⟩ | ⟨ha, _⟩
        · exact hdisj.1 _ ht₁ _ ht₂ (Sum.inl.inj ha) (Sum.inl.inj (Sum.inr.inj hb))
        · cases ha
      · have hs := h1.symm.trans h2; rw [Sym2.eq_iff] at hs
        rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp at ha hb
      · have hs := h1.symm.trans h2; rw [Sym2.eq_iff] at hs
        rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp at ha hb
      · have hs := h1.symm.trans h2; rw [Sym2.eq_iff] at hs
        rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp at ha hb
      · have hs := h1.symm.trans h2
        rw [Sym2.eq_iff] at hs
        rcases hs with ⟨ha, hb⟩ | ⟨ha, _⟩
        · exact hdisj.2.1 _ ht₁ _ ht₂ (Sum.inl.inj ha) (Sum.inr.inj (Sum.inr.inj hb))
        · cases ha
      · have hs := h1.symm.trans h2; rw [Sym2.eq_iff] at hs
        rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp at ha hb
      · have hs := h1.symm.trans h2; rw [Sym2.eq_iff] at hs
        rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp at ha hb
      · have hs := h1.symm.trans h2; rw [Sym2.eq_iff] at hs
        rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp at ha hb
      · have hs := h1.symm.trans h2
        rw [Sym2.eq_iff] at hs
        rcases hs with ⟨ha, hb⟩ | ⟨ha, _⟩
        · exact hdisj.2.2 _ ht₁ _ ht₂ (Sum.inl.inj (Sum.inr.inj ha))
            (Sum.inr.inj (Sum.inr.inj hb))
        · cases Sum.inr.inj ha
    have hinj_sub : Function.Injective (fun t : {x // x ∈ T} =>
        (⟨pick t.1 t.2, (hex_miss t.1 t.2).choose_spec.2⟩ : {e // e ∈ miss})) := by
      rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ hEq
      exact Subtype.ext (hpick_inj t₁ ht₁ t₂ ht₂ (Subtype.mk.inj hEq))
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hinj_sub

/-- Unconditional Section 5.2 dichotomy from Mathlib's `SimpleGraph.triangle_removal`:
for any `ε > 0` and any `n, N`, either `ᾱ_3(n, N) < ε * (2n + N)^2` or
`triangleRemovalBound ε * (2n + N)^3 ≤ ᾱ_3(n, N)`. -/
public theorem theorem30_mathlib_triangle_removal {ε : ℝ} (n N : ℕ) :
    (barAlpha3 n N : ℝ) < ε * ((2 * n + N : ℕ) ^ 2 : ℝ) ∨
      SimpleGraph.triangleRemovalBound ε * ((2 * n + N : ℕ) ^ 3 : ℝ) ≤ (barAlpha3 n N : ℝ) := by
  classical
  by_cases hlt : (barAlpha3 n N : ℝ) < ε * ((2 * n + N : ℕ) ^ 2 : ℝ)
  · exact Or.inl hlt
  · right
    push Not at hlt
    have hne : {c : ℕ | ∃ T : Finset (Fin n × Fin n × Fin N),
        IsEdgeDisjointTriFamily T ∧ IsGStarFree T ∧ T.card = c}.Nonempty :=
      ⟨0, ∅, ⟨fun _ h => False.elim (Finset.notMem_empty _ h),
        fun _ h => False.elim (Finset.notMem_empty _ h),
        fun _ h => False.elim (Finset.notMem_empty _ h)⟩,
        fun _ _ _ ⟨_, hw⟩ _ _ => False.elim (Finset.notMem_empty _ hw), rfl⟩
    have hbdd : BddAbove {c : ℕ | ∃ T : Finset (Fin n × Fin n × Fin N),
        IsEdgeDisjointTriFamily T ∧ IsGStarFree T ∧ T.card = c} :=
      ⟨Fintype.card (Fin n × Fin n × Fin N), fun _ ⟨T, _, _, hc⟩ => hc ▸ T.card_le_univ⟩
    have hmem : barAlpha3 n N ∈ {c : ℕ | ∃ T : Finset (Fin n × Fin n × Fin N),
        IsEdgeDisjointTriFamily T ∧ IsGStarFree T ∧ T.card = c} := by
      rw [barAlpha3_eq_sSup_triFamily]
      exact Nat.sSup_mem hne hbdd
    obtain ⟨T, hdisj, hstar, hTcard⟩ := hmem
    have hbridge := triFamilyGraph_triangles_and_removal T hdisj hstar
    have hcardV : Fintype.card (TriVertex n N) = 2 * n + N := card_triVertex n N
    have hfar : (triFamilyGraph T).FarFromTriangleFree ε := by
      rw [SimpleGraph.farFromTriangleFree_iff]
      intro F' _ hF'le hF'free
      have hrem := hbridge.2 F' hF'le hF'free
      have hsub_le : F'.edgeFinset.card ≤ (triFamilyGraph T).edgeFinset.card :=
        Finset.card_le_card fun e he =>
          SimpleGraph.mem_edgeFinset.mpr
            (SimpleGraph.edgeSet_mono hF'le (SimpleGraph.mem_edgeFinset.mp he))
      have hcast : ((triFamilyGraph T).edgeFinset.card - F'.edgeFinset.card : ℝ) =
          (((triFamilyGraph T).edgeFinset.card - F'.edgeFinset.card : ℕ) : ℝ) := by
        rw [Nat.cast_sub hsub_le]
      rw [hcardV]
      simpa only [Nat.cast_pow] using
        (calc ε * ((2 * n + N : ℕ) ^ 2 : ℝ) ≤ (barAlpha3 n N : ℝ) := hlt
          _ = (T.card : ℝ) := by exact_mod_cast hTcard.symm
          _ ≤ (((triFamilyGraph T).edgeFinset.card - F'.edgeFinset.card : ℕ) : ℝ) := by
              exact_mod_cast hrem
          _ = ((triFamilyGraph T).edgeFinset.card - F'.edgeFinset.card : ℝ) := hcast.symm)
    have htr := hfar.le_card_cliqueFinset
    rw [hcardV, hbridge.1, hTcard] at htr
    simpa only [Nat.cast_pow] using htr

/-- Unconditional Section 5.2 subquadratic bound from Mathlib's `SimpleGraph.triangle_removal`:
for every `ε > 0`, for all sufficiently large `n`, `α_3(n, n) < ε * n^2`. -/
public theorem theorem30_subquadratic_unconditional {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, (alphaMax 2 n n : ℝ) < ε * (n : ℝ) ^ 2 := by
  have hδ : 0 < SimpleGraph.triangleRemovalBound (ε / 9) :=
    SimpleGraph.triangleRemovalBound_pos (by positivity)
  refine ⟨⌈1 / (27 * SimpleGraph.triangleRemovalBound (ε / 9))⌉₊ + 1, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_gt : 1 / (27 * SimpleGraph.triangleRemovalBound (ε / 9)) < (n : ℝ) := by
    have h1 : 1 / (27 * SimpleGraph.triangleRemovalBound (ε / 9)) ≤
        (⌈1 / (27 * SimpleGraph.triangleRemovalBound (ε / 9))⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈1 / (27 * SimpleGraph.triangleRemovalBound (ε / 9))⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast hn
    linarith
  have hbar_le_n2 : barAlpha3 n n ≤ n ^ 2 := by
    rw [barAlpha3_eq_sSup_triFamily]
    refine csSup_le ⟨0, ∅, ⟨fun _ h => False.elim (Finset.notMem_empty _ h),
      fun _ h => False.elim (Finset.notMem_empty _ h),
      fun _ h => False.elim (Finset.notMem_empty _ h)⟩,
      fun _ _ _ ⟨_, hw⟩ _ _ => False.elim (Finset.notMem_empty _ hw), rfl⟩ ?_
    rintro c ⟨T, hdisj, -, rfl⟩
    have hinj : Set.InjOn (fun p : Fin n × Fin n × Fin n => (p.1, p.2.1)) (T : Set _) := by
      intro t₁ ht₁ t₂ ht₂ hEq
      have h' := Prod.mk.inj hEq
      exact hdisj.1 t₁ ht₁ t₂ ht₂ h'.1 h'.2
    calc T.card = (T.image (fun p => (p.1, p.2.1))).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_le_univ _
      _ = n ^ 2 := by simp [pow_two]
  have hle : (alphaMax 2 n n : ℝ) ≤ (barAlpha3 n n : ℝ) := by
    exact_mod_cast theorem14_le (le_refl n)
  rcases theorem30_mathlib_triangle_removal (ε := ε / 9) n n with hlt | hge
  · have hmul : (ε / 9) * ((2 * n + n : ℕ) ^ 2 : ℝ) = ε * (n : ℝ) ^ 2 := by
      push_cast; ring
    linarith
  · exfalso
    have hbarR : (barAlpha3 n n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hbar_le_n2
    have hcube : ((2 * n + n : ℕ) ^ 3 : ℝ) = 27 * (n : ℝ) ^ 3 := by push_cast; ring
    rw [hcube] at hge
    have hcomb : 27 * SimpleGraph.triangleRemovalBound (ε / 9) * (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 2 := by
      linarith
    have hmul : 27 * SimpleGraph.triangleRemovalBound (ε / 9) * (n : ℝ) ≤ 1 := by
      have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      have : (27 * SimpleGraph.triangleRemovalBound (ε / 9) * (n : ℝ)) * (n : ℝ) ^ 2 ≤
          1 * (n : ℝ) ^ 2 := by linarith
      exact le_of_mul_le_mul_right this hn2
    have hgt1 : 1 < 27 * SimpleGraph.triangleRemovalBound (ε / 9) * (n : ℝ) :=
      (div_lt_iff₀' (by positivity)).mp hn_gt
    linarith

/-! ### Section 5.3: Elementary Rectangle-Shrinking Lower Bound -/

private lemma exists_map_of_isLinjection {m n N : ℕ} (hN : 1 ≤ N)
    {f : (∀ i : Fin (m + 1), NOFDomain m n N i) → Bool} (hf : IsLinjection f) :
    ∃ A : (Fin m → Fin n) → Fin N, IsLineInjective A ∧ f = funcOfMap A := by
  let A : (Fin m → Fin n) → Fin N := fun x =>
    nofLast (graphPoint hf.1 (NOF.view (Fin.last m) (mkNOFInput x ⟨0, hN⟩)))
  have hEq : f = funcOfMap A := by
    funext v
    have hv : NOF.view (Fin.last m) v =
        NOF.view (Fin.last m) (mkNOFInput (nofPrefix v) ⟨0, hN⟩) :=
      view_last_eq_of_nofPrefix_eq (by simp)
    set p := graphPoint hf.1 (NOF.view (Fin.last m) (mkNOFInput (nofPrefix v) ⟨0, hN⟩))
    have hpt := graphPoint_mem_line hf.1 (NOF.view (Fin.last m) (mkNOFInput (nofPrefix v) ⟨0, hN⟩))
    have hpref : nofPrefix p = nofPrefix v := by
      simpa [p, nofPrefix_mkNOFInput] using nofPrefix_eq_of_view_last_eq hpt
    apply Bool.eq_iff_iff.mpr
    rw [funcOfMap_eq_true_iff]
    constructor
    · intro hfv
      have hveq := eq_graphPoint hf.1 hv hfv
      exact congrArg nofLast hveq
    · intro hlast
      have hlast' : nofLast v = nofLast p := hlast
      have hveq : v = p := by
        rw [← mkNOFInput_nofPrefix_nofLast v, hlast', ← hpref]
        exact mkNOFInput_nofPrefix_nofLast p
      rw [hveq]
      exact graphPoint_eval hf.1 _
  refine ⟨A, (isLinjection_funcOfMap_iff A).mp (hEq ▸ hf), hEq⟩

/-- Projection of a 1-monochromatic cylinder intersection for `funcOfMap A` onto `[n]^2` satisfies
the star-free off-diagonal exclusion property: if `(r₁, c₁), (r₂, c₂) ∈ P` are distinct with
`A ![r₁, c₁] = A ![r₂, c₂]`, then `(r₁, c₂) ∉ P`. -/
lemma proj_starFree_of_oneMonoCylInter {n N : ℕ} {A : (Fin 2 → Fin n) → Fin N}
    (hA : IsLineInjective A) {S : Set (∀ i : Fin 3, NOFDomain 2 n N i)}
    (hS : IsOneMonoCylInter (funcOfMap A) S)
    {r₁ c₁ r₂ c₂ : Fin n}
    (h1 : mkNOFInput ![r₁, c₁] (A ![r₁, c₁]) ∈ S)
    (h2 : mkNOFInput ![r₂, c₂] (A ![r₂, c₂]) ∈ S)
    (h3 : mkNOFInput ![r₁, c₂] (A ![r₁, c₂]) ∈ S)
    (hAeq : A ![r₁, c₁] = A ![r₂, c₂]) :
    c₁ = c₂ := by
  set w := A ![r₁, c₁]
  have hv : mkNOFInput ![r₁, c₂] w ∈ S := by
    refine isCylinderIntersection_mem_of_views hS.1 (mkNOFInput ![r₁, c₂] w) fun i => ?_
    fin_cases i
    · refine ⟨mkNOFInput ![r₂, c₂] (A ![r₂, c₂]), h2, ?_⟩
      exact (view_triToNOF_iff (r₂, c₂, A ![r₂, c₂]) (r₁, c₂, w)).1.mpr ⟨rfl, hAeq.symm⟩
    · refine ⟨mkNOFInput ![r₁, c₁] (A ![r₁, c₁]), h1, ?_⟩
      exact (view_triToNOF_iff (r₁, c₁, A ![r₁, c₁]) (r₁, c₂, w)).2.1.mpr ⟨rfl, rfl⟩
    · refine ⟨mkNOFInput ![r₁, c₂] (A ![r₁, c₂]), h3, ?_⟩
      exact (view_triToNOF_iff (r₁, c₂, A ![r₁, c₂]) (r₁, c₂, w)).2.2.mpr ⟨rfl, rfl⟩
  have htrue : funcOfMap A (mkNOFInput ![r₁, c₂] w) = true := hS.2 hv
  rw [funcOfMap_eq_true_iff] at htrue
  simp only [nofLast_mkNOFInput, nofPrefix_mkNOFInput] at htrue
  exact hA ![r₁, c₁] 1 c₁ c₂ (by
    have hu1 : Function.update ![r₁, c₁] 1 c₁ = ![r₁, c₁] := by funext j; fin_cases j <;> rfl
    have hu2 : Function.update ![r₁, c₁] 1 c₂ = ![r₁, c₂] := by funext j; fin_cases j <;> rfl
    rw [hu1, hu2]; exact htrue)

/-- Elementary Section 5.3 rectangle-shrinking induction: if an `s × s` subgrid `U ×ˢ V` of a
line-injective matrix `A : [n]^2 → [N]` is covered by `k` (`1 ≤ k ≤ L`) 1-monochromatic cylinder
intersections of `funcOfMap A`, then `s ^ (2 ^ k) ≤ (4 * L * N) ^ (2 ^ k - 1)`. -/
lemma rectangle_shrinking_induction {n N L : ℕ} {A : (Fin 2 → Fin n) → Fin N}
    (hA : IsLineInjective A) (C : Fin L → Set (∀ i : Fin 3, NOFDomain 2 n N i))
    (hC : ∀ j, IsOneMonoCylInter (funcOfMap A) (C j)) :
    ∀ (k : ℕ), 1 ≤ k → ∀ (J : Finset (Fin L)), J.card = k →
      ∀ (U V : Finset (Fin n)) (s : ℕ), U.card = s → V.card = s →
        (∀ r ∈ U, ∀ c ∈ V, ∃ j ∈ J, mkNOFInput ![r, c] (A ![r, c]) ∈ C j) →
          s ^ (2 ^ k) ≤ (4 * L * N) ^ (2 ^ k - 1) := by
  classical
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro J hJcard U V s hU hV hcov
    have hLpos : 1 ≤ L := by
      have : J.card ≤ L := by simpa using J.card_le_univ
      omega
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · -- Base case `k + 1 = 1`: all of `U ×ˢ V` has a single color `j₀`, so `A` is injective on it.
      obtain ⟨j₀, rfl⟩ := Finset.card_eq_one.mp hJcard
      have hAinj : Set.InjOn (fun p : Fin n × Fin n => A ![p.1, p.2])
          ((U ×ˢ V : Finset (Fin n × Fin n)) : Set (Fin n × Fin n)) := by
        rintro ⟨r₁, c₁⟩ h1 ⟨r₂, c₂⟩ h2 hAeq
        simp only [Finset.mem_coe, Finset.mem_product] at h1 h2
        have hp1 : mkNOFInput ![r₁, c₁] (A ![r₁, c₁]) ∈ C j₀ := by
          obtain ⟨j, hj, hmem⟩ := hcov r₁ h1.1 c₁ h1.2
          simpa [Finset.mem_singleton.mp hj] using hmem
        have hp2 : mkNOFInput ![r₂, c₂] (A ![r₂, c₂]) ∈ C j₀ := by
          obtain ⟨j, hj, hmem⟩ := hcov r₂ h2.1 c₂ h2.2
          simpa [Finset.mem_singleton.mp hj] using hmem
        have hp3 : mkNOFInput ![r₁, c₂] (A ![r₁, c₂]) ∈ C j₀ := by
          obtain ⟨j, hj, hmem⟩ := hcov r₁ h1.1 c₂ h2.2
          simpa [Finset.mem_singleton.mp hj] using hmem
        have hc : c₁ = c₂ := proj_starFree_of_oneMonoCylInter hA (hC j₀) hp1 hp2 hp3 hAeq
        subst hc
        have hr : r₁ = r₂ := hA ![r₁, c₁] 0 r₁ r₂ (by
          have hu1 : Function.update ![r₁, c₁] 0 r₁ = ![r₁, c₁] := by funext j; fin_cases j <;> rfl
          have hu2 : Function.update ![r₁, c₁] 0 r₂ = ![r₂, c₁] := by funext j; fin_cases j <;> rfl
          rw [hu1, hu2]; exact hAeq)
        subst hr; rfl
      have hcard_le : (U ×ˢ V).card ≤ N := by
        calc (U ×ˢ V).card
            = ((U ×ˢ V).image (fun p : Fin n × Fin n => A ![p.1, p.2])).card :=
              (Finset.card_image_of_injOn hAinj).symm
          _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ _
          _ = N := Fintype.card_fin N
      rw [Finset.card_product, hU, hV] at hcard_le
      have h4 : N ≤ 4 * L * N := by nlinarith
      simpa [pow_two] using hcard_le.trans h4
    · -- Inductive step `k + 1 ≥ 2`: pigeonhole over `(j, w) ∈ J × Fin N`.
      let bucket : Fin L × Fin N → Finset (Fin n × Fin n) := fun p =>
        (U ×ˢ V).filter (fun rc => mkNOFInput ![rc.1, rc.2] (A ![rc.1, rc.2]) ∈ C p.1 ∧
          A ![rc.1, rc.2] = p.2)
      have hsum_ge : s ^ 2 ≤ ∑ p ∈ J ×ˢ (Finset.univ : Finset (Fin N)), (bucket p).card := by
        have hsub : U ×ˢ V ⊆ (J ×ˢ (Finset.univ : Finset (Fin N))).biUnion bucket := by
          intro ⟨r, c⟩ hrc
          rw [Finset.mem_product] at hrc
          obtain ⟨j, hj, hmem⟩ := hcov r hrc.1 c hrc.2
          rw [Finset.mem_biUnion]
          exact ⟨(j, A ![r, c]), Finset.mem_product.mpr ⟨hj, Finset.mem_univ _⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hrc, hmem, rfl⟩⟩
        calc s ^ 2 = (U ×ˢ V).card := by rw [Finset.card_product, hU, hV, pow_two]
          _ ≤ ((J ×ˢ (Finset.univ : Finset (Fin N))).biUnion bucket).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ p ∈ J ×ˢ (Finset.univ : Finset (Fin N)), (bucket p).card :=
              Finset.card_biUnion_le
      have hcard_idx : (J ×ˢ (Finset.univ : Finset (Fin N))).card = (k + 1) * N := by
        rw [Finset.card_product, hJcard, Finset.card_univ, Fintype.card_fin]
      rcases Nat.eq_zero_or_pos N with rfl | hNpos
      · have hs0 : s = 0 := by
          have : (J ×ˢ (Finset.univ : Finset (Fin 0))) = ∅ := by simp
          rw [this, Finset.sum_empty] at hsum_ge
          nlinarith
        subst hs0
        simp [zero_pow (by positivity : 2 ^ (k + 1) ≠ 0)]
      have hne_idx : (J ×ˢ (Finset.univ : Finset (Fin N))).Nonempty :=
        Finset.card_pos.mp (by rw [hcard_idx]; positivity)
      obtain ⟨⟨j, w⟩, hjw_mem, hjw_max⟩ :=
        Finset.exists_max_image (J ×ˢ (Finset.univ : Finset (Fin N))) (fun p => (bucket p).card)
          hne_idx
      have hjJ : j ∈ J := (Finset.mem_product.mp hjw_mem).1
      set M := bucket (j, w)
      set m := M.card
      have hs2_le : s ^ 2 ≤ m * (L * N) := by
        have h1 : s ^ 2 ≤ (J ×ˢ (Finset.univ : Finset (Fin N))).card * m := by
          calc s ^ 2 ≤ ∑ p ∈ J ×ˢ (Finset.univ : Finset (Fin N)), (bucket p).card := hsum_ge
            _ ≤ ∑ _p ∈ J ×ˢ (Finset.univ : Finset (Fin N)), m :=
                Finset.sum_le_sum fun p hp => hjw_max p hp
            _ = (J ×ˢ (Finset.univ : Finset (Fin N))).card * m := by simp
        have hkL : k + 1 ≤ L := by rw [← hJcard]; simpa using J.card_le_univ
        rw [hcard_idx] at h1
        have h2 : (k + 1) * N ≤ L * N := Nat.mul_le_mul_right N hkL
        nlinarith
      by_cases hm2 : m ≤ 1
      · -- Degenerate subcase `m ≤ 1`: `s^2 ≤ L * N`, so `s^(2^(k+1)) ≤ (4*L*N)^(2^(k+1) - 1)`.
        have hs2_LN : s ^ 2 ≤ 4 * L * N := by nlinarith
        have hpow_le : 2 ^ k ≤ 2 ^ (k + 1) - 1 := by
          have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
          rw [pow_succ]; omega
        have hbase_pos : 1 ≤ 4 * L * N := by nlinarith
        calc s ^ (2 ^ (k + 1))
            = (s ^ 2) ^ (2 ^ k) := by rw [← pow_mul, pow_succ']
          _ ≤ (4 * L * N) ^ (2 ^ k) := Nat.pow_le_pow_left hs2_LN (2 ^ k)
          _ ≤ (4 * L * N) ^ (2 ^ (k + 1) - 1) := Nat.pow_le_pow_right hbase_pos hpow_le
      · -- Main subcase `m ≥ 2`: split matching `M` into two disjoint halves of size `t = m / 2`.
        push Not at hm2
        set t := m / 2
        have hm_le_4t : m ≤ 4 * t := by omega
        have hs2_t : s ^ 2 ≤ (4 * L * N) * t := by
          calc s ^ 2 ≤ m * (L * N) := hs2_le
            _ ≤ (4 * t) * (L * N) := Nat.mul_le_mul_right _ hm_le_4t
            _ = (4 * L * N) * t := by ring
        obtain ⟨M₁, hM₁sub, hM₁card⟩ := Finset.exists_subset_card_eq (show t ≤ M.card by omega)
        have hrem_card : t ≤ (M \ M₁).card := by
          rw [Finset.card_sdiff_of_subset hM₁sub, hM₁card]; omega
        obtain ⟨M₂, hM₂sub, hM₂card⟩ := Finset.exists_subset_card_eq hrem_card
        have hM₂M : M₂ ⊆ M := hM₂sub.trans Finset.sdiff_subset
        have hdisj12 : Disjoint M₁ M₂ :=
          Finset.disjoint_sdiff.mono_right hM₂sub
        have hfst_inj : Set.InjOn Prod.fst (M : Set (Fin n × Fin n)) := by
          rintro ⟨r₁, c₁⟩ h1 ⟨r₂, c₂⟩ h2 hr
          dsimp only at hr; subst hr
          have hA1 : A ![r₁, c₁] = w := (Finset.mem_filter.mp h1).2.2
          have hA2 : A ![r₁, c₂] = w := (Finset.mem_filter.mp h2).2.2
          have hc : c₁ = c₂ := hA ![r₁, c₁] 1 c₁ c₂ (by
            have hu1 : Function.update ![r₁, c₁] 1 c₁ = ![r₁, c₁] := by
              funext i; fin_cases i <;> rfl
            have hu2 : Function.update ![r₁, c₁] 1 c₂ = ![r₁, c₂] := by
              funext i; fin_cases i <;> rfl
            rw [hu1, hu2, hA1, hA2])
          subst hc; rfl
        have hsnd_inj : Set.InjOn Prod.snd (M : Set (Fin n × Fin n)) := by
          rintro ⟨r₁, c₁⟩ h1 ⟨r₂, c₂⟩ h2 hc
          dsimp only at hc; subst hc
          have hA1 : A ![r₁, c₁] = w := (Finset.mem_filter.mp h1).2.2
          have hA2 : A ![r₂, c₁] = w := (Finset.mem_filter.mp h2).2.2
          have hr : r₁ = r₂ := hA ![r₁, c₁] 0 r₁ r₂ (by
            have hu1 : Function.update ![r₁, c₁] 0 r₁ = ![r₁, c₁] := by
              funext i; fin_cases i <;> rfl
            have hu2 : Function.update ![r₁, c₁] 0 r₂ = ![r₂, c₁] := by
              funext i; fin_cases i <;> rfl
            rw [hu1, hu2, hA1, hA2])
          subst hr; rfl
        let U' : Finset (Fin n) := M₁.image Prod.fst
        let V' : Finset (Fin n) := M₂.image Prod.snd
        have hU'card : U'.card = t := by
          rw [Finset.card_image_of_injOn (hfst_inj.mono (by exact_mod_cast hM₁sub)), hM₁card]
        have hV'card : V'.card = t := by
          rw [Finset.card_image_of_injOn (hsnd_inj.mono (by exact_mod_cast hM₂M)), hM₂card]
        have hJ'_card : (J.erase j).card = k := by
          rw [Finset.card_erase_of_mem hjJ, hJcard]; omega
        have hcov' : ∀ r ∈ U', ∀ c ∈ V',
            ∃ j' ∈ J.erase j, mkNOFInput ![r, c] (A ![r, c]) ∈ C j' := by
          intro r hr c hc
          obtain ⟨⟨r₁, c₁⟩, h1M₁, rfl⟩ := Finset.mem_image.mp hr
          obtain ⟨⟨r₂, c₂⟩, h2M₂, rfl⟩ := Finset.mem_image.mp hc
          have h1M := Finset.mem_filter.mp (hM₁sub h1M₁)
          have h2M := Finset.mem_filter.mp (hM₂M h2M₂)
          have hrU : r₁ ∈ U := (Finset.mem_product.mp h1M.1).1
          have hcV : c₂ ∈ V := (Finset.mem_product.mp h2M.1).2
          obtain ⟨j', hj'J, hj'mem⟩ := hcov r₁ hrU c₂ hcV
          refine ⟨j', Finset.mem_erase.mpr ⟨?_, hj'J⟩, hj'mem⟩
          intro hjeq
          subst hjeq
          have hc_eq : c₁ = c₂ := proj_starFree_of_oneMonoCylInter hA (hC j')
            h1M.2.1 h2M.2.1 hj'mem (h1M.2.2.trans h2M.2.2.symm)
          have hEqPair : (r₁, c₁) = (r₂, c₂) :=
            hsnd_inj (hM₁sub h1M₁) (hM₂M h2M₂) hc_eq
          exact Finset.disjoint_left.mp hdisj12 h1M₁ (hEqPair ▸ h2M₂)
        have ht_ih : t ^ (2 ^ k) ≤ (4 * L * N) ^ (2 ^ k - 1) :=
          ih hkpos (J.erase j) hJ'_card U' V' t hU'card hV'card hcov'
        have hexp : 2 ^ k + (2 ^ k - 1) = 2 ^ (k + 1) - 1 := by
          have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
          rw [pow_succ]; omega
        calc s ^ (2 ^ (k + 1))
            = (s ^ 2) ^ (2 ^ k) := by rw [← pow_mul, pow_succ']
          _ ≤ ((4 * L * N) * t) ^ (2 ^ k) := Nat.pow_le_pow_left hs2_t (2 ^ k)
          _ = (4 * L * N) ^ (2 ^ k) * t ^ (2 ^ k) := mul_pow _ _ _
          _ ≤ (4 * L * N) ^ (2 ^ k) * (4 * L * N) ^ (2 ^ k - 1) :=
              Nat.mul_le_mul_left _ ht_ih
          _ = (4 * L * N) ^ (2 ^ k + (2 ^ k - 1)) := (pow_add _ _ _).symm
          _ = (4 * L * N) ^ (2 ^ (k + 1) - 1) := by rw [hexp]

/-- Section 5.3 core inequality: for any line-injective `A : [n]^2 → [N]` with
`chi (funcOfMap A) ≤ L` (`1 ≤ L`), `n ^ (2 ^ L) ≤ (4 * L * N) ^ (2 ^ L - 1)`. -/
public theorem section5_3_power_bound_of_map {n N L : ℕ} (hL : 1 ≤ L)
    {A : (Fin 2 → Fin n) → Fin N} (hA : IsLineInjective A) (hchi : chi (funcOfMap A) ≤ L) :
    n ^ (2 ^ L) ≤ (4 * L * N) ^ (2 ^ L - 1) := by
  classical
  obtain ⟨C₀, hC₀, hC₀cov⟩ := exists_cover_eq_chi (funcOfMap A)
  let C : Fin L → Set (∀ i : Fin 3, NOFDomain 2 n N i) := fun j =>
    if h : j.val < chi (funcOfMap A) then C₀ ⟨j.val, h⟩ else ∅
  have hC : ∀ j, IsOneMonoCylInter (funcOfMap A) (C j) := by
    intro j
    dsimp only [C]
    split_ifs with h
    · exact hC₀ ⟨j.val, h⟩
    · exact ⟨isCylinderIntersection_empty, Set.empty_subset _⟩
  have hcov : ∀ r ∈ (Finset.univ : Finset (Fin n)), ∀ c ∈ (Finset.univ : Finset (Fin n)),
      ∃ j ∈ (Finset.univ : Finset (Fin L)), mkNOFInput ![r, c] (A ![r, c]) ∈ C j := by
    intro r _ c _
    have hv : mkNOFInput ![r, c] (A ![r, c]) ∈ ⋃ j : Fin (chi (funcOfMap A)), C₀ j := by
      rw [← hC₀cov]; exact funcOfMap_mkNOFInput_self A ![r, c]
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
    refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hchi⟩, Finset.mem_univ _, ?_⟩
    simpa [C, j.isLt] using hj
  exact rectangle_shrinking_induction hA C hC L hL Finset.univ (Fintype.card_fin L)
    Finset.univ Finset.univ n (Fintype.card_fin n) (Fintype.card_fin n) hcov

/-- Section 5.3 core inequality for `chiMin 2 n N`: for `1 ≤ n ≤ N`,
`n ^ (2 ^ chiMin 2 n N) ≤ (4 * chiMin 2 n N * N) ^ (2 ^ chiMin 2 n N - 1)`. -/
public theorem section5_3_power_bound {n N : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) :
    n ^ (2 ^ chiMin 2 n N) ≤ (4 * chiMin 2 n N * N) ^ (2 ^ chiMin 2 n N - 1) := by
  obtain ⟨f, hlinj, hfchi⟩ := exists_linjection_chi_eq_chiMin (m := 2) (by decide) hnN
  obtain ⟨A, hAinj, rfl⟩ := exists_map_of_isLinjection (by omega : 1 ≤ N) hlinj
  have hchipos : 1 ≤ chi (funcOfMap A) := by
    have ha : Fin 2 → Fin n := fun _ => ⟨0, by omega⟩
    exact chi_pos_of_exists_true ⟨mkNOFInput ha (A ha), funcOfMap_mkNOFInput_self A ha⟩
  rw [← hfchi]
  exact section5_3_power_bound_of_map hchipos hAinj le_rfl

/-- Corollary 34: if `chiMin 2 n N ≤ L` (`1 ≤ n ≤ N`, `1 ≤ L`), then
`n ^ (1 + 1 / (2 ^ L - 1)) / (4 * L) ≤ N`. -/
public theorem corollary34 {n N L : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) (hL : 1 ≤ L)
    (hchi : chiMin 2 n N ≤ L) :
    (n : ℝ) ^ (1 + 1 / ((2 : ℝ) ^ L - 1)) / (4 * (L : ℝ)) ≤ (N : ℝ) := by
  obtain ⟨f, hlinj, hfchi⟩ := exists_linjection_chi_eq_chiMin (m := 2) (by decide) hnN
  obtain ⟨A, hAinj, rfl⟩ := exists_map_of_isLinjection (by omega : 1 ≤ N) hlinj
  have hpow : n ^ (2 ^ L) ≤ (4 * L * N) ^ (2 ^ L - 1) :=
    section5_3_power_bound_of_map hL hAinj (hfchi.trans_le hchi)
  have h2L : (1 : ℕ) ≤ 2 ^ L - 1 := by
    have : 2 ≤ 2 ^ L := by
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hL
    omega
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ L - 1 := by
    have : (1 : ℝ) ≤ (2 ^ L - 1 : ℕ) := by exact_mod_cast h2L
    have hcast : ((2 ^ L - 1 : ℕ) : ℝ) = (2 : ℝ) ^ L - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ L)]; simp
    linarith
  have h4L_pos : (0 : ℝ) < 4 * (L : ℝ) := by positivity
  rw [div_le_iff₀ h4L_pos]
  have hpowR : ((n : ℝ) ^ (2 ^ L : ℕ)) ≤ (4 * (L : ℝ) * (N : ℝ)) ^ (2 ^ L - 1 : ℕ) := by
    exact_mod_cast hpow
  have hrpow := Real.rpow_le_rpow (by positivity) hpowR
    (show (0 : ℝ) ≤ 1 / ((2 : ℝ) ^ L - 1) by positivity)
  have hLHS : ((n : ℝ) ^ (2 ^ L : ℕ)) ^ (1 / ((2 : ℝ) ^ L - 1)) =
      (n : ℝ) ^ (1 + 1 / ((2 : ℝ) ^ L - 1)) := by
    rw [← Real.rpow_natCast (n : ℝ) (2 ^ L), ← Real.rpow_mul (by positivity)]
    congr 1
    field_simp
    push_cast; ring
  have hRHS : ((4 * (L : ℝ) * (N : ℝ)) ^ (2 ^ L - 1 : ℕ)) ^ (1 / ((2 : ℝ) ^ L - 1)) =
      4 * (L : ℝ) * (N : ℝ) := by
    rw [← Real.rpow_natCast _ (2 ^ L - 1), ← Real.rpow_mul (by positivity)]
    have hcast : ((2 ^ L - 1 : ℕ) : ℝ) = (2 : ℝ) ^ L - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ L)]; simp
    rw [hcast, mul_one_div_cancel (ne_of_gt hden_pos), Real.rpow_one]
  rw [hLHS, hRHS] at hrpow
  linarith

/-- Lemma 33 (logarithmic form): for `1 ≤ n ≤ N` and `L = chiMin 2 n N`,
`Real.log n ≤ (2 ^ L - 1) * Real.log (4 * L * N / n)`. -/
public theorem lemma33_log_bound {n N : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) :
    let L := chiMin 2 n N
    Real.log n ≤ ((2 ^ L - 1 : ℕ) : ℝ) * Real.log (4 * (L : ℝ) * (N : ℝ) / (n : ℝ)) := by
  intro L
  have hpow := section5_3_power_bound hn hnN
  have hLpos : 1 ≤ L := by
    obtain ⟨f, hlinj, hfchi⟩ := exists_linjection_chi_eq_chiMin (m := 2) (by decide) hnN
    obtain ⟨A, -, rfl⟩ := exists_map_of_isLinjection (by omega : 1 ≤ N) hlinj
    rw [show L = chi (funcOfMap A) from hfchi.symm]
    let a0 : Fin 2 → Fin n := fun _ => ⟨0, by omega⟩
    exact chi_pos_of_exists_true ⟨mkNOFInput a0 (A a0), funcOfMap_mkNOFInput_self A a0⟩
  have h1 : (n : ℝ) ≤ (4 * (L : ℝ) * (N : ℝ) / (n : ℝ)) ^ (2 ^ L - 1) := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hpowR : (n : ℝ) ^ (2 ^ L) ≤ (4 * (L : ℝ) * (N : ℝ)) ^ (2 ^ L - 1) := by
      exact_mod_cast hpow
    rw [div_pow, le_div_iff₀ (by positivity)]
    have hexp : 1 + (2 ^ L - 1) = 2 ^ L := by
      have : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
      omega
    calc (n : ℝ) * (n : ℝ) ^ (2 ^ L - 1)
        = (n : ℝ) ^ (1 + (2 ^ L - 1)) := by rw [pow_add, pow_one]
      _ = (n : ℝ) ^ (2 ^ L) := by rw [hexp]
      _ ≤ (4 * (L : ℝ) * (N : ℝ)) ^ (2 ^ L - 1) := hpowR
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog := Real.log_le_log hn_pos h1
  rwa [Real.log_pow] at hlog

/-- Helper arithmetic bound: `4 * L ≤ 2 ^ (L + 1)` and `L + 1 ≤ 2 ^ L` for all `L ≥ 1`. -/
private lemma four_mul_le_two_pow_succ {L : ℕ} (hL : 1 ≤ L) : 4 * L ≤ 2 ^ (L + 1) := by
  induction L with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · decide
    · have hih := ih hk
      rw [pow_succ]
      omega

private lemma add_one_le_two_pow {L : ℕ} (hL : 1 ≤ L) : L + 1 ≤ 2 ^ L := by
  induction L with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · decide
    · have hih := ih hk
      rw [pow_succ]
      omega

/-- Lemma 33 (explicit `Ω(log log n)` lower bound for `χ_3(n, n)`):
for every `n ≥ 1`, `n ≤ 2 ^ (2 ^ (2 * chiMin 2 n n))`, and hence
`Nat.clog 2 (Nat.clog 2 n) ≤ 2 * chiMin 2 n n`. -/
public theorem lemma33_chi3_nn_lower {n : ℕ} (hn : 1 ≤ n) :
    n ≤ 2 ^ (2 ^ (2 * chiMin 2 n n)) ∧
      Nat.clog 2 (Nat.clog 2 n) ≤ 2 * chiMin 2 n n := by
  set L := chiMin 2 n n
  have hLpos : 1 ≤ L := by
    obtain ⟨f, hlinj, hfchi⟩ := exists_linjection_chi_eq_chiMin (m := 2) (by decide) (le_refl n)
    obtain ⟨A, -, rfl⟩ := exists_map_of_isLinjection hn hlinj
    rw [show L = chi (funcOfMap A) from hfchi.symm]
    let a0 : Fin 2 → Fin n := fun _ => ⟨0, by omega⟩
    exact chi_pos_of_exists_true ⟨mkNOFInput a0 (A a0), funcOfMap_mkNOFInput_self A a0⟩
  have hpow := section5_3_power_bound hn (le_refl n)
  have h2L : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
  have hn_le_4L : n ≤ (4 * L) ^ (2 ^ L - 1) := by
    have h1 : n * n ^ (2 ^ L - 1) = n ^ (2 ^ L) := by
      rw [← pow_succ', Nat.sub_add_cancel h2L]
    have h2 : (4 * L * n) ^ (2 ^ L - 1) = (4 * L) ^ (2 ^ L - 1) * n ^ (2 ^ L - 1) :=
      mul_pow (4 * L) n (2 ^ L - 1)
    rw [← h1, h2] at hpow
    exact Nat.le_of_mul_le_mul_right hpow (Nat.pow_pos hn)
  have hn_tower : n ≤ 2 ^ (2 ^ (2 * L)) := by
    calc n ≤ (4 * L) ^ (2 ^ L - 1) := hn_le_4L
      _ ≤ (4 * L) ^ (2 ^ L) := Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
      _ ≤ (2 ^ (L + 1)) ^ (2 ^ L) := Nat.pow_le_pow_left (four_mul_le_two_pow_succ hLpos) _
      _ = 2 ^ ((L + 1) * 2 ^ L) := (Nat.pow_mul 2 (L + 1) (2 ^ L)).symm
      _ ≤ 2 ^ (2 ^ L * 2 ^ L) :=
          Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (add_one_le_two_pow hLpos))
      _ = 2 ^ (2 ^ (2 * L)) := by rw [← pow_add, two_mul]
  refine ⟨hn_tower, ?_⟩
  have h1 : Nat.clog 2 n ≤ 2 ^ (2 * L) := Nat.clog_le_of_le_pow hn_tower
  exact Nat.clog_le_of_le_pow h1

/-- Headline Section 5.3 NOF lower bound for ALL 2-dimensional permutations (Latin squares):
for every `n ≥ 1` and every 2-dimensional permutation `f : (Fin 3 → Fin n) → Bool`,
`Nat.clog 2 (Nat.clog 2 (Nat.clog 2 n)) ≤ (NOF.Protocol.ecomplexityFun f).toNat + 1`
(i.e. `D_3(f) = Ω(log log log n)`). -/
public theorem nof_lower_bound_all_2d_permutations {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin 3 → Fin n) → Bool} (hf : IsPermutation f) :
    Nat.clog 2 (Nat.clog 2 (Nat.clog 2 n)) ≤ (NOF.Protocol.ecomplexityFun f).toNat + 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hfin : NOF.Protocol.ecomplexityFun f ≠ ⊤ := by
    have hup := theorem5_upper (i₀ := (0 : Fin 3)) (hf 0)
    exact ne_top_of_le_ne_top (by simp) hup
  set d := (NOF.Protocol.ecomplexityFun f).toNat
  have hd_eq : (d : ℕ∞) = NOF.Protocol.ecomplexityFun f := ENat.natCast_toNat hfin
  have hchi_le : chi f ≤ 2 ^ d := by
    have hlo : (Nat.clog 2 (chi f) : ℕ∞) ≤ d := by rw [hd_eq]; exact theorem5_lower f
    have hclog : Nat.clog 2 (chi f) ≤ d := by exact_mod_cast hlo
    exact (Nat.le_pow_clog (by decide) (chi f)).trans (Nat.pow_le_pow_right (by decide) hclog)
  let eDom : ∀ j : Fin 3, NOFDomain 2 n n j ≃ Fin n := fun j =>
    Equiv.cast (NOFDomain_eq_self j)
  let g : (∀ i : Fin 3, NOFDomain 2 n n i) → Bool := fun v => f (fun j => eDom j (v j))
  have hchiMin_le : chiMin 2 n n ≤ chi f := by
    have hlinj : IsLinjection g := by
      refine ⟨fun a => ?_, fun i a u v hu hv hgu hgv => ?_⟩
      · let a' : NOF.View (fun _ : Fin 3 => Fin n) (Fin.last 2) := fun j => eDom j.1 (a j)
        obtain ⟨u, ⟨hu_view, hu_eval⟩, hu_uniq⟩ := hf (Fin.last 2) a'
        refine ⟨fun j => (eDom j).symm (u j), ⟨?_, ?_⟩, ?_⟩
        · funext j; simp only [NOF.view]
          have := congrFun hu_view j
          simp only [NOF.view, a'] at this
          rw [this, Equiv.symm_apply_apply]
        · simpa only [g, Equiv.apply_symm_apply] using hu_eval
        · rintro v ⟨hv_view, hv_eval⟩
          have hv_eq := hu_uniq (fun j => eDom j (v j))
            ⟨funext fun j => by
              have := congrFun hv_view j
              simp only [NOF.view, a'] at this ⊢
              rw [this], hv_eval⟩
          funext j
          exact (eDom j).injective (by simpa only [Equiv.apply_symm_apply] using congrFun hv_eq j)
      · let a' : NOF.View (fun _ : Fin 3 => Fin n) i := fun j => eDom j.1 (a j)
        obtain ⟨_, _, hu_uniq⟩ := hf i a'
        have hu' : (fun j => eDom j (u j)) ∈ Line i a' ∧ f (fun j => eDom j (u j)) = true :=
          ⟨funext fun j => by simpa [NOF.view, a'] using congrArg (eDom j.1) (congrFun hu j), hgu⟩
        have hv' : (fun j => eDom j (v j)) ∈ Line i a' ∧ f (fun j => eDom j (v j)) = true :=
          ⟨funext fun j => by simpa [NOF.view, a'] using congrArg (eDom j.1) (congrFun hv j), hgv⟩
        have heq := (hu_uniq _ hu').trans (hu_uniq _ hv').symm
        funext j
        exact (eDom j).injective (congrFun heq j)
    have hchi_eq : chi g ≤ chi f := by
      obtain ⟨C, hC, hCcov⟩ := exists_cover_eq_chi f
      let C' : Fin (chi f) → Set (∀ j : Fin 3, NOFDomain 2 n n j) :=
        fun r => {v | (fun j => eDom j (v j)) ∈ C r}
      refine chi_le_of_cover C' (fun r => ?_) ?_
      · refine ⟨?_, fun v hv => (hC r).2 hv⟩
        obtain ⟨φ, hφ⟩ := NOF.isCylinderIntersection_iff.mp (hC r).1
        rw [NOF.isCylinderIntersection_iff]
        refine ⟨fun i a => φ i (fun j => eDom j.1 (a j)), ?_⟩
        ext v
        simp only [C', Set.mem_ofPred_eq, hφ, NOF.mem_cylinderIntersection]
        rfl
      · ext v
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, C', g]
        have := congrFun (congrArg Membership.mem hCcov) (fun j => eDom j (v j))
        simpa [Set.mem_iUnion] using this
    exact (chiMin_le_chi hlinj).trans hchi_eq
  have h2 := (lemma33_chi3_nn_lower hn).2
  have hle : Nat.clog 2 (Nat.clog 2 n) ≤ 2 ^ (d + 1) := by
    calc Nat.clog 2 (Nat.clog 2 n) ≤ 2 * chiMin 2 n n := h2
      _ ≤ 2 * chi f := Nat.mul_le_mul_left 2 hchiMin_le
      _ ≤ 2 * 2 ^ d := Nat.mul_le_mul_left 2 hchi_le
      _ = 2 ^ (d + 1) := by rw [pow_succ']
  exact Nat.clog_le_of_le_pow hle

/-- Theorem 18 (lower bound direction, deduced from Corollary 34): for every `0 < ε ≤ 1/2`,
for all sufficiently large `n` (specifically `(n : ℝ) ^ ε ≥ 4 * (Nat.clog 2 ⌈1 / (2 * ε)⌉₊ + 2)`),
any `N ≤ ⌊(n : ℝ) ^ (1 + ε)⌋₊` with `n ≤ N` satisfies
`Real.logb 2 (1 / (2 * ε)) ≤ chiMin 2 n N`. -/
public theorem theorem18_lower_bound {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 2)
    {n N : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N) (hN_le : (N : ℝ) ≤ (n : ℝ) ^ (1 + ε))
    (hn_large : 4 * ((Nat.clog 2 ⌈1 / (2 * ε)⌉₊ + 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ ε) :
    Real.logb 2 (1 / (2 * ε)) ≤ (chiMin 2 n N : ℝ) := by
  set L := chiMin 2 n N
  by_contra hlt
  push Not at hlt
  have hLpos : 1 ≤ L := by
    obtain ⟨f, hlinj, hfchi⟩ := exists_linjection_chi_eq_chiMin (m := 2) (by decide) hnN
    obtain ⟨A, -, rfl⟩ := exists_map_of_isLinjection (by omega : 1 ≤ N) hlinj
    rw [show L = chi (funcOfMap A) from hfchi.symm]
    let a0 : Fin 2 → Fin n := fun _ => ⟨0, by omega⟩
    exact chi_pos_of_exists_true ⟨mkNOFInput a0 (A a0), funcOfMap_mkNOFInput_self A a0⟩
  have h2L_lt : (2 : ℝ) ^ L < 1 / (2 * ε) := by
    have hpos : 0 < 1 / (2 * ε) := by positivity
    have h1 := (Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) hpos).mp hlt
    simpa [Real.rpow_natCast] using h1
  have hL_le_clog : L ≤ Nat.clog 2 ⌈1 / (2 * ε)⌉₊ := by
    have hceil : (2 : ℝ) ^ L < (⌈1 / (2 * ε)⌉₊ : ℝ) := lt_of_lt_of_le h2L_lt (Nat.le_ceil _)
    have hnat : 2 ^ L < ⌈1 / (2 * ε)⌉₊ := by exact_mod_cast hceil
    have hle_pow : 2 ^ L ≤ 2 ^ Nat.clog 2 ⌈1 / (2 * ε)⌉₊ :=
      hnat.le.trans (Nat.le_pow_clog (by decide) _)
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle_pow
  have h4L_le : 4 * (L : ℝ) ≤ (n : ℝ) ^ ε := by
    have : (L : ℝ) ≤ (Nat.clog 2 ⌈1 / (2 * ε)⌉₊ + 2 : ℕ) := by
      exact_mod_cast (by omega : L ≤ Nat.clog 2 ⌈1 / (2 * ε)⌉₊ + 2)
    linarith
  have hcor := corollary34 (by omega : 1 ≤ n) hnN hLpos le_rfl
  have hcor' : (n : ℝ) ^ (1 + 1 / ((2 : ℝ) ^ L - 1)) ≤ 4 * (L : ℝ) * (N : ℝ) := by
    have h4L_pos : (0 : ℝ) < 4 * (L : ℝ) := by positivity
    linarith [(div_le_iff₀ h4L_pos).mp hcor]
  have hRHS_le : 4 * (L : ℝ) * (N : ℝ) ≤ (n : ℝ) ^ (1 + 2 * ε) := by
    calc 4 * (L : ℝ) * (N : ℝ)
        ≤ (n : ℝ) ^ ε * (n : ℝ) ^ (1 + ε) :=
          mul_le_mul h4L_le hN_le (by positivity) (by positivity)
      _ = (n : ℝ) ^ (ε + (1 + ε)) := (Real.rpow_add (by positivity) _ _).symm
      _ = (n : ℝ) ^ (1 + 2 * ε) := by ring_nf
  have hpow_le : (n : ℝ) ^ (1 + 1 / ((2 : ℝ) ^ L - 1)) ≤ (n : ℝ) ^ (1 + 2 * ε) :=
    hcor'.trans hRHS_le
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hexp_le : 1 + 1 / ((2 : ℝ) ^ L - 1) ≤ 1 + 2 * ε :=
    (Real.rpow_le_rpow_left_iff hn1).mp hpow_le
  have h2L_ge : (1 : ℝ) ≤ (2 : ℝ) ^ L - 1 := by
    have : (2 : ℕ) ≤ 2 ^ L := by
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hLpos
    have : (2 : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast this
    linarith
  have hdiv_le : 1 / ((2 : ℝ) ^ L - 1) ≤ 2 * ε := by linarith
  have hmul : 1 ≤ 2 * ε * ((2 : ℝ) ^ L - 1) :=
    (div_le_iff₀ (by linarith)).mp hdiv_le
  have h2L_lt' : 2 * ε * (2 : ℝ) ^ L < 1 := by
    have hpos : 0 < 2 * ε := by positivity
    exact (lt_div_iff₀' hpos).mp h2L_lt
  linarith

/-- Quantitative Theorem 30 / `k = 3` Theorem 32 derivation from any tower-height triangle removal
bound (such as Fox's Lemma 31 with `C = 405`): if every graph on `v` vertices that is `ε`-far from
triangle-free (`0 < ε ≤ 1/2`) has at least `v^3 / 2 ↑↑ (C * ⌈log₂ ⌈1/ε⌉₊⌉)` triangles, then for
`t ≥ 1` with `C * t + 1 ≤ Nat.logStar n - 1`,
`ᾱ_3(n, N) < (2 * n + N) ^ 2 / 2 ^ t` (and for `N = n`, `α_3(n, n) < 9 * n ^ 2 / 2 ^ t`). -/
public theorem theorem30_from_tower_removal {C : ℕ}
    (hRemoval : ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ},
      0 < ε → ε ≤ 1 / 2 → G.FarFromTriangleFree ε →
        ((Fintype.card V : ℝ) ^ 3) / (Nat.twoTower (C * Nat.clog 2 ⌈1 / ε⌉₊) : ℝ) ≤
          (G.cliqueFinset 3).card)
    {n N t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t)
    (ht_tower : C * t + 1 ≤ Nat.logStar n - 1) :
    (barAlpha3 n N : ℝ) < ((2 * n + N : ℕ) ^ 2 : ℝ) / (2 : ℝ) ^ t := by
  classical
  by_contra hge
  push Not at hge
  set ε : ℝ := 1 / (2 : ℝ) ^ t
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 2 := by
    simp only [ε]
    have h2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ t := by
      exact_mod_cast Nat.pow_le_pow_right (by decide) ht
    have h2' : (2 : ℝ) ≤ (2 : ℝ) ^ t := by simpa using h2
    exact one_div_le_one_div_of_le (by norm_num) h2'
  have hne : {c : ℕ | ∃ T : Finset (Fin n × Fin n × Fin N),
      IsEdgeDisjointTriFamily T ∧ IsGStarFree T ∧ T.card = c}.Nonempty :=
    ⟨0, ∅, ⟨fun _ h => False.elim (Finset.notMem_empty _ h),
      fun _ h => False.elim (Finset.notMem_empty _ h),
      fun _ h => False.elim (Finset.notMem_empty _ h)⟩,
      fun _ _ _ ⟨_, hw⟩ _ _ => False.elim (Finset.notMem_empty _ hw), rfl⟩
  have hbdd : BddAbove {c : ℕ | ∃ T : Finset (Fin n × Fin n × Fin N),
      IsEdgeDisjointTriFamily T ∧ IsGStarFree T ∧ T.card = c} :=
    ⟨Fintype.card (Fin n × Fin n × Fin N), fun _ ⟨T, _, _, hc⟩ => hc ▸ T.card_le_univ⟩
  have hmem : barAlpha3 n N ∈ {c : ℕ | ∃ T : Finset (Fin n × Fin n × Fin N),
      IsEdgeDisjointTriFamily T ∧ IsGStarFree T ∧ T.card = c} := by
    rw [barAlpha3_eq_sSup_triFamily]
    exact Nat.sSup_mem hne hbdd
  obtain ⟨T, hdisj, hstar, hTcard⟩ := hmem
  have hbridge := triFamilyGraph_triangles_and_removal T hdisj hstar
  have hcardV : Fintype.card (TriVertex n N) = 2 * n + N := card_triVertex n N
  have hfar : (triFamilyGraph T).FarFromTriangleFree ε := by
    rw [SimpleGraph.farFromTriangleFree_iff]
    intro F' _ hF'le hF'free
    have hrem := hbridge.2 F' hF'le hF'free
    have hsub_le : F'.edgeFinset.card ≤ (triFamilyGraph T).edgeFinset.card :=
      Finset.card_le_card fun e he =>
        SimpleGraph.mem_edgeFinset.mpr
          (SimpleGraph.edgeSet_mono hF'le (SimpleGraph.mem_edgeFinset.mp he))
    rw [hcardV]
    simpa only [Nat.cast_pow] using
      (calc ε * ((2 * n + N : ℕ) ^ 2 : ℝ)
          = ((2 * n + N : ℕ) ^ 2 : ℝ) / (2 : ℝ) ^ t := by simp only [ε]; ring
        _ ≤ (barAlpha3 n N : ℝ) := hge
        _ = (T.card : ℝ) := by exact_mod_cast hTcard.symm
        _ ≤ (((triFamilyGraph T).edgeFinset.card - F'.edgeFinset.card : ℕ) : ℝ) := by
            exact_mod_cast hrem
        _ = ((triFamilyGraph T).edgeFinset.card - F'.edgeFinset.card : ℝ) := by
            rw [Nat.cast_sub hsub_le])
  have htr := hRemoval (triFamilyGraph T) hε_pos hε_le hfar
  rw [hcardV, hbridge.1] at htr
  -- Upper bound `T.card ≤ n^2` since `(r, c)` uniquely determines `b` in `T`.
  have hT_le_n2 : T.card ≤ n ^ 2 := by
    have hinj : Set.InjOn (fun p : Fin n × Fin n × Fin N => (p.1, p.2.1)) (T : Set _) := by
      intro t₁ ht₁ t₂ ht₂ hEq
      have h' := Prod.mk.inj hEq
      exact hdisj.1 t₁ ht₁ t₂ ht₂ h'.1 h'.2
    calc T.card = (T.image (fun p => (p.1, p.2.1))).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_le_univ _
      _ = n ^ 2 := by simp [pow_two]
  -- Evaluate `Nat.clog 2 ⌈1 / ε⌉₊ = t`.
  have hceil_eq : ⌈1 / ε⌉₊ = 2 ^ t := by
    simp only [ε, one_div_one_div]
    exact_mod_cast Nat.ceil_natCast (2 ^ t)
  have hclog_eq : Nat.clog 2 ⌈1 / ε⌉₊ = t := by
    rw [hceil_eq, Nat.clog_pow 2 t (by decide)]
  rw [hclog_eq] at htr
  -- Show `Nat.twoTower (C * t) < n`, contradicting `(2n + N)^3 / twoTower (C * t) ≤ T.card ≤ n^2`.
  have htower_lt : Nat.twoTower (C * t) < n := by
    have hlt1 : Nat.twoTower (Nat.logStar n - 1) < n :=
      Nat.twoTower_logStar_pred_lt (by omega)
    have hle1 : Nat.twoTower (C * t) ≤ Nat.twoTower (Nat.logStar n - 1) :=
      Nat.twoTower_monotone (by omega)
    exact lt_of_le_of_lt hle1 hlt1
  have hV_ge : 2 * n ≤ 2 * n + N := Nat.le_add_right _ _
  have htow_pos : (0 : ℝ) < (Nat.twoTower (C * t) : ℝ) := by
    exact_mod_cast Nat.twoTower_pos (C * t)
  have hcomb : ((2 * n + N : ℕ) ^ 3 : ℝ) ≤ (n ^ 2 : ℝ) * (Nat.twoTower (C * t) : ℝ) := by
    have h1 := (div_le_iff₀ htow_pos).mp htr
    have h2 : (T.card : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hT_le_n2
    nlinarith
  have hcomb_nat : (2 * n + N) ^ 3 ≤ n ^ 2 * Nat.twoTower (C * t) := by
    exact_mod_cast hcomb
  have h2n3 : 8 * n ^ 3 ≤ (2 * n + N) ^ 3 := by
    have : (2 * n) ^ 3 ≤ (2 * n + N) ^ 3 := Nat.pow_le_pow_left hV_ge 3
    linarith [show (2 * n) ^ 3 = 8 * n ^ 3 by ring]
  have hn2_pos : 0 < n ^ 2 := by positivity
  have : 8 * n ^ 3 < n ^ 2 * n := by
    calc 8 * n ^ 3 ≤ (2 * n + N) ^ 3 := h2n3
      _ ≤ n ^ 2 * Nat.twoTower (C * t) := hcomb_nat
      _ < n ^ 2 * n := Nat.mul_lt_mul_of_pos_left htower_lt hn2_pos
  have : n ^ 2 * n = n ^ 3 := by ring
  omega

end Papers.lipics_itcs_2019_54
