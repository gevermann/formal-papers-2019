module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasamin Nazari, "Sparse Hopsets in
   Congested Clique", arXiv:1911.07154, https://arxiv.org/abs/1911.07154. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1911_07154.HopsetMath

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6: Single-Scale Cohen-Style MPC Hopset Algebra and Stretch Induction

This module formalizes the deterministic single-scale hopset matrices, edge-count bounds, and
inductive stretch invariants for the sublinear-memory MPC hopset construction of Section 6 of
Yasamin Nazari, *Sparse Hopsets in Congested Clique* (`arXiv:1911.07154`, `main.tex:309-313`).

Unlike Algorithm 1 in Congested Clique (which places recursive Huang–Pettie hopsets inside small
clusters to achieve size `Õ(n^{1 + 1/(2k)})`), the Section 6 MPC construction adds:
1. exact `(2β + 1)`-hop cliques inside every small cluster (`|C| < ⌊√n⌋`),
2. exact `(4β + 1)`-hop stars centered at every big cluster (`|C| ≥ ⌊√n⌋`), and
3. an exact `(4β + 1)`-hop clique between all big cluster centers `bigCentersOf out`.

Because small clusters use exact 1-hop cliques (`β' = 1`, `δ = 0`), the resulting hopbound drops
to `mpcHopBound n Wmax ε = 2 * alg1SegCount n Wmax ε + 5 = O((log n · log(n · Wmax)) / ε)`
(`= O(log² n / ε)` for polynomial edge weights `Wmax = n^{O(1)}`).

## Main definitions

* `mpcHopBound`, `mpcScaleFailExp`, `mpcLddM`, `mpcLddT`, `mpcLddAlpha`: Section 6 parameters.
* `mpcSmallClusterAdj`, `mpcScaleSmallAdj`, `mpcBigCliqueAdj`, `mpcScaleHopsetAdj`: exact
  single-scale Cohen-style MPC hopset adjacency matrices.
* `MpcScaleInv`: per-scale invariant maintained across scales `0, ..., alg1ScaleCount n Wmax`.

## Main results

* `edgeCount_mpcScaleHopsetAdj_le`: single-scale edge count `≤ T · n^{3/2} + T · n + 9 · T² · n`.
* `mpcScaleInv_zero`: base case `κ = 0` of `MpcScaleInv`.
* `mpcScaleStep_invariant`: inductive scale-`κ → κ + 1` stretch and validity theorem.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_1911_07154

universe u

/-! ### Section 6 Parameters (`main.tex:309-313`) -/

/-- Explicit hopbound `β = 2 * alg1SegCount n Wmax ε + 5` of the Section 6 MPC hopset
(`main.tex:309-312`), which is `O((log n · log(n · Wmax)) / ε)` (`= O(log² n / ε)` for
polynomial edge weights `Wmax = n^{O(1)}`). -/
@[expose]
noncomputable def mpcHopBound (n : ℕ) (Wmax ε : ℝ) : ℕ :=
  2 * alg1SegCount n Wmax ε + 5

/-- The Section 6 MPC hopbound is always at least `1`. -/
theorem one_le_mpcHopBound (n : ℕ) (Wmax ε : ℝ) : 1 ≤ mpcHopBound n Wmax ε := by
  unfold mpcHopBound; omega

/-- Per-scale failure exponent `c_s = c + ⌈log_n(Rmax + 1)⌉` ensuring a union bound of at most
`n⁻ᶜ` across all `Rmax + 1` sequential distance scales. -/
@[expose]
noncomputable def mpcScaleFailExp (n : ℕ) (Wmax : ℝ) (c : ℕ) : ℕ :=
  c + Nat.clog n (alg1ScaleCount n Wmax + 1)

/-- Explicit formula for `mpcScaleFailExp`. -/
theorem mpcScaleFailExp_eq (n : ℕ) (Wmax : ℝ) (c : ℕ) :
    mpcScaleFailExp n Wmax c = c + Nat.clog n (alg1ScaleCount n Wmax + 1) :=
  rfl

/-- `mpcScaleFailExp` is always at least `c`. -/
theorem le_mpcScaleFailExp (n : ℕ) (Wmax : ℝ) (c : ℕ) : c ≤ mpcScaleFailExp n Wmax c := by
  unfold mpcScaleFailExp; omega

/-- Discrete MPX truncation parameter `M = ⌈(4(2β + 1) + 1)(log n + 3)⌉` for Section 6. -/
@[expose]
noncomputable def mpcLddM (n : ℕ) (Wmax ε : ℝ) : ℕ :=
  Nat.ceil (((4 * (2 * mpcHopBound n Wmax ε + 1) + 1 : ℕ) : ℝ) * (Real.log (n : ℝ) + 3))

/-- Number of independent LDD repetitions `T = ⌈4(c_s + 1) log n⌉` per scale in Section 6. -/
@[expose]
noncomputable def mpcLddT (n : ℕ) (Wmax : ℝ) (c : ℕ) : ℕ :=
  Nat.ceil (4 * ((mpcScaleFailExp n Wmax c + 1 : ℕ) : ℝ) * Real.log (n : ℝ))

/-- Discrete MPX geometric rate parameter `α = 1 / (4(2β + 1) + 1)` for Section 6. -/
@[expose]
noncomputable def mpcLddAlpha (n : ℕ) (Wmax ε : ℝ) : ℝ :=
  1 / ((4 * (2 * mpcHopBound n Wmax ε + 1) + 1 : ℕ) : ℝ)

/-- Positivity of `mpcLddAlpha`. -/
theorem mpcLddAlpha_pos (n : ℕ) (Wmax ε : ℝ) : 0 < mpcLddAlpha n Wmax ε := by
  unfold mpcLddAlpha; positivity

/-! ### Single-Scale Cohen-Style Hopset Matrices (`main.tex:309-310`) -/

/-- Exact `ℓ_small`-hop clique adjacency matrix on a single small cluster `C` (`|C| < ⌊√n⌋`),
retaining only entries at most `Wcap`. -/
@[expose]
noncomputable def mpcSmallClusterAdj {V : Type u} [Fintype V] [DecidableEq V]
    (A : V → V → ℝ≥0∞) (C : Finset V) (ℓ_small : ℕ) (Wcap : ℝ) (u v : V) : ℝ≥0∞ := by
  classical
  exact if u = v then 0
  else if h : C.card < Nat.sqrt (Fintype.card V) ∧ u ∈ C ∧ v ∈ C then
    let d := hopDist ((graphOfAdj A).induce (C : Set V))
      (inducedWeight (C := (C : Set V)) (weightOfAdj A)) ℓ_small ⟨u, h.2.1⟩ ⟨v, h.2.2⟩
    if d ≤ ENNReal.ofReal Wcap then d else ⊤
  else ⊤

/-- Combined adjacency matrix of all small-cluster exact `ℓ_small`-hop cliques across `T` runs. -/
@[expose]
noncomputable def mpcScaleSmallAdj {V : Type u} [Fintype V] [DecidableEq V] {T : ℕ}
    (A : V → V → ℝ≥0∞) (out : V → Fin T → V) (ℓ_small : ℕ) (Wcap : ℝ) (u v : V) : ℝ≥0∞ :=
  if u = v then 0
  else ⨅ (t : Fin T) (c : V), mpcSmallClusterAdj A (runCluster out t c) ℓ_small Wcap u v

/-- Exact `ℓ_big`-hop clique adjacency matrix between all big cluster centers `bigCentersOf out`
(retaining entries at most `Wcap`). -/
@[expose]
noncomputable def mpcBigCliqueAdj {V : Type u} [Fintype V] [LinearOrder V] {T : ℕ}
    (A : V → V → ℝ≥0∞) (out : V → Fin T → V) (ℓ_big : ℕ) (Wcap : ℝ) (u v : V) : ℝ≥0∞ := by
  classical
  exact if u = v then 0
  else if u ∈ bigCentersOf out ∧ v ∈ bigCentersOf out ∧
      hopDist (graphOfAdj A) (weightOfAdj A) ℓ_big u v ≤ ENNReal.ofReal Wcap then
    hopDist (graphOfAdj A) (weightOfAdj A) ℓ_big u v
  else ⊤

/-- Full Section 6 single-scale hopset adjacency matrix combining small-cluster cliques,
big-cluster stars, and the big-center clique (`main.tex:309-310`). -/
@[expose]
noncomputable def mpcScaleHopsetAdj {V : Type u} [Fintype V] [LinearOrder V] {T : ℕ}
    (A : V → V → ℝ≥0∞) (out : V → Fin T → V) (ℓ_small ℓ_big : ℕ) (Wcap : ℝ) (u v : V) : ℝ≥0∞ :=
  minAdj (mpcScaleSmallAdj A out ℓ_small Wcap)
    (minAdj (scaleStarAdj A out ℓ_big Wcap) (mpcBigCliqueAdj A out ℓ_big Wcap)) u v

/-- Symmetry of `mpcSmallClusterAdj`. -/
theorem mpcSmallClusterAdj_symm {V : Type u} [Fintype V] [DecidableEq V]
    (A : V → V → ℝ≥0∞) (C : Finset V) (ℓ_small : ℕ) (Wcap : ℝ) (u v : V) :
    mpcSmallClusterAdj A C ℓ_small Wcap u v = mpcSmallClusterAdj A C ℓ_small Wcap v u := by
  classical
  unfold mpcSmallClusterAdj
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, Ne.symm huv, ↓reduceIte]
    by_cases h1 : C.card < Nat.sqrt (Fintype.card V) ∧ u ∈ C ∧ v ∈ C
    · have h2 : C.card < Nat.sqrt (Fintype.card V) ∧ v ∈ C ∧ u ∈ C := ⟨h1.1, h1.2.2, h1.2.1⟩
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
      simp only [hopDist_comm ((graphOfAdj A).induce (C : Set V))
        (inducedWeight (C := (C : Set V)) (weightOfAdj A)) ℓ_small ⟨v, h2.2.1⟩ ⟨u, h2.2.2⟩]
    · have h2 : ¬ (C.card < Nat.sqrt (Fintype.card V) ∧ v ∈ C ∧ u ∈ C) :=
        fun h ↦ h1 ⟨h.1, h.2.2, h.2.1⟩
      rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]

/-- Symmetry of `mpcScaleSmallAdj`. -/
theorem mpcScaleSmallAdj_symm {V : Type u} [Fintype V] [DecidableEq V] {T : ℕ}
    (A : V → V → ℝ≥0∞) (out : V → Fin T → V) (ℓ_small : ℕ) (Wcap : ℝ) (u v : V) :
    mpcScaleSmallAdj A out ℓ_small Wcap u v = mpcScaleSmallAdj A out ℓ_small Wcap v u := by
  unfold mpcScaleSmallAdj
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, Ne.symm huv, ↓reduceIte]
    exact iInf_congr fun t ↦ iInf_congr fun c ↦ mpcSmallClusterAdj_symm A _ ℓ_small Wcap u v

/-- Symmetry of `mpcBigCliqueAdj`. -/
theorem mpcBigCliqueAdj_symm {V : Type u} [Fintype V] [LinearOrder V] {T : ℕ}
    (A : V → V → ℝ≥0∞) (out : V → Fin T → V) (ℓ_big : ℕ) (Wcap : ℝ) (u v : V) :
    mpcBigCliqueAdj A out ℓ_big Wcap u v = mpcBigCliqueAdj A out ℓ_big Wcap v u := by
  classical
  unfold mpcBigCliqueAdj
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, Ne.symm huv, ↓reduceIte,
      hopDist_comm (graphOfAdj A) (weightOfAdj A) ℓ_big v u, and_left_comm]

/-- Symmetry of `mpcScaleHopsetAdj`. -/
theorem mpcScaleHopsetAdj_symm {V : Type u} [Fintype V] [LinearOrder V] {T : ℕ}
    (A : V → V → ℝ≥0∞) (out : V → Fin T → V) (ℓ_small ℓ_big : ℕ) (Wcap : ℝ) (u v : V) :
    mpcScaleHopsetAdj A out ℓ_small ℓ_big Wcap u v =
      mpcScaleHopsetAdj A out ℓ_small ℓ_big Wcap v u :=
  minAdj_symm (mpcScaleSmallAdj_symm A out ℓ_small Wcap)
    (minAdj_symm (scaleStarAdj_symm A out ℓ_big Wcap)
      (mpcBigCliqueAdj_symm A out ℓ_big Wcap)) u v

/-- Zero-diagonal property of `mpcScaleHopsetAdj`. -/
theorem mpcScaleHopsetAdj_diag {V : Type u} [Fintype V] [LinearOrder V] {T : ℕ}
    (A : V → V → ℝ≥0∞) (out : V → Fin T → V) (ℓ_small ℓ_big : ℕ) (Wcap : ℝ) (u : V) :
    mpcScaleHopsetAdj A out ℓ_small ℓ_big Wcap u u = 0 :=
  minAdj_diag (by intro x; simp [mpcScaleSmallAdj])
    (minAdj_diag (scaleStarAdj_self A out ℓ_big Wcap) (by intro x; simp [mpcBigCliqueAdj])) u

/-! ### Single-Scale Edge-Count Bound (`main.tex:309-312`) -/

/-- Single-scale MPC hopset edge-count bound:
`edgeCount H_κ ≤ T · n^{3/2} + T · n + 9 · T² · n`. -/
theorem edgeCount_mpcScaleHopsetAdj_le {V : Type u} [Fintype V] [LinearOrder V] {T : ℕ}
    (hn : 2 ≤ Fintype.card V) (A : V → V → ℝ≥0∞) (out : V → Fin T → V)
    (ℓ_small ℓ_big : ℕ) (Wcap : ℝ) :
    let n := Fintype.card V
    (edgeCount (graphOfAdj (mpcScaleHopsetAdj A out ℓ_small ℓ_big Wcap)) : ℝ) ≤
      (T : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) + (T : ℝ) * (n : ℝ) + 9 * (T : ℝ) ^ 2 * (n : ℝ) := by
  classical
  intro n
  have hn1 : 1 ≤ n := by omega
  have heq_f : ∀ H : SimpleGraph V, edgeCount H = H.edgeFinset.card := fun H ↦ by
    have h' : (H.edgeFinset : Set (Sym2 V)) = H.edgeSet := by ext e; simp
    rw [edgeCount_eq, ← h', Set.ncard_coe_finset]
  have h1 : graphOfAdj (mpcScaleHopsetAdj A out ℓ_small ℓ_big Wcap) =
      graphOfAdj (mpcScaleSmallAdj A out ℓ_small Wcap) ⊔
      (graphOfAdj (scaleStarAdj A out ℓ_big Wcap) ⊔
       graphOfAdj (mpcBigCliqueAdj A out ℓ_big Wcap)) := by
    unfold mpcScaleHopsetAdj
    rw [graphOfAdj_minAdj (mpcScaleSmallAdj_symm A out ℓ_small Wcap)
          (minAdj_symm (scaleStarAdj_symm A out ℓ_big Wcap)
            (mpcBigCliqueAdj_symm A out ℓ_big Wcap)),
        graphOfAdj_minAdj (scaleStarAdj_symm A out ℓ_big Wcap)
          (mpcBigCliqueAdj_symm A out ℓ_big Wcap)]
  have hsplit : edgeCount (graphOfAdj (mpcScaleHopsetAdj A out ℓ_small ℓ_big Wcap)) ≤
      edgeCount (graphOfAdj (mpcScaleSmallAdj A out ℓ_small Wcap)) +
      edgeCount (graphOfAdj (scaleStarAdj A out ℓ_big Wcap)) +
      edgeCount (graphOfAdj (mpcBigCliqueAdj A out ℓ_big Wcap)) := by
    rw [h1]
    have hsup1 := edgeCount_sup_le (graphOfAdj (mpcScaleSmallAdj A out ℓ_small Wcap))
      (graphOfAdj (scaleStarAdj A out ℓ_big Wcap) ⊔ graphOfAdj (mpcBigCliqueAdj A out ℓ_big Wcap))
    have hsup2 := edgeCount_sup_le (graphOfAdj (scaleStarAdj A out ℓ_big Wcap))
      (graphOfAdj (mpcBigCliqueAdj A out ℓ_big Wcap))
    omega
  -- 1. Small cluster cliques: `≤ T * n * ⌊√n⌋ ≤ T * n^{3/2}`
  have hsmall_le : (edgeCount (graphOfAdj (mpcScaleSmallAdj A out ℓ_small Wcap)) : ℝ) ≤
      (T : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
    let Hsm := graphOfAdj (mpcScaleSmallAdj A out ℓ_small Wcap)
    have hsub : Hsm.edgeFinset ⊆ (Finset.univ : Finset (Fin T)).biUnion fun t ↦
        (Finset.univ : Finset V).biUnion fun c ↦
          (graphOfAdj (mpcSmallClusterAdj A (runCluster out t c) ℓ_small Wcap)).edgeFinset := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset] at he
        have hadj : Hsm.Adj a b := he
        rw [graphOfAdj_adj_iff] at hadj
        have hlt := hadj.2.1
        unfold mpcScaleSmallAdj at hlt
        simp only [hadj.1, ↓reduceIte, iInf_lt_iff] at hlt
        rcases hlt with ⟨t, c, hlt_tc⟩
        refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Finset.mem_biUnion.mpr
          ⟨c, Finset.mem_univ c, ?_⟩⟩
        rw [SimpleGraph.mem_edgeFinset]
        exact graphOfAdj_adj_iff.mpr
          ⟨hadj.1, hlt_tc, mpcSmallClusterAdj_symm A _ ℓ_small Wcap a b ▸ hlt_tc⟩
    have hcl_le : ∀ (C : Finset V),
        edgeCount (graphOfAdj (mpcSmallClusterAdj A C ℓ_small Wcap)) ≤ C.card * Nat.sqrt n := by
      intro C
      let HC := graphOfAdj (mpcSmallClusterAdj A C ℓ_small Wcap)
      rw [heq_f]
      by_cases hsm : C.card < Nat.sqrt n
      · have hsubC : HC.edgeFinset ⊆ (C ×ˢ C).image fun p ↦ s(p.1, p.2) := by
          intro e he
          induction e using Sym2.ind with
          | _ a b =>
            rw [SimpleGraph.mem_edgeFinset] at he
            have hadj : HC.Adj a b := he
            rw [graphOfAdj_adj_iff] at hadj
            have hlt := hadj.2.1
            unfold mpcSmallClusterAdj at hlt
            simp only [hadj.1, ↓reduceIte] at hlt
            by_cases hc : C.card < Nat.sqrt (Fintype.card V) ∧ a ∈ C ∧ b ∈ C
            · exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨hc.2.1, hc.2.2⟩, rfl⟩
            · rw [dite_eq_right_of_eq_false (eq_false hc)] at hlt
              exact absurd hlt (lt_irrefl _)
        calc HC.edgeFinset.card
            ≤ ((C ×ˢ C).image fun p ↦ s(p.1, p.2)).card := Finset.card_le_card hsubC
          _ ≤ (C ×ˢ C).card := Finset.card_image_le
          _ = C.card * C.card := Finset.card_product C C
          _ ≤ C.card * Nat.sqrt n := Nat.mul_le_mul_left _ hsm.le
      · have hemp : HC.edgeFinset = ∅ := by
          ext e
          induction e using Sym2.ind with
          | _ a b =>
            simp only [SimpleGraph.mem_edgeFinset, Finset.notMem_empty, iff_false]
            intro hadj
            have hadj' : HC.Adj a b := hadj
            rw [graphOfAdj_adj_iff] at hadj'
            have hlt := hadj'.2.1
            unfold mpcSmallClusterAdj at hlt
            simp only [hadj'.1, ↓reduceIte] at hlt
            have hnc : ¬ (C.card < Nat.sqrt (Fintype.card V) ∧ a ∈ C ∧ b ∈ C) :=
              fun h ↦ hsm h.1
            rw [dite_eq_right_of_eq_false (eq_false hnc)] at hlt
            exact lt_irrefl ⊤ hlt
        rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    have hnat : edgeCount Hsm ≤ T * n * Nat.sqrt n := by
      rw [heq_f]
      calc Hsm.edgeFinset.card
          ≤ ((Finset.univ : Finset (Fin T)).biUnion _).card := Finset.card_le_card hsub
        _ ≤ ∑ t : Fin T, ∑ c : V,
              edgeCount (graphOfAdj (mpcSmallClusterAdj A (runCluster out t c) ℓ_small Wcap)) := by
            refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t _ ↦ ?_)
            refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun c _ ↦ ?_)
            rw [heq_f]
        _ ≤ ∑ t : Fin T, ∑ c : V, (runCluster out t c).card * Nat.sqrt n :=
            Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun c _ ↦ hcl_le _
        _ = ∑ _t : Fin T, n * Nat.sqrt n := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [← Finset.sum_mul]
            have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset V) : Set V)
                (fun c ↦ runCluster out t c) := by
              intro c₁ _ c₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro u hu1 hu2
              rw [mem_runCluster_iff] at hu1 hu2
              exact hne (hu1.symm.trans hu2)
            have hsum_cards : ∑ c : V, (runCluster out t c).card = n := by
              rw [← Finset.card_biUnion hdisj]
              have huniv : Finset.univ.biUnion (fun c : V ↦ runCluster out t c) = Finset.univ := by
                ext u; simp [mem_runCluster_iff]
              rw [huniv, Finset.card_univ]
            rw [hsum_cards]
        _ = T * n * Nat.sqrt n := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
    have hsqrt_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
      exact_mod_cast Nat.sqrt_le n
    have hn32 : (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) ^ ((3 : ℝ) / 2) := by
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hn_nn (by norm_num)]
      norm_num
    calc (edgeCount Hsm : ℝ) ≤ ((T * n * Nat.sqrt n : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = (T : ℝ) * (n : ℝ) * (Nat.sqrt n : ℝ) := by push_cast; ring
      _ ≤ (T : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = (T : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) := by rw [mul_assoc, hn32]
  -- 2. Big cluster stars: `≤ T * n`
  have hstar_le : (edgeCount (graphOfAdj (scaleStarAdj A out ℓ_big Wcap)) : ℝ) ≤
      (T : ℝ) * (n : ℝ) := by
    let Hst := graphOfAdj (scaleStarAdj A out ℓ_big Wcap)
    have hsub : Hst.edgeFinset ⊆ (Finset.univ : Finset (Fin T)).biUnion fun t ↦
        (Finset.univ : Finset V).image fun u ↦
          if h : (runCluster out t (out u t)).Nonempty then
            s(canonicalCenter _ h, u)
          else s(u, u) := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset] at he
        have hadj : Hst.Adj a b := he
        rw [graphOfAdj_adj_iff] at hadj
        have hlt := hadj.2.1
        rcases (scaleStarAdj_lt_top_imp A out ℓ_big Wcap hadj.1 hlt).1 with
          ⟨t, c, hne, _, ⟨rfl, hb⟩ | ⟨rfl, ha⟩⟩
        · have hcb : out b t = c := mem_runCluster_iff.mp hb
          refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t,
            Finset.mem_image.mpr ⟨b, Finset.mem_univ b, ?_⟩⟩
          subst hcb
          rw [dite_eq_left_of_eq_true (eq_true hne)]
        · have hca : out a t = c := mem_runCluster_iff.mp ha
          refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t,
            Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ?_⟩⟩
          subst hca
          rw [dite_eq_left_of_eq_true (eq_true hne), Sym2.eq_swap]
    have hnat : edgeCount Hst ≤ T * n := by
      rw [heq_f]
      calc Hst.edgeFinset.card
          ≤ ((Finset.univ : Finset (Fin T)).biUnion _).card := Finset.card_le_card hsub
        _ ≤ ∑ t : Fin T, ((Finset.univ : Finset V).image _).card := Finset.card_biUnion_le
        _ ≤ ∑ _t : Fin T, (Finset.univ : Finset V).card :=
            Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
        _ = T * n := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.card_univ, smul_eq_mul]
    exact_mod_cast hnat
  -- 3. Big center clique: `≤ |bigCentersOf out|^2 ≤ 9 * T^2 * n`
  have hclq_le : (edgeCount (graphOfAdj (mpcBigCliqueAdj A out ℓ_big Wcap)) : ℝ) ≤
      9 * (T : ℝ) ^ 2 * (n : ℝ) := by
    let Hcl := graphOfAdj (mpcBigCliqueAdj A out ℓ_big Wcap)
    let B := bigCentersOf out
    have hsub : Hcl.edgeFinset ⊆ (B ×ˢ B).image fun p ↦ s(p.1, p.2) := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset] at he
        have hadj : Hcl.Adj a b := he
        rw [graphOfAdj_adj_iff] at hadj
        have hlt := hadj.2.1
        unfold mpcBigCliqueAdj at hlt
        simp only [hadj.1, ↓reduceIte] at hlt
        split_ifs at hlt with hc
        · exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨hc.1, hc.2.1⟩, rfl⟩
        · exact absurd hlt (lt_irrefl _)
    have hnat : edgeCount Hcl ≤ 9 * T ^ 2 * n := by
      rw [heq_f]
      have hB := card_bigCentersOf_le hn1 out
      have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
      calc Hcl.edgeFinset.card
          ≤ ((B ×ˢ B).image fun p ↦ s(p.1, p.2)).card := Finset.card_le_card hsub
        _ ≤ (B ×ˢ B).card := Finset.card_image_le
        _ = B.card * B.card := Finset.card_product B B
        _ ≤ (3 * T * Nat.sqrt n) * (3 * T * Nat.sqrt n) := Nat.mul_le_mul hB hB
        _ = 9 * T ^ 2 * (Nat.sqrt n * Nat.sqrt n) := by ring
        _ ≤ 9 * T ^ 2 * n := Nat.mul_le_mul_left _ hsq
    have : (edgeCount Hcl : ℝ) ≤ ((9 * T ^ 2 * n : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at this; exact this
  have hcast : (edgeCount (graphOfAdj (mpcScaleHopsetAdj A out ℓ_small ℓ_big Wcap)) : ℝ) ≤
      (edgeCount (graphOfAdj (mpcScaleSmallAdj A out ℓ_small Wcap)) : ℝ) +
      (edgeCount (graphOfAdj (scaleStarAdj A out ℓ_big Wcap)) : ℝ) +
      (edgeCount (graphOfAdj (mpcBigCliqueAdj A out ℓ_big Wcap)) : ℝ) := by exact_mod_cast hsplit
  linarith

/-! ### Per-Scale Invariant and Inductive Step (`main.tex:309-313`) -/

/-- Scale-`κ` invariant maintained across doubling scales `κ = 0, ..., alg1ScaleCount n Wmax`
of the Section 6 MPC hopset construction. -/
@[expose]
def MpcScaleInv {V : Type u} [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (Wmax ε : ℝ) (κ : ℕ) (A : V → V → ℝ≥0∞) : Prop :=
  let n := Fintype.card V
  let ε' := alg1EpsPrime n Wmax ε
  let β := mpcHopBound n Wmax ε
  (∀ u v, A u v = A v u) ∧
  (∀ u, A u u = 0) ∧
  (G ≤ graphOfAdj A) ∧
  (∀ ⦃a b : V⦄, G.Adj a b → weightOfAdj A s(a, b) ≤ w s(a, b)) ∧
  IsUnitLowerBounded (graphOfAdj A) (weightOfAdj A) ∧
  (∀ ⦃a b : V⦄, (graphOfAdj A).Adj a b → weightOfAdj A s(a, b) ≤ alg1AugWmax n Wmax) ∧
  (∀ u v, graphDist G w u v ≤ graphDist (graphOfAdj A) (weightOfAdj A) u v) ∧
  (∀ u v, graphDist G w u v ≤ ENNReal.ofReal ((2 : ℝ) ^ κ) →
    hopDist (graphOfAdj A) (weightOfAdj A) β u v ≤
      ENNReal.ofReal ((1 + ε') ^ κ) * graphDist G w u v)

/-- Base case `κ = 0` of `MpcScaleInv`: the input graph `adjWeight G w` satisfies all scale-0
invariants. -/
theorem mpcScaleInv_zero {V : Type u} [Fintype V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {Wmax : ℝ} (hn : 2 ≤ Fintype.card V) (hu : IsUnitLowerBounded G w) (hW : 1 ≤ Wmax)
    (hWmax : ∀ ⦃a b : V⦄, G.Adj a b → w s(a, b) ≤ Wmax) (ε : ℝ) :
    MpcScaleInv G w Wmax ε 0 (adjWeight G w) := by
  have hbase := alg1ScaleInv_zero hn hu hW hWmax 2 ε
  rcases hbase with ⟨h1, h2, h3, h4, h5, h6, h7, _⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun u v huv ↦ ?_⟩
  have h0 : graphDist G w u v ≤ ENNReal.ofReal ((2 : ℝ) ^ 0) := huv
  have hw0 : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b) := fun _ _ h ↦ by linarith [hu h]
  have hG_eq : graphOfAdj (adjWeight G w) = G := graphOfAdj_adjWeight G w
  have hw_eq : ∀ ⦃a b : V⦄, G.Adj a b → weightOfAdj (adjWeight G w) s(a, b) = w s(a, b) := by
    intro a b hab
    rw [weightOfAdj_mk, adjWeight_comm G w b a, min_self, adjWeight_of_adj hab,
      ENNReal.toReal_ofReal (hw0 hab)]
  rw [hG_eq, hopDist_eq_of_adj_eq hw_eq, pow_zero, ENNReal.ofReal_one, one_mul]
  have hfin : graphDist G w u v < ⊤ := lt_of_le_of_lt h0 ENNReal.ofReal_lt_top
  have hreach : G.Reachable u v := by
    by_contra hnr
    rw [graphDist_eq_top_of_not_reachable hnr] at hfin
    exact lt_irrefl _ hfin
  obtain ⟨p, _, hp_eq⟩ := exists_isPath_eq_graphDist hw0 hreach
  have hlen : p.length ≤ 1 := by
    have hwt_le : SimpleGraph.walkLength w p ≤ 1 := by
      have : ENNReal.ofReal (SimpleGraph.walkLength w p) ≤ ENNReal.ofReal 1 := by
        simpa [hp_eq] using h0
      exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp this
    have hlen_le_wt : ∀ {x y : V} (q : G.Walk x y), (q.length : ℝ) ≤
      SimpleGraph.walkLength w q := by
      intro x y q
      induction q with
      | nil => simp
      | cons hadj r ih =>
        rw [SimpleGraph.Walk.length_cons, SimpleGraph.walkLength_cons]
        push_cast; linarith [hu hadj]
    have : (p.length : ℝ) ≤ 1 := (hlen_le_wt p).trans hwt_le
    exact_mod_cast this
  rw [← hp_eq]
  have h1_le_β : 1 ≤ mpcHopBound (Fintype.card V) Wmax ε := by unfold mpcHopBound; omega
  exact hopDist_le_of_walk p (hlen.trans h1_le_β)

private theorem mpcScaleStep_edges_valid {V : Type u} [Fintype V] [LinearOrder V] {T : ℕ}
    {G : SimpleGraph V} {w : Sym2 V → ℝ} {Wmax : ℝ}
    {A : V → V → ℝ≥0∞}
    (hAsym : ∀ u v, A u v = A v u)
    (huA : IsUnitLowerBounded (graphOfAdj A) (weightOfAdj A))
    (hAmax : ∀ ⦃a b : V⦄, (graphOfAdj A).Adj a b →
      weightOfAdj A s(a, b) ≤ alg1AugWmax (Fintype.card V) Wmax)
    (hGdist_le : ∀ u v, graphDist G w u v ≤ graphDist (graphOfAdj A) (weightOfAdj A) u v)
    (hW : 1 ≤ Wmax) (out : V → Fin T → V) (ℓ_small ℓ_big : ℕ) :
    let n := Fintype.card V
    let Wcap := alg1AugWmax n Wmax
    let H_adj := mpcScaleHopsetAdj A out ℓ_small ℓ_big Wcap
    IsUnitLowerBounded (graphOfAdj H_adj) (weightOfAdj H_adj) ∧
    IsUnitLowerBounded (graphOfAdj (minAdj A H_adj)) (weightOfAdj (minAdj A H_adj)) ∧
    (∀ ⦃a b : V⦄, (graphOfAdj (minAdj A H_adj)).Adj a b →
      weightOfAdj (minAdj A H_adj) s(a, b) ≤ Wcap) ∧
    (∀ u v, graphDist (graphOfAdj A) (weightOfAdj A) u v ≤
      graphDist (graphOfAdj (minAdj A H_adj)) (weightOfAdj (minAdj A H_adj)) u v) ∧
    (∀ u v, graphDist G w u v ≤ graphDist (graphOfAdj H_adj) (weightOfAdj H_adj) u v) := by
  classical
  intro n Wcap H_adj
  let Gκ := graphOfAdj A
  let wκ := weightOfAdj A
  let Hκ := graphOfAdj H_adj
  let wHκ := weightOfAdj H_adj
  let Gnext := graphOfAdj (minAdj A H_adj)
  let wnext := weightOfAdj (minAdj A H_adj)
  have hwκ0 : ∀ ⦃a b : V⦄, Gκ.Adj a b → 0 ≤ wκ s(a, b) := fun _ _ h ↦ by linarith [huA h]
  have hHsym : ∀ u v, H_adj u v = H_adj v u :=
    mpcScaleHopsetAdj_symm A out ℓ_small ℓ_big Wcap
  have hWcap_nn : 0 ≤ Wcap := alg1AugWmax_nonneg n (by linarith)
  -- Every edge of `Hκ` has weight in `[graphDist Gκ wκ a b, Wcap]`.
  have hH_dist_ge : ∀ ⦃a b : V⦄, Hκ.Adj a b →
      graphDist Gκ wκ a b ≤ ENNReal.ofReal (wHκ s(a, b)) ∧ wHκ s(a, b) ≤ Wcap := by
    intro a b hab
    have hne : a ≠ b := Hκ.ne_of_adj hab
    have hlt : H_adj a b < ⊤ := (graphOfAdj_adj_iff.mp hab).2.1
    have hw_eq : ENNReal.ofReal (wHκ s(a, b)) = H_adj a b := by
      dsimp only [wHκ]
      rw [weightOfAdj_mk, hHsym b a, min_self, ENNReal.ofReal_toReal hlt.ne]
    rw [hw_eq]
    have hsmall_ge : ∀ t c, graphDist Gκ wκ a b ≤
        mpcSmallClusterAdj A (runCluster out t c) ℓ_small Wcap a b := by
      intro t c
      unfold mpcSmallClusterAdj
      simp only [hne, ↓reduceIte]
      by_cases hc : (runCluster out t c).card < Nat.sqrt (Fintype.card V) ∧
          a ∈ runCluster out t c ∧ b ∈ runCluster out t c
      · rw [dite_eq_left_of_eq_true (eq_true hc)]
        let GC := Gκ.induce (runCluster out t c : Set V)
        let wC := inducedWeight (C := (runCluster out t c : Set V)) wκ
        let aC : (runCluster out t c : Set V) := ⟨a, hc.2.1⟩
        let bC : (runCluster out t c : Set V) := ⟨b, hc.2.2⟩
        split_ifs with hcap
        · refine le_trans ?_ (graphDist_le_hopDist GC wC ℓ_small aC bC)
          have hl : ∀ {x y : (runCluster out t c : Set V)} (p : GC.Walk x y),
              ∃ p' : Gκ.Walk x.1 y.1,
                SimpleGraph.walkLength wκ p' = SimpleGraph.walkLength wC p :=
            fun p ↦ by
              induction p with
              | nil => exact ⟨.nil, rfl⟩
              | @cons u₀ v₀ _ hadj r ih =>
                obtain ⟨r', hr'⟩ := ih
                have hadj' : Gκ.Adj u₀.1 v₀.1 := hadj
                refine ⟨.cons hadj' r', ?_⟩
                rw [SimpleGraph.walkLength_cons, SimpleGraph.walkLength_cons, hr']
                dsimp only [wC]; rw [inducedWeight_mk]
          by_cases hfin : graphDist GC wC aC bC = ⊤
          · rw [hfin]; exact le_top
          · have hwC0 : ∀ ⦃x y : (runCluster out t c : Set V)⦄, GC.Adj x y → 0 ≤ wC s(x, y) :=
              fun _ _ h ↦ by dsimp only [wC]; rw [inducedWeight_mk]; exact hwκ0 h
            have hreachC : GC.Reachable aC bC := by
              by_contra hnr
              exact hfin (graphDist_eq_top_of_not_reachable hnr)
            obtain ⟨p, _, hpeq⟩ := exists_isPath_eq_graphDist hwC0 hreachC
            obtain ⟨p', hp'⟩ := hl p
            rw [← hpeq, ← hp']
            exact graphDist_le_of_walk p'
        · exact le_top
      · rw [dite_eq_right_of_eq_false (eq_false hc)]; exact le_top
    have hstar_ge : graphDist Gκ wκ a b ≤ scaleStarAdj A out ℓ_big Wcap a b :=
      graphDist_le_scaleStarAdj A out ℓ_big Wcap hne
    have hclq_ge : graphDist Gκ wκ a b ≤ mpcBigCliqueAdj A out ℓ_big Wcap a b := by
      unfold mpcBigCliqueAdj
      simp only [hne, ↓reduceIte]
      split_ifs with hcond
      · exact graphDist_le_hopDist Gκ wκ ℓ_big a b
      · exact le_top
    have hge : graphDist Gκ wκ a b ≤ H_adj a b := by
      refine le_min ?_ (le_min hstar_ge hclq_ge)
      unfold mpcScaleSmallAdj
      simp only [hne, ↓reduceIte]
      exact le_iInf fun t ↦ le_iInf fun c ↦ hsmall_ge t c
    have hle_cap : H_adj a b ≤ ENNReal.ofReal Wcap := by
      unfold H_adj mpcScaleHopsetAdj at hlt ⊢
      rw [minAdj_eq_min, minAdj_eq_min] at hlt ⊢
      rcases min_lt_iff.mp hlt with hsm | hsb
      · refine (min_le_left _ _).trans ?_
        unfold mpcScaleSmallAdj at hsm ⊢
        simp only [hne, ↓reduceIte] at hsm ⊢
        rcases iInf_lt_iff.mp hsm with ⟨t, ht⟩
        rcases iInf_lt_iff.mp ht with ⟨c, hc⟩
        refine iInf_le_of_le t (iInf_le_of_le c ?_)
        unfold mpcSmallClusterAdj at hc ⊢
        simp only [hne, ↓reduceIte] at hc ⊢
        by_cases hcond : (runCluster out t c).card < Nat.sqrt (Fintype.card V) ∧
            a ∈ runCluster out t c ∧ b ∈ runCluster out t c
        · rw [dite_eq_left_of_eq_true (eq_true hcond)] at hc ⊢
          split_ifs at hc ⊢ with hle
          · exact hle
          · exact absurd hc (lt_irrefl _)
        · rw [dite_eq_right_of_eq_false (eq_false hcond)] at hc
          exact absurd hc (lt_irrefl _)
      · refine (min_le_right _ _).trans ?_
        rcases min_lt_iff.mp hsb with hst | hcl
        · exact (min_le_left _ _).trans
            (scaleStarAdj_lt_top_imp A out ℓ_big Wcap hne hst).2
        · refine (min_le_right _ _).trans ?_
          unfold mpcBigCliqueAdj at hcl ⊢
          simp only [hne, ↓reduceIte] at hcl ⊢
          split_ifs at hcl ⊢ with hcond
          · exact hcond.2.2
          · exact absurd hcl (lt_irrefl _)
    have hw_le : wHκ s(a, b) ≤ Wcap := by
      have h1 : ENNReal.ofReal (wHκ s(a, b)) ≤ ENNReal.ofReal Wcap := hw_eq.symm ▸ hle_cap
      exact (ENNReal.ofReal_le_ofReal_iff hWcap_nn).mp h1
    exact ⟨hge, hw_le⟩
  have huH : IsUnitLowerBounded Hκ wHκ := by
    intro a b hab
    have hne : a ≠ b := Hκ.ne_of_adj hab
    have hge := (hH_dist_ge hab).1
    have h1 : (1 : ℝ≥0∞) ≤ graphDist Gκ wκ a b := by
      by_cases hr : Gκ.Reachable a b
      · obtain ⟨p, _, hp_eq⟩ := exists_isPath_eq_graphDist hwκ0 hr
        rw [← hp_eq]
        cases p with
        | nil => exact absurd rfl hne
        | @cons _ v _ hadj r =>
          rw [SimpleGraph.walkLength_cons]
          have h1' : (1 : ℝ) ≤ wκ s(a, v) + SimpleGraph.walkLength wκ r := by
            linarith [huA hadj, SimpleGraph.walkLength_nonneg wκ hwκ0 r]
          simpa using ENNReal.ofReal_le_ofReal h1'
      · rw [graphDist_eq_top_of_not_reachable hr]; exact le_top
    have h1' : ENNReal.ofReal 1 ≤ ENNReal.ofReal (wHκ s(a, b)) := by
      simpa using h1.trans hge
    by_contra hlt
    have h0 : 0 ≤ wHκ s(a, b) := by
      dsimp only [wHκ]; rw [weightOfAdj_mk]; exact ENNReal.toReal_nonneg
    have := (ENNReal.ofReal_le_ofReal_iff h0).mp h1'
    linarith
  have hwH0 : ∀ ⦃a b : V⦄, Hκ.Adj a b → 0 ≤ wHκ s(a, b) := fun _ _ h ↦ by linarith [huH h]
  have hGnext_eq : Gnext = Gκ ⊔ Hκ := graphOfAdj_minAdj hAsym hHsym
  have hwnext_eq : ∀ ⦃a b : V⦄, (Gκ ⊔ Hκ).Adj a b →
      wnext s(a, b) = unionWeight Gκ Hκ wκ wHκ s(a, b) :=
    weightOfAdj_minAdj_eq_unionWeight hAsym hHsym
  have huNext : IsUnitLowerBounded Gnext wnext := by
    intro a b hadj
    rw [hGnext_eq] at hadj
    rw [hwnext_eq hadj]
    rcases unionWeight_cases Gκ Hκ wκ wHκ hadj with ⟨hG, hEq⟩ | ⟨hH, hEq⟩
    · rw [hEq]; exact huA hG
    · rw [hEq]; exact huH hH
  have hNextMax : ∀ ⦃a b : V⦄, Gnext.Adj a b → wnext s(a, b) ≤ Wcap := by
    intro a b hadj
    rw [hGnext_eq] at hadj
    rw [hwnext_eq hadj]
    rcases hadj with hG | hH
    · exact (unionWeight_le_left Gκ Hκ wκ wHκ hG).trans (hAmax hG)
    · exact (unionWeight_le_right Gκ Hκ wκ wHκ hH).trans (hH_dist_ge hH).2
  have hDist_Gκ_le_next : ∀ u v, graphDist Gκ wκ u v ≤ graphDist Gnext wnext u v := by
    intro u v
    rw [hGnext_eq, graphDist_eq_of_adj_eq hwnext_eq]
    exact graphDist_le_union_of_ge hwκ0 hwH0 (fun _ _ h ↦ (hH_dist_ge h).1) u v
  have hDist_G_le_H : ∀ u v, graphDist G w u v ≤ graphDist Hκ wHκ u v := by
    intro u v
    calc graphDist G w u v ≤ graphDist Gκ wκ u v := hGdist_le u v
      _ ≤ graphDist Gnext wnext u v := hDist_Gκ_le_next u v
      _ ≤ graphDist Hκ wHκ u v := by
          rw [hGnext_eq, graphDist_eq_of_adj_eq hwnext_eq]
          exact graphDist_mono_graph le_sup_right
            (fun _ _ h ↦ unionWeight_le_right Gκ Hκ wκ wHκ h) u v
  exact ⟨huH, huNext, hNextMax, hDist_Gκ_le_next, hDist_G_le_H⟩

/-- **Single-Scale Inductive Step of Section 6 (`main.tex:309-313`)**:
If `A` satisfies `MpcScaleInv G w Wmax ε κ A` (`κ ≤ alg1ScaleCount n Wmax`) and `out` yields a
`(2β + 1)`-limited `W_κ`-neighborhood cover of `(graphOfAdj A, weightOfAdj A)` with strong
diameter `Dcov ≤ ε' * 2^κ / 16`, then adding `mpcScaleHopsetAdj A out (2β + 1) (4β + 1) Wcap`
advances `MpcScaleInv` from scale `2^κ` to `2^{κ+1}`. -/
theorem mpcScaleStep_invariant {V : Type u} [Fintype V] [LinearOrder V] {T : ℕ}
    {G : SimpleGraph V} {w : Sym2 V → ℝ} {Wmax : ℝ}
    (hn : 2 ≤ Fintype.card V) (hu : IsUnitLowerBounded G w) (hW : 1 ≤ Wmax)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {κ : ℕ} (hκ : κ ≤ alg1ScaleCount (Fintype.card V) Wmax)
    {A : V → V → ℝ≥0∞} (hinv : MpcScaleInv G w Wmax ε κ A)
    {out : V → Fin T → V} {Dcov : ℝ}
    (hDcov0 : 0 ≤ Dcov)
    (hDcov_le : Dcov ≤ alg1EpsPrime (Fintype.card V) Wmax ε * (2 : ℝ) ^ κ / 16)
    (hcov : IsLimitedNeighborhoodCover (graphOfAdj A) (weightOfAdj A)
      (2 * mpcHopBound (Fintype.card V) Wmax ε + 1)
      (alg1CoverRadius (Fintype.card V) Wmax ε κ) Dcov T (clustersOfMultiCenters out)) :
    let n := Fintype.card V
    let β := mpcHopBound n Wmax ε
    let H_adj := mpcScaleHopsetAdj A out (2 * β + 1) (4 * β + 1) (alg1AugWmax n Wmax)
    MpcScaleInv G w Wmax ε (κ + 1) (minAdj A H_adj) ∧
    (∀ u v, graphDist G w u v ≤ graphDist (graphOfAdj H_adj) (weightOfAdj H_adj) u v) ∧
    IsUnitLowerBounded (graphOfAdj H_adj) (weightOfAdj H_adj) ∧
    (edgeCount (graphOfAdj H_adj) : ℝ) ≤
      (T : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) + (T : ℝ) * (n : ℝ) + 9 * (T : ℝ) ^ 2 * (n : ℝ) := by
  classical
  intro n β H_adj
  let ε' := alg1EpsPrime n Wmax ε
  rcases hinv with ⟨hAsym, hAdiag, hGleA, hwAle, huA, hAmax, hGdist_le, hstretchκ⟩
  obtain ⟨huH, huNext, hNextMax, hDist_Gκ_le_next, hDist_G_le_H⟩ :=
    mpcScaleStep_edges_valid hAsym huA hAmax hGdist_le hW out (2 * β + 1) (4 * β + 1)
  let Gκ := graphOfAdj A
  let wκ := weightOfAdj A
  let Hκ := graphOfAdj H_adj
  let wHκ := weightOfAdj H_adj
  let Anext := minAdj A H_adj
  let Gnext := graphOfAdj Anext
  let wnext := weightOfAdj Anext
  let Wcap := alg1AugWmax n Wmax
  let W := alg1CoverRadius n Wmax ε κ
  have hw0 : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b) := fun _ _ h ↦ by linarith [hu h]
  have hwκ_pos : ∀ ⦃a b : V⦄, Gκ.Adj a b → 0 < wκ s(a, b) := fun _ _ h ↦ by linarith [huA h]
  have hwκ0 : ∀ ⦃a b : V⦄, Gκ.Adj a b → 0 ≤ wκ s(a, b) := fun _ _ h ↦ (hwκ_pos h).le
  have hε'0 : 0 < ε' := alg1EpsPrime_pos n Wmax hε0
  have hε'half : ε' ≤ 1 / 2 := alg1EpsPrime_le_half n Wmax hε1
  have hW_pos : 0 < W := alg1CoverRadius_pos hn Wmax hε0 κ
  have hHsym : ∀ u v, H_adj u v = H_adj v u :=
    mpcScaleHopsetAdj_symm A out (2 * β + 1) (4 * β + 1) Wcap
  have hHdiag : ∀ u, H_adj u u = 0 :=
    mpcScaleHopsetAdj_diag A out (2 * β + 1) (4 * β + 1) Wcap
  have hAnext_sym : ∀ u v, Anext u v = Anext v u := minAdj_symm hAsym hHsym
  have hAnext_diag : ∀ u, Anext u u = 0 := minAdj_diag hAdiag hHdiag
  have hGnext_eq : Gnext = Gκ ⊔ Hκ := graphOfAdj_minAdj hAsym hHsym
  have hwnext_eq : ∀ ⦃a b : V⦄, (Gκ ⊔ Hκ).Adj a b →
      wnext s(a, b) = unionWeight Gκ Hκ wκ wHκ s(a, b) :=
    weightOfAdj_minAdj_eq_unionWeight hAsym hHsym
  have hwnext0 : ∀ ⦃a b : V⦄, Gnext.Adj a b → 0 ≤ wnext s(a, b) :=
    fun _ _ h ↦ by linarith [huNext h]
  have hGκ_le_next : Gκ ≤ Gnext := by rw [hGnext_eq]; exact le_sup_left
  have hwnext_le_κ : ∀ ⦃a b : V⦄, Gκ.Adj a b → wnext s(a, b) ≤ wκ s(a, b) := by
    intro a b hadj
    rw [hwnext_eq (Or.inl hadj)]
    exact unionWeight_le_left Gκ Hκ wκ wHκ hadj
  have hpw : IsLimitedPairwiseCover Gκ wκ (2 * β + 1) W Dcov T (clustersOfMultiCenters out) :=
    hcov.toPairwiseCover hwκ0
  -- Advance the stretch invariant from `2^κ` to `2^(κ + 1)`.
  have hstretch_next : ∀ u v, graphDist G w u v ≤ ENNReal.ofReal ((2 : ℝ) ^ (κ + 1)) →
      hopDist Gnext wnext β u v ≤ ENNReal.ofReal ((1 + ε') ^ (κ + 1)) * graphDist G w u v := by
    intro u v huv_le
    by_cases hprev : graphDist G w u v ≤ ENNReal.ofReal ((2 : ℝ) ^ κ)
    · calc hopDist Gnext wnext β u v
          ≤ hopDist Gκ wκ β u v := hopDist_mono_graph hGκ_le_next hwnext_le_κ β u v
        _ ≤ ENNReal.ofReal ((1 + ε') ^ κ) * graphDist G w u v := hstretchκ u v hprev
        _ ≤ ENNReal.ofReal ((1 + ε') ^ (κ + 1)) * graphDist G w u v := by
            refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
            rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + ε') κ]
    · have hpow_le2 : (1 + ε') ^ κ ≤ 2 := by
        have hκ_le : κ ≤ alg1ScaleCount n Wmax + 1 := by dsimp only [n]; omega
        have h1 : (1 + ε') ^ κ ≤ (1 + ε') ^ (alg1ScaleCount n Wmax + 1) :=
          pow_le_pow_right₀ (by linarith) hκ_le
        exact h1.trans ((alg1_compound_stretch n Wmax hε0 hε1).trans (by linarith))
      let R : ℝ := (2 : ℝ) ^ κ
      have hR_pos : 0 < R := by positivity
      have hR_le_3nW : R ≤ 3 * (n : ℝ) * Wmax := alg1_two_pow_scale_le hn hW hκ
      have hrec : hopDist Gκ wκ (2 * β + 1) u v ≤
          ENNReal.ofReal ((1 + ε') ^ κ) * graphDist G w u v := by
        have h2R : (2 : ℝ) ^ (κ + 1) = 2 * R := by dsimp only [R]; ring
        have hGκ_eq : Gκ = G ⊔ Gκ := (sup_eq_right.mpr hGleA).symm
        have hwκ_union : ∀ ⦃a b : V⦄, (G ⊔ Gκ).Adj a b →
            wκ s(a, b) = unionWeight G Gκ w wκ s(a, b) := by
          intro a b hab
          by_cases hG : G.Adj a b
          · rw [unionWeight_of_adj_both G Gκ w wκ hG (hGleA hG), min_eq_right (hwAle hG)]
          · rcases hab with hG' | hA
            · exact absurd hG' hG
            · rw [unionWeight_of_adj_right_only G Gκ w wκ hG hA]
        have hrec' := rec_hopbound_exists_walk (G := G) (H := Gκ) (w := w) (wH := wκ)
          hw0 hwκ0 (ε := (1 + ε') ^ κ - 1) (R := R)
          (by have : (1 : ℝ) ≤ (1 + ε') ^ κ := one_le_pow₀ (by linarith); linarith) hR_pos.le
          (fun x y hxy ↦ by
            rw [← hopDist_eq_of_adj_eq hwκ_union, ← hGκ_eq]
            have : 1 + ((1 + ε') ^ κ - 1) = (1 + ε') ^ κ := by ring
            rw [this]; exact hstretchκ x y hxy)
          (h2R ▸ huv_le)
        rw [← hopDist_eq_of_adj_eq hwκ_union, ← hGκ_eq] at hrec'
        have : 1 + ((1 + ε') ^ κ - 1) = (1 + ε') ^ κ := by ring
        rw [this] at hrec'
        exact hrec'
      have hfin_G : graphDist G w u v < ⊤ := lt_of_le_of_lt huv_le ENNReal.ofReal_lt_top
      have hfin_rec : hopDist Gκ wκ (2 * β + 1) u v < ⊤ :=
        lt_of_le_of_lt hrec (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_G)
      obtain ⟨q, hqlen, hqeq⟩ := exists_walk_eq_hopDist hfin_rec
      let D : ℝ := (graphDist G w u v).toReal
      have hD_eq : ENNReal.ofReal D = graphDist G w u v := ENNReal.ofReal_toReal hfin_G.ne
      have hD_gt_R : R < D := by
        by_contra hle
        exact hprev (hD_eq ▸ ENNReal.ofReal_le_ofReal (le_of_not_gt hle))
      have hD_le_2R : D ≤ 2 * R := by
        have h1 : ENNReal.ofReal D ≤ ENNReal.ofReal (2 * R) := by
          rw [hD_eq]; simpa [R, pow_succ'] using huv_le
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
      have hqwt_le_D' : SimpleGraph.walkLength wκ q ≤ (1 + ε') ^ κ * D := by
        have h1 : ENNReal.ofReal (SimpleGraph.walkLength wκ q) ≤
            ENNReal.ofReal ((1 + ε') ^ κ * D) := by
          rw [hqeq, ENNReal.ofReal_mul (by positivity), hD_eq]; exact hrec
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
      have hqwt_le_4R : SimpleGraph.walkLength wκ q ≤ 4 * R := by nlinarith
      let S_seg := alg1SegCount n Wmax ε
      have h4R_le_SW : 4 * R ≤ (S_seg : ℝ) * W := by
        have hlog_pos : 0 < Real.log (n : ℝ) + 3 := by
          have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
          linarith
        have hceil : 1536 * (Real.log (n : ℝ) + 3) / ε' ≤ (S_seg : ℝ) := Nat.le_ceil _
        have hmul : (1536 * (Real.log (n : ℝ) + 3) / ε') * W = 4 * R := by
          have hε'_ne : alg1EpsPrime n Wmax ε ≠ 0 := hε'0.ne'
          dsimp only [W, R, ε']; rw [alg1CoverRadius_eq]
          field_simp [hε'_ne, hlog_pos.ne']
          ring
        have := mul_le_mul_of_nonneg_right hceil hW_pos.le
        linarith
      -- Per-segment covering: small cluster gives 1-hop exact clique (`β' = 1, δ = 0`)!
      have hseg : ∀ {a b : V} (r : Gκ.Walk a b), r.length ≤ 2 * β + 1 →
          SimpleGraph.walkLength wκ r ≤ W →
          hopDist Gnext wnext 1 a b ≤
            ENNReal.ofReal (1 + 0) * ENNReal.ofReal (SimpleGraph.walkLength wκ r) ∨
          ∃ (t : Fin T) (c : V) (h : (runCluster out t c).Nonempty),
            Nat.sqrt n ≤ (runCluster out t c).card ∧
            a ∈ runCluster out t c ∧ b ∈ runCluster out t c ∧
            graphDist Gκ wκ a (canonicalCenter _ h) ≤ ENNReal.ofReal Dcov ∧
            graphDist Gκ wκ b (canonicalCenter _ h) ≤ ENNReal.ofReal Dcov := by
        intro a b r hrlen hrwt
        obtain ⟨C, hC_mem, hr_sub⟩ := hpw.2.2 a b r hrlen hrwt
        obtain ⟨hneC, t, c, rfl⟩ := mem_clustersOfMultiCenters_iff.mp hC_mem
        change (runCluster out t c).Nonempty at hneC
        have hstrongC : strongDiamLe Gκ wκ (runCluster out t c : Set V) Dcov := hpw.1 _ hC_mem
        have haC : a ∈ runCluster out t c := hr_sub a (SimpleGraph.Walk.start_mem_support r)
        have hbC : b ∈ runCluster out t c := hr_sub b (SimpleGraph.Walk.end_mem_support r)
        by_cases hsm : (runCluster out t c).card < Nat.sqrt n
        · left
          rw [add_zero, ENNReal.ofReal_one, one_mul]
          by_cases hab : a = b
          · subst hab; rw [hopDist_self]; exact zero_le
          · let G_C := Gκ.induce (runCluster out t c : Set V)
            let w_C := inducedWeight (C := (runCluster out t c : Set V)) wκ
            have hl : ∀ {x y : V} (p : Gκ.Walk x y) (hx : x ∈ runCluster out t c)
                (hy : y ∈ runCluster out t c),
                (∀ z ∈ p.support, z ∈ runCluster out t c) →
                ∃ p' : G_C.Walk ⟨x, hx⟩ ⟨y, hy⟩,
                  p'.length = p.length ∧
                  SimpleGraph.walkLength w_C p' = SimpleGraph.walkLength wκ p := by
              intro x y p
              induction p with
              | nil => intro hx hy _; exact ⟨.nil, rfl, rfl⟩
              | cons hadj p' ih =>
                rename_i x₀ y₀ z₀
                intro hx hz hsupp
                have hy : y₀ ∈ runCluster out t c := hsupp y₀ (by simp)
                obtain ⟨q', hqlen', hqwt'⟩ := ih hy hz (fun z hzm ↦ hsupp z (by simp [hzm]))
                have hadjC : G_C.Adj ⟨x₀, hx⟩ ⟨y₀, hy⟩ := hadj
                refine ⟨.cons hadjC q', by simp [hqlen'], ?_⟩
                rw [SimpleGraph.walkLength_cons, SimpleGraph.walkLength_cons, hqwt']
                dsimp only [w_C]; rw [inducedWeight_mk]
            obtain ⟨r', hr'len, hr'wt⟩ := hl r haC hbC hr_sub
            have hhop_C : hopDist G_C w_C (2 * β + 1) ⟨a, haC⟩ ⟨b, hbC⟩ ≤
                ENNReal.ofReal (SimpleGraph.walkLength wκ r) :=
              hr'wt ▸ hopDist_le_of_walk (w := w_C) r' (hr'len ▸ hrlen)
            have hW_le_Wcap : SimpleGraph.walkLength wκ r ≤ Wcap := by
              have hW_le_R : W ≤ R := by
                dsimp only [W, R]; rw [alg1CoverRadius_eq]
                have hlog : 0 ≤ Real.log (n : ℝ) :=
                  Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
                rw [div_le_iff₀ (by linarith)]; nlinarith
              have : Wcap = 16 * (n : ℝ) * Wmax := rfl
              nlinarith
            have hsm_le : mpcSmallClusterAdj A (runCluster out t c) (2 * β + 1) Wcap a b ≤
                ENNReal.ofReal (SimpleGraph.walkLength wκ r) := by
              unfold mpcSmallClusterAdj
              have hc_all : (runCluster out t c).card < Nat.sqrt (Fintype.card V) ∧
                  a ∈ runCluster out t c ∧ b ∈ runCluster out t c := ⟨hsm, haC, hbC⟩
              simp only [hab, ↓reduceIte]
              rw [dite_eq_left_of_eq_true (eq_true hc_all)]
              have hcap : hopDist G_C w_C (2 * β + 1) ⟨a, haC⟩ ⟨b, hbC⟩ ≤ ENNReal.ofReal Wcap :=
                hhop_C.trans (ENNReal.ofReal_le_ofReal hW_le_Wcap)
              dsimp only [G_C, w_C, Gκ, wκ] at hcap
              simp only [hcap, ↓reduceIte]
              exact hhop_C
            have hH_le : H_adj a b ≤ ENNReal.ofReal (SimpleGraph.walkLength wκ r) :=
              (min_le_left _ _).trans (by
                unfold mpcScaleSmallAdj; simp only [hab, ↓reduceIte]
                exact iInf_le_of_le t (iInf_le_of_le c hsm_le))
            have hH_fin : H_adj a b < ⊤ := lt_of_le_of_lt hH_le ENNReal.ofReal_lt_top
            have hHadj : Hκ.Adj a b :=
              graphOfAdj_adj_iff.mpr ⟨hab, hH_fin, hHsym a b ▸ hH_fin⟩
            refine (hopDist_adj_le (ℓ := 1) le_rfl (by rw [hGnext_eq]; exact Or.inr hHadj)).trans ?_
            rw [hwnext_eq (Or.inr hHadj)]
            refine (ENNReal.ofReal_le_ofReal (unionWeight_le_right Gκ Hκ wκ wHκ hHadj)).trans ?_
            dsimp only [wHκ]; rw [weightOfAdj_mk, hHsym b a, min_self,
              ENNReal.ofReal_toReal hH_fin.ne]
            exact hH_le
        · right
          have hbig : Nat.sqrt n ≤ (runCluster out t c).card := le_of_not_gt hsm
          have hweak := strongDiamLe_imp_weakDiamLe hstrongC
          have hzC : canonicalCenter _ hneC ∈ runCluster out t c := canonicalCenter_mem hneC
          exact ⟨t, c, hneC, hbig, haC, hbC, hweak a haC _ hzC, hweak b hbC _ hzC⟩
      -- Big-cluster star edge `x ↔ z` has `hopDist Gκ wκ β x z ≤ 2 * Dcov` and
      -- `hopDist Gnext wnext 1 x z ≤ 2 * Dcov`.
      have hstar_edge : ∀ (t : Fin T) (c : V) (hne : (runCluster out t c).Nonempty) (x : V),
          Nat.sqrt n ≤ (runCluster out t c).card → x ∈ runCluster out t c →
          graphDist Gκ wκ x (canonicalCenter _ hne) ≤ ENNReal.ofReal Dcov →
          hopDist Gκ wκ β x (canonicalCenter _ hne) ≤ ENNReal.ofReal (2 * Dcov) ∧
          hopDist Gnext wnext 1 x (canonicalCenter _ hne) ≤ ENNReal.ofReal (2 * Dcov) := by
        intro t c hne x hbig hxC hdxz
        let z := canonicalCenter _ hne
        have hDcov_le_R : Dcov ≤ R := by dsimp only [R]; nlinarith
        have hdG_xz : graphDist G w x z ≤ ENNReal.ofReal R :=
          (hGdist_le x z).trans (hdxz.trans (ENNReal.ofReal_le_ofReal hDcov_le_R))
        have hhop_β : hopDist Gκ wκ β x z ≤ ENNReal.ofReal (2 * Dcov) := by
          calc hopDist Gκ wκ β x z
              ≤ ENNReal.ofReal ((1 + ε') ^ κ) * graphDist G w x z := hstretchκ x z hdG_xz
            _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal Dcov :=
                mul_le_mul (ENNReal.ofReal_le_ofReal hpow_le2)
                  ((hGdist_le x z).trans hdxz) zero_le (by positivity)
            _ = ENNReal.ofReal (2 * Dcov) := (ENNReal.ofReal_mul (by norm_num)).symm
        refine ⟨hhop_β, ?_⟩
        by_cases hxz : x = z
        · rw [hxz, hopDist_self]; exact zero_le
        · have hhop_xz : hopDist Gκ wκ (4 * β + 1) x z ≤ ENNReal.ofReal (2 * Dcov) :=
            (hopDist_anti_hops (by omega) x z).trans hhop_β
          have h2D_le_Wcap : 2 * Dcov ≤ Wcap := by
            have : Wcap = 16 * (n : ℝ) * Wmax := rfl; nlinarith
          have hst_le : scaleStarAdj A out (4 * β + 1) Wcap x z ≤ ENNReal.ofReal (2 * Dcov) := by
            rw [scaleStarAdj_eq_hopDist A out (4 * β + 1) Wcap hxz
              ⟨t, c, hne, hbig, Or.inr ⟨rfl, hxC⟩⟩
              (hhop_xz.trans (ENNReal.ofReal_le_ofReal h2D_le_Wcap))]
            exact hhop_xz
          have hH_le : H_adj x z ≤ ENNReal.ofReal (2 * Dcov) :=
            (min_le_right _ _).trans ((min_le_left _ _).trans hst_le)
          have hH_fin : H_adj x z < ⊤ := lt_of_le_of_lt hH_le ENNReal.ofReal_lt_top
          have hHadj : Hκ.Adj x z :=
            graphOfAdj_adj_iff.mpr ⟨hxz, hH_fin, hHsym x z ▸ hH_fin⟩
          refine (hopDist_adj_le (ℓ := 1) le_rfl (by rw [hGnext_eq]; exact Or.inr hHadj)).trans ?_
          rw [hwnext_eq (Or.inr hHadj)]
          refine (ENNReal.ofReal_le_ofReal (unionWeight_le_right Gκ Hκ wκ wHκ hHadj)).trans ?_
          dsimp only [wHκ]; rw [weightOfAdj_mk, hHsym z x, min_self,
            ENNReal.ofReal_toReal hH_fin.ne]
          exact hH_le
      -- Apply the unified 3-case path decomposition with `β' = 1, δ = 0`!
      rcases alg1_three_case_walk hwκ_pos hGκ_le_next hwnext0 hwnext_le_κ out hW_pos
          (le_refl (0 : ℝ)) hseg S_seg q hqlen (hqwt_le_4R.trans h4R_le_SW) with
          hcase1 | ⟨h₁, h₂, _, kmid, x₁, x₂, L₁, Lmid, L₂, t₁, t₂, c₁, c₂, hne₁, hne₂,
            hhs, hk1m, hL1, hLm, hL2, hsumL, _, hhopmid, hx1, hx2, hbig1, hx1C, hdx1, hbig2,
            hx2C, hdx2⟩
      · -- Case 1: all segments covered by small clusters!
        have hstep : S_seg * (1 + 1) ≤ β := by dsimp only [β, mpcHopBound, S_seg]; omega
        rw [add_zero, ENNReal.ofReal_one, one_mul] at hcase1
        calc hopDist Gnext wnext β u v
            ≤ hopDist Gnext wnext (S_seg * (1 + 1)) u v := hopDist_anti_hops hstep u v
          _ ≤ ENNReal.ofReal (SimpleGraph.walkLength wκ q) := hcase1
          _ ≤ ENNReal.ofReal ((1 + ε') ^ κ) * graphDist G w u v := hqeq ▸ hrec
          _ ≤ ENNReal.ofReal ((1 + ε') ^ (κ + 1)) * graphDist G w u v := by
              refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
              rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + ε') κ]
      · -- Cases 2 & 3 unified: `u ⇝ x₁ → z₁ → z₂ → x₂ ⇝ v`!
        let z₁ := canonicalCenter _ hne₁
        let z₂ := canonicalCenter _ hne₂
        obtain ⟨hz1_β, hz1_star⟩ := hstar_edge t₁ c₁ hne₁ x₁ hbig1 hx1C hdx1
        obtain ⟨hz2_β, hz2_star_rev⟩ := hstar_edge t₂ c₂ hne₂ x₂ hbig2 hx2C hdx2
        have hz2_star : hopDist Gnext wnext 1 z₂ x₂ ≤ ENNReal.ofReal (2 * Dcov) :=
          hopDist_comm Gnext wnext 1 z₂ x₂ ▸ hz2_star_rev
        have hhop_z1z2 : hopDist Gκ wκ (4 * β + 1) z₁ z₂ ≤ ENNReal.ofReal (Lmid + 4 * Dcov) := by
          have hkmid_le : kmid ≤ 2 * β + 1 := by omega
          calc hopDist Gκ wκ (4 * β + 1) z₁ z₂
              ≤ hopDist Gκ wκ (β + ((2 * β + 1) + β)) z₁ z₂ :=
                hopDist_anti_hops (by omega) z₁ z₂
            _ ≤ hopDist Gκ wκ β z₁ x₁ + hopDist Gκ wκ ((2 * β + 1) + β) x₁ z₂ :=
                hopDist_triangle_add hwκ0 _ _ z₁ x₁ z₂
            _ ≤ hopDist Gκ wκ β z₁ x₁ +
                (hopDist Gκ wκ (2 * β + 1) x₁ x₂ + hopDist Gκ wκ β x₂ z₂) :=
                add_le_add le_rfl (hopDist_triangle_add hwκ0 _ _ x₁ x₂ z₂)
            _ ≤ hopDist Gκ wκ β z₁ x₁ +
                (hopDist Gκ wκ kmid x₁ x₂ + hopDist Gκ wκ β x₂ z₂) :=
                add_le_add le_rfl (add_le_add (hopDist_anti_hops hkmid_le x₁ x₂) le_rfl)
            _ ≤ ENNReal.ofReal (2 * Dcov) + (ENNReal.ofReal Lmid + ENNReal.ofReal (2 * Dcov)) :=
                add_le_add (hopDist_comm Gκ wκ β z₁ x₁ ▸ hz1_β) (add_le_add hhopmid hz2_β)
            _ = ENNReal.ofReal (Lmid + 4 * Dcov) := by
                rw [← ENNReal.ofReal_add hLm (by linarith),
                  ← ENNReal.ofReal_add (by linarith) (by linarith)]
                congr 1; ring
        have hclq_z1z2 : hopDist Gnext wnext 1 z₁ z₂ ≤ ENNReal.ofReal (Lmid + 4 * Dcov) := by
          by_cases hz_eq : z₁ = z₂
          · rw [hz_eq, hopDist_self]; exact zero_le
          · have hz1_big : z₁ ∈ bigCentersOf out :=
              mem_bigCentersOf_iff.mpr ⟨t₁, c₁, hne₁, hbig1, rfl⟩
            have hz2_big : z₂ ∈ bigCentersOf out :=
              mem_bigCentersOf_iff.mpr ⟨t₂, c₂, hne₂, hbig2, rfl⟩
            have hLmid_le_Wcap : Lmid + 4 * Dcov ≤ Wcap := by
              have hLmid_le_4R : Lmid ≤ 4 * R := by linarith
              have : Wcap = 16 * (n : ℝ) * Wmax := rfl
              nlinarith
            have hbc_le : mpcBigCliqueAdj A out (4 * β + 1) Wcap z₁ z₂ ≤
                ENNReal.ofReal (Lmid + 4 * Dcov) := by
              unfold mpcBigCliqueAdj
              have hcap : hopDist (graphOfAdj A) (weightOfAdj A) (4 * β + 1) z₁ z₂ ≤
                  ENNReal.ofReal Wcap :=
                hhop_z1z2.trans (ENNReal.ofReal_le_ofReal hLmid_le_Wcap)
              simp only [hz_eq, hz1_big, hz2_big, hcap, and_self, ↓reduceIte]
              exact hhop_z1z2
            have hH_le : H_adj z₁ z₂ ≤ ENNReal.ofReal (Lmid + 4 * Dcov) :=
              (min_le_right _ _).trans ((min_le_right _ _).trans hbc_le)
            have hH_fin : H_adj z₁ z₂ < ⊤ := lt_of_le_of_lt hH_le ENNReal.ofReal_lt_top
            have hHadj : Hκ.Adj z₁ z₂ :=
              graphOfAdj_adj_iff.mpr ⟨hz_eq, hH_fin, hHsym z₁ z₂ ▸ hH_fin⟩
            refine (hopDist_adj_le (ℓ := 1) le_rfl (by rw [hGnext_eq]; exact Or.inr hHadj)).trans ?_
            rw [hwnext_eq (Or.inr hHadj)]
            refine (ENNReal.ofReal_le_ofReal (unionWeight_le_right Gκ Hκ wκ wHκ hHadj)).trans ?_
            dsimp only [wHκ]; rw [weightOfAdj_mk, hHsym z₂ z₁, min_self,
              ENNReal.ofReal_toReal hH_fin.ne]
            exact hH_le
        rw [add_zero, ENNReal.ofReal_one, one_mul] at hx1 hx2
        have hstep_hops : h₁ + (1 + (1 + (1 + h₂))) ≤ β := by
          dsimp only [β, mpcHopBound, S_seg] at hhs ⊢; omega
        have htotal_real : L₁ + 2 * Dcov + (Lmid + 4 * Dcov) + 2 * Dcov + L₂ ≤
            (1 + ε') ^ (κ + 1) * D := by
          have hpow1 : (1 : ℝ) ≤ (1 + ε') ^ κ := one_le_pow₀ (by linarith)
          have h8D : 8 * Dcov ≤ ε' * (1 + ε') ^ κ * D := by
            have h1 : 8 * Dcov ≤ ε' * R / 2 := by dsimp only [R]; linarith
            have h2 : ε' * R / 2 ≤ ε' * D := by nlinarith
            have h3 : ε' * D ≤ ε' * (1 + ε') ^ κ * D := by nlinarith
            linarith
          rw [pow_succ']
          nlinarith
        calc hopDist Gnext wnext β u v
            ≤ hopDist Gnext wnext (h₁ + (1 + (1 + (1 + h₂)))) u v :=
              hopDist_anti_hops hstep_hops u v
          _ ≤ hopDist Gnext wnext h₁ u x₁ +
              hopDist Gnext wnext (1 + (1 + (1 + h₂))) x₁ v :=
              hopDist_triangle_add hwnext0 _ _ u x₁ v
          _ ≤ hopDist Gnext wnext h₁ u x₁ +
              (hopDist Gnext wnext 1 x₁ z₁ + hopDist Gnext wnext (1 + (1 + h₂)) z₁ v) :=
              add_le_add le_rfl (hopDist_triangle_add hwnext0 _ _ x₁ z₁ v)
          _ ≤ hopDist Gnext wnext h₁ u x₁ +
              (hopDist Gnext wnext 1 x₁ z₁ +
                (hopDist Gnext wnext 1 z₁ z₂ + hopDist Gnext wnext (1 + h₂) z₂ v)) :=
              add_le_add le_rfl (add_le_add le_rfl (hopDist_triangle_add hwnext0 _ _ z₁ z₂ v))
          _ ≤ hopDist Gnext wnext h₁ u x₁ +
              (hopDist Gnext wnext 1 x₁ z₁ +
                (hopDist Gnext wnext 1 z₁ z₂ +
                  (hopDist Gnext wnext 1 z₂ x₂ + hopDist Gnext wnext h₂ x₂ v))) :=
              add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl
                (hopDist_triangle_add hwnext0 _ _ z₂ x₂ v)))
          _ ≤ ENNReal.ofReal L₁ +
              (ENNReal.ofReal (2 * Dcov) +
                (ENNReal.ofReal (Lmid + 4 * Dcov) +
                  (ENNReal.ofReal (2 * Dcov) + ENNReal.ofReal L₂))) :=
              add_le_add hx1 (add_le_add hz1_star (add_le_add hclq_z1z2 (add_le_add hz2_star hx2)))
          _ = ENNReal.ofReal (L₁ + 2 * Dcov + (Lmid + 4 * Dcov) + 2 * Dcov + L₂) := by
              rw [← ENNReal.ofReal_add (by linarith) hL2,
                ← ENNReal.ofReal_add (by linarith) (by linarith),
                ← ENNReal.ofReal_add (by linarith) (by linarith),
                ← ENNReal.ofReal_add hL1 (by linarith)]
              congr 1; ring
          _ ≤ ENNReal.ofReal ((1 + ε') ^ (κ + 1) * D) := ENNReal.ofReal_le_ofReal htotal_real
          _ = ENNReal.ofReal ((1 + ε') ^ (κ + 1)) * graphDist G w u v := by
              rw [ENNReal.ofReal_mul (by positivity), hD_eq]
  have hGle_next : G ≤ Gnext := hGleA.trans hGκ_le_next
  have hwNext_le : ∀ ⦃a b : V⦄, G.Adj a b → wnext s(a, b) ≤ w s(a, b) :=
    fun _ _ h ↦ (hwnext_le_κ (hGleA h)).trans (hwAle h)
  have hGdist_next : ∀ u v, graphDist G w u v ≤ graphDist Gnext wnext u v :=
    fun u v ↦ (hGdist_le u v).trans (hDist_Gκ_le_next u v)
  refine ⟨⟨hAnext_sym, hAnext_diag, hGle_next, hwNext_le, huNext, hNextMax, hGdist_next,
    hstretch_next⟩, hDist_G_le_H, huH, ?_⟩
  exact edgeCount_mpcScaleHopsetAdj_le hn A out (2 * β + 1) (4 * β + 1) Wcap

end Papers.arxiv_1911_07154

end
