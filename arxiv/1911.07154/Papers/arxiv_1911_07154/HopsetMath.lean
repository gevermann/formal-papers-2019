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

public import Papers.arxiv_1911_07154.HopsetAlgebra

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Scale Stretch Induction and Overlap Note for Algorithm 1

This module establishes the deterministic 3-case stretch/hopbound induction (`main.tex:252-293`)
and compiling cover-overlap counterexample for Yasamin Nazari, *Sparse Hopsets in Congested Clique*
(`arXiv:1911.07154`):

* `Alg1ScaleInv`, `alg1ScaleInv_zero`, `scale_step_invariant`: proves that one scale of Algorithm 1
  preserves `d_G ≤ d_{G_{κ+1}}`, `IsUnitLowerBounded`, and weight cap `16 * n * Wmax`, extends
  `(β, (1 + ε')^κ)`-stretch from distance `2^κ` to `2^{κ+1}` via Lemma `lem:rec_hopbound` and the
  3-case analysis (`main.tex:286-293`), and bounds `edgeCount H_κ`.
* `small_cluster_overlap_counterexample`: compiling Case-1 witness illustrating the `T`-fold
  overlap factor when counting clusters of size `s` across `T` independent partitions
  (`main.tex:279-283`).
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_1911_07154

universe u

/-! ### Single-Scale Stretch, Hopbound, and Invariant Preservation (`main.tex:274-293`) -/

/-- Walk greedy splitting lemma for partitioning a `(2β + 1)`-hop walk into `≤ m` subpaths of
weight `≤ W` and `≤ m - 1` single edges. -/
private theorem walk_split_alg1 {V : Type u} {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {u v : V} (p : G.Walk u v) : ∀ {W : ℝ}, 0 < W → W < SimpleGraph.walkLength w p →
      ∃ (z z' : V) (p₁ : G.Walk u z) (hadj : G.Adj z z') (p₂ : G.Walk z' v),
        p = p₁.append (.cons hadj p₂) ∧
        p₁.length + 1 + p₂.length = p.length ∧
        SimpleGraph.walkLength w p₁ < W ∧
        W ≤ SimpleGraph.walkLength w p₁ + w s(z, z') := by
  induction p with
  | nil => intro W hW hlt; simp at hlt; linarith
  | cons hadj q ih =>
    rename_i a b c
    intro W hW hlt
    rw [SimpleGraph.walkLength_cons] at hlt
    by_cases h1 : W ≤ w s(a, b)
    · exact ⟨a, b, .nil, hadj, q, rfl, by simp; omega, by simpa using hW, by simpa using h1⟩
    · have hW' : 0 < W - w s(a, b) := by linarith
      obtain ⟨z, z', q₁, hadj', q₂, hq, hlen, hlt1, hge1⟩ := ih hW' (by linarith)
      refine ⟨z, z', .cons hadj q₁, hadj', q₂, by simp [hq], ?_, ?_, ?_⟩
      · simp only [SimpleGraph.Walk.length_cons]; omega
      · rw [SimpleGraph.walkLength_cons]; linarith
      · rw [SimpleGraph.walkLength_cons]; linarith

/-- **3-Case Path Decomposition Lemma (`main.tex:274-276, 286-293`)**:
Given a walk `q` of `≤ ℓ_bf` hops and weight `≤ m * W` in `G_κ`, where every `≤ ℓ_bf`-hop subpath
of weight `≤ W` lies inside either a small cluster (giving a `β'`-hop `(1 + δ)`-stretch path in
`G_{κ+1}`) or a big cluster with center `z ∈ bigCentersOf out`, EITHER all segments lie in small
clusters (Case 1: `m * (β' + 1)` hops, `(1 + δ)`-stretch), OR there exist entry/exit vertices
`x₁, x₂` and big centers `z₁, z₂` (Cases 2 & 3 unified!) such that the prefix `u ⇝ x₁` and suffix
`x₂ ⇝ v` are all-small with combined hops `≤ m * (β' + 1)` and `d_{G_κ}(x₁, x₂) ≤ Lmid`. -/
theorem alg1_three_case_walk {V : Type u} [Fintype V] [LinearOrder V] {T : ℕ}
    {Gκ Gnext : SimpleGraph V} {wκ wnext : Sym2 V → ℝ}
    (hwκ : ∀ ⦃a b : V⦄, Gκ.Adj a b → 0 < wκ s(a, b))
    (hG_le : Gκ ≤ Gnext)
    (hwnext0 : ∀ ⦃a b : V⦄, Gnext.Adj a b → 0 ≤ wnext s(a, b))
    (hwnext_le : ∀ ⦃a b : V⦄, Gκ.Adj a b → wnext s(a, b) ≤ wκ s(a, b))
    (out : V → Fin T → V) {ℓ_bf β' : ℕ} {W δ Dcov : ℝ}
    (hW : 0 < W) (hδ0 : 0 ≤ δ)
    (hseg : ∀ {a b : V} (r : Gκ.Walk a b), r.length ≤ ℓ_bf → SimpleGraph.walkLength wκ r ≤ W →
      hopDist Gnext wnext β' a b ≤
        ENNReal.ofReal (1 + δ) * ENNReal.ofReal (SimpleGraph.walkLength wκ r) ∨
      ∃ (t : Fin T) (c : V) (h : (runCluster out t c).Nonempty),
        Nat.sqrt (Fintype.card V) ≤ (runCluster out t c).card ∧
        a ∈ runCluster out t c ∧ b ∈ runCluster out t c ∧
        graphDist Gκ wκ a (canonicalCenter _ h) ≤ ENNReal.ofReal Dcov ∧
        graphDist Gκ wκ b (canonicalCenter _ h) ≤ ENNReal.ofReal Dcov) :
    ∀ (m : ℕ) {u v : V} (q : Gκ.Walk u v),
      q.length ≤ ℓ_bf → SimpleGraph.walkLength wκ q ≤ (m : ℝ) * W →
      hopDist Gnext wnext (m * (β' + 1)) u v ≤
        ENNReal.ofReal (1 + δ) * ENNReal.ofReal (SimpleGraph.walkLength wκ q) ∨
      ∃ (h₁ h₂ k₁ kmid : ℕ) (x₁ x₂ : V) (L₁ Lmid L₂ : ℝ)
        (t₁ t₂ : Fin T) (c₁ c₂ : V)
        (hne₁ : (runCluster out t₁ c₁).Nonempty) (hne₂ : (runCluster out t₂ c₂).Nonempty),
        h₁ + h₂ ≤ m * (β' + 1) ∧
        k₁ + kmid ≤ q.length ∧
        0 ≤ L₁ ∧ 0 ≤ Lmid ∧ 0 ≤ L₂ ∧
        L₁ + Lmid + L₂ = SimpleGraph.walkLength wκ q ∧
        hopDist Gκ wκ k₁ u x₁ ≤ ENNReal.ofReal L₁ ∧
        hopDist Gκ wκ kmid x₁ x₂ ≤ ENNReal.ofReal Lmid ∧
        hopDist Gnext wnext h₁ u x₁ ≤ ENNReal.ofReal (1 + δ) * ENNReal.ofReal L₁ ∧
        hopDist Gnext wnext h₂ x₂ v ≤ ENNReal.ofReal (1 + δ) * ENNReal.ofReal L₂ ∧
        Nat.sqrt (Fintype.card V) ≤ (runCluster out t₁ c₁).card ∧
        x₁ ∈ runCluster out t₁ c₁ ∧
        graphDist Gκ wκ x₁ (canonicalCenter _ hne₁) ≤ ENNReal.ofReal Dcov ∧
        Nat.sqrt (Fintype.card V) ≤ (runCluster out t₂ c₂).card ∧
        x₂ ∈ runCluster out t₂ c₂ ∧
        graphDist Gκ wκ x₂ (canonicalCenter _ hne₂) ≤ ENNReal.ofReal Dcov := by
  have hwκ0 : ∀ ⦃a b : V⦄, Gκ.Adj a b → 0 ≤ wκ s(a, b) := fun _ _ h ↦ (hwκ h).le
  have hedge : ∀ {a b : V} (hab : Gκ.Adj a b),
      hopDist Gnext wnext 1 a b ≤ ENNReal.ofReal (1 + δ) * ENNReal.ofReal (wκ s(a, b)) := by
    intro a b hab
    have h1 : hopDist Gnext wnext 1 a b ≤ ENNReal.ofReal (wκ s(a, b)) :=
      (hopDist_adj_le (ℓ := 1) le_rfl (hG_le hab)).trans (ENNReal.ofReal_le_ofReal (hwnext_le hab))
    refine h1.trans ?_
    rw [← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [hwκ hab])
  intro m
  induction m with
  | zero =>
    intro u v q _ hq
    simp only [Nat.cast_zero, zero_mul] at hq
    have hq0 : SimpleGraph.walkLength wκ q = 0 :=
      le_antisymm hq (SimpleGraph.walkLength_nonneg wκ hwκ0 q)
    cases q with
    | nil => left; simp
    | cons hadj r =>
      rw [SimpleGraph.walkLength_cons] at hq0
      linarith [hwκ hadj, SimpleGraph.walkLength_nonneg wκ hwκ0 r]
  | succ m ih =>
    intro u v q hqlen hqwt
    by_cases hleW : SimpleGraph.walkLength wκ q ≤ W
    · rcases hseg q hqlen hleW with hsm | ⟨t, c, hne, hbig, huC, hvC, hdu, hdv⟩
      · left
        have hstep : β' ≤ (m + 1) * (β' + 1) := by nlinarith
        exact (hopDist_anti_hops hstep u v).trans hsm
      · right
        exact ⟨0, 0, 0, q.length, u, v, 0, SimpleGraph.walkLength wκ q, 0, t, t, c, c, hne, hne,
          by omega, by omega, le_rfl, SimpleGraph.walkLength_nonneg wκ hwκ0 q, le_rfl, by ring,
          by simp, hopDist_le_of_walk (w := wκ) q le_rfl, by simp, by simp,
          hbig, huC, hdu, hbig, hvC, hdv⟩
    · have hgtW : W < SimpleGraph.walkLength wκ q := lt_of_not_ge hleW
      obtain ⟨z, z', q₁, hadj, q₂, hq_eq, hq_lens, hq1_lt, hcross⟩ := walk_split_alg1 q hW hgtW
      have hq_sum : SimpleGraph.walkLength wκ q =
          SimpleGraph.walkLength wκ q₁ + wκ s(z, z') + SimpleGraph.walkLength wκ q₂ := by
        rw [hq_eq, SimpleGraph.walkLength_append, SimpleGraph.walkLength_cons]; ring
      have hq1_nn : 0 ≤ SimpleGraph.walkLength wκ q₁ := SimpleGraph.walkLength_nonneg wκ hwκ0 q₁
      have hq2_nn : 0 ≤ SimpleGraph.walkLength wκ q₂ := SimpleGraph.walkLength_nonneg wκ hwκ0 q₂
      have hq2_wt : SimpleGraph.walkLength wκ q₂ ≤ (m : ℝ) * W := by push_cast at hqwt; linarith
      rcases hseg q₁ (by omega) hq1_lt.le with hsm1 | ⟨t₁, c₁, hne₁, hbig₁, huC₁, hzC₁, hdu₁, hdz₁⟩
      · rcases ih q₂ (by omega) hq2_wt with hsm2 |
            ⟨h₁, h₂, k₁, kmid, x₁, x₂, L₁, Lmid, L₂, t₁, t₂, c₁, c₂, hne₁, hne₂,
              hhs, hk1m, hL1, hLm, hL2, hsum2, hdL1, hdmid, hx1, hx2, hbig1, hx1C, hdx1, hbig2,
                hx2C, hdx2⟩
        · left
          have hhop : (m + 1) * (β' + 1) = β' + (1 + m * (β' + 1)) := by ring
          rw [hhop]
          calc hopDist Gnext wnext (β' + (1 + m * (β' + 1))) u v
              ≤ hopDist Gnext wnext β' u z + hopDist Gnext wnext (1 + m * (β' + 1)) z v :=
                hopDist_triangle_add hwnext0 _ _ u z v
            _ ≤ hopDist Gnext wnext β' u z +
                (hopDist Gnext wnext 1 z z' + hopDist Gnext wnext (m * (β' + 1)) z' v) :=
                add_le_add le_rfl (hopDist_triangle_add hwnext0 _ _ z z' v)
            _ ≤ ENNReal.ofReal (1 + δ) * ENNReal.ofReal (SimpleGraph.walkLength wκ q₁) +
                (ENNReal.ofReal (1 + δ) * ENNReal.ofReal (wκ s(z, z')) +
                 ENNReal.ofReal (1 + δ) * ENNReal.ofReal (SimpleGraph.walkLength wκ q₂)) :=
                add_le_add hsm1 (add_le_add (hedge hadj) hsm2)
            _ = ENNReal.ofReal (1 + δ) * ENNReal.ofReal (SimpleGraph.walkLength wκ q) := by
                rw [← mul_add, ← mul_add, ← ENNReal.ofReal_add (hwκ hadj).le hq2_nn,
                  ← ENNReal.ofReal_add hq1_nn (add_nonneg (hwκ hadj).le hq2_nn), hq_sum, add_assoc]
        · right
          have hd_ux1 : hopDist Gκ wκ (q₁.length + 1 + k₁) u x₁ ≤
              ENNReal.ofReal (SimpleGraph.walkLength wκ q₁ + wκ s(z, z') + L₁) := by
            calc hopDist Gκ wκ (q₁.length + 1 + k₁) u x₁
                ≤ hopDist Gκ wκ q₁.length u z + hopDist Gκ wκ (1 + k₁) z x₁ := by
                  rw [add_assoc]; exact hopDist_triangle_add hwκ0 _ _ u z x₁
              _ ≤ hopDist Gκ wκ q₁.length u z +
                  (hopDist Gκ wκ 1 z z' + hopDist Gκ wκ k₁ z' x₁) :=
                  add_le_add le_rfl (hopDist_triangle_add hwκ0 _ _ z z' x₁)
              _ ≤ ENNReal.ofReal (SimpleGraph.walkLength wκ q₁) +
                  (ENNReal.ofReal (wκ s(z, z')) + ENNReal.ofReal L₁) :=
                  add_le_add (hopDist_le_of_walk (w := wκ) q₁ le_rfl)
                    (add_le_add (hopDist_adj_le (w := wκ) (ℓ := 1) le_rfl hadj) hdL1)
              _ = ENNReal.ofReal (SimpleGraph.walkLength wκ q₁ + wκ s(z, z') + L₁) := by
                  rw [← ENNReal.ofReal_add (hwκ hadj).le hL1,
                    ← ENNReal.ofReal_add hq1_nn (add_nonneg (hwκ hadj).le hL1), add_assoc]
          refine ⟨β' + 1 + h₁, h₂, q₁.length + 1 + k₁, kmid, x₁, x₂,
            SimpleGraph.walkLength wκ q₁ + wκ s(z, z') + L₁,
            Lmid, L₂, t₁, t₂, c₁, c₂, hne₁, hne₂, by nlinarith, by omega,
            by linarith [hwκ hadj], hLm, hL2,
            by linarith, hd_ux1, hdmid, ?_, hx2, hbig1, hx1C, hdx1, hbig2, hx2C, hdx2⟩
          calc hopDist Gnext wnext (β' + 1 + h₁) u x₁
              ≤ hopDist Gnext wnext β' u z + hopDist Gnext wnext (1 + h₁) z x₁ := by
                rw [add_assoc]; exact hopDist_triangle_add hwnext0 _ _ u z x₁
            _ ≤ hopDist Gnext wnext β' u z +
                (hopDist Gnext wnext 1 z z' + hopDist Gnext wnext h₁ z' x₁) :=
                add_le_add le_rfl (hopDist_triangle_add hwnext0 _ _ z z' x₁)
            _ ≤ ENNReal.ofReal (1 + δ) * ENNReal.ofReal (SimpleGraph.walkLength wκ q₁) +
                (ENNReal.ofReal (1 + δ) * ENNReal.ofReal (wκ s(z, z')) +
                 ENNReal.ofReal (1 + δ) * ENNReal.ofReal L₁) :=
                add_le_add hsm1 (add_le_add (hedge hadj) hx1)
            _ = ENNReal.ofReal (1 + δ) *
                  ENNReal.ofReal (SimpleGraph.walkLength wκ q₁ + wκ s(z, z') + L₁) := by
                rw [← mul_add, ← mul_add, ← ENNReal.ofReal_add (hwκ hadj).le hL1,
                  ← ENNReal.ofReal_add hq1_nn (add_nonneg (hwκ hadj).le hL1), add_assoc]
      · rcases ih q₂ (by omega) hq2_wt with hsm2 |
            ⟨h₁, h₂, k₁, kmid, x₁, x₂, L₁, Lmid, L₂, _, t₂, _, c₂, _, hne₂,
              hhs, hk1m, hL1, hLm, hL2, hsum2, hdL1, hdmid, _, hx2, _, _, _, hbig2, hx2C, hdx2⟩
        · right
          have hhop : 0 + (1 + m * (β' + 1)) ≤ (m + 1) * (β' + 1) := by nlinarith
          refine ⟨0, 1 + m * (β' + 1), 0, q₁.length, u, z, 0, SimpleGraph.walkLength wκ q₁,
            wκ s(z, z') + SimpleGraph.walkLength wκ q₂, t₁, t₁, c₁, c₁, hne₁, hne₁,
            hhop, by omega, le_rfl, hq1_nn, add_nonneg (hwκ hadj).le hq2_nn, by linarith, by simp,
            hopDist_le_of_walk (w := wκ) q₁ le_rfl, by simp, ?_, hbig₁, huC₁, hdu₁, hbig₁, hzC₁,
            hdz₁⟩
          calc hopDist Gnext wnext (1 + m * (β' + 1)) z v
              ≤ hopDist Gnext wnext 1 z z' + hopDist Gnext wnext (m * (β' + 1)) z' v :=
                hopDist_triangle_add hwnext0 _ _ z z' v
            _ ≤ ENNReal.ofReal (1 + δ) * ENNReal.ofReal (wκ s(z, z')) +
                ENNReal.ofReal (1 + δ) * ENNReal.ofReal (SimpleGraph.walkLength wκ q₂) :=
                add_le_add (hedge hadj) hsm2
            _ = ENNReal.ofReal (1 + δ) *
                  ENNReal.ofReal (wκ s(z, z') + SimpleGraph.walkLength wκ q₂) := by
                rw [← mul_add, ← ENNReal.ofReal_add (hwκ hadj).le hq2_nn]
        · right
          have hhop : 0 + h₂ ≤ (m + 1) * (β' + 1) := by nlinarith
          have hd_ux2 : hopDist Gκ wκ (q₁.length + 1 + k₁ + kmid) u x₂ ≤
              ENNReal.ofReal (SimpleGraph.walkLength wκ q₁ + wκ s(z, z') + L₁ + Lmid) := by
            calc hopDist Gκ wκ (q₁.length + 1 + k₁ + kmid) u x₂
                ≤ hopDist Gκ wκ q₁.length u z + hopDist Gκ wκ (1 + (k₁ + kmid)) z x₂ := by
                  rw [show q₁.length + 1 + k₁ + kmid = q₁.length + (1 + (k₁ + kmid)) by omega]
                  exact hopDist_triangle_add hwκ0 _ _ u z x₂
              _ ≤ hopDist Gκ wκ q₁.length u z +
                  (hopDist Gκ wκ 1 z z' + hopDist Gκ wκ (k₁ + kmid) z' x₂) :=
                  add_le_add le_rfl (hopDist_triangle_add hwκ0 _ _ z z' x₂)
              _ ≤ hopDist Gκ wκ q₁.length u z +
                  (hopDist Gκ wκ 1 z z' + (hopDist Gκ wκ k₁ z' x₁ + hopDist Gκ wκ kmid x₁ x₂)) :=
                  add_le_add le_rfl (add_le_add le_rfl (hopDist_triangle_add hwκ0 _ _ z' x₁ x₂))
              _ ≤ ENNReal.ofReal (SimpleGraph.walkLength wκ q₁) +
                  (ENNReal.ofReal (wκ s(z, z')) + (ENNReal.ofReal L₁ + ENNReal.ofReal Lmid)) :=
                  add_le_add (hopDist_le_of_walk (w := wκ) q₁ le_rfl)
                    (add_le_add (hopDist_adj_le (w := wκ) (ℓ := 1) le_rfl hadj)
                      (add_le_add hdL1 hdmid))
              _ = ENNReal.ofReal (SimpleGraph.walkLength wκ q₁ + wκ s(z, z') + L₁ + Lmid) := by
                  rw [← ENNReal.ofReal_add hL1 hLm,
                    ← ENNReal.ofReal_add (hwκ hadj).le (add_nonneg hL1 hLm),
                    ← ENNReal.ofReal_add hq1_nn
                      (add_nonneg (hwκ hadj).le (add_nonneg hL1 hLm)),
                    add_assoc, add_assoc]
          exact ⟨0, h₂, 0, q₁.length + 1 + k₁ + kmid, u, x₂, 0,
            SimpleGraph.walkLength wκ q₁ + wκ s(z, z') + L₁ + Lmid, L₂,
            t₁, t₂, c₁, c₂, hne₁, hne₂, hhop, by omega, le_rfl, by linarith [hwκ hadj], hL2,
            by linarith, by simp, hd_ux2, by simp, hx2, hbig₁, huC₁, hdu₁, hbig2, hx2C, hdx2⟩

/-- **Scale-`κ` Invariant Bundle**: encapsulates the exact induction hypotheses maintained across
scales `κ = 0, 1, ..., alg1ScaleCount n Wmax` of Algorithm 1 (`main.tex:252-293`). -/
@[expose]
def Alg1ScaleInv {V : Type u} [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (k : ℕ) (Wmax ε : ℝ) (κ : ℕ) (A : V → V → ℝ≥0∞) : Prop :=
  let n := Fintype.card V
  let ε' := alg1EpsPrime n Wmax ε
  let β := alg1HopBound n k Wmax ε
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

/-- Base case `κ = 0` of `Alg1ScaleInv`: the input graph `adjWeight G w` itself satisfies all
scale-0 invariants. -/
theorem alg1ScaleInv_zero {V : Type u} [Fintype V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {Wmax : ℝ} (hn : 2 ≤ Fintype.card V) (hu : IsUnitLowerBounded G w) (hW : 1 ≤ Wmax)
    (hWmax : ∀ ⦃a b : V⦄, G.Adj a b → w s(a, b) ≤ Wmax)
    (k : ℕ) (ε : ℝ) :
    Alg1ScaleInv G w k Wmax ε 0 (adjWeight G w) := by
  have hw0 : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b) := fun _ _ h ↦ by linarith [hu h]
  have hG_eq : graphOfAdj (adjWeight G w) = G := graphOfAdj_adjWeight G w
  have hw_eq : ∀ ⦃a b : V⦄, G.Adj a b → weightOfAdj (adjWeight G w) s(a, b) = w s(a, b) := by
    intro a b hab
    rw [weightOfAdj_mk, adjWeight_comm G w b a, min_self, adjWeight_of_adj hab,
      ENNReal.toReal_ofReal (hw0 hab)]
  refine ⟨adjWeight_comm G w, adjWeight_self G w, by rw [hG_eq],
    fun _ _ h ↦ (hw_eq h).le, ?_, ?_, ?_, ?_⟩
  · intro a b hab; rw [hG_eq] at hab; rw [hw_eq hab]; exact hu hab
  · intro a b hab
    rw [hG_eq] at hab; rw [hw_eq hab]
    have h1 : Wmax ≤ alg1AugWmax (Fintype.card V) Wmax := by
      rw [alg1AugWmax_eq]
      have hn2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
      nlinarith
    exact (hWmax hab).trans h1
  · intro u v
    rw [hG_eq, graphDist_eq_of_adj_eq hw_eq]
  · intro u v hd
    rw [hG_eq, hopDist_eq_of_adj_eq hw_eq]
    simp only [pow_zero, ENNReal.ofReal_one, one_mul] at hd ⊢
    have hβ : 1 ≤ alg1HopBound (Fintype.card V) k Wmax ε :=
      one_le_alg1HopBound (Fintype.card V) k Wmax ε
    calc hopDist G w (alg1HopBound (Fintype.card V) k Wmax ε) u v
        ≤ hopDist G w 1 u v := hopDist_anti_hops hβ u v
      _ = graphDist G w u v := hopDist_eq_graphDist_of_unit_lower hu (by simpa using hd)

/-- Step 1 of `scale_step_invariant`: every edge of `scaleHopsetAdj` is lower-bounded by
`graphDist Gκ wκ`, capped at `Wcap`, and `≥ 1`, so `minAdj A H_adj` preserves unit lower bounds,
weight caps, and shortest-path lower bounds. -/
private theorem scale_step_edges_valid {V : Type u} [Fintype V] [LinearOrder V] {T : ℕ}
    {G : SimpleGraph V} {w : Sym2 V → ℝ} {Wmax : ℝ}
    {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {A : V → V → ℝ≥0∞}
    (hAsym : ∀ u v, A u v = A v u)
    (huA : IsUnitLowerBounded (graphOfAdj A) (weightOfAdj A))
    (hAmax : ∀ ⦃a b : V⦄, (graphOfAdj A).Adj a b →
      weightOfAdj A s(a, b) ≤ alg1AugWmax (Fintype.card V) Wmax)
    (hGdist_le : ∀ u v, graphDist G w u v ≤ graphDist (graphOfAdj A) (weightOfAdj A) u v)
    (hW : 1 ≤ Wmax) (out : V → Fin T → V) {est : V → V → ℝ≥0∞}
    (hest : ∀ u : V, ∀ z ∈ bigCentersOf out,
      graphDist (graphOfAdj A) (weightOfAdj A) u z ≤ est u z ∧
      est u z ≤ ENNReal.ofReal (1 + alg1EpsPrime (Fintype.card V) Wmax ε / 4) *
        graphDist (graphOfAdj A) (weightOfAdj A) u z) :
    let n := Fintype.card V
    let ε' := alg1EpsPrime n Wmax ε
    let β := alg1HopBound n k Wmax ε
    let H_adj := scaleHopsetAdj A out est k (2 * β + 1) (ε' / 4) (alg1AugWmax n Wmax)
    IsUnitLowerBounded (graphOfAdj H_adj) (weightOfAdj H_adj) ∧
    IsUnitLowerBounded (graphOfAdj (minAdj A H_adj)) (weightOfAdj (minAdj A H_adj)) ∧
    (∀ ⦃a b : V⦄, (graphOfAdj (minAdj A H_adj)).Adj a b →
      weightOfAdj (minAdj A H_adj) s(a, b) ≤ alg1AugWmax n Wmax) ∧
    (∀ u v, graphDist (graphOfAdj A) (weightOfAdj A) u v ≤
      graphDist (graphOfAdj (minAdj A H_adj)) (weightOfAdj (minAdj A H_adj)) u v) ∧
    (∀ u v, graphDist G w u v ≤ graphDist (graphOfAdj H_adj) (weightOfAdj H_adj) u v) := by
  classical
  intro n ε' β H_adj
  let Gκ := graphOfAdj A
  let wκ := weightOfAdj A
  let Hκ := graphOfAdj H_adj
  let wHκ := weightOfAdj H_adj
  let Anext := minAdj A H_adj
  let Gnext := graphOfAdj Anext
  let wnext := weightOfAdj Anext
  let Wcap := alg1AugWmax n Wmax
  have hwκ_pos : ∀ ⦃a b : V⦄, Gκ.Adj a b → 0 < wκ s(a, b) := fun _ _ h ↦ by linarith [huA h]
  have hwκ0 : ∀ ⦃a b : V⦄, Gκ.Adj a b → 0 ≤ wκ s(a, b) := fun _ _ h ↦ (hwκ_pos h).le
  have hε'0 : 0 < ε' := alg1EpsPrime_pos n Wmax hε0
  have hε'half : ε' ≤ 1 / 2 := alg1EpsPrime_le_half n Wmax hε1
  have hε'4_0 : 0 < ε' / 4 := by linarith
  have hε'4_1 : ε' / 4 ≤ 1 := by linarith
  have hHsym : ∀ u v, H_adj u v = H_adj v u :=
    scaleHopsetAdj_symm A out est k (2 * β + 1) (ε' / 4) Wcap
  have hH_dist_ge : ∀ ⦃a b : V⦄, Hκ.Adj a b →
      graphDist Gκ wκ a b ≤ ENNReal.ofReal (wHκ s(a, b)) ∧ wHκ s(a, b) ≤ Wcap := by
    intro a b hadj
    rw [graphOfAdj_adj_iff] at hadj
    have hfin : H_adj a b < ⊤ := hadj.2.1
    have hw_eq : wHκ s(a, b) = (H_adj a b).toReal := by
      dsimp only [wHκ]; rw [weightOfAdj_mk, hHsym b a, min_self]
    have hofReal : ENNReal.ofReal (wHκ s(a, b)) = H_adj a b := by
      rw [hw_eq, ENNReal.ofReal_toReal hfin.ne]
    rw [hofReal, hw_eq]
    have hWcap_nn : 0 ≤ Wcap := alg1AugWmax_nonneg n (by linarith)
    have hsm_ge : ∀ u v, u ≠ v →
        graphDist Gκ wκ u v ≤ scaleSmallAdj A out k (ε' / 4) Wcap u v := by
      intro u v huv
      rw [scaleSmallAdj_of_ne A out k (ε' / 4) Wcap huv]
      refine le_iInf fun t ↦ le_iInf fun c ↦ ?_
      by_cases hc : (runCluster out t c).card < Nat.sqrt (Fintype.card V) ∧
          u ∈ runCluster out t c ∧ v ∈ runCluster out t c
      · by_cases hres :
            let res := canonicalHP (Gκ.induce (runCluster out t c : Set V))
              (inducedWeight (C := (runCluster out t c : Set V)) wκ) k (ε' / 4)
            res.1.Adj ⟨u, hc.2.1⟩ ⟨v, hc.2.2⟩ ∧ res.2 s(⟨u, hc.2.1⟩, ⟨v, hc.2.2⟩) ≤ Wcap
        · rw [smallClusterHPAdj_of_adj A (runCluster out t c) k (ε' / 4) Wcap huv hc hres]
          let G_C := Gκ.induce (runCluster out t c : Set V)
          let w_C := inducedWeight (C := (runCluster out t c : Set V)) wκ
          have hwC : ∀ ⦃x y : (runCluster out t c : Set V)⦄, G_C.Adj x y → 0 < w_C s(x, y) :=
            fun _ _ h ↦ by dsimp only [w_C]; rw [inducedWeight_mk]; exact hwκ_pos h
          have hwC0 : ∀ ⦃x y : (runCluster out t c : Set V)⦄, G_C.Adj x y → 0 ≤ w_C s(x, y) :=
            fun _ _ h ↦ (hwC h).le
          have hspec := canonicalHP_spec G_C w_C hwC hk hε'4_0 hε'4_1
          let res := canonicalHP G_C w_C k (ε' / 4)
          have hβ'1 : 1 ≤ hpHopBound k (ε' / 4) := one_le_hpHopBound k (ε' / 4)
          have h1 : graphDist Gκ wκ u v ≤ graphDist G_C w_C ⟨u, hc.2.1⟩ ⟨v, hc.2.2⟩ := by
            by_cases hr : G_C.Reachable ⟨u, hc.2.1⟩ ⟨v, hc.2.2⟩
            · obtain ⟨p, -, hp⟩ := exists_isPath_eq_graphDist hwC0 hr
              rw [← hp]
              have hlen_map : ∀ {x y : (runCluster out t c : Set V)} (q : G_C.Walk x y),
                  SimpleGraph.walkLength wκ
                    (q.map (SimpleGraph.Embedding.induce (runCluster out t c : Set V)).toHom) =
                    SimpleGraph.walkLength w_C q := by
                intro x y q
                induction q with
                | nil => simp
                | cons _ _ ih =>
                  simp only [SimpleGraph.Walk.map_cons, SimpleGraph.walkLength_cons, ih]
                  dsimp only [w_C]; rw [inducedWeight_mk]; rfl
              exact hlen_map p ▸ graphDist_le_of_walk (w := wκ) _
            · rw [graphDist_eq_top_of_not_reachable hr]; exact le_top
          have h2 : graphDist G_C w_C ⟨u, hc.2.1⟩ ⟨v, hc.2.2⟩ ≤
              hopDist (G_C ⊔ res.1) (unionWeight G_C res.1 w_C res.2)
                (hpHopBound k (ε' / 4)) ⟨u, hc.2.1⟩ ⟨v, hc.2.2⟩ :=
            (hspec.1.2 ⟨u, hc.2.1⟩ ⟨v, hc.2.2⟩).1
          have h3 : hopDist (G_C ⊔ res.1) (unionWeight G_C res.1 w_C res.2)
              (hpHopBound k (ε' / 4)) ⟨u, hc.2.1⟩ ⟨v, hc.2.2⟩ ≤
              ENNReal.ofReal (res.2 s(⟨u, hc.2.1⟩, ⟨v, hc.2.2⟩)) :=
            (hopDist_anti_hops hβ'1 _ _).trans
              ((hopDist_adj_le (ℓ := 1) le_rfl (Or.inr hres.1)).trans
                (ENNReal.ofReal_le_ofReal (unionWeight_le_right G_C res.1 w_C res.2 hres.1)))
          exact h1.trans (h2.trans h3)
        · rw [smallClusterHPAdj_eq_top_of_not_adj A (runCluster out t c) k (ε' / 4) Wcap
            huv hc hres]
          exact le_top
      · rw [smallClusterHPAdj_eq_top_of_not_mem A (runCluster out t c) k (ε' / 4) Wcap huv hc]
        exact le_top
    have hst_ge : ∀ u v, u ≠ v →
        graphDist Gκ wκ u v ≤ scaleStarAdj A out (2 * β + 1) Wcap u v :=
      fun _ _ huv ↦ graphDist_le_scaleStarAdj A out (2 * β + 1) Wcap huv
    have hcl_ge : ∀ u v, u ≠ v →
        graphDist Gκ wκ u v ≤ scaleBigCliqueAdj out est Wcap u v := fun u v huv ↦
      le_scaleBigCliqueAdj out est Wcap huv fun hu hv ↦
        le_min (hest u v hv).1 (graphDist_comm Gκ wκ u v ▸ (hest v u hu).1)
    have hge : graphDist Gκ wκ a b ≤ H_adj a b :=
      le_min (hsm_ge a b hadj.1) (le_min (hst_ge a b hadj.1) (hcl_ge a b hadj.1))
    have hle_cap : H_adj a b ≤ ENNReal.ofReal Wcap := by
      dsimp only [H_adj] at hfin ⊢
      rw [scaleHopsetAdj_eq_min] at hfin ⊢
      rcases min_lt_iff.mp hfin with hsm | hrc
      · refine (min_le_left _ _).trans ?_
        rw [scaleSmallAdj_of_ne A out k (ε' / 4) Wcap hadj.1] at hsm ⊢
        rcases iInf_lt_iff.mp hsm with ⟨t, hlt_t⟩
        rcases iInf_lt_iff.mp hlt_t with ⟨c, hlt_tc⟩
        exact iInf_le_of_le t (iInf_le_of_le c
          (smallClusterHPAdj_le_cap_of_lt_top A (runCluster out t c) k (ε' / 4) Wcap hadj.1 hlt_tc))
      · refine (min_le_right _ _).trans ?_
        rcases min_lt_iff.mp hrc with hst | hcl
        · exact (min_le_left _ _).trans
            (scaleStarAdj_lt_top_imp A out (2 * β + 1) Wcap hadj.1 hst).2
        · exact (min_le_right _ _).trans
            (scaleBigCliqueAdj_le_cap_of_lt_top out est Wcap hadj.1 hcl)
    refine ⟨hge, ?_⟩
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_cap).trans
      (by rw [ENNReal.toReal_ofReal hWcap_nn])
  have huH : IsUnitLowerBounded Hκ wHκ := by
    intro a b hadj
    have hge := (hH_dist_ge hadj).1
    have hne : a ≠ b := Hκ.ne_of_adj hadj
    have h1 : (1 : ℝ≥0∞) ≤ graphDist Gκ wκ a b := by
      by_cases hr : Gκ.Reachable a b
      · obtain ⟨p, -, hp⟩ := exists_isPath_eq_graphDist hwκ0 hr
        rw [← hp]
        have hlen1 : 1 ≤ p.length := by
          by_contra h0; exact hne (SimpleGraph.Walk.eq_of_length_eq_zero (p := p) (by omega))
        have hwl := walk_length_le_walkLength_of_unit huA p
        have : (1 : ℝ) ≤ SimpleGraph.walkLength wκ p := by
          have : (1 : ℝ) ≤ (p.length : ℝ) := by exact_mod_cast hlen1
          linarith
        simpa using ENNReal.ofReal_le_ofReal this
      · rw [graphDist_eq_top_of_not_reachable hr]; exact le_top
    have h1' : ENNReal.ofReal 1 ≤ ENNReal.ofReal (wHκ s(a, b)) := by
      simpa using h1.trans hge
    by_contra hlt
    have hle0 : wHκ s(a, b) < 1 := lt_of_not_ge hlt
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

/-- **Single-Scale Inductive Step of Algorithm 1 (`main.tex:252-293`)**:
If `A` satisfies `Alg1ScaleInv G w k Wmax ε κ A` (`κ ≤ alg1ScaleCount n Wmax`), `out` yields a
`(2β + 1)`-limited `W`-pairwise cover of `(graphOfAdj A, weightOfAdj A)` with strong diameter
`Dcov ≤ ε' * 2^κ / 16`, and `est` gives `(1 + ε'/4)`-approximate distances from `bigCentersOf out`
in `(graphOfAdj A, weightOfAdj A)`, then merging `A` with `H_κ = scaleHopsetAdj ...` preserves all
invariants and advances the stretch scale from `2^κ` to `2^{κ+1}`. -/
theorem scale_step_invariant {V : Type u} [Fintype V] [LinearOrder V] {T : ℕ}
    {G : SimpleGraph V} {w : Sym2 V → ℝ} {Wmax : ℝ}
    (hn : 2 ≤ Fintype.card V) (hu : IsUnitLowerBounded G w) (hW : 1 ≤ Wmax)
    {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {κ : ℕ} (hκ : κ ≤ alg1ScaleCount (Fintype.card V) Wmax)
    {A : V → V → ℝ≥0∞} (hinv : Alg1ScaleInv G w k Wmax ε κ A)
    {out : V → Fin T → V} {Dcov : ℝ}
    (hDcov0 : 0 ≤ Dcov)
    (hDcov_le : Dcov ≤ alg1EpsPrime (Fintype.card V) Wmax ε * (2 : ℝ) ^ κ / 16)
    (hcov : IsLimitedPairwiseCover (graphOfAdj A) (weightOfAdj A)
      (2 * alg1HopBound (Fintype.card V) k Wmax ε + 1)
      (alg1CoverRadius (Fintype.card V) Wmax ε κ) Dcov T (clustersOfMultiCenters out))
    {est : V → V → ℝ≥0∞}
    (hest : ∀ u : V, ∀ z ∈ bigCentersOf out,
      graphDist (graphOfAdj A) (weightOfAdj A) u z ≤ est u z ∧
      est u z ≤ ENNReal.ofReal (1 + alg1EpsPrime (Fintype.card V) Wmax ε / 4) *
        graphDist (graphOfAdj A) (weightOfAdj A) u z) :
    let n := Fintype.card V
    let ε' := alg1EpsPrime n Wmax ε
    let β := alg1HopBound n k Wmax ε
    let H_adj := scaleHopsetAdj A out est k (2 * β + 1) (ε' / 4) (alg1AugWmax n Wmax)
    Alg1ScaleInv G w k Wmax ε (κ + 1) (minAdj A H_adj) ∧
    (∀ u v, graphDist G w u v ≤ graphDist (graphOfAdj H_adj) (weightOfAdj H_adj) u v) ∧
    IsUnitLowerBounded (graphOfAdj H_adj) (weightOfAdj H_adj) ∧
    (edgeCount (graphOfAdj H_adj) : ℝ) ≤
      7 * (T : ℝ) * (n : ℝ) ^ (1 + 1 / (2 * (k : ℝ))) +
      (T : ℝ) * (n : ℝ) +
      9 * (T : ℝ) ^ 2 * (n : ℝ) := by
  classical
  intro n ε' β H_adj
  rcases hinv with ⟨hAsym, hAdiag, hGleA, hwAle, huA, hAmax, hGdist_le, hstretchκ⟩
  obtain ⟨huH, huNext, hNextMax, hDist_Gκ_le_next, hDist_G_le_H⟩ :=
    scale_step_edges_valid hk hε0 hε1 hAsym huA hAmax hGdist_le hW out hest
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
  have hε'4_0 : 0 < ε' / 4 := by linarith
  have hε'4_1 : ε' / 4 ≤ 1 := by linarith
  have hW_pos : 0 < W := alg1CoverRadius_pos hn Wmax hε0 κ
  have hHsym : ∀ u v, H_adj u v = H_adj v u :=
    scaleHopsetAdj_symm A out est k (2 * β + 1) (ε' / 4) Wcap
  have hHdiag : ∀ u, H_adj u u = 0 :=
    scaleHopsetAdj_diag A out est k (2 * β + 1) (ε' / 4) Wcap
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
  -- Step 2: Advance the stretch invariant from `2^κ` to `2^(κ + 1)`!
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
      -- Apply `rec_hopbound_exists_walk` (`lem:rec_hopbound`) on `Gκ`!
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
      -- Verify the per-segment small/big covering property for `alg1_three_case_walk`!
      have hseg : ∀ {a b : V} (r : Gκ.Walk a b), r.length ≤ 2 * β + 1 →
          SimpleGraph.walkLength wκ r ≤ W →
          hopDist Gnext wnext (hpHopBound k (ε' / 4)) a b ≤
            ENNReal.ofReal (1 + ε' / 4) * ENNReal.ofReal (SimpleGraph.walkLength wκ r) ∨
          ∃ (t : Fin T) (c : V) (h : (runCluster out t c).Nonempty),
            Nat.sqrt n ≤ (runCluster out t c).card ∧
            a ∈ runCluster out t c ∧ b ∈ runCluster out t c ∧
            graphDist Gκ wκ a (canonicalCenter _ h) ≤ ENNReal.ofReal Dcov ∧
            graphDist Gκ wκ b (canonicalCenter _ h) ≤ ENNReal.ofReal Dcov := by
        intro a b r hrlen hrwt
        obtain ⟨C, hC_mem, hr_sub⟩ := hcov.2.2 a b r hrlen hrwt
        obtain ⟨hneC, t, c, rfl⟩ := mem_clustersOfMultiCenters_iff.mp hC_mem
        change (runCluster out t c).Nonempty at hneC
        have hstrongC : strongDiamLe Gκ wκ (runCluster out t c : Set V) Dcov := hcov.1 _ hC_mem
        have haC : a ∈ runCluster out t c := hr_sub a (SimpleGraph.Walk.start_mem_support r)
        have hbC : b ∈ runCluster out t c := hr_sub b (SimpleGraph.Walk.end_mem_support r)
        by_cases hsm : (runCluster out t c).card < Nat.sqrt n
        · left
          let G_C := Gκ.induce (runCluster out t c : Set V)
          let w_C := inducedWeight (C := (runCluster out t c : Set V)) wκ
          have hwC : ∀ ⦃x y : (runCluster out t c : Set V)⦄, G_C.Adj x y → 0 < w_C s(x, y) :=
            fun _ _ h ↦ by dsimp only [w_C]; rw [inducedWeight_mk]; exact hwκ_pos h
          have hspec := canonicalHP_spec G_C w_C hwC hk hε'4_0 hε'4_1
          let res := canonicalHP G_C w_C k (ε' / 4)
          have hr_lift : graphDist G_C w_C ⟨a, haC⟩ ⟨b, hbC⟩ ≤
              ENNReal.ofReal (SimpleGraph.walkLength wκ r) := by
            have hl : ∀ {x y : V} (p : Gκ.Walk x y) (hx : x ∈ runCluster out t c)
                (hy : y ∈ runCluster out t c),
                (∀ z ∈ p.support, z ∈ runCluster out t c) →
                ∃ p' : G_C.Walk ⟨x, hx⟩ ⟨y, hy⟩,
                  SimpleGraph.walkLength w_C p' = SimpleGraph.walkLength wκ p := by
              intro x y p
              induction p with
              | nil => intro hx hy _; exact ⟨.nil, rfl⟩
              | cons hadj p' ih =>
                rename_i x₀ y₀ z₀
                intro hx hz hsupp
                have hy : y₀ ∈ runCluster out t c := hsupp y₀ (by simp)
                obtain ⟨q', hq'⟩ := ih hy hz (fun z hzm ↦ hsupp z (by simp [hzm]))
                have hadjC : G_C.Adj ⟨x₀, hx⟩ ⟨y₀, hy⟩ := hadj
                refine ⟨.cons hadjC q', ?_⟩
                rw [SimpleGraph.walkLength_cons, SimpleGraph.walkLength_cons, hq']
                dsimp only [w_C]; rw [inducedWeight_mk]
            obtain ⟨r', hr'⟩ := hl r haC hbC hr_sub
            exact hr' ▸ graphDist_le_of_walk (w := w_C) r'
          have hhop_C : hopDist (G_C ⊔ res.1) (unionWeight G_C res.1 w_C res.2)
              (hpHopBound k (ε' / 4)) ⟨a, haC⟩ ⟨b, hbC⟩ ≤
              ENNReal.ofReal (1 + ε' / 4) * ENNReal.ofReal (SimpleGraph.walkLength wκ r) :=
            (hspec.1.2 ⟨a, haC⟩ ⟨b, hbC⟩).2.trans (mul_le_mul_right hr_lift _)
          have hfin_C : hopDist (G_C ⊔ res.1) (unionWeight G_C res.1 w_C res.2)
              (hpHopBound k (ε' / 4)) ⟨a, haC⟩ ⟨b, hbC⟩ < ⊤ :=
            lt_of_le_of_lt hhop_C (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
          obtain ⟨pC, hpClen, hpCeq⟩ := exists_walk_eq_hopDist hfin_C
          have hpC_wt_le : SimpleGraph.walkLength (unionWeight G_C res.1 w_C res.2) pC ≤
              (1 + ε' / 4) * SimpleGraph.walkLength wκ r := by
            have h1 : ENNReal.ofReal (SimpleGraph.walkLength (unionWeight G_C res.1 w_C res.2) pC) ≤
                ENNReal.ofReal ((1 + ε' / 4) * SimpleGraph.walkLength wκ r) := by
              rw [hpCeq, ENNReal.ofReal_mul (by linarith)]; exact hhop_C
            exact (ENNReal.ofReal_le_ofReal_iff
              (mul_nonneg (by linarith) (SimpleGraph.walkLength_nonneg wκ hwκ0 r))).mp h1
          have hW_le_Wcap : (1 + ε' / 4) * SimpleGraph.walkLength wκ r ≤ Wcap := by
            have hW_le_R : W ≤ R := by
              dsimp only [W, R]; rw [alg1CoverRadius_eq]
              have hlog : 0 ≤ Real.log (n : ℝ) :=
                Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
              rw [div_le_iff₀ (by linarith)]; nlinarith
            have : Wcap = 16 * (n : ℝ) * Wmax := rfl
            nlinarith
          have hwalk_next : ∀ {x y : (runCluster out t c : Set V)} (qC : (G_C ⊔ res.1).Walk x y),
              SimpleGraph.walkLength (unionWeight G_C res.1 w_C res.2) qC ≤ Wcap →
              ∃ qN : Gnext.Walk x.1 y.1, qN.length = qC.length ∧
                SimpleGraph.walkLength wnext qN ≤
                  SimpleGraph.walkLength (unionWeight G_C res.1 w_C res.2) qC := by
            have hwU0 : ∀ ⦃x y : (runCluster out t c : Set V)⦄, (G_C ⊔ res.1).Adj x y →
                0 ≤ unionWeight G_C res.1 w_C res.2 s(x, y) :=
              unionWeight_nonneg (fun _ _ h ↦ (hwC h).le) (fun _ _ h ↦ (hspec.1.1 h).le)
            intro x y qC
            induction qC with
            | nil => intro _; exact ⟨.nil, rfl, le_rfl⟩
            | cons hadjC rC ihC =>
              rename_i x₀ y₀ z₀
              intro hqC
              rw [SimpleGraph.walkLength_cons] at hqC
              have hrC_nn : 0 ≤ SimpleGraph.walkLength (unionWeight G_C res.1 w_C res.2) rC :=
                SimpleGraph.walkLength_nonneg _ hwU0 rC
              have he_le : unionWeight G_C res.1 w_C res.2 s(x₀, y₀) ≤ Wcap := by linarith
              have hrC_le : SimpleGraph.walkLength (unionWeight G_C res.1 w_C res.2) rC ≤ Wcap := by
                linarith [hwU0 hadjC]
              obtain ⟨rN, hrN_len, hrN_wt⟩ := ihC hrC_le
              have hedgeN : Gnext.Adj x₀.1 y₀.1 ∧
                  wnext s(x₀.1, y₀.1) ≤ unionWeight G_C res.1 w_C res.2 s(x₀, y₀) := by
                rcases unionWeight_cases G_C res.1 w_C res.2 hadjC with ⟨hG, hEq⟩ | ⟨hH, hEq⟩
                · rw [hEq]; dsimp only [w_C]; rw [inducedWeight_mk]
                  exact ⟨hGκ_le_next hG, hwnext_le_κ hG⟩
                · rw [hEq] at he_le ⊢
                  have hne_xy : x₀.1 ≠ y₀.1 :=
                    fun h ↦ (G_C ⊔ res.1).ne_of_adj hadjC (Subtype.ext h)
                  have hsm_le : smallClusterHPAdj A (runCluster out t c) k (ε' / 4) Wcap x₀.1 y₀.1 ≤
                      ENNReal.ofReal (res.2 s(x₀, y₀)) := by
                    have hc_all : (runCluster out t c).card < Nat.sqrt (Fintype.card V) ∧
                        x₀.1 ∈ runCluster out t c ∧ y₀.1 ∈ runCluster out t c := ⟨hsm, x₀.2, y₀.2⟩
                    rw [smallClusterHPAdj_of_adj A (runCluster out t c) k (ε' / 4) Wcap hne_xy
                      hc_all ⟨hH, he_le⟩]
                  have hHadj_le : H_adj x₀.1 y₀.1 ≤ ENNReal.ofReal (res.2 s(x₀, y₀)) :=
                    (min_le_left _ _).trans (by
                      rw [scaleSmallAdj_of_ne A out k (ε' / 4) Wcap hne_xy]
                      exact iInf_le_of_le t (iInf_le_of_le c hsm_le))
                  have hHadj_fin : H_adj x₀.1 y₀.1 < ⊤ :=
                    lt_of_le_of_lt hHadj_le ENNReal.ofReal_lt_top
                  have hHadj : Hκ.Adj x₀.1 y₀.1 :=
                    graphOfAdj_adj_iff.mpr ⟨hne_xy, hHadj_fin, hHsym x₀.1 y₀.1 ▸ hHadj_fin⟩
                  refine ⟨by rw [hGnext_eq]; exact Or.inr hHadj, ?_⟩
                  rw [hwnext_eq (Or.inr hHadj)]
                  refine (unionWeight_le_right Gκ Hκ wκ wHκ hHadj).trans ?_
                  dsimp only [wHκ]; rw [weightOfAdj_mk, hHsym y₀.1 x₀.1, min_self]
                  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hHadj_le).trans
                    (by rw [ENNReal.toReal_ofReal (hspec.1.1 hH).le])
              refine ⟨.cons hedgeN.1 rN, by simp [hrN_len], ?_⟩
              rw [SimpleGraph.walkLength_cons, SimpleGraph.walkLength_cons]
              linarith
          obtain ⟨pN, hpNlen, hpNwt⟩ := hwalk_next pC (hpC_wt_le.trans hW_le_Wcap)
          calc hopDist Gnext wnext (hpHopBound k (ε' / 4)) a b
              ≤ ENNReal.ofReal (SimpleGraph.walkLength wnext pN) :=
                hopDist_le_of_walk (w := wnext) pN (hpNlen ▸ hpClen)
            _ ≤ ENNReal.ofReal (SimpleGraph.walkLength (unionWeight G_C res.1 w_C res.2) pC) :=
                ENNReal.ofReal_le_ofReal hpNwt
            _ = hopDist (G_C ⊔ res.1) (unionWeight G_C res.1 w_C res.2)
                  (hpHopBound k (ε' / 4)) ⟨a, haC⟩ ⟨b, hbC⟩ := hpCeq
            _ ≤ ENNReal.ofReal (1 + ε' / 4) * ENNReal.ofReal (SimpleGraph.walkLength wκ r) := hhop_C
        · right
          have hbig : Nat.sqrt n ≤ (runCluster out t c).card := le_of_not_gt hsm
          have hweak := strongDiamLe_imp_weakDiamLe hstrongC
          have hzC : canonicalCenter _ hneC ∈ runCluster out t c := canonicalCenter_mem hneC
          exact ⟨t, c, hneC, hbig, haC, hbC, hweak a haC _ hzC, hweak b hbC _ hzC⟩
      -- Helper: any big-cluster star edge `x ↔ z` has `hopDist Gnext wnext 1 x z ≤ 2 * Dcov`!
      have hstar_edge : ∀ (t : Fin T) (c : V) (hne : (runCluster out t c).Nonempty) (x : V),
          Nat.sqrt n ≤ (runCluster out t c).card → x ∈ runCluster out t c →
          graphDist Gκ wκ x (canonicalCenter _ hne) ≤ ENNReal.ofReal Dcov →
          hopDist Gnext wnext 1 x (canonicalCenter _ hne) ≤ ENNReal.ofReal (2 * Dcov) := by
        intro t c hne x hbig hxC hdxz
        let z := canonicalCenter _ hne
        by_cases hxz : x = z
        · rw [hxz, hopDist_self]; exact zero_le
        · have hDcov_le_R : Dcov ≤ R := by dsimp only [R]; nlinarith
          have hdG_xz : graphDist G w x z ≤ ENNReal.ofReal R :=
            (hGdist_le x z).trans (hdxz.trans (ENNReal.ofReal_le_ofReal hDcov_le_R))
          have hhop_xz : hopDist Gκ wκ (2 * β + 1) x z ≤ ENNReal.ofReal (2 * Dcov) := by
            calc hopDist Gκ wκ (2 * β + 1) x z
                ≤ hopDist Gκ wκ β x z := hopDist_anti_hops (by omega) x z
              _ ≤ ENNReal.ofReal ((1 + ε') ^ κ) * graphDist G w x z := hstretchκ x z hdG_xz
              _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal Dcov :=
                  mul_le_mul (ENNReal.ofReal_le_ofReal hpow_le2)
                    ((hGdist_le x z).trans hdxz) zero_le (by positivity)
              _ = ENNReal.ofReal (2 * Dcov) := (ENNReal.ofReal_mul (by norm_num)).symm
          have h2D_le_Wcap : 2 * Dcov ≤ Wcap := by
            have : Wcap = 16 * (n : ℝ) * Wmax := rfl; nlinarith
          have hst_le : scaleStarAdj A out (2 * β + 1) Wcap x z ≤ ENNReal.ofReal (2 * Dcov) := by
            rw [scaleStarAdj_eq_hopDist A out (2 * β + 1) Wcap hxz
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
      -- Apply the unified 3-case decomposition!
      rcases alg1_three_case_walk hwκ_pos hGκ_le_next hwnext0 hwnext_le_κ out hW_pos
          (by linarith : (0 : ℝ) ≤ ε' / 4) hseg S_seg q hqlen
          (hqwt_le_4R.trans h4R_le_SW) with
          hcase1 | ⟨h₁, h₂, _, kmid, x₁, x₂, L₁, Lmid, L₂, t₁, t₂, c₁, c₂, hne₁, hne₂,
            hhs, _, hL1, hLm, hL2, hsumL, _, hhopmid, hx1, hx2, hbig1, hx1C, hdx1, hbig2,
            hx2C, hdx2⟩
      · -- Case 1: All segments covered by small clusters!
        have hstep : S_seg * (hpHopBound k (ε' / 4) + 1) ≤ β := by
          dsimp only [β, S_seg, ε']; rw [alg1HopBound_eq]; omega
        calc hopDist Gnext wnext β u v
            ≤ hopDist Gnext wnext (S_seg * (hpHopBound k (ε' / 4) + 1)) u v :=
              hopDist_anti_hops hstep u v
          _ ≤ ENNReal.ofReal (1 + ε' / 4) * ENNReal.ofReal (SimpleGraph.walkLength wκ q) := hcase1
          _ ≤ ENNReal.ofReal (1 + ε') * (ENNReal.ofReal ((1 + ε') ^ κ) * graphDist G w u v) := by
              rw [hqeq]
              exact mul_le_mul (ENNReal.ofReal_le_ofReal (by linarith)) hrec zero_le (by positivity)
          _ = ENNReal.ofReal ((1 + ε') ^ (κ + 1)) * graphDist G w u v := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith), pow_succ']
      · -- Cases 2 & 3 unified: `u ⇝ x₁ → z₁ → z₂ → x₂ ⇝ v`!
        have hdmid : graphDist Gκ wκ x₁ x₂ ≤ ENNReal.ofReal Lmid :=
          (graphDist_le_hopDist Gκ wκ kmid x₁ x₂).trans hhopmid
        let z₁ := canonicalCenter _ hne₁
        let z₂ := canonicalCenter _ hne₂
        have hz1_star : hopDist Gnext wnext 1 x₁ z₁ ≤ ENNReal.ofReal (2 * Dcov) :=
          hstar_edge t₁ c₁ hne₁ x₁ hbig1 hx1C hdx1
        have hz2_star : hopDist Gnext wnext 1 z₂ x₂ ≤ ENNReal.ofReal (2 * Dcov) :=
          hopDist_comm Gnext wnext 1 z₂ x₂ ▸ hstar_edge t₂ c₂ hne₂ x₂ hbig2 hx2C hdx2
        have hdz1_z2 : graphDist Gκ wκ z₁ z₂ ≤ ENNReal.ofReal (Lmid + 2 * Dcov) := by
          calc graphDist Gκ wκ z₁ z₂
              ≤ graphDist Gκ wκ z₁ x₁ + graphDist Gκ wκ x₁ z₂ := graphDist_triangle hwκ0 z₁ x₁ z₂
            _ ≤ graphDist Gκ wκ z₁ x₁ + (graphDist Gκ wκ x₁ x₂ + graphDist Gκ wκ x₂ z₂) :=
                add_le_add le_rfl (graphDist_triangle hwκ0 x₁ x₂ z₂)
            _ ≤ ENNReal.ofReal Dcov + (ENNReal.ofReal Lmid + ENNReal.ofReal Dcov) :=
                add_le_add (graphDist_comm Gκ wκ z₁ x₁ ▸ hdx1) (add_le_add hdmid hdx2)
            _ = ENNReal.ofReal (Lmid + 2 * Dcov) := by
                rw [← ENNReal.ofReal_add hLm hDcov0,
                  ← ENNReal.ofReal_add hDcov0 (add_nonneg hLm hDcov0)]
                congr 1; ring
        have hclq_z1z2 : hopDist Gnext wnext 1 z₁ z₂ ≤
            ENNReal.ofReal ((1 + ε' / 4) * (Lmid + 2 * Dcov)) := by
          by_cases hz_eq : z₁ = z₂
          · rw [hz_eq, hopDist_self]; exact zero_le
          · have hz1_big : z₁ ∈ bigCentersOf out :=
              mem_bigCentersOf_iff.mpr ⟨t₁, c₁, hne₁, hbig1, rfl⟩
            have hz2_big : z₂ ∈ bigCentersOf out :=
              mem_bigCentersOf_iff.mpr ⟨t₂, c₂, hne₂, hbig2, rfl⟩
            have hest_le : min (est z₁ z₂) (est z₂ z₁) ≤
                ENNReal.ofReal ((1 + ε' / 4) * (Lmid + 2 * Dcov)) := by
              refine (min_le_left _ _).trans ((hest z₁ z₂ hz2_big).2.trans ?_)
              calc ENNReal.ofReal (1 + ε' / 4) * graphDist Gκ wκ z₁ z₂
                  ≤ ENNReal.ofReal (1 + ε' / 4) * ENNReal.ofReal (Lmid + 2 * Dcov) :=
                    mul_le_mul_right hdz1_z2 _
                _ = ENNReal.ofReal ((1 + ε' / 4) * (Lmid + 2 * Dcov)) :=
                    (ENNReal.ofReal_mul (by linarith)).symm
            have hcap_z1z2 : (1 + ε' / 4) * (Lmid + 2 * Dcov) ≤ Wcap := by
              have hLm_le_4R : Lmid ≤ 4 * R := by linarith
              have hD_le_R : Dcov ≤ R := by dsimp only [R]; nlinarith
              have : Wcap = 16 * (n : ℝ) * Wmax := rfl
              nlinarith
            have hcl_le : scaleBigCliqueAdj out est Wcap z₁ z₂ ≤
                ENNReal.ofReal ((1 + ε' / 4) * (Lmid + 2 * Dcov)) := by
              rw [scaleBigCliqueAdj_of_mem out est Wcap hz_eq hz1_big hz2_big
                (hest_le.trans (ENNReal.ofReal_le_ofReal hcap_z1z2))]
              exact hest_le
            have hH_le : H_adj z₁ z₂ ≤ ENNReal.ofReal ((1 + ε' / 4) * (Lmid + 2 * Dcov)) :=
              (min_le_right _ _).trans ((min_le_right _ _).trans hcl_le)
            have hH_fin : H_adj z₁ z₂ < ⊤ := lt_of_le_of_lt hH_le ENNReal.ofReal_lt_top
            have hHadj : Hκ.Adj z₁ z₂ :=
              graphOfAdj_adj_iff.mpr ⟨hz_eq, hH_fin, hHsym z₁ z₂ ▸ hH_fin⟩
            refine (hopDist_adj_le (ℓ := 1) le_rfl (by rw [hGnext_eq]; exact Or.inr hHadj)).trans ?_
            rw [hwnext_eq (Or.inr hHadj)]
            refine (ENNReal.ofReal_le_ofReal (unionWeight_le_right Gκ Hκ wκ wHκ hHadj)).trans ?_
            dsimp only [wHκ]; rw [weightOfAdj_mk, hHsym z₂ z₁, min_self,
              ENNReal.ofReal_toReal hH_fin.ne]
            exact hH_le
        have hhop_le : h₁ + (1 + (1 + (1 + h₂))) ≤ β := by
          dsimp only [β, S_seg, ε'] at hhs ⊢; rw [alg1HopBound_eq]; omega
        calc hopDist Gnext wnext β u v
            ≤ hopDist Gnext wnext (h₁ + (1 + (1 + (1 + h₂)))) u v :=
              hopDist_anti_hops hhop_le u v
          _ ≤ hopDist Gnext wnext h₁ u x₁ +
              (hopDist Gnext wnext 1 x₁ z₁ +
                (hopDist Gnext wnext 1 z₁ z₂ +
                  (hopDist Gnext wnext 1 z₂ x₂ + hopDist Gnext wnext h₂ x₂ v))) :=
              (hopDist_triangle_add hwnext0 _ _ u x₁ v).trans
                (add_le_add le_rfl ((hopDist_triangle_add hwnext0 _ _ x₁ z₁ v).trans
                  (add_le_add le_rfl ((hopDist_triangle_add hwnext0 _ _ z₁ z₂ v).trans
                    (add_le_add le_rfl (hopDist_triangle_add hwnext0 _ _ z₂ x₂ v))))))
          _ ≤ ENNReal.ofReal (1 + ε' / 4) * ENNReal.ofReal L₁ +
              (ENNReal.ofReal (2 * Dcov) +
                (ENNReal.ofReal ((1 + ε' / 4) * (Lmid + 2 * Dcov)) +
                  (ENNReal.ofReal (2 * Dcov) + ENNReal.ofReal (1 + ε' / 4) * ENNReal.ofReal L₂))) :=
              add_le_add hx1 (add_le_add hz1_star (add_le_add hclq_z1z2 (add_le_add hz2_star hx2)))
          _ = ENNReal.ofReal ((1 + ε' / 4) * (L₁ + Lmid + L₂) + (6 + ε' / 2) * Dcov) := by
              rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith),
                ← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; ring
          _ ≤ ENNReal.ofReal ((1 + ε') ^ (κ + 1) * D) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have h1pow : (1 : ℝ) ≤ (1 + ε') ^ κ := one_le_pow₀ (by linarith)
              have h65 : (6 + ε' / 2) * Dcov ≤ 7 * (ε' * R / 16) := by
                have h65_le : 6 + ε' / 2 ≤ 7 := by linarith
                have hR_nn : 0 ≤ ε' * R / 16 := by positivity
                calc (6 + ε' / 2) * Dcov ≤ 7 * Dcov :=
                      mul_le_mul_of_nonneg_right h65_le hDcov0
                  _ ≤ 7 * (ε' * R / 16) := mul_le_mul_of_nonneg_left hDcov_le (by norm_num)
              have hR_le_D' : R ≤ (1 + ε') ^ κ * D := by
                calc R ≤ D := hD_gt_R.le
                  _ = 1 * D := (one_mul D).symm
                  _ ≤ (1 + ε') ^ κ * D := mul_le_mul_of_nonneg_right h1pow (by linarith)
              have hDcov_bound : (6 + ε' / 2) * Dcov ≤ (3 / 4 : ℝ) * ε' * ((1 + ε') ^ κ * D) := by
                have h716 : 7 * (ε' * R / 16) ≤ (3 / 4 : ℝ) * ε' * R := by
                  have : (7 / 16 : ℝ) ≤ 3 / 4 := by norm_num
                  calc 7 * (ε' * R / 16) = (7 / 16 : ℝ) * (ε' * R) := by ring
                    _ ≤ (3 / 4 : ℝ) * (ε' * R) :=
                        mul_le_mul_of_nonneg_right this (mul_nonneg hε'0.le hR_pos.le)
                    _ = (3 / 4 : ℝ) * ε' * R := by ring
                exact (h65.trans h716).trans
                  (mul_le_mul_of_nonneg_left hR_le_D' (by positivity))
              have hsum_le : (1 + ε' / 4) * (L₁ + Lmid + L₂) ≤
                  (1 + ε' / 4) * ((1 + ε') ^ κ * D) := by
                rw [hsumL]; exact mul_le_mul_of_nonneg_left hqwt_le_D' (by linarith)
              have hpow_eq : (1 + ε') ^ (κ + 1) * D =
                  (1 + ε' / 4) * ((1 + ε') ^ κ * D) + (3 / 4 : ℝ) * ε' * ((1 + ε') ^ κ * D) := by
                rw [pow_succ']; ring
              rw [hpow_eq]
              exact add_le_add hsum_le hDcov_bound
          _ = ENNReal.ofReal ((1 + ε') ^ (κ + 1)) * graphDist G w u v := by
              rw [ENNReal.ofReal_mul (by positivity), hD_eq]
  refine ⟨⟨hAnext_sym, hAnext_diag, hGleA.trans hGκ_le_next,
    fun _ _ h ↦ (hwnext_le_κ (hGleA h)).trans (hwAle h), huNext, hNextMax,
    fun u v ↦ (hGdist_le u v).trans (hDist_Gκ_le_next u v), hstretch_next⟩,
    hDist_G_le_H, huH,
    edgeCount_scaleHopsetAdj_le hn A out est hk (2 * β + 1) hε'4_0 hε'4_1 hwκ_pos⟩

/-! ### Case-1 Formalization Note Witness: Multi-Run Cover Overlap (`main.tex:279-283`) -/

/-- **Compiling Witness for `main.tex:279-283`**:
Across `T` independent partitions of an `n`-vertex graph into clusters of size `s` (`s ∣ n`,
`1 ≤ s`, `2 ≤ T`), the total number of clusters of size `s` is `T * (n / s)`, which strictly
exceeds the single-partition bound `n / s` asserted in `main.tex:279` ("we have at most `O(n / s)`
clusters of size within `[s, 2s]`"). Consequently, summing `O(s^{1 + 1/k})` small-cluster hopset
edges across `T = O(log n)` runs per scale and `O(log n)` scales incurs an extra `T = O(log n)`
overlap factor (`O(n^{1 + 1/(2k)} log² n + n log³ n)`, matching Algorithm 1's `Õ(n^{1 + 1/(2k)})`
bound in `main.tex:250`). -/
theorem small_cluster_overlap_counterexample {n s T : ℕ} (hs : 1 ≤ s) (hdiv : s ∣ n)
    (hn : s ≤ n) (hT : 2 ≤ T) :
    let out : Fin n → Fin T → Fin n := fun v _ ↦ ⟨(v.val / s) * s,
      lt_of_le_of_lt (Nat.div_mul_le_self v.val s) v.isLt⟩
    (clustersOfMultiCenters out).length = T * (n / s) ∧
    (∀ C ∈ clustersOfMultiCenters out, C.card = s) ∧
    n / s < (clustersOfMultiCenters out).length := by
  classical
  intro out
  rcases hdiv with ⟨q, rfl⟩
  have hq : 1 ≤ q := by
    by_contra h0; have : q = 0 := by omega
    subst this; simp at hn; omega
  have hdiv_eq : s * q / s = q := Nat.mul_div_right q hs
  have hcluster_card : ∀ (t : Fin T) (c : Fin (s * q)),
      (Finset.univ.filter fun u : Fin (s * q) ↦ out u t = c).card =
        if c.val % s = 0 then s else 0 := by
    intro t c
    by_cases hmod : c.val % s = 0
    · simp only [hmod, ↓reduceIte]
      have hc_eq : c.val = s * (c.val / s) := by
        have hdm := Nat.div_add_mod c.val s
        rw [hmod, add_zero] at hdm; exact hdm.symm
      have hdiv_lt : c.val / s < q := by
        have hlt : s * (c.val / s) < s * q := hc_eq ▸ c.isLt
        exact Nat.lt_of_mul_lt_mul_left hlt
      let g : Fin s → Fin (s * q) := fun j ↦ ⟨c.val + j.val, by
        have hstep : s * (c.val / s + 1) ≤ s * q := Nat.mul_le_mul_left s hdiv_lt
        have hmul : s * (c.val / s + 1) = s * (c.val / s) + s := by ring
        omega⟩
      have hfilt : (Finset.univ.filter fun u : Fin (s * q) ↦ out u t = c) =
          Finset.univ.image g := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff,
          out, g]
        constructor
        · intro h
          refine ⟨⟨u.val % s, Nat.mod_lt _ hs⟩, ?_⟩
          have hdm := Nat.div_add_mod u.val s
          rw [mul_comm] at h
          change c.val + u.val % s = u.val
          omega
        · rintro ⟨j, hj⟩
          have h1 : (c.val + j.val) / s = c.val / s := by
            calc (c.val + j.val) / s = (s * (c.val / s) + j.val) / s := by rw [← hc_eq]
              _ = c.val / s + j.val / s := Nat.mul_add_div hs _ _
              _ = c.val / s := by rw [Nat.div_eq_of_lt j.isLt, add_zero]
          rw [← hj, h1, mul_comm, ← hc_eq]
      rw [hfilt, Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ by
        simp only [g, Fin.ext_iff] at h; exact Fin.ext (by omega)), Finset.card_univ,
        Fintype.card_fin]
    · simp only [hmod, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _ hEq
      have hval : (u.val / s) * s = c.val := congrArg Fin.val hEq
      have : c.val % s = 0 := by rw [← hval, Nat.mul_mod_left]
      exact hmod this
  have hsingle_card : ∀ t : Fin T,
      (Finset.univ.filter fun c : Fin (s * q) ↦
        (Finset.univ.filter fun u : Fin (s * q) ↦ out u t = c).Nonempty).card = q := by
    intro t
    let f : Fin q → Fin (s * q) := fun i ↦ ⟨s * i.val, Nat.mul_lt_mul_of_pos_left i.isLt hs⟩
    have hfilt : (Finset.univ.filter fun c : Fin (s * q) ↦
        (Finset.univ.filter fun u : Fin (s * q) ↦ out u t = c).Nonempty) =
        Finset.univ.image f := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      rw [← Finset.card_pos, hcluster_card t c]
      constructor
      · intro hpos
        have hmod : c.val % s = 0 := by
          by_contra hm; simp [hm] at hpos
        have hc_eq : c.val = s * (c.val / s) := by
          have hdm := Nat.div_add_mod c.val s
          rw [hmod, add_zero] at hdm; exact hdm.symm
        have hlt : c.val / s < q := Nat.lt_of_mul_lt_mul_left (hc_eq ▸ c.isLt)
        exact ⟨⟨c.val / s, hlt⟩, Fin.ext hc_eq.symm⟩
      · rintro ⟨i, hi⟩
        have hm : c.val % s = 0 := by
          have hval : s * i.val = c.val := congrArg Fin.val hi
          rw [← hval, Nat.mul_mod_right]
        simp only [hm, ↓reduceIte]; omega
    rw [hfilt, Finset.card_image_of_injective _ (fun i₁ i₂ h ↦ by
      simp only [f, Fin.ext_iff] at h
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left hs h)), Finset.card_univ, Fintype.card_fin]
  have hlen : (clustersOfMultiCenters out).length = T * q := by
    rw [length_clustersOfMultiCenters]
    simp_rw [hsingle_card]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hall_s : ∀ C ∈ clustersOfMultiCenters out, C.card = s := by
    intro C hC
    obtain ⟨hne, t, c, rfl⟩ := mem_clustersOfMultiCenters_iff.mp hC
    have hpos : 0 < (Finset.univ.filter fun u : Fin (s * q) ↦ out u t = c).card :=
      Finset.card_pos.mpr hne
    rw [hcluster_card t c] at hpos ⊢
    split_ifs at hpos ⊢
    · rfl
    · omega
  rw [hdiv_eq]
  exact ⟨hlen, hall_s, by nlinarith⟩

end Papers.arxiv_1911_07154

end
