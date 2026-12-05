module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan Anh Pham, "On restricted colorings of
   $(d,s)$-edge colorable graphs", arXiv:1904.07728v2 (2019-05-25),
   https://arxiv.org/abs/1904.07728. Original paper copyright (c) 2019 Lan Anh Pham, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.ColorSubgraph
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_1904_07728.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Card

/-!
# Non-Cayley Families of $(d,s)$-Edge Colorable Graphs

Formalization of Section 3 non-Cayley graph families from Lan Anh Pham, *"On restricted colorings
of $(d,s)$-edge colorable graphs"*, `arXiv:1904.07728v2` (2019-05-25), formalized under standard
Lean axioms:

* Complete bipartite graphs $K_{2^t, 2^t}$ are $(2^t, 2^t)$-edge colorable.
* Hypercube graphs $Q_d$ are $(d, d)$-edge colorable.
* Deleting $k$ standard matchings from a $(d, d)$-standardly colored graph (and in particular from
  $K_{2^t, 2^t}$, Lemma 3.1) yields a $(d - k, d - k)$-edge colorable graph.
* The Cartesian box product $G_1 \square G_2$ of a $(d_1, s_1)$-edge colorable graph and a
  $(d_2, s_2)$-edge colorable graph is $(d_1 + d_2, \min(d_1 + s_2, d_2 + s_1))$-edge colorable
  (Lemma 3.2).

## Main declarations

* `Papers.arxiv_1904_07728.completeBipartiteTwoPowColoring`,
  `Papers.arxiv_1904_07728.completeBipartiteGraph_twoPow_isStandardColoring`,
  `Papers.arxiv_1904_07728.completeBipartiteGraph_twoPow_isDSEdgeColorable`:
  $(2^t, 2^t)$-edge colorability of $K_{2^t, 2^t}$.
* `Papers.arxiv_1904_07728.hypercubeColoring`,
  `Papers.arxiv_1904_07728.hypercubeGraph_isStandardColoring`,
  `Papers.arxiv_1904_07728.hypercubeGraph_isDSEdgeColorable`:
  $(d, d)$-edge colorability of $Q_d$.
* `Papers.arxiv_1904_07728.deleteStandardMatchings_isStandardColoring`,
  `Papers.arxiv_1904_07728.deleteStandardMatchings_isDSEdgeColorable`,
  `Papers.arxiv_1904_07728.completeBipartiteGraph_twoPow_delete_isDSEdgeColorable`,
  `Papers.arxiv_1904_07728.Completedelete`:
  Lemma 3.1 in general and specialized to $K_{2^t, 2^t}$.
* `Papers.arxiv_1904_07728.cartesianProductColoring`,
  `Papers.arxiv_1904_07728.cartesianProduct_isStandardColoring`,
  `Papers.arxiv_1904_07728.cartesianProduct_isDSEdgeColorable`,
  `Papers.arxiv_1904_07728.Cartesianproduct`:
  Lemma 3.2.

## Source correspondence

* Section 3 (`main.tex`, lines 534–596): $K_{2^t, 2^t}$, $Q_d$, Lemma 3.1, and Lemma 3.2.
-/

public section

namespace Papers.arxiv_1904_07728

open SimpleGraph

/-! ### Internal helpers -/

section Helpers

private lemma isDSEdgeColorable_of_eq {V : Type*} {G₁ G₂ : SimpleGraph V}
    [G₁.LocallyFinite] [G₂.LocallyFinite] {d s : ℕ}
    (hEq : G₁ = G₂) (h₁ : IsDSEdgeColorable G₁ d s) :
    IsDSEdgeColorable G₂ d s := by
  subst hEq
  convert h₁

private lemma isRegularOfDegree_completeBipartiteGraph_same (d : ℕ)
    [(completeBipartiteGraph (Fin d) (Fin d)).LocallyFinite] :
    (completeBipartiteGraph (Fin d) (Fin d)).IsRegularOfDegree d := by
  rintro (u | v) <;> rw [← card_neighborSet_eq_degree]
  · refine (Fintype.card_congr
      { toFun := fun ⟨x, hx⟩ ↦
          match x, hx with
          | Sum.inr w, _ => w
          | Sum.inl _, hx => (by simp at hx : False).elim
        invFun := fun w ↦ ⟨Sum.inr w, by simp⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          rcases x with w | w
          · simp at hx
          · rfl
        right_inv := fun _ ↦ rfl }).trans (Fintype.card_fin d)
  · refine (Fintype.card_congr
      { toFun := fun ⟨x, hx⟩ ↦
          match x, hx with
          | Sum.inl w, _ => w
          | Sum.inr _, hx => (by simp at hx : False).elim
        invFun := fun w ↦ ⟨Sum.inl w, by simp⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          rcases x with w | w
          · rfl
          · simp at hx
        right_inv := fun _ ↦ rfl }).trans (Fintype.card_fin d)

private noncomputable def bitVecFinEquiv (t : ℕ) : (Fin t → Bool) ≃ Fin (2 ^ t) :=
  Fintype.equivFinOfCardEq (by simp)

private def bitXor {t : ℕ} (x y : Fin t → Bool) : Fin t → Bool :=
  fun i ↦ xor (x i) (y i)

private lemma bitXor_comm {t : ℕ} (x y : Fin t → Bool) : bitXor x y = bitXor y x := by
  funext i; exact Bool.xor_comm (x i) (y i)

private lemma bitXor_self_cancel_left {t : ℕ} (x y : Fin t → Bool) :
    bitXor x (bitXor x y) = y := by
  funext i; simp [bitXor]

private lemma bitXor_self_cancel_right {t : ℕ} (x y : Fin t → Bool) :
    bitXor (bitXor x y) y = x := by
  funext i; simp [bitXor]

private lemma bitXor_pair_cancel {t : ℕ} (a b c : Fin t → Bool) :
    bitXor (bitXor b c) (bitXor a c) = bitXor a b := by
  funext i; simp only [bitXor]; cases a i <;> cases b i <;> cases c i <;> rfl

private lemma bitXor_left_inj {t : ℕ} (x : Fin t → Bool) :
    Function.Injective (bitXor x) := fun _ _ h ↦ by
  simpa [bitXor_self_cancel_left] using congrArg (bitXor x) h

private lemma bitXor_right_inj {t : ℕ} (y : Fin t → Bool) :
    Function.Injective (fun x ↦ bitXor x y) := fun _ _ h ↦ by
  simpa [bitXor_self_cancel_right] using congrArg (fun z ↦ bitXor z y) h

private lemma ncard_twoColoredFourCyclesContaining_le_of_iso
    {V₁ V₂ K₁ K₂ : Type*} [Finite K₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {φ₁ : G₁.EdgeLabeling K₁} {φ₂ : G₂.EdgeLabeling K₂}
    (hprop₂ : G₂.IsProperEdgeColoring φ₂)
    (e : G₁ ≃g G₂) {f : K₁ → K₂} (hf : Function.Injective f)
    (hcol : ∀ {x y : V₁} (hxy : G₁.Adj x y),
      φ₂.get (e x) (e y) (e.map_adj_iff.mpr hxy) = f (φ₁.get x y hxy))
    {u v : V₁} (huv : G₁.Adj u v) :
    (twoColoredFourCyclesContaining G₁ φ₁ ⟨s(u, v), huv⟩).ncard ≤
      (twoColoredFourCyclesContaining G₂ φ₂
        ⟨s(e u, e v), e.map_adj_iff.mpr huv⟩).ncard := by
  let e₀₁ : G₁.edgeSet := ⟨s(u, v), huv⟩
  let e₀₂ : G₂.edgeSet := ⟨s(e u, e v), e.map_adj_iff.mpr huv⟩
  let mapCyc : twoColoredFourCyclesContaining G₁ φ₁ e₀₁ →
      twoColoredFourCyclesContaining G₂ φ₂ e₀₂ := fun ⟨C, hC⟩ ↦
    ⟨Sym2.map e '' C, by
      rw [mem_twoColoredFourCyclesContaining_iff] at hC ⊢
      rcases hC.1.exists_rooted_of_mem huv hC.2 with
        ⟨z, t, h1, h2, h3, h4, h5, h6, hvz, hzt, htu, rfl, hc1, hc2, hne⟩
      have hset : Sym2.map e '' {s(u, v), s(v, z), s(z, t), s(t, u)} =
          {s(e u, e v), s(e v, e z), s(e z, e t), s(e t, e u)} := by
        ext p; simp [Sym2.map_mk]
      rw [hset, isTwoColoredFourCycle_iff]
      refine ⟨⟨e u, e v, e z, e t, e.injective.ne h1, e.injective.ne h2, e.injective.ne h3,
        e.injective.ne h4, e.injective.ne h5, e.injective.ne h6,
        e.map_adj_iff.mpr huv, e.map_adj_iff.mpr hvz,
        e.map_adj_iff.mpr hzt, e.map_adj_iff.mpr htu, rfl, ?_, ?_, ?_⟩, by simp [e₀₂]⟩
      · rw [hcol huv, hcol hzt, hc1]
      · rw [hcol hvz, hcol htu, hc2]
      · rw [hcol huv, hcol hvz]; exact hf.ne hne⟩
  have hinj : Function.Injective mapCyc := by
    intro C₁ C₂ heq
    exact Subtype.ext (Set.image_injective.mpr (Sym2.map.injective e.injective)
      (congrArg Subtype.val heq))
  have hfin : Finite (twoColoredFourCyclesContaining G₂ φ₂ e₀₂) :=
    (finite_twoColoredFourCyclesContaining hprop₂ e₀₂).to_subtype
  have hle := Nat.card_le_card_of_injective mapCyc hinj
  simpa only [Nat.card_coe_set_eq] using hle

end Helpers

/-! ### Complete bipartite graphs `K_{2^t, 2^t}` -/

section CompleteBipartiteTwoPow

private noncomputable def twoPowPairColor (t : ℕ) (a b : Fin (2 ^ t)) : Fin (2 ^ t) :=
  bitVecFinEquiv t (bitXor ((bitVecFinEquiv t).symm a) ((bitVecFinEquiv t).symm b))

/-- Standard $(2^t)$-edge coloring of $K_{2^t, 2^t}$ obtained by transferring endpoints via
$(\mathrm{Fin}\, t \to \mathrm{Bool}) \simeq \mathrm{Fin}(2^t)$ and taking coordinatewise Boolean
XOR. -/
noncomputable def completeBipartiteTwoPowColoring (t : ℕ) :
    (completeBipartiteGraph (Fin (2 ^ t)) (Fin (2 ^ t))).EdgeLabeling (Fin (2 ^ t)) :=
  EdgeLabeling.mk
    (fun u v huv ↦ match u, v, huv with
      | Sum.inl a, Sum.inr b, _ => twoPowPairColor t a b
      | Sum.inr b, Sum.inl a, _ => twoPowPairColor t a b)
    (fun u v huv ↦ by
      rcases u with a | b <;> rcases v with a' | b'
      · simp at huv
      · rfl
      · rfl
      · simp at huv)

private lemma completeBipartiteTwoPowColoring_get_inl_inr (t : ℕ) (a b : Fin (2 ^ t))
    (h : (completeBipartiteGraph (Fin (2 ^ t)) (Fin (2 ^ t))).Adj (Sum.inl a) (Sum.inr b)) :
    (completeBipartiteTwoPowColoring t).get (Sum.inl a) (Sum.inr b) h =
      twoPowPairColor t a b :=
  rfl

private lemma completeBipartiteTwoPowColoring_get_inr_inl (t : ℕ) (a b : Fin (2 ^ t))
    (h : (completeBipartiteGraph (Fin (2 ^ t)) (Fin (2 ^ t))).Adj (Sum.inr b) (Sum.inl a)) :
    (completeBipartiteTwoPowColoring t).get (Sum.inr b) (Sum.inl a) h =
      twoPowPairColor t a b :=
  rfl

private lemma isProperEdgeColoring_completeBipartiteTwoPowColoring (t : ℕ) :
    (completeBipartiteGraph (Fin (2 ^ t)) (Fin (2 ^ t))).IsProperEdgeColoring
      (completeBipartiteTwoPowColoring t) := by
  rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj]
  intro v w₁ w₂ h₁ h₂ heq
  rw [← EdgeLabeling.get_eq (completeBipartiteTwoPowColoring t) v w₁ h₁,
    ← EdgeLabeling.get_eq (completeBipartiteTwoPowColoring t) v w₂ h₂] at heq
  rcases v with a | b
  · rcases w₁ with a₁ | b₁
    · simp at h₁
    · rcases w₂ with a₂ | b₂
      · simp at h₂
      · simp only [completeBipartiteTwoPowColoring_get_inl_inr, twoPowPairColor] at heq
        have hxor := (bitVecFinEquiv t).injective heq
        have hsym := bitXor_left_inj ((bitVecFinEquiv t).symm a) hxor
        exact congrArg Sum.inr ((bitVecFinEquiv t).symm.injective hsym)
  · rcases w₁ with a₁ | b₁
    · rcases w₂ with a₂ | b₂
      · simp only [completeBipartiteTwoPowColoring_get_inr_inl, twoPowPairColor] at heq
        have hxor := (bitVecFinEquiv t).injective heq
        have hsym := bitXor_right_inj ((bitVecFinEquiv t).symm b) hxor
        exact congrArg Sum.inl ((bitVecFinEquiv t).symm.injective hsym)
      · simp at h₂
    · simp at h₁

/-- `completeBipartiteTwoPowColoring t` is a $(2^t, 2^t)$-standard coloring of
$K_{2^t, 2^t}$. -/
theorem completeBipartiteGraph_twoPow_isStandardColoring (t : ℕ)
    [(completeBipartiteGraph (Fin (2 ^ t)) (Fin (2 ^ t))).LocallyFinite] :
    IsStandardColoring (completeBipartiteGraph (Fin (2 ^ t)) (Fin (2 ^ t)))
      (2 ^ t) (2 ^ t) (completeBipartiteTwoPowColoring t) := by
  let G := completeBipartiteGraph (Fin (2 ^ t)) (Fin (2 ^ t))
  let φ := completeBipartiteTwoPowColoring t
  have hprop : G.IsProperEdgeColoring φ := isProperEdgeColoring_completeBipartiteTwoPowColoring t
  rw [isStandardColoring_iff]
  refine ⟨isRegularOfDegree_completeBipartiteGraph_same (2 ^ t), le_rfl, hprop, fun e ↦ ?_⟩
  obtain ⟨e_val, he_mem⟩ := e
  induction e_val using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := (mem_edgeSet _).mp he_mem
    have hside : ∀ a b : Fin (2 ^ t),
        ∀ hab : G.Adj (Sum.inl a) (Sum.inr b),
          2 ^ t ≤ (twoColoredFourCyclesContaining G φ
            ⟨s(Sum.inl a, Sum.inr b), hab⟩).ncard + 1 := by
      intro a b hab
      let e₀ : G.edgeSet := ⟨s(Sum.inl a, Sum.inr b), hab⟩
      let eB := bitVecFinEquiv t
      let A := eB.symm a
      let B := eB.symm b
      let c := φ e₀
      have hc_eq : c = eB (bitXor A B) :=
        EdgeLabeling.get_eq φ (Sum.inl a) (Sum.inr b) hab
      let cycSet (k : Fin (2 ^ t)) : Set (Sym2 (Fin (2 ^ t) ⊕ Fin (2 ^ t))) :=
        {s(Sum.inl a, Sum.inr b), s(Sum.inr b, Sum.inl (eB (bitXor B (eB.symm k)))),
          s(Sum.inl (eB (bitXor B (eB.symm k))), Sum.inr (eB (bitXor A (eB.symm k)))),
          s(Sum.inr (eB (bitXor A (eB.symm k))), Sum.inl a)}
      have hcyc_spec : ∀ k : Fin (2 ^ t), k ≠ c →
          cycSet k ∈ twoColoredFourCyclesContaining G φ e₀ ∧
            cycleColors φ (cycSet k) = {c, k} := by
        intro k hk
        let C' := eB.symm k
        let a' := eB (bitXor B C')
        let b' := eB (bitXor A C')
        have hne_CC' : bitXor A B ≠ C' := fun hEq ↦
          hk ((eB.apply_symm_apply k).symm.trans ((congrArg eB hEq.symm).trans hc_eq.symm))
        have ha_ne : a ≠ a' := fun hEq ↦ hne_CC' (by
          have h1 : A = bitXor B C' := by simpa [A, a'] using congrArg eB.symm hEq
          have h2 := congrArg (bitXor B) h1
          rw [bitXor_comm B A, bitXor_self_cancel_left] at h2
          exact h2)
        have hb_ne : b ≠ b' := fun hEq ↦ hne_CC' (by
          have h1 : B = bitXor A C' := by simpa [B, b'] using congrArg eB.symm hEq
          have h2 := congrArg (bitXor A) h1
          rwa [bitXor_self_cancel_left] at h2)
        have h12 : G.Adj (Sum.inl a) (Sum.inr b) := by simp [G]
        have h23 : G.Adj (Sum.inr b) (Sum.inl a') := by simp [G]
        have h34 : G.Adj (Sum.inl a') (Sum.inr b') := by simp [G]
        have h41 : G.Adj (Sum.inr b') (Sum.inl a) := by simp [G]
        have hcol1 : φ.get _ _ h12 = φ.get _ _ h34 := by
          simp only [φ, completeBipartiteTwoPowColoring_get_inl_inr, twoPowPairColor,
            a', b', A, B, C', eB, Equiv.symm_apply_apply]
          congr 1
          exact (bitXor_pair_cancel _ _ _).symm
        have hcol2 : φ.get _ _ h23 = φ.get _ _ h41 := by
          simp only [φ, completeBipartiteTwoPowColoring_get_inr_inl, twoPowPairColor,
            a', b', A, B, C', eB, Equiv.symm_apply_apply]
          congr 1
          rw [bitXor_comm (bitXor _ _) _, bitXor_self_cancel_left, bitXor_self_cancel_left]
        have hc1_val : φ.get _ _ h12 = c :=
          (EdgeLabeling.get_eq φ (Sum.inl a) (Sum.inr b) h12).symm
        have hc2_val : φ.get _ _ h23 = k := by
          simp only [φ, completeBipartiteTwoPowColoring_get_inr_inl, twoPowPairColor,
            a', B, C', eB, Equiv.symm_apply_apply]
          rw [bitXor_comm (bitXor _ _) _, bitXor_self_cancel_left, Equiv.apply_symm_apply]
        have hcol_ne : φ.get _ _ h12 ≠ φ.get _ _ h23 := by
          rw [hc1_val, hc2_val]
          exact hk.symm
        refine ⟨?_, ?_⟩
        · rw [mem_twoColoredFourCyclesContaining_iff, isTwoColoredFourCycle_iff]
          exact ⟨⟨Sum.inl a, Sum.inr b, Sum.inl a', Sum.inr b',
            by simp, by simp [ha_ne], by simp, by simp, by simp [hb_ne], by simp,
            h12, h23, h34, h41, rfl, hcol1, hcol2, hcol_ne⟩, by simp [cycSet, e₀]⟩
        · have hpair := IsTwoColoredFourCycle.cycleColors_eq_pair hcol1 hcol2
          simpa [cycSet, hc1_val, hc2_val] using hpair
      let cycOf : {k : Fin (2 ^ t) // k ≠ c} → twoColoredFourCyclesContaining G φ e₀ :=
        fun ⟨k, hk⟩ ↦ ⟨cycSet k, (hcyc_spec k hk).1⟩
      have hinj : Function.Injective cycOf := by
        rintro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ heq
        have hcol_eq : cycleColors φ (cycSet k₁) = cycleColors φ (cycSet k₂) :=
          congrArg (cycleColors φ ∘ Subtype.val) heq
        rw [(hcyc_spec k₁ hk₁).2, (hcyc_spec k₂ hk₂).2] at hcol_eq
        have hmem : k₁ ∈ ({c, k₂} : Set (Fin (2 ^ t))) := by rw [← hcol_eq]; simp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        exact Subtype.ext (hmem.resolve_left hk₁)
      have hfin : Finite (twoColoredFourCyclesContaining G φ e₀) :=
        (finite_twoColoredFourCyclesContaining hprop e₀).to_subtype
      have hcard_le := Nat.card_le_card_of_injective cycOf hinj
      have hsub_card : Nat.card {k : Fin (2 ^ t) // k ≠ c} = 2 ^ t - 1 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
          Fintype.card_fin]
      rw [Nat.card_coe_set_eq, hsub_card] at hcard_le
      change 2 ^ t ≤ (twoColoredFourCyclesContaining G φ e₀).ncard + 1
      omega
    rcases u with a | b <;> rcases v with a' | b'
    · simp [G] at huv
    · exact hside a b' huv
    · have hswap : (⟨s(Sum.inr b, Sum.inl a'), huv⟩ : G.edgeSet) =
          ⟨s(Sum.inl a', Sum.inr b), huv.symm⟩ := by
        ext; simp [Sym2.eq_swap]
      change 2 ^ t ≤ (twoColoredFourCyclesContaining G φ ⟨s(Sum.inr b, Sum.inl a'), huv⟩).ncard + 1
      rw [hswap]
      exact hside a' b huv.symm
    · simp [G] at huv

/-- For every $t \in \mathbb{N}$, the complete bipartite graph $K_{2^t, 2^t}$ is
$(2^t, 2^t)$-edge colorable. -/
theorem completeBipartiteGraph_twoPow_isDSEdgeColorable (t : ℕ)
    [(completeBipartiteGraph (Fin (2 ^ t)) (Fin (2 ^ t))).LocallyFinite] :
    IsDSEdgeColorable (completeBipartiteGraph (Fin (2 ^ t)) (Fin (2 ^ t))) (2 ^ t) (2 ^ t) :=
  (completeBipartiteGraph_twoPow_isStandardColoring t).isDSEdgeColorable

end CompleteBipartiteTwoPow

/-! ### Hypercube graphs `Q_d` -/

section Hypercube

/-- Standard $d$-edge coloring of the $d$-dimensional hypercube $Q_d$, assigning to each edge
$s(x, y)$ the unique coordinate $i \in \mathrm{Fin}\, d$ at which $x(i) \neq y(i)$. -/
noncomputable def hypercubeColoring (d : ℕ) : (hypercubeGraph d).EdgeLabeling (Fin d) :=
  EdgeLabeling.mk
    (fun x y hxy ↦ Classical.choose (hypercubeGraph_adj.mp hxy))
    (fun x y hxy ↦ by
      have hx := Classical.choose_spec (hypercubeGraph_adj.mp hxy)
      have hy := Classical.choose_spec (hypercubeGraph_adj.mp hxy.symm)
      by_contra hne
      exact hy.1 (hx.2 _ hne).symm)

theorem hypercubeColoring_get_eq_iff {d : ℕ} {x y : Fin d → Bool}
    (hxy : (hypercubeGraph d).Adj x y) (i : Fin d) :
    (hypercubeColoring d).get x y hxy = i ↔ x i ≠ y i := by
  have hspec := Classical.choose_spec (hypercubeGraph_adj.mp hxy)
  change Classical.choose (hypercubeGraph_adj.mp hxy) = i ↔ x i ≠ y i
  exact ⟨fun heq ↦ heq ▸ hspec.1, fun hne ↦ by_contra fun hne_i ↦ hne (hspec.2 i (Ne.symm hne_i))⟩

@[simp]
theorem hypercubeColoring_get_update_not {d : ℕ} (x : Fin d → Bool) (i : Fin d)
    (h : (hypercubeGraph d).Adj x (Function.update x i (!x i))) :
    (hypercubeColoring d).get x (Function.update x i (!x i)) h = i :=
  (hypercubeColoring_get_eq_iff h i).mpr (by simp)

private lemma isProperEdgeColoring_hypercubeColoring (d : ℕ) :
    (hypercubeGraph d).IsProperEdgeColoring (hypercubeColoring d) := by
  rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj]
  intro v w₁ w₂ h₁ h₂ heq
  rw [← EdgeLabeling.get_eq (hypercubeColoring d) v w₁ h₁,
    ← EdgeLabeling.get_eq (hypercubeColoring d) v w₂ h₂] at heq
  set i := (hypercubeColoring d).get v w₁ h₁
  have hi₁ : v i ≠ w₁ i := (hypercubeColoring_get_eq_iff h₁ i).mp rfl
  have hi₂ : v i ≠ w₂ i := (hypercubeColoring_get_eq_iff h₂ i).mp heq.symm
  have hall₁ := (Classical.choose_spec (hypercubeGraph_adj.mp h₁)).2
  have hall₂ := (Classical.choose_spec (hypercubeGraph_adj.mp h₂)).2
  have hi₂_eq : Classical.choose (hypercubeGraph_adj.mp h₂) = i := heq.symm
  funext j
  by_cases hj : j = i
  · rw [hj]
    have hb : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c := by decide
    exact hb _ _ _ hi₁ hi₂
  · exact (hall₁ j hj).symm.trans (hall₂ j (hi₂_eq ▸ hj))

/-- `hypercubeColoring d` is a $(d, d)$-standard coloring of $Q_d$. -/
theorem hypercubeGraph_isStandardColoring (d : ℕ) :
    IsStandardColoring (hypercubeGraph d) d d (hypercubeColoring d) := by
  let G := hypercubeGraph d
  let φ := hypercubeColoring d
  have hprop : G.IsProperEdgeColoring φ := isProperEdgeColoring_hypercubeColoring d
  rw [isStandardColoring_iff]
  refine ⟨isRegularOfDegree_hypercubeGraph d, le_rfl, hprop, fun e ↦ ?_⟩
  obtain ⟨e_val, he_mem⟩ := e
  induction e_val using Sym2.ind with
  | _ x y =>
    have hxy : G.Adj x y := (mem_edgeSet _).mp he_mem
    let e₀ : G.edgeSet := ⟨s(x, y), hxy⟩
    let i : Fin d := φ.get x y hxy
    have hi_ne : x i ≠ y i := (hypercubeColoring_get_eq_iff hxy i).mp rfl
    have hxy_eq : ∀ k : Fin d, k ≠ i → x k = y k :=
      (Classical.choose_spec (hypercubeGraph_adj.mp hxy)).2
    let cycSet (j : Fin d) : Set (Sym2 (Fin d → Bool)) :=
      {s(x, y), s(y, Function.update y j (!y j)),
        s(Function.update y j (!y j), Function.update x j (!x j)),
        s(Function.update x j (!x j), x)}
    have hcyc_spec : ∀ j : Fin d, j ≠ i →
        cycSet j ∈ twoColoredFourCyclesContaining G φ e₀ ∧
          cycleColors φ (cycSet j) = {i, j} := by
      intro j hj
      let z := Function.update y j (!y j)
      let t := Function.update x j (!x j)
      have hxj_eq_yj : x j = y j := hxy_eq j hj
      have hzx : x ≠ z := fun hEq ↦ by
        have hv := congrFun hEq j
        simp [z, hxj_eq_yj] at hv
      have hty : y ≠ t := fun hEq ↦ by
        have hv := congrFun hEq i
        simp only [t, Function.update_of_ne hj.symm] at hv
        exact hi_ne hv.symm
      have hyz : G.Adj y z := adj_hypercubeGraph_update y j (Bool.not_ne_self (y j))
      have htx : G.Adj t x := (adj_hypercubeGraph_update x j (Bool.not_ne_self (x j))).symm
      have hzt : G.Adj z t := by
        refine hypercubeGraph_adj.mpr ⟨i, ?_, fun k hk ↦ ?_⟩
        · simp [z, t, hj.symm, hi_ne.symm]
        · by_cases hkj : k = j
          · subst hkj; simp [z, t, hxj_eq_yj]
          · simp [z, t, hkj, (hxy_eq k hk).symm]
      have hcol1 : φ.get x y hxy = φ.get z t hzt :=
        ((hypercubeColoring_get_eq_iff hzt i).mpr (by simp [z, t, hj.symm, hi_ne.symm])).symm
      have hcol2 : φ.get y z hyz = φ.get t x htx := by
        rw [hypercubeColoring_get_update_not y j hyz, EdgeLabeling.get_comm,
          hypercubeColoring_get_update_not x j htx.symm]
      have hcol_ne : φ.get x y hxy ≠ φ.get y z hyz := by
        rw [hypercubeColoring_get_update_not y j hyz]
        exact hj.symm
      refine ⟨?_, ?_⟩
      · rw [mem_twoColoredFourCyclesContaining_iff, isTwoColoredFourCycle_iff]
        exact ⟨⟨x, y, z, t, hxy.ne, hzx, htx.ne', hyz.ne, hty, hzt.ne,
          hxy, hyz, hzt, htx, rfl, hcol1, hcol2, hcol_ne⟩, by simp [cycSet, e₀]⟩
      · have hpair := IsTwoColoredFourCycle.cycleColors_eq_pair hcol1 hcol2
        rw [hypercubeColoring_get_update_not y j hyz] at hpair
        exact hpair
    let cycOf : {j : Fin d // j ≠ i} → twoColoredFourCyclesContaining G φ e₀ :=
      fun ⟨j, hj⟩ ↦ ⟨cycSet j, (hcyc_spec j hj).1⟩
    have hinj : Function.Injective cycOf := by
      rintro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ heq
      have hcol_eq : cycleColors φ (cycSet j₁) = cycleColors φ (cycSet j₂) :=
        congrArg (cycleColors φ ∘ Subtype.val) heq
      rw [(hcyc_spec j₁ hj₁).2, (hcyc_spec j₂ hj₂).2] at hcol_eq
      have hmem : j₁ ∈ ({i, j₂} : Set (Fin d)) := by rw [← hcol_eq]; simp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      exact Subtype.ext (hmem.resolve_left hj₁)
    have hfin : Finite (twoColoredFourCyclesContaining G φ e₀) :=
      (finite_twoColoredFourCyclesContaining hprop e₀).to_subtype
    have hcard_le := Nat.card_le_card_of_injective cycOf hinj
    have hsub_card : Nat.card {j : Fin d // j ≠ i} = d - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
        Fintype.card_fin]
    rw [Nat.card_coe_set_eq, hsub_card] at hcard_le
    change d ≤ (twoColoredFourCyclesContaining G φ e₀).ncard + 1
    omega

/-- For every $d \in \mathbb{N}$, the $d$-dimensional hypercube graph $Q_d$ is
$(d, d)$-edge colorable. -/
theorem hypercubeGraph_isDSEdgeColorable (d : ℕ) :
    IsDSEdgeColorable (hypercubeGraph d) d d :=
  (hypercubeGraph_isStandardColoring d).isDSEdgeColorable

end Hypercube

/-! ### Deleting standard matchings (Lemma 3.1) -/

section DeleteStandardMatchings

/-- Restriction of a `Fin d`-edge coloring `h` of `G` to `h.colorSubgraph ((S : Set (Fin d))ᶜ)`,
re-indexing the remaining colors `{c : Fin d // c ∉ S}` to `Fin (d - S.card)`. -/
noncomputable def restrictColorSubgraphColoring {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (h : G.EdgeLabeling (Fin d)) (S : Finset (Fin d)) :
    (h.colorSubgraph ((S : Set (Fin d))ᶜ)).EdgeLabeling (Fin (d - S.card)) :=
  let eRem : {c : Fin d // c ∉ S} ≃ Fin (d - S.card) :=
    Fintype.equivFinOfCardEq
      (by rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin])
  let hSub : (h.colorSubgraph ((S : Set (Fin d))ᶜ)).EdgeLabeling {c : Fin d // c ∉ S} :=
    EdgeLabeling.mk
      (fun u v huv ↦ ⟨h.get u v huv.1, huv.2⟩)
      (fun u v huv ↦ Subtype.ext (EdgeLabeling.get_comm u v huv.1.symm))
  hSub.compRight eRem

@[simp]
theorem restrictColorSubgraphColoring_get_eq_iff {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (h : G.EdgeLabeling (Fin d)) (S : Finset (Fin d))
    {u₁ v₁ u₂ v₂ : V} (h₁ : (h.colorSubgraph ((S : Set (Fin d))ᶜ)).Adj u₁ v₁)
    (h₂ : (h.colorSubgraph ((S : Set (Fin d))ᶜ)).Adj u₂ v₂) :
    (restrictColorSubgraphColoring h S).get u₁ v₁ h₁ =
        (restrictColorSubgraphColoring h S).get u₂ v₂ h₂ ↔
      h.get u₁ v₁ h₁.1 = h.get u₂ v₂ h₂.1 := by
  let eRem : {c : Fin d // c ∉ S} ≃ Fin (d - S.card) :=
    Fintype.equivFinOfCardEq
      (by rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin])
  change eRem ⟨h.get u₁ v₁ h₁.1, h₁.2⟩ = eRem ⟨h.get u₂ v₂ h₂.1, h₂.2⟩ ↔ _
  rw [eRem.apply_eq_iff_eq, Subtype.ext_iff]

/-- The color subgraph obtained by keeping all colors outside `S` coincides with deleting the
monochromatic classes `standardMatching h c` for `c ∈ S`. -/
theorem colorSubgraph_compl_coe_eq_deleteEdges {V : Type*} {G : SimpleGraph V} {K : Type*}
    (h : G.EdgeLabeling K) (S : Finset K) :
    h.colorSubgraph ((S : Set K)ᶜ) = G.deleteEdges (⋃ c ∈ S, standardMatching h c) := by
  ext u v
  rw [EdgeLabeling.colorSubgraph_adj, deleteEdges_adj]
  simp only [Set.mem_compl_iff, Finset.mem_coe, Set.mem_iUnion, mem_standardMatching_iff,
    mem_edgeSet]
  refine ⟨fun ⟨hadj, hnot⟩ ↦ ⟨hadj, fun ⟨c, hc, _, hcol⟩ ↦ hnot ?_⟩,
    fun ⟨hadj, hnot⟩ ↦ ⟨hadj, fun hmem ↦ hnot ⟨_, hmem, hadj, EdgeLabeling.get_eq h u v hadj⟩⟩⟩
  have hc_eq : h.get u v hadj = c := (EdgeLabeling.get_eq h u v hadj).symm.trans hcol
  exact hc_eq ▸ hc

private lemma exists_rooted_cycle_of_second_color {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} {h : G.EdgeLabeling (Fin d)} (hG : IsStandardColoring G d d h)
    {u v : V} (huv : G.Adj u v) (c' : Fin d) (hc' : c' ≠ h.get u v huv) :
    ∃ z t : V,
      u ≠ v ∧ u ≠ z ∧ u ≠ t ∧ v ≠ z ∧ v ≠ t ∧ z ≠ t ∧
      ∃ (hvz : G.Adj v z) (hzt : G.Adj z t) (htu : G.Adj t u),
        h.get u v huv = h.get z t hzt ∧
        h.get v z hvz = c' ∧
        h.get t u htu = c' := by
  rw [isStandardColoring_iff] at hG
  let e₀ : G.edgeSet := ⟨s(u, v), huv⟩
  let c₀ : Fin d := h.get u v huv
  have hprop : G.IsProperEdgeColoring h := hG.2.2.1
  have hex_second : ∀ C ∈ twoColoredFourCyclesContaining G h e₀,
      ∃ k : {k : Fin d // k ≠ c₀}, k.1 ∈ cycleColors h C := by
    intro C hC
    rw [mem_twoColoredFourCyclesContaining_iff] at hC
    rcases hC.1.exists_rooted_of_mem huv hC.2 with
      ⟨z, t, -, -, -, -, -, -, hvz, hzt, htu, hC_eq, hc1, hc2, hne⟩
    refine ⟨⟨h.get v z hvz, hne.symm⟩, ?_⟩
    rw [hC_eq, IsTwoColoredFourCycle.cycleColors_eq_pair hc1 hc2]
    simp
  let secondCol : twoColoredFourCyclesContaining G h e₀ → {k : Fin d // k ≠ c₀} :=
    fun ⟨C, hC⟩ ↦ Classical.choose (hex_second C hC)
  have hinj : Function.Injective secondCol := by
    rintro ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩ heq
    have hval : (secondCol ⟨C₁, hC₁⟩).1 = (secondCol ⟨C₂, hC₂⟩).1 := congrArg Subtype.val heq
    have hm₁ : (secondCol ⟨C₁, hC₁⟩).1 ∈ cycleColors h C₁ :=
      Classical.choose_spec (hex_second C₁ hC₁)
    have hm₂ : (secondCol ⟨C₂, hC₂⟩).1 ∈ cycleColors h C₂ :=
      Classical.choose_spec (hex_second C₂ hC₂)
    have hC₁' := mem_twoColoredFourCyclesContaining_iff.mp hC₁
    have hC₂' := mem_twoColoredFourCyclesContaining_iff.mp hC₂
    rcases hC₁'.1.exists_rooted_of_mem huv hC₁'.2 with
      ⟨z₁, t₁, -, -, -, -, -, -, hvz₁, hzt₁, htu₁, hC₁_eq, hc1₁, hc2₁, -⟩
    rcases hC₂'.1.exists_rooted_of_mem huv hC₂'.2 with
      ⟨z₂, t₂, -, -, -, -, -, -, hvz₂, hzt₂, htu₂, hC₂_eq, hc1₂, hc2₂, -⟩
    have hk₁ : (secondCol ⟨C₁, hC₁⟩).1 = h.get v z₁ hvz₁ := by
      have hm₁' : (secondCol ⟨C₁, hC₁⟩).1 ∈
          cycleColors h {s(u, v), s(v, z₁), s(z₁, t₁), s(t₁, u)} := by
        rw [← hC₁_eq]; exact hm₁
      rw [IsTwoColoredFourCycle.cycleColors_eq_pair hc1₁ hc2₁] at hm₁'
      exact hm₁'.resolve_left (secondCol ⟨C₁, hC₁⟩).2
    have hk₂ : (secondCol ⟨C₂, hC₂⟩).1 = h.get v z₂ hvz₂ := by
      have hm₂' : (secondCol ⟨C₂, hC₂⟩).1 ∈
          cycleColors h {s(u, v), s(v, z₂), s(z₂, t₂), s(t₂, u)} := by
        rw [← hC₂_eq]; exact hm₂
      rw [IsTwoColoredFourCycle.cycleColors_eq_pair hc1₂ hc2₂] at hm₂'
      exact hm₂'.resolve_left (secondCol ⟨C₂, hC₂⟩).2
    have hEqSet := eq_of_isTwoColoredFourCycle_of_second_color_eq hprop hc2₁ hc2₂
      (hk₁.symm.trans (hval.trans hk₂))
    exact Subtype.ext (hC₁_eq.trans (hEqSet.trans hC₂_eq.symm))
  have hfin : Finite (twoColoredFourCyclesContaining G h e₀) :=
    (finite_twoColoredFourCyclesContaining hprop e₀).to_subtype
  cases nonempty_fintype (twoColoredFourCyclesContaining G h e₀)
  have hle : (twoColoredFourCyclesContaining G h e₀).ncard ≤ d - 1 := by
    simpa [Fintype.card_fin] using ncard_twoColoredFourCyclesContaining_le hprop e₀
  have hge : d ≤ (twoColoredFourCyclesContaining G h e₀).ncard + 1 := hG.2.2.2 e₀
  have hncard_eq : (twoColoredFourCyclesContaining G h e₀).ncard = d - 1 := by omega
  have hcard_eq : Fintype.card (twoColoredFourCyclesContaining G h e₀) =
      Fintype.card {k : Fin d // k ≠ c₀} := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hncard_eq,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  obtain ⟨⟨C, hC⟩, hC_col⟩ :=
    ((Fintype.bijective_iff_injective_and_card secondCol).mpr ⟨hinj, hcard_eq⟩).surjective
      ⟨c', hc'⟩
  have hm : c' ∈ cycleColors h C := by
    have hval : (secondCol ⟨C, hC⟩).1 = c' := congrArg Subtype.val hC_col
    rw [← hval]
    exact Classical.choose_spec (hex_second C hC)
  have hC' := mem_twoColoredFourCyclesContaining_iff.mp hC
  rcases hC'.1.exists_rooted_of_mem huv hC'.2 with
    ⟨z, t, h1, h2, h3, h4, h5, h6, hvz, hzt, htu, hC_eq, hc1, hc2, -⟩
  have hval : c' = h.get v z hvz := by
    have hm' : c' ∈ cycleColors h {s(u, v), s(v, z), s(z, t), s(t, u)} := by
      rw [← hC_eq]; exact hm
    rw [IsTwoColoredFourCycle.cycleColors_eq_pair hc1 hc2] at hm'
    exact hm'.resolve_left hc'
  exact ⟨z, t, h1, h2, h3, h4, h5, h6, hvz, hzt, htu, hc1, hval.symm, hc2.symm.trans hval.symm⟩

/-- Deleting a subset `S` of color classes from a $(d, d)$-standard coloring of a locally finite
$d$-regular graph yields a $(d - |S|, d - |S|)$-standard coloring on `h.colorSubgraph Sᶜ`. -/
theorem deleteStandardMatchings_isStandardColoring {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {d : ℕ} {h : G.EdgeLabeling (Fin d)}
    (hG : IsStandardColoring G d d h) (S : Finset (Fin d))
    [(h.colorSubgraph ((S : Set (Fin d))ᶜ)).LocallyFinite] :
    IsStandardColoring (h.colorSubgraph ((S : Set (Fin d))ᶜ))
      (d - S.card) (d - S.card) (restrictColorSubgraphColoring h S) := by
  have hG' := isStandardColoring_iff.mp hG
  let H := h.colorSubgraph ((S : Set (Fin d))ᶜ)
  let eRem : {c : Fin d // c ∉ S} ≃ Fin (d - S.card) :=
    Fintype.equivFinOfCardEq
      (by rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin])
  let hSub : H.EdgeLabeling {c : Fin d // c ∉ S} :=
    EdgeLabeling.mk
      (fun u v huv ↦ ⟨h.get u v huv.1, huv.2⟩)
      (fun u v huv ↦ Subtype.ext (EdgeLabeling.get_comm u v huv.1.symm))
  have hSub_prop : H.IsProperEdgeColoring hSub := by
    rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj]
    intro v w₁ w₂ h₁ h₂ heq
    rw [← EdgeLabeling.get_eq hSub v w₁ h₁, ← EdgeLabeling.get_eq hSub v w₂ h₂] at heq
    have heq' : h ⟨s(v, w₁), h₁.1⟩ = h ⟨s(v, w₂), h₂.1⟩ :=
      (EdgeLabeling.get_eq h v w₁ h₁.1).trans
        ((congrArg Subtype.val heq).trans (EdgeLabeling.get_eq h v w₂ h₂.1).symm)
    exact (SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hG'.2.2.1)
      v w₁ w₂ h₁.1 h₂.1 heq'
  have hreg : H.IsRegularOfDegree (d - S.card) := by
    intro v
    let incMap : G.neighborSet v → Fin d := fun ⟨w, hw⟩ ↦ h.get v w hw
    have hinj_inc : Function.Injective incMap := by
      rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ heq
      have hadj₁ : G.Adj v w₁ := hw₁
      have hadj₂ : G.Adj v w₂ := hw₂
      have heq' : h ⟨s(v, w₁), hadj₁⟩ = h ⟨s(v, w₂), hadj₂⟩ :=
        (EdgeLabeling.get_eq h v w₁ hadj₁).trans
          (heq.trans (EdgeLabeling.get_eq h v w₂ hadj₂).symm)
      exact Subtype.ext ((SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hG'.2.2.1)
        v w₁ w₂ hadj₁ hadj₂ heq')
    have hcard_nbhd : Fintype.card (G.neighborSet v) = Fintype.card (Fin d) :=
      (G.card_neighborSet_eq_degree v).trans ((hG'.1 v).trans (Fintype.card_fin d).symm)
    let eInc : G.neighborSet v ≃ Fin d :=
      Equiv.ofBijective incMap ((Fintype.bijective_iff_injective_and_card incMap).mpr
        ⟨hinj_inc, hcard_nbhd⟩)
    have hright : ∀ c : Fin d, h.get v (eInc.symm c).1 (eInc.symm c).2 = c := fun c ↦
      eInc.apply_symm_apply c
    have heq_nbhd : Fintype.card (H.neighborSet v) = Fintype.card {c : Fin d // c ∉ S} :=
      Fintype.card_congr
        { toFun := fun ⟨w, hw⟩ ↦ ⟨h.get v w hw.1, hw.2⟩
          invFun := fun ⟨c, hc⟩ ↦ ⟨(eInc.symm c).1, (eInc.symm c).2, by simpa [hright c] using hc⟩
          left_inv := fun ⟨w, hw⟩ ↦ Subtype.ext (by
            have h1 : (⟨h.get v w hw.1, hw.2⟩ : {c : Fin d // c ∉ S}).1 = eInc ⟨w, hw.1⟩ := rfl
            simpa only [Equiv.symm_apply_apply] using congrArg (fun x ↦ (eInc.symm x).1) h1)
          right_inv := fun ⟨c, _⟩ ↦ Subtype.ext (hright c) }
    rw [← H.card_neighborSet_eq_degree v, heq_nbhd,
      Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  have hprop' : H.IsProperEdgeColoring (restrictColorSubgraphColoring h S) :=
    hSub_prop.compRight_of_injective eRem.injective
  rw [isStandardColoring_iff]
  refine ⟨hreg, le_rfl, hprop', fun e ↦ ?_⟩
  change d - S.card ≤ (twoColoredFourCyclesContaining H (hSub.compRight eRem) e).ncard + 1
  rw [twoColoredFourCyclesContaining_compRight eRem.bijective e]
  obtain ⟨e_val, he_mem⟩ := e
  induction e_val using Sym2.ind with
  | _ u v =>
    have huv : H.Adj u v := (mem_edgeSet _).mp he_mem
    let e₀ : H.edgeSet := ⟨s(u, v), huv⟩
    have huvG : G.Adj u v := huv.1
    have hc₀ : h.get u v huvG ∉ S := huv.2
    let c₀ : Fin d := h.get u v huvG
    choose z t h1 h2 h3 h4 h5 h6 hvz hzt htu hc1 hc2 hc3 using
      fun (k : {k : Fin d // k ≠ c₀}) ↦ exists_rooted_cycle_of_second_color hG huvG k.1 k.2
    let cycSet (k : {k : Fin d // k ≠ c₀}) : Set (Sym2 V) :=
      {s(u, v), s(v, z k), s(z k, t k), s(t k, u)}
    have hcyc_spec : ∀ (k : Fin d) (hkS : k ∉ S) (hk_ne : k ≠ c₀),
        cycSet ⟨k, hk_ne⟩ ∈ twoColoredFourCyclesContaining H hSub e₀ ∧
          cycleColors hSub (cycSet ⟨k, hk_ne⟩) = {⟨c₀, hc₀⟩, ⟨k, hkS⟩} := by
      intro k hkS hk_ne
      let k' : {k : Fin d // k ≠ c₀} := ⟨k, hk_ne⟩
      have hvzH : H.Adj v (z k') := ⟨hvz k', by simpa [hc2 k'] using hkS⟩
      have hztH : H.Adj (z k') (t k') := ⟨hzt k', by simpa [← hc1 k'] using hc₀⟩
      have htuH : H.Adj (t k') u := ⟨htu k', by simpa [hc3 k'] using hkS⟩
      have hsub1 : hSub.get u v huv = hSub.get (z k') (t k') hztH := Subtype.ext (hc1 k')
      have hsub2 : hSub.get v (z k') hvzH = hSub.get (t k') u htuH :=
        Subtype.ext ((hc2 k').trans (hc3 k').symm)
      have hsub_ne : hSub.get u v huv ≠ hSub.get v (z k') hvzH := fun hEq ↦
        hk_ne ((hc2 k').symm.trans (congrArg Subtype.val hEq).symm)
      refine ⟨?_, ?_⟩
      · rw [mem_twoColoredFourCyclesContaining_iff, isTwoColoredFourCycle_iff]
        exact ⟨⟨u, v, z k', t k', h1 k', h2 k', h3 k', h4 k', h5 k', h6 k',
          huv, hvzH, hztH, htuH, rfl, hsub1, hsub2, hsub_ne⟩, by simp [cycSet, e₀]⟩
      · have hpair := IsTwoColoredFourCycle.cycleColors_eq_pair hsub1 hsub2
        have hcol_uv : hSub.get u v huv = ⟨c₀, hc₀⟩ := rfl
        have hcol_vz : hSub.get v (z k') hvzH = ⟨k, hkS⟩ := Subtype.ext (hc2 k')
        simpa [cycSet, hcol_uv, hcol_vz] using hpair
    let cycOf : {k : Fin d // k ∉ S ∧ k ≠ c₀} →
        twoColoredFourCyclesContaining H hSub e₀ :=
      fun ⟨k, hkS, hk_ne⟩ ↦ ⟨cycSet ⟨k, hk_ne⟩, (hcyc_spec k hkS hk_ne).1⟩
    have hinj : Function.Injective cycOf := by
      rintro ⟨k₁, hk₁S, hk₁_ne⟩ ⟨k₂, hk₂S, hk₂_ne⟩ heq
      have hcol_eq : cycleColors hSub (cycSet ⟨k₁, hk₁_ne⟩) =
          cycleColors hSub (cycSet ⟨k₂, hk₂_ne⟩) :=
        congrArg (cycleColors hSub ∘ Subtype.val) heq
      rw [(hcyc_spec k₁ hk₁S hk₁_ne).2, (hcyc_spec k₂ hk₂S hk₂_ne).2] at hcol_eq
      have hmem : (⟨k₁, hk₁S⟩ : {x : Fin d // x ∉ S}) ∈
          ({⟨c₀, hc₀⟩, ⟨k₂, hk₂S⟩} : Set {x : Fin d // x ∉ S}) := by
        rw [← hcol_eq]; simp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff] at hmem
      exact Subtype.ext (hmem.resolve_left hk₁_ne)
    have hfin : Finite (twoColoredFourCyclesContaining H hSub e₀) :=
      (finite_twoColoredFourCyclesContaining hSub_prop e₀).to_subtype
    have hcard_le := Nat.card_le_card_of_injective cycOf hinj
    have hsub_equiv : {k : Fin d // k ∉ S ∧ k ≠ c₀} ≃
        {x : {c : Fin d // c ∉ S} // x ≠ ⟨c₀, hc₀⟩} :=
      { toFun := fun ⟨k, hkS, hk_ne⟩ ↦ ⟨⟨k, hkS⟩, fun hEq ↦ hk_ne (congrArg Subtype.val hEq)⟩
        invFun := fun ⟨⟨k, hkS⟩, hk_ne⟩ ↦ ⟨k, hkS, fun hEq ↦ hk_ne (Subtype.ext hEq)⟩
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    have hcard_sub : Nat.card {k : Fin d // k ∉ S ∧ k ≠ c₀} = d - S.card - 1 := by
      rw [Nat.card_congr hsub_equiv, Nat.card_eq_fintype_card,
        Fintype.card_subtype_compl, Fintype.card_subtype_eq,
        Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
    rw [Nat.card_coe_set_eq, hcard_sub] at hcard_le
    change d - S.card ≤ (twoColoredFourCyclesContaining H hSub e₀).ncard + 1
    omega

/-- Removing the color classes `S` from a $(d, d)$-standard coloring yields a
$(d - |S|, d - |S|)$-edge colorable subgraph `h.colorSubgraph ((S : Set (Fin d))ᶜ)`. -/
theorem deleteStandardMatchings_colorSubgraph_isDSEdgeColorable {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} {h : G.EdgeLabeling (Fin d)}
    (hG : IsStandardColoring G d d h) (S : Finset (Fin d))
    [(h.colorSubgraph ((S : Set (Fin d))ᶜ)).LocallyFinite] :
    IsDSEdgeColorable (h.colorSubgraph ((S : Set (Fin d))ᶜ))
      (d - S.card) (d - S.card) :=
  (deleteStandardMatchings_isStandardColoring hG S).isDSEdgeColorable

/-- Deleting the standard matchings `⋃ c ∈ S, standardMatching h c` from a $(d, d)$-standardly
colored graph yields a $(d - |S|, d - |S|)$-edge colorable graph. -/
theorem deleteStandardMatchings_isDSEdgeColorable {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {d : ℕ} {h : G.EdgeLabeling (Fin d)}
    (hG : IsStandardColoring G d d h) (S : Finset (Fin d))
    [instDel : (G.deleteEdges (⋃ c ∈ S, standardMatching h c)).LocallyFinite] :
    IsDSEdgeColorable (G.deleteEdges (⋃ c ∈ S, standardMatching h c))
      (d - S.card) (d - S.card) := by
  have heq : h.colorSubgraph ((S : Set (Fin d))ᶜ) =
      G.deleteEdges (⋃ c ∈ S, standardMatching h c) :=
    colorSubgraph_compl_coe_eq_deleteEdges h S
  exact @isDSEdgeColorable_of_eq V _ _ (heq ▸ instDel) instDel _ _ heq
    (@deleteStandardMatchings_colorSubgraph_isDSEdgeColorable _ G _ d h hG S (heq ▸ instDel))

/-- Deleting any finset `ℳ` of standard matchings (with respect to a $(d, d)$-standard coloring
`h` on a finite graph `G`) yields a $(d - |ℳ|, d - |ℳ|)$-edge colorable graph. -/
theorem deleteStandardMatchings_finset_isDSEdgeColorable {V : Type*} [Finite V]
    {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} {h : G.EdgeLabeling (Fin d)}
    (hG : IsStandardColoring G d d h) (ℳ : Finset (Set (Sym2 V)))
    (hℳ : ∀ M ∈ ℳ, IsStandardMatching h M)
    [instDel : (G.deleteEdges (⋃ M ∈ ℳ, M)).LocallyFinite] :
    IsDSEdgeColorable (G.deleteEdges (⋃ M ∈ ℳ, M)) (d - ℳ.card) (d - ℳ.card) := by
  classical
  cases nonempty_fintype V
  have hG' := isStandardColoring_iff.mp hG
  cases isEmpty_or_nonempty V with
  | inl hempty =>
    rw [isDSEdgeColorable_iff]
    refine ⟨EdgeLabeling.mk (fun u _ _ ↦ isEmptyElim u) (fun u _ _ ↦ isEmptyElim u), ?_⟩
    rw [isStandardColoring_iff]
    refine ⟨IsRegularOfDegree.of_isEmpty, le_rfl, ?_, ?_⟩
    · rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj]
      intro v; exact isEmptyElim v
    · intro ⟨e_val, _⟩
      exact isEmptyElim e_val.out.1
  | inr hne =>
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have hℳ_empty : ℳ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro M hM
        obtain ⟨⟨c, -⟩, -⟩ := isStandardMatching_iff.mp (hℳ M hM)
        exact Fin.elim0 c
      subst hℳ_empty
      have heq : G = G.deleteEdges (⋃ M ∈ (∅ : Finset (Set (Sym2 V))), M) := by simp
      exact @isDSEdgeColorable_of_eq V _ _ inferInstance instDel _ _ heq hG.isDSEdgeColorable
    · have hinj_std : Function.Injective (standardMatching h) := by
        intro c₁ c₂ heq
        have hncard := two_mul_ncard_standardMatching hG'.1 hG'.2.2.1 c₁
        have hcard_pos : 0 < Fintype.card V := Fintype.card_pos
        have hne_std : (standardMatching h c₁).Nonempty := by
          rw [← Set.ncard_pos (Set.toFinite _)]
          omega
        obtain ⟨e_val, he_mem⟩ := hne_std
        exact (mem_standardMatching_iff.mp he_mem).2.symm.trans
          (mem_standardMatching_iff.mp (heq ▸ he_mem)).2
      let S : Finset (Fin d) := Finset.univ.filter fun c ↦ standardMatching h c ∈ ℳ
      have himg : S.image (standardMatching h) = ℳ := by
        ext M
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S]
        refine ⟨fun ⟨c, hc, hEq⟩ ↦ hEq ▸ hc, fun hM ↦ ?_⟩
        obtain ⟨c, rfl⟩ := (isStandardMatching_iff_exists_eq hG'.1 hG'.2.2.1).mp (hℳ M hM)
        exact ⟨c, hM, rfl⟩
      have hcard_eq : S.card = ℳ.card := by
        rw [← himg, Finset.card_image_of_injective S hinj_std]
      have hunion : (⋃ c ∈ S, standardMatching h c) = (⋃ M ∈ ℳ, M) := by
        rw [← himg]
        ext e
        simp
      have heq : G.deleteEdges (⋃ c ∈ S, standardMatching h c) =
          G.deleteEdges (⋃ M ∈ ℳ, M) := congrArg G.deleteEdges hunion
      rw [← hcard_eq]
      exact @isDSEdgeColorable_of_eq V _ _ (heq ▸ instDel) instDel _ _ heq
        (@deleteStandardMatchings_isDSEdgeColorable _ G _ d h hG S (heq ▸ instDel))

/-- Specialized form of Lemma 3.1: removing a finset `S` of color
classes from the canonical $(2^t, 2^t)$-standard coloring of $K_{2^t, 2^t}$ yields a
$(2^t - |S|, 2^t - |S|)$-edge colorable graph. -/
theorem completeBipartiteGraph_twoPow_delete_isDSEdgeColorable (t : ℕ)
    [(completeBipartiteGraph (Fin (2 ^ t)) (Fin (2 ^ t))).LocallyFinite]
    (S : Finset (Fin (2 ^ t)))
    [((completeBipartiteGraph (Fin (2 ^ t)) (Fin (2 ^ t))).deleteEdges
      (⋃ c ∈ S, standardMatching (completeBipartiteTwoPowColoring t) c)).LocallyFinite] :
    IsDSEdgeColorable
      ((completeBipartiteGraph (Fin (2 ^ t)) (Fin (2 ^ t))).deleteEdges
        (⋃ c ∈ S, standardMatching (completeBipartiteTwoPowColoring t) c))
      (2 ^ t - S.card) (2 ^ t - S.card) :=
  deleteStandardMatchings_isDSEdgeColorable
    (completeBipartiteGraph_twoPow_isStandardColoring t) S

/-- Lemma 3.1: the graph obtained by removing $k$ standard matchings
from $K_{2^t, 2^t}$ (with respect to any standard coloring $h$) is $(2^t - k, 2^t - k)$-edge
colorable. -/
theorem Completedelete (t k : ℕ)
    [(completeBipartiteGraph (Fin (2 ^ t)) (Fin (2 ^ t))).LocallyFinite]
    {h : (completeBipartiteGraph (Fin (2 ^ t)) (Fin (2 ^ t))).EdgeLabeling (Fin (2 ^ t))}
    (hh : IsStandardColoring (completeBipartiteGraph (Fin (2 ^ t)) (Fin (2 ^ t)))
      (2 ^ t) (2 ^ t) h)
    (ℳ : Finset (Set (Sym2 (Fin (2 ^ t) ⊕ Fin (2 ^ t))))) (hk : ℳ.card = k)
    (hℳ : ∀ M ∈ ℳ, IsStandardMatching h M)
    [((completeBipartiteGraph (Fin (2 ^ t)) (Fin (2 ^ t))).deleteEdges
      (⋃ M ∈ ℳ, M)).LocallyFinite] :
    IsDSEdgeColorable
      ((completeBipartiteGraph (Fin (2 ^ t)) (Fin (2 ^ t))).deleteEdges (⋃ M ∈ ℳ, M))
      (2 ^ t - k) (2 ^ t - k) := by
  rw [← hk]
  exact deleteStandardMatchings_finset_isDSEdgeColorable hh ℳ hℳ

end DeleteStandardMatchings

/-! ### Cartesian products of `(d, s)`-edge colorable graphs (Lemma 3.2) -/

section CartesianProduct

/-- Disjoint-palette product coloring on the Cartesian box product $G_1 \square G_2$, coloring
$G_1$-edges by `Fin.castAdd d₂ (h₁.get ...)` and $G_2$-edges by `Fin.natAdd d₁ (h₂.get ...)`. -/
noncomputable def cartesianProductColoring {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {d₁ d₂ : ℕ}
    (h₁ : G₁.EdgeLabeling (Fin d₁)) (h₂ : G₂.EdgeLabeling (Fin d₂)) :
    (G₁ □ G₂).EdgeLabeling (Fin (d₁ + d₂)) := by
  classical
  exact EdgeLabeling.mk
    (fun u v huv ↦
      if h : G₁.Adj u.1 v.1 then
        Fin.castAdd d₂ (h₁.get u.1 v.1 h)
      else
        Fin.natAdd d₁ (h₂.get u.2 v.2 (by
          rcases boxProd_adj.mp huv with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact False.elim (h h1)
          · exact h2)))
    (fun u v huv ↦ by
      by_cases h1 : G₁.Adj u.1 v.1
      · have h1' : G₁.Adj v.1 u.1 := h1.symm
        simp only [dite_eq_left h1, dite_eq_left h1']
        exact congrArg (Fin.castAdd d₂) (EdgeLabeling.get_comm u.1 v.1 h1')
      · have h1' : ¬ G₁.Adj v.1 u.1 := fun ha ↦ h1 ha.symm
        simp only [dite_eq_right h1, dite_eq_right h1']
        exact congrArg (Fin.natAdd d₁) (EdgeLabeling.get_comm u.2 v.2 _))

@[simp]
theorem cartesianProductColoring_get_left {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {d₁ d₂ : ℕ}
    (h₁ : G₁.EdgeLabeling (Fin d₁)) (h₂ : G₂.EdgeLabeling (Fin d₂))
    {u₁ v₁ : V₁} (u₂ : V₂) (hadj : (G₁ □ G₂).Adj (u₁, u₂) (v₁, u₂)) :
    (cartesianProductColoring h₁ h₂).get (u₁, u₂) (v₁, u₂) hadj =
      Fin.castAdd d₂ (h₁.get u₁ v₁ (boxProd_adj_left.mp hadj)) := by
  classical
  have huv : G₁.Adj u₁ v₁ := boxProd_adj_left.mp hadj
  change (if h : G₁.Adj u₁ v₁ then Fin.castAdd d₂ (h₁.get u₁ v₁ h) else _) = _
  rw [dite_eq_left huv]

@[simp]
theorem cartesianProductColoring_get_right {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {d₁ d₂ : ℕ}
    (h₁ : G₁.EdgeLabeling (Fin d₁)) (h₂ : G₂.EdgeLabeling (Fin d₂))
    (u₁ : V₁) {u₂ v₂ : V₂} (hadj : (G₁ □ G₂).Adj (u₁, u₂) (u₁, v₂)) :
    (cartesianProductColoring h₁ h₂).get (u₁, u₂) (u₁, v₂) hadj =
      Fin.natAdd d₁ (h₂.get u₂ v₂ (boxProd_adj_right.mp hadj)) := by
  classical
  change (if h : G₁.Adj u₁ u₁ then _ else Fin.natAdd d₁ (h₂.get u₂ v₂ _)) = _
  rw [dite_eq_right G₁.irrefl]

private lemma castAdd_ne_natAdd {d₁ d₂ : ℕ} (a : Fin d₁) (b : Fin d₂) :
    Fin.castAdd d₂ a ≠ Fin.natAdd d₁ b := by
  intro heq
  have hval := congrArg Fin.val heq
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
  omega

private lemma isProperEdgeColoring_cartesianProductColoring {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {d₁ d₂ : ℕ}
    {h₁ : G₁.EdgeLabeling (Fin d₁)} {h₂ : G₂.EdgeLabeling (Fin d₂)}
    (hp₁ : G₁.IsProperEdgeColoring h₁) (hp₂ : G₂.IsProperEdgeColoring h₂) :
    (G₁ □ G₂).IsProperEdgeColoring (cartesianProductColoring h₁ h₂) := by
  rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj]
  rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ ⟨z₁, z₂⟩ hxy hxz heq
  rw [← EdgeLabeling.get_eq (cartesianProductColoring h₁ h₂) (x₁, x₂) (y₁, y₂) hxy,
    ← EdgeLabeling.get_eq (cartesianProductColoring h₁ h₂) (x₁, x₂) (z₁, z₂) hxz] at heq
  rcases boxProd_adj.mp hxy with ⟨hxy1, rfl⟩ | ⟨hxy2, rfl⟩
  · rcases boxProd_adj.mp hxz with ⟨hxz1, rfl⟩ | ⟨hxz2, rfl⟩
    · rw [cartesianProductColoring_get_left, cartesianProductColoring_get_left] at heq
      have hcol := Fin.castAdd_injective d₁ d₂ heq
      rw [EdgeLabeling.get_eq, EdgeLabeling.get_eq] at hcol
      have hyz : y₁ = z₁ :=
        (SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hp₁) x₁ y₁ z₁ hxy1 hxz1 hcol
      subst hyz
      rfl
    · rw [cartesianProductColoring_get_left, cartesianProductColoring_get_right] at heq
      exact False.elim (castAdd_ne_natAdd _ _ heq)
  · rcases boxProd_adj.mp hxz with ⟨hxz1, rfl⟩ | ⟨hxz2, rfl⟩
    · rw [cartesianProductColoring_get_right, cartesianProductColoring_get_left] at heq
      exact False.elim (castAdd_ne_natAdd _ _ heq.symm)
    · rw [cartesianProductColoring_get_right, cartesianProductColoring_get_right] at heq
      have hcol := Fin.natAdd_injective _ _ heq
      rw [EdgeLabeling.get_eq, EdgeLabeling.get_eq] at hcol
      have hyz : y₂ = z₂ :=
        (SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hp₂) x₂ y₂ z₂ hxy2 hxz2 hcol
      subst hyz
      rfl

private lemma cartesianProduct_ncard_left {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [G₁.LocallyFinite] [G₂.LocallyFinite]
    {d₁ s₁ d₂ s₂ : ℕ} {h₁ : G₁.EdgeLabeling (Fin d₁)} {h₂ : G₂.EdgeLabeling (Fin d₂)}
    (hh₁ : IsStandardColoring G₁ d₁ s₁ h₁) (hh₂ : IsStandardColoring G₂ d₂ s₂ h₂)
    (hprop : (G₁ □ G₂).IsProperEdgeColoring (cartesianProductColoring h₁ h₂))
    {u₁ v₁ : V₁} (u₂ : V₂) (huv1 : G₁.Adj u₁ v₁) :
    d₂ + s₁ ≤ (twoColoredFourCyclesContaining (G₁ □ G₂) (cartesianProductColoring h₁ h₂)
      ⟨s((u₁, u₂), (v₁, u₂)), boxProd_adj_left.mpr huv1⟩).ncard + 1 := by
  rw [isStandardColoring_iff] at hh₁ hh₂
  let G := G₁ □ G₂
  let φ := cartesianProductColoring h₁ h₂
  let e₀ : G.edgeSet := ⟨s((u₁, u₂), (v₁, u₂)), boxProd_adj_left.mpr huv1⟩
  let e₁ : G₁.edgeSet := ⟨s(u₁, v₁), huv1⟩
  have hfin_G : (twoColoredFourCyclesContaining G φ e₀).Finite :=
    finite_twoColoredFourCyclesContaining hprop e₀
  have hfin₁ : Finite (twoColoredFourCyclesContaining G₁ h₁ e₁) :=
    (finite_twoColoredFourCyclesContaining hh₁.2.2.1 e₁).to_subtype
  let lift₁ : twoColoredFourCyclesContaining G₁ h₁ e₁ → Set (Sym2 (V₁ × V₂)) := fun ⟨C, _⟩ ↦
    Sym2.map (fun a ↦ (a, u₂)) '' C
  have hmem₁ : ∀ C : twoColoredFourCyclesContaining G₁ h₁ e₁,
      lift₁ C ∈ twoColoredFourCyclesContaining G φ e₀ := by
    rintro ⟨C, hC⟩
    rw [mem_twoColoredFourCyclesContaining_iff] at hC ⊢
    rcases hC.1.exists_rooted_of_mem huv1 hC.2 with
      ⟨z₁, t₁, h1, h2, h3, h4, h5, h6, hvz, hzt, htu, rfl, hc1, hc2, hne⟩
    have hl1 : G.Adj (u₁, u₂) (v₁, u₂) := boxProd_adj_left.mpr huv1
    have hl2 : G.Adj (v₁, u₂) (z₁, u₂) := boxProd_adj_left.mpr hvz
    have hl3 : G.Adj (z₁, u₂) (t₁, u₂) := boxProd_adj_left.mpr hzt
    have hl4 : G.Adj (t₁, u₂) (u₁, u₂) := boxProd_adj_left.mpr htu
    have hcol1 : φ.get _ _ hl1 = φ.get _ _ hl3 := by
      simp only [φ, cartesianProductColoring_get_left, hc1]
    have hcol2 : φ.get _ _ hl2 = φ.get _ _ hl4 := by
      simp only [φ, cartesianProductColoring_get_left, hc2]
    have hcol_ne : φ.get _ _ hl1 ≠ φ.get _ _ hl2 := by
      simp only [φ, cartesianProductColoring_get_left]
      exact fun heq ↦ hne (Fin.castAdd_injective d₁ d₂ heq)
    have hset_eq : lift₁ ⟨{s(u₁, v₁), s(v₁, z₁), s(z₁, t₁), s(t₁, u₁)},
        mem_twoColoredFourCyclesContaining_iff.mpr hC⟩ =
        {s((u₁, u₂), (v₁, u₂)), s((v₁, u₂), (z₁, u₂)),
          s((z₁, u₂), (t₁, u₂)), s((t₁, u₂), (u₁, u₂))} := by
      ext p; simp [lift₁, Sym2.map_mk]
    rw [hset_eq, isTwoColoredFourCycle_iff]
    exact ⟨⟨(u₁, u₂), (v₁, u₂), (z₁, u₂), (t₁, u₂),
      by simpa using h1, by simpa using h2, by simpa using h3,
      by simpa using h4, by simpa using h5, by simpa using h6,
      hl1, hl2, hl3, hl4, rfl, hcol1, hcol2, hcol_ne⟩, by simp [e₀]⟩
  have hinj₁ : Function.Injective lift₁ := by
    intro C₁ C₂ heq
    exact Subtype.ext (Set.image_injective.mpr
      (Sym2.map.injective (fun a b hab ↦ (Prod.ext_iff.mp hab).1)) heq)
  let cross₁ : G₂.neighborSet u₂ → Set (Sym2 (V₁ × V₂)) := fun ⟨w₂, _⟩ ↦
    {s((u₁, u₂), (v₁, u₂)), s((v₁, u₂), (v₁, w₂)),
      s((v₁, w₂), (u₁, w₂)), s((u₁, w₂), (u₁, u₂))}
  have hmem_cross₁ : ∀ w : G₂.neighborSet u₂,
      cross₁ w ∈ twoColoredFourCyclesContaining G φ e₀ := by
    rintro ⟨w₂, hw₂⟩
    have hw₂_adj : G₂.Adj u₂ w₂ := hw₂
    have hl1 : G.Adj (u₁, u₂) (v₁, u₂) := boxProd_adj_left.mpr huv1
    have hl2 : G.Adj (v₁, u₂) (v₁, w₂) := boxProd_adj_right.mpr hw₂_adj
    have hl3 : G.Adj (v₁, w₂) (u₁, w₂) := boxProd_adj_left.mpr huv1.symm
    have hl4 : G.Adj (u₁, w₂) (u₁, u₂) := boxProd_adj_right.mpr hw₂_adj.symm
    have hcol1 : φ.get _ _ hl1 = φ.get _ _ hl3 := by
      simp only [φ, cartesianProductColoring_get_left]
      exact congrArg (Fin.castAdd d₂) (h₁.get_comm v₁ u₁ huv1)
    have hcol2 : φ.get _ _ hl2 = φ.get _ _ hl4 := by
      simp only [φ, cartesianProductColoring_get_right]
      exact congrArg (Fin.natAdd d₁) (h₂.get_comm w₂ u₂ hw₂_adj)
    have hcol_ne : φ.get _ _ hl1 ≠ φ.get _ _ hl2 := by
      simp only [φ, cartesianProductColoring_get_left, cartesianProductColoring_get_right]
      exact castAdd_ne_natAdd _ _
    rw [mem_twoColoredFourCyclesContaining_iff, isTwoColoredFourCycle_iff]
    exact ⟨⟨(u₁, u₂), (v₁, u₂), (v₁, w₂), (u₁, w₂),
      by simp [huv1.ne], by simp [hw₂_adj.ne], by simp [hw₂_adj.ne],
      by simp [hw₂_adj.ne], by simp [hw₂_adj.ne], by simp [huv1.ne'],
      hl1, hl2, hl3, hl4, rfl, hcol1, hcol2, hcol_ne⟩, by simp [cross₁, e₀]⟩
  have hinj_cross₁ : Function.Injective cross₁ := by
    rintro ⟨w₂, hw₂⟩ ⟨w₂', hw₂'⟩ heq
    have hw_mem : s((v₁, w₂), (u₁, w₂)) ∈ cross₁ ⟨w₂', hw₂'⟩ := by
      rw [← heq]; simp [cross₁]
    rcases hw_mem with h | h | h | h
    · have hmem : (v₁, w₂) ∈ s((u₁, u₂), (v₁, u₂)) := h ▸ Sym2.mem_mk_left _ _
      simp only [Sym2.mem_iff, Prod.ext_iff] at hmem
      rcases hmem with ⟨-, hne⟩ | ⟨-, hne⟩ <;> exact False.elim (hw₂.ne' hne)
    · have hmem : (u₁, w₂) ∈ s((v₁, u₂), (v₁, w₂')) := h ▸ Sym2.mem_mk_right _ _
      simp only [Sym2.mem_iff, Prod.ext_iff] at hmem
      rcases hmem with ⟨huv, -⟩ | ⟨huv, -⟩ <;> exact False.elim (huv1.ne huv)
    · have hmem : (v₁, w₂) ∈ s((v₁, w₂'), (u₁, w₂')) := h ▸ Sym2.mem_mk_left _ _
      simp only [Sym2.mem_iff, Prod.ext_iff] at hmem
      rcases hmem with ⟨-, h_eq⟩ | ⟨-, h_eq⟩ <;> exact Subtype.ext h_eq
    · have hmem : (v₁, w₂) ∈ s((u₁, w₂'), (u₁, u₂)) := h ▸ Sym2.mem_mk_left _ _
      simp only [Sym2.mem_iff, Prod.ext_iff] at hmem
      rcases hmem with ⟨huv, -⟩ | ⟨huv, -⟩ <;> exact False.elim (huv1.ne' huv)
  have hdisj₁ : Disjoint (Set.range lift₁) (Set.range cross₁) := by
    rw [Set.disjoint_left]
    rintro _ ⟨C, rfl⟩ ⟨⟨w₂, hw₂⟩, heq⟩
    have hw_mem : s((v₁, w₂), (u₁, w₂)) ∈ lift₁ C := by rw [← heq]; simp [cross₁]
    rcases hw_mem with ⟨p, _, hp⟩
    induction p using Sym2.ind with
    | _ a b =>
      simp only [Sym2.map_mk, Sym2.eq_iff, Prod.ext_iff] at hp
      rcases hp with ⟨⟨-, hu⟩, -⟩ | ⟨⟨-, hu⟩, -⟩ <;> exact hw₂.ne hu
  have hsub_union : Set.range lift₁ ∪ Set.range cross₁ ⊆
      twoColoredFourCyclesContaining G φ e₀ := by
    rintro C (⟨C₁, rfl⟩ | ⟨w, rfl⟩)
    · exact hmem₁ C₁
    · exact hmem_cross₁ w
  have hcard_union := Set.ncard_le_ncard hsub_union hfin_G
  rw [Set.ncard_union_eq hdisj₁ (Set.finite_range lift₁) (Set.finite_range cross₁)] at hcard_union
  have hcard_lift : (Set.range lift₁).ncard =
      (twoColoredFourCyclesContaining G₁ h₁ e₁).ncard := by
    rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hinj₁, Nat.card_coe_set_eq]
  have hcard_cross : (Set.range cross₁).ncard = d₂ := by
    rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hinj_cross₁,
      Nat.card_eq_fintype_card, G₂.card_neighborSet_eq_degree u₂, hh₂.1 u₂]
  rw [hcard_lift, hcard_cross] at hcard_union
  have hs₁_le := hh₁.2.2.2 e₁
  change d₂ + s₁ ≤ (twoColoredFourCyclesContaining G φ e₀).ncard + 1
  omega

/-- `cartesianProductColoring h₁ h₂` is a $(d_1 + d_2, \min(d_1 + s_2, d_2 + s_1))$-standard
coloring of $G_1 \square G_2$. -/
theorem cartesianProduct_isStandardColoring {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [G₁.LocallyFinite] [G₂.LocallyFinite]
    {d₁ s₁ d₂ s₂ : ℕ} {h₁ : G₁.EdgeLabeling (Fin d₁)} {h₂ : G₂.EdgeLabeling (Fin d₂)}
    (hh₁ : IsStandardColoring G₁ d₁ s₁ h₁) (hh₂ : IsStandardColoring G₂ d₂ s₂ h₂) :
    IsStandardColoring (G₁ □ G₂) (d₁ + d₂) (min (d₁ + s₂) (d₂ + s₁))
      (cartesianProductColoring h₁ h₂) := by
  have hs₁_deg : s₁ ≤ d₁ := hh₁.le_degree
  have hs₂_deg : s₂ ≤ d₂ := hh₂.le_degree
  have hprop : (G₁ □ G₂).IsProperEdgeColoring (cartesianProductColoring h₁ h₂) :=
    isProperEdgeColoring_cartesianProductColoring
      (isStandardColoring_iff.mp hh₁).2.2.1 (isStandardColoring_iff.mp hh₂).2.2.1
  have hreg : (G₁ □ G₂).IsRegularOfDegree (d₁ + d₂) := fun x ↦ by
    rw [SimpleGraph.degree_boxProd, (isStandardColoring_iff.mp hh₁).1 x.1,
      (isStandardColoring_iff.mp hh₂).1 x.2]
  rw [isStandardColoring_iff]
  refine ⟨hreg, by omega, hprop, fun e ↦ ?_⟩
  obtain ⟨e_val, he_mem⟩ := e
  induction e_val using Sym2.ind with
  | _ x y =>
    have hxy : (G₁ □ G₂).Adj x y := (mem_edgeSet _).mp he_mem
    rcases x with ⟨u₁, u₂⟩
    rcases y with ⟨v₁, v₂⟩
    rcases boxProd_adj.mp hxy with ⟨huv1, h_eq⟩ | ⟨huv2, h_eq⟩
    · dsimp only at huv1 h_eq
      subst h_eq
      have hle := cartesianProduct_ncard_left hh₁ hh₂ hprop u₂ huv1
      exact le_trans (min_le_right _ _) hle
    · dsimp only at huv2 h_eq
      subst h_eq
      have hprop₂₁ : (G₂ □ G₁).IsProperEdgeColoring (cartesianProductColoring h₂ h₁) :=
        isProperEdgeColoring_cartesianProductColoring
          (isStandardColoring_iff.mp hh₂).2.2.1 (isStandardColoring_iff.mp hh₁).2.2.1
      have hleft := cartesianProduct_ncard_left hh₂ hh₁ hprop₂₁ u₁ huv2
      let fSwap : Fin (d₂ + d₁) ≃ Fin (d₁ + d₂) :=
        (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin d₂) (Fin d₁))).trans finSumFinEquiv
      have hcol_iso : ∀ {a b : V₂ × V₁} (hab : (G₂ □ G₁).Adj a b),
          (cartesianProductColoring h₁ h₂).get
              ((boxProdComm G₂ G₁) a) ((boxProdComm G₂ G₁) b)
              ((boxProdComm G₂ G₁).map_adj_iff.mpr hab) =
            fSwap ((cartesianProductColoring h₂ h₁).get a b hab) := by
        rintro ⟨a₂, a₁⟩ ⟨b₂, b₁⟩ hab
        rcases boxProd_adj.mp hab with ⟨h2, heq1⟩ | ⟨h1, heq2⟩
        · dsimp only at h2 heq1
          subst heq1
          have hadj' : (G₁ □ G₂).Adj (a₁, a₂) (a₁, b₂) := boxProd_adj_right.mpr h2
          have hlhs : (cartesianProductColoring h₁ h₂).get
              ((boxProdComm G₂ G₁) (a₂, a₁)) ((boxProdComm G₂ G₁) (b₂, a₁))
              ((boxProdComm G₂ G₁).map_adj_iff.mpr hab) =
              (cartesianProductColoring h₁ h₂).get (a₁, a₂) (a₁, b₂) hadj' := rfl
          rw [hlhs, cartesianProductColoring_get_right, cartesianProductColoring_get_left]
          simp [fSwap]
        · dsimp only at h1 heq2
          subst heq2
          have hadj' : (G₁ □ G₂).Adj (a₁, a₂) (b₁, a₂) := boxProd_adj_left.mpr h1
          have hlhs : (cartesianProductColoring h₁ h₂).get
              ((boxProdComm G₂ G₁) (a₂, a₁)) ((boxProdComm G₂ G₁) (a₂, b₁))
              ((boxProdComm G₂ G₁).map_adj_iff.mpr hab) =
              (cartesianProductColoring h₁ h₂).get (a₁, a₂) (b₁, a₂) hadj' := rfl
          rw [hlhs, cartesianProductColoring_get_left, cartesianProductColoring_get_right]
          simp [fSwap]
      have hiso := ncard_twoColoredFourCyclesContaining_le_of_iso hprop
        (boxProdComm G₂ G₁) fSwap.injective hcol_iso ((boxProd_adj_left (b := u₁)).mpr huv2)
      change min (d₁ + s₂) (d₂ + s₁) ≤
        (twoColoredFourCyclesContaining (G₁ □ G₂) (cartesianProductColoring h₁ h₂)
          ⟨s((u₁, u₂), (u₁, v₂)), hxy⟩).ncard + 1
      have hmin : min (d₁ + s₂) (d₂ + s₁) ≤ d₁ + s₂ := min_le_left _ _
      exact hmin.trans (hleft.trans (Nat.add_le_add_right hiso 1))

/-- If $G_1$ is $(d_1, s_1)$-edge colorable and $G_2$ is $(d_2, s_2)$-edge colorable, then
$G_1 \square G_2$ is $(d_1 + d_2, \min(d_1 + s_2, d_2 + s_1))$-edge colorable. -/
theorem cartesianProduct_isDSEdgeColorable {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [G₁.LocallyFinite] [G₂.LocallyFinite]
    {d₁ s₁ d₂ s₂ : ℕ}
    (h₁ : IsDSEdgeColorable G₁ d₁ s₁) (h₂ : IsDSEdgeColorable G₂ d₂ s₂) :
    IsDSEdgeColorable (G₁ □ G₂) (d₁ + d₂) (min (d₁ + s₂) (d₂ + s₁)) := by
  rw [isDSEdgeColorable_iff] at h₁ h₂
  obtain ⟨φ₁, hφ₁⟩ := h₁
  obtain ⟨φ₂, hφ₂⟩ := h₂
  exact (cartesianProduct_isStandardColoring hφ₁ hφ₂).isDSEdgeColorable

/-- Lemma 3.2: if $G_1$ is $(d_1, s_1)$-edge colorable and $G_2$ is
$(d_2, s_2)$-edge colorable, then $G_1 \square G_2$ is
$(d_1 + d_2, \min(d_1 + s_2, d_2 + s_1))$-edge colorable. -/
theorem Cartesianproduct {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [G₁.LocallyFinite] [G₂.LocallyFinite]
    {d₁ s₁ d₂ s₂ : ℕ}
    (h₁ : IsDSEdgeColorable G₁ d₁ s₁) (h₂ : IsDSEdgeColorable G₂ d₂ s₂) :
    IsDSEdgeColorable (G₁ □ G₂) (d₁ + d₂) (min (d₁ + s₂) (d₂ + s₁)) :=
  cartesianProduct_isDSEdgeColorable h₁ h₂

end CartesianProduct

end Papers.arxiv_1904_07728
