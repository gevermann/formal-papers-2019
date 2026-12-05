module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Rosenthal, "Beating Treewidth for
   Average-Case Subgraph Isomorphism", lipics-ipec-2019-24, DOI:
   https://doi.org/10.4230/LIPIcs.IPEC.2019.24. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Papers.lipics_ipec_2019_24.Defs
public import Papers.lipics_ipec_2019_24.Embedding
public import Papers.lipics_ipec_2019_24.HammingLower
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.Product
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5: Alon–Marx Embeddability of Hamming Graphs $\mathrm{emb}(K_q^d) = \Theta(q^d / d)$

This module formalizes the tight embeddability bound `emb(K_q^d) = Θ(q^d / d)` cited in Section 1
and Section 5 of Rosenthal (IPEC 2019), completely unconditionally under standard Lean axioms:

1. **Minor-embedding from low-congestion connected branch sets (`isMinor_blowup_of_congestion`)**:
   if every vertex `u` of `H` is assigned a nonempty connected branch set `B u ⊆ V(G)` such that
   adjacent vertices have touching branch sets and every `x ∈ V(G)` belongs to at most `p` branch
   sets, then `H` is a minor of `blowup G p`.
2. **Half-edge degree-3 splitting (`exists_maxDegree_three_minor`)**:
   every finite graph `H` with `m` edges and no isolated vertices is a minor of a graph `H'` on
   `2 m` vertices with at most `3 m` edges and maximum degree at most `3`.
3. **Valiant randomized bit-fixing routing on `K_q^d`** (`emb_uniformHammingGraph_ge`):
   placing the `2 m` vertices of `H'` balancedly on `K_q^d` and routing each of its `≤ 3 m` edges
   through an independent uniformly random midpoint `z_e ∈ V(K_q^d)` via two bit-fixing paths gives
   expected vertex congestion `≤ 6 (d + 1) ⌈2 m / q^d⌉`. Applying the multiplicative Chernoff bound
   `Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one` with `δ = 1` and union-bounding over
   all `q^d` vertices of `K_q^d` proves `(1 / 144) · q^d / d ≤ emb(K_q^d)` for all `d ≥ 1, q ≥ 2`.
4. **Tight asymptotic characterization (`emb_uniformHammingGraph_theta`)**:
   combining `emb_uniformHammingGraph_ge` with Theorem 1.5 (`emb_le_const_mul_max_kappa`) and
   Theorem 1.4 (`kappa_uniformHammingGraph_le`) gives `emb(K_q^d) = Θ(q^d / d)`.
-/

open SimpleGraph
open scoped BigOperators

namespace Papers.lipics_ipec_2019_24

public section

section ValiantRouting

/-- **Congestion-to-blowup-minor lemma**: if `H` admits nonempty connected branch sets
`B : W → Finset V` in `G` such that adjacent vertices of `H` have intersecting or adjacent branch
sets and every `x : V` lies in at most `p` branch sets, then `H` is a minor of `blowup G p`. -/
theorem isMinor_blowup_of_congestion {W V : Type*} [Fintype W] [Finite V] [DecidableEq V]
    {H : SimpleGraph W} {G : SimpleGraph V} {p : ℕ} (B : W → Finset V)
    (hne : ∀ u : W, (B u).Nonempty)
    (hconn : ∀ u : W, (G.induce (B u : Set V)).Connected)
    (htouch : ∀ u v : W, H.Adj u v →
      (∃ x ∈ B u, x ∈ B v) ∨ (∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y))
    (hcong : ∀ x : V, (Finset.univ.filter fun u : W => x ∈ B u).card ≤ p) :
    H.IsMinor (blowup G p) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  -- For each `x : V`, assign every `u` with `x ∈ B u` a distinct slot in `Fin p`.
  have hslot_ex : ∀ x : V,
      ∃ f : {u : W // x ∈ B u} → Fin p, Function.Injective f := by
    intro x
    have hcard : Fintype.card {u : W // x ∈ B u} ≤ Fintype.card (Fin p) := by
      rw [Fintype.card_fin]
      have h1 : Fintype.card {u : W // x ∈ B u} =
          (Finset.univ.filter fun u : W => x ∈ B u).card := by
        rw [Fintype.card_subtype]
      rw [h1]
      exact hcong x
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
    exact ⟨e, e.injective⟩
  choose slot hslot_inj using hslot_ex
  -- Lifted branch sets `L u := {(x, slot x ⟨u, hx⟩) | x ∈ B u}`.
  let L (u : W) : Set (V × Fin p) :=
    {z | ∃ hx : z.1 ∈ B u, z.2 = slot z.1 ⟨u, hx⟩}
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · intro u
    obtain ⟨x, hx⟩ := hne u
    exact ⟨(x, slot x ⟨u, hx⟩), hx, rfl⟩
  · intro u
    rw [SimpleGraph.connected_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, ix⟩, hx, hix⟩ ⟨⟨y, iy⟩, hy, hiy⟩
      obtain ⟨walk⟩ := (hconn u).preconnected ⟨x, hx⟩ ⟨y, hy⟩
      have hlift : ∀ {a b : (B u : Set V)}, (G.induce (B u : Set V)).Walk a b →
          ((blowup G p).induce (L u)).Reachable
            ⟨(a.1, slot a.1 ⟨u, a.2⟩), a.2, rfl⟩
            ⟨(b.1, slot b.1 ⟨u, b.2⟩), b.2, rfl⟩ := by
        intro a b q
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons c d e hcd q' ih =>
          have hadj : ((blowup G p).induce (L u)).Adj
              ⟨(c.1, slot c.1 ⟨u, c.2⟩), c.2, rfl⟩
              ⟨(d.1, slot d.1 ⟨u, d.2⟩), d.2, rfl⟩ := by
            change (blowup G p).Adj _ _
            rw [blowup_adj]
            exact ⟨fun h => hcd.ne (Subtype.ext (Prod.mk.inj h).1), Or.inr hcd⟩
          exact hadj.reachable.trans ih
      have h1 : (⟨(x, ix), hx, hix⟩ : (L u : Set _)) =
          ⟨(x, slot x ⟨u, hx⟩), hx, rfl⟩ := Subtype.ext (Prod.ext rfl hix)
      have h2 : (⟨(y, iy), hy, hiy⟩ : (L u : Set _)) =
          ⟨(y, slot y ⟨u, hy⟩), hy, rfl⟩ := Subtype.ext (Prod.ext rfl hiy)
      rw [h1, h2]
      exact hlift walk
    · obtain ⟨x, hx⟩ := hne u
      exact ⟨⟨(x, slot x ⟨u, hx⟩), hx, rfl⟩⟩
  · intro u v hne_uv
    rw [Set.disjoint_left]
    rintro ⟨x, i⟩ ⟨hxu, hiu⟩ ⟨hxv, hiv⟩
    have hEq : slot x ⟨u, hxu⟩ = slot x ⟨v, hxv⟩ := hiu.symm.trans hiv
    have hsub := hslot_inj x hEq
    exact hne_uv (congrArg Subtype.val hsub)
  · intro u v huv
    rcases htouch u v huv with ⟨x, hxu, hxv⟩ | ⟨x, hxu, y, hyv, hxy⟩
    · refine ⟨(x, slot x ⟨u, hxu⟩), ⟨hxu, rfl⟩, (x, slot x ⟨v, hxv⟩), ⟨hxv, rfl⟩, ?_⟩
      rw [blowup_adj]
      refine ⟨fun h => huv.ne ?_, Or.inl rfl⟩
      have h2 := (Prod.mk.inj h).2
      exact congrArg Subtype.val (hslot_inj x h2)
    · refine ⟨(x, slot x ⟨u, hxu⟩), ⟨hxu, rfl⟩, (y, slot y ⟨v, hyv⟩), ⟨hyv, rfl⟩, ?_⟩
      rw [blowup_adj]
      exact ⟨fun h => hxy.ne (Prod.mk.inj h).1, Or.inr hxy⟩

/-- Bit-fixing path vertex at step `t` (`0 ≤ t ≤ d`) from `a` to `b` in `K_q^d`:
agrees with `b` on coordinates `< t` and with `a` on coordinates `≥ t`. -/
@[expose] def bitFixStep {d q : ℕ} (a b : Fin d → Fin q) (t : Fin (d + 1)) : Fin d → Fin q :=
  fun j => if j.val < t.val then b j else a j

lemma bitFixStep_zero {d q : ℕ} (a b : Fin d → Fin q) :
    bitFixStep a b ⟨0, Nat.zero_lt_succ d⟩ = a := by
  ext j; simp [bitFixStep]

lemma bitFixStep_last {d q : ℕ} (a b : Fin d → Fin q) :
    bitFixStep a b ⟨d, Nat.lt_succ_self d⟩ = b := by
  ext j; simp [bitFixStep, j.isLt]

lemma bitFixStep_adj_or_eq {d q : ℕ} (a b : Fin d → Fin q) (t : Fin d) :
    bitFixStep a b ⟨t.val, by omega⟩ = bitFixStep a b ⟨t.val + 1, by omega⟩ ∨
      (uniformHammingGraph d q).Adj
        (bitFixStep a b ⟨t.val, by omega⟩) (bitFixStep a b ⟨t.val + 1, by omega⟩) := by
  by_cases h : a t = b t
  · left
    ext j
    simp only [bitFixStep]
    by_cases hlt : j.val < t.val
    · have hlt' : j.val < t.val + 1 := by omega
      simp [hlt, hlt']
    · by_cases heq : j.val = t.val
      · have hjt : j = t := Fin.ext heq
        subst hjt
        simp [h]
      · have hnot : ¬ j.val < t.val + 1 := by omega
        simp [hlt, hnot]
  · right
    refine ⟨t, ?_, fun j hj => ?_⟩
    · simp [bitFixStep, h]
    · have hne : j.val ≠ t.val := fun heq => hj (Fin.ext heq)
      simp only [bitFixStep]
      by_cases hlt : j.val < t.val
      · have hlt' : j.val < t.val + 1 := by omega
        simp [hlt, hlt']
      · have hnot : ¬ j.val < t.val + 1 := by omega
        simp [hlt, hnot]

/-- The set of vertices visited by the bit-fixing path from `a` to `b` in `K_q^d`. -/
@[expose] def bitFixPathSet {d q : ℕ} (a b : Fin d → Fin q) : Finset (Fin d → Fin q) :=
  Finset.univ.image (bitFixStep a b)

lemma start_mem_bitFixPathSet {d q : ℕ} (a b : Fin d → Fin q) :
    a ∈ bitFixPathSet a b :=
  Finset.mem_image.mpr ⟨⟨0, Nat.zero_lt_succ d⟩, Finset.mem_univ _, bitFixStep_zero a b⟩

lemma end_mem_bitFixPathSet {d q : ℕ} (a b : Fin d → Fin q) :
    b ∈ bitFixPathSet a b :=
  Finset.mem_image.mpr ⟨⟨d, Nat.lt_succ_self d⟩, Finset.mem_univ _, bitFixStep_last a b⟩

lemma reachable_start_bitFixPathSet {d q : ℕ} (a b : Fin d → Fin q)
    {S : Finset (Fin d → Fin q)} (hsub : bitFixPathSet a b ⊆ S)
    (t : Fin (d + 1)) :
    ((uniformHammingGraph d q).induce (S : Set _)).Reachable
      ⟨a, hsub (start_mem_bitFixPathSet a b)⟩
      ⟨bitFixStep a b t, hsub (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)⟩ := by
  rcases t with ⟨k, hk⟩
  induction k with
  | zero =>
    have hEq : (⟨a, hsub (start_mem_bitFixPathSet a b)⟩ : (S : Set _)) =
        ⟨bitFixStep a b ⟨0, hk⟩, hsub (Finset.mem_image.mpr ⟨⟨0, hk⟩, Finset.mem_univ _, rfl⟩)⟩ :=
      Subtype.ext (bitFixStep_zero a b).symm
    rw [hEq]
  | succ k ih =>
    have hprev := ih (by omega)
    rcases bitFixStep_adj_or_eq a b ⟨k, by omega⟩ with hEq | hadj
    · have hsubEq : (⟨bitFixStep a b ⟨k, by omega⟩,
          hsub (Finset.mem_image.mpr ⟨⟨k, by omega⟩, Finset.mem_univ _, rfl⟩)⟩ : (S : Set _)) =
          ⟨bitFixStep a b ⟨k + 1, hk⟩,
          hsub (Finset.mem_image.mpr ⟨⟨k + 1, hk⟩, Finset.mem_univ _, rfl⟩)⟩ := Subtype.ext hEq
      rwa [hsubEq] at hprev
    · exact hprev.trans (SimpleGraph.Adj.reachable hadj)

/-- **Half-edge degree-3 splitting**: every finite graph `H` on `Fin n` with `m` edges and no
isolated vertices is a minor of a graph `H'` on `Fin (2 * m)` with at most `3 * m` edges and
maximum degree at most `3`. -/
private theorem exists_maxDegree_three_minor {n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (hdeg : ∀ v : Fin n, 1 ≤ H.degree v) :
    ∃ (H' : SimpleGraph (Fin (2 * H.edgeFinset.card))) (_ : DecidableRel H'.Adj),
      H.IsMinor H' ∧
      (∀ w : Fin (2 * H.edgeFinset.card),
        (Finset.univ.filter fun w' => H'.Adj w w').card ≤ 3) ∧
      H'.edgeFinset.card ≤ 3 * H.edgeFinset.card := by
  classical
  -- Vertices of `H'` are darts `(u, v)` with `H.Adj u v` (there are `∑ u, H.degree u = 2 m`).
  let Dart := {p : Fin n × Fin n // H.Adj p.1 p.2}
  have hcard_dart : Fintype.card Dart = 2 * H.edgeFinset.card := by
    have h1 : Fintype.card Dart = ∑ u : Fin n, H.degree u := by
      have heq : Fintype.card Dart = Fintype.card (Σ u : Fin n, H.neighborFinset u) := by
        refine Fintype.card_congr
          { toFun := fun ⟨⟨u, v⟩, h⟩ => ⟨u, ⟨v, (SimpleGraph.mem_neighborFinset H u v).mpr h⟩⟩
            invFun := fun ⟨u, ⟨v, h⟩⟩ => ⟨(u, v), (SimpleGraph.mem_neighborFinset H u v).mp h⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [heq, Fintype.card_sigma]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree]
    rw [h1, H.sum_degrees_eq_twice_card_edges]
  let eDart : Dart ≃ Fin (2 * H.edgeFinset.card) :=
    Fintype.equivOfCardEq (by rw [hcard_dart, Fintype.card_fin])
  -- For each `u : Fin n`, enumerate its `H.degree u` neighbors via `Fin (H.degree u)`.
  let nbrEquiv (u : Fin n) : H.neighborFinset u ≃ Fin (H.degree u) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree, Fintype.card_fin])
  let idxOf (d : Dart) : Fin (H.degree d.1.1) :=
    nbrEquiv d.1.1 ⟨d.1.2, (SimpleGraph.mem_neighborFinset H _ _).mpr d.2⟩
  -- Define `HDart`: connect `(u, v)` to `(v, u)` (matching edge) and connect consecutive
  -- neighbors `(u, v_k) ~ (u, v_{k+1})` in a path around each `u`!
  let HDart : SimpleGraph Dart :=
    { Adj := fun d₁ d₂ =>
        (d₁.1.1 = d₂.1.2 ∧ d₁.1.2 = d₂.1.1) ∨
        (∃ hu : d₁.1.1 = d₂.1.1,
          (idxOf d₁).val + 1 = (idxOf d₂).val ∨ (idxOf d₂).val + 1 = (idxOf d₁).val)
      symm := ⟨by
        intro d₁ d₂ h
        rcases h with ⟨h1, h2⟩ | ⟨hu, h1 | h2⟩
        · exact Or.inl ⟨h2.symm, h1.symm⟩
        · exact Or.inr ⟨hu.symm, Or.inr h1⟩
        · exact Or.inr ⟨hu.symm, Or.inl h2⟩⟩
      loopless := ⟨by
        intro d h
        rcases h with ⟨h1, _⟩ | ⟨_, h1 | h2⟩
        · exact d.2.ne h1
        · omega
        · omega⟩ }
  -- Transport `HDart` along `eDart` to `Fin (2 * H.edgeFinset.card)`.
  let H' : SimpleGraph (Fin (2 * H.edgeFinset.card)) := HDart.map eDart.toEmbedding
  have hH'_adj : ∀ a b : Fin (2 * H.edgeFinset.card),
      H'.Adj a b ↔ HDart.Adj (eDart.symm a) (eDart.symm b) := by
    intro a b
    dsimp only [H']
    rw [SimpleGraph.map_adj]
    constructor
    · rintro ⟨x, y, hxy, hx, hy⟩
      have hx' : x = eDart.symm a := by rw [← hx]; exact (eDart.symm_apply_apply x).symm
      have hy' : y = eDart.symm b := by rw [← hy]; exact (eDart.symm_apply_apply y).symm
      rwa [← hx', ← hy']
    · intro h
      exact ⟨eDart.symm a, eDart.symm b, h, eDart.apply_symm_apply a, eDart.apply_symm_apply b⟩
  -- Every dart has degree ≤ 3 in `HDart` (1 opposite dart + at most 2 path neighbors at same `u`).
  have hdeg_dart : ∀ d : Dart,
      (Finset.univ.filter fun d' : Dart => HDart.Adj d d').card ≤ 3 := by
    intro d
    let opp : Dart := ⟨(d.1.2, d.1.1), d.2.symm⟩
    let prevSet : Finset Dart :=
      if h : 0 < (idxOf d).val then
        let v' := (nbrEquiv d.1.1).symm ⟨(idxOf d).val - 1, by omega⟩
        {⟨(d.1.1, v'.1), (SimpleGraph.mem_neighborFinset H _ _).mp v'.2⟩}
      else ∅
    let nextSet : Finset Dart :=
      if h : (idxOf d).val + 1 < H.degree d.1.1 then
        let v' := (nbrEquiv d.1.1).symm ⟨(idxOf d).val + 1, h⟩
        {⟨(d.1.1, v'.1), (SimpleGraph.mem_neighborFinset H _ _).mp v'.2⟩}
      else ∅
    have hsub : Finset.univ.filter (fun d' : Dart => HDart.Adj d d') ⊆
        {opp} ∪ (prevSet ∪ nextSet) := by
      intro d' hd'
      obtain ⟨_, hadj⟩ := Finset.mem_filter.mp hd'
      rcases hadj with ⟨h1, h2⟩ | ⟨hu, hstep | hstep⟩
      · refine Finset.mem_union_left _ (Finset.mem_singleton.mpr ?_)
        exact Subtype.ext (Prod.ext h2.symm h1.symm)
      · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
        have hlt : (idxOf d).val + 1 < H.degree d.1.1 := by
          have hlt' : (idxOf d').val < H.degree d'.1.1 := (idxOf d').isLt
          have hdeg_eq : H.degree d'.1.1 = H.degree d.1.1 := congrArg (fun v => H.degree v) hu.symm
          omega
        simp only [nextSet, hlt, ↓reduceDIte, Finset.mem_singleton]
        have hidx_eq : (nbrEquiv d.1.1) ⟨d'.1.2, (SimpleGraph.mem_neighborFinset H _ _).mpr
            (hu ▸ d'.2)⟩ = ⟨(idxOf d).val + 1, hlt⟩ := by
          apply Fin.ext
          have h1 : (idxOf d').val = (nbrEquiv d.1.1 ⟨d'.1.2,
              (SimpleGraph.mem_neighborFinset H _ _).mpr (hu ▸ d'.2)⟩).val := by
            rcases d' with ⟨⟨u', v'⟩, hd'2⟩
            dsimp only at hu
            subst hu
            rfl
          change (nbrEquiv d.1.1 ⟨d'.1.2, _⟩).val = (idxOf d).val + 1
          omega
        have hv_eq : d'.1.2 = ((nbrEquiv d.1.1).symm ⟨(idxOf d).val + 1, hlt⟩).1 := by
          have := congrArg (fun x => ((nbrEquiv d.1.1).symm x).1) hidx_eq
          simpa using this
        exact Subtype.ext (Prod.ext hu.symm hv_eq)
      · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
        have hpos : 0 < (idxOf d).val := by omega
        simp only [prevSet, hpos, ↓reduceDIte, Finset.mem_singleton]
        have hidx_eq : (nbrEquiv d.1.1) ⟨d'.1.2, (SimpleGraph.mem_neighborFinset H _ _).mpr
            (hu ▸ d'.2)⟩ = ⟨(idxOf d).val - 1, by omega⟩ := by
          apply Fin.ext
          have h1 : (idxOf d').val = (nbrEquiv d.1.1 ⟨d'.1.2,
              (SimpleGraph.mem_neighborFinset H _ _).mpr (hu ▸ d'.2)⟩).val := by
            rcases d' with ⟨⟨u', v'⟩, hd'2⟩
            dsimp only at hu
            subst hu
            rfl
          change (nbrEquiv d.1.1 ⟨d'.1.2, _⟩).val = (idxOf d).val - 1
          omega
        have hv_eq : d'.1.2 = ((nbrEquiv d.1.1).symm ⟨(idxOf d).val - 1, by omega⟩).1 := by
          have := congrArg (fun x => ((nbrEquiv d.1.1).symm x).1) hidx_eq
          simpa using this
        exact Subtype.ext (Prod.ext hu.symm hv_eq)
    have hprev_card : prevSet.card ≤ 1 := by dsimp only [prevSet]; split_ifs <;> simp
    have hnext_card : nextSet.card ≤ 1 := by dsimp only [nextSet]; split_ifs <;> simp
    calc (Finset.univ.filter fun d' : Dart => HDart.Adj d d').card
        ≤ ({opp} ∪ (prevSet ∪ nextSet)).card := Finset.card_le_card hsub
      _ ≤ ({opp} : Finset Dart).card + (prevSet ∪ nextSet).card := Finset.card_union_le _ _
      _ ≤ 1 + (prevSet.card + nextSet.card) := by
          rw [Finset.card_singleton]; exact Nat.add_le_add_left (Finset.card_union_le _ _) 1
      _ ≤ 3 := by omega
  have hdeg_H' : ∀ w : Fin (2 * H.edgeFinset.card),
      (Finset.univ.filter fun w' => H'.Adj w w').card ≤ 3 := by
    intro w
    have hbij : (Finset.univ.filter fun w' => H'.Adj w w').card =
        (Finset.univ.filter fun d' : Dart => HDart.Adj (eDart.symm w) d').card := by
      refine Finset.card_bij (fun w' _ => eDart.symm w') ?_ ?_ ?_
      · intro w' hw'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hH'_adj w w').mp (Finset.mem_filter.mp hw').2⟩
      · intro a _ b _ h; exact eDart.symm.injective h
      · intro d' hd'
        refine ⟨eDart d', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eDart.symm_apply_apply d'⟩
        rw [hH'_adj, eDart.symm_apply_apply]
        exact (Finset.mem_filter.mp hd').2
    rw [hbij]
    exact hdeg_dart (eDart.symm w)
  -- `H` is a minor of `H'` via the branch sets `B u = {eDart (u, v) | H.Adj u v}`.
  have hminor : H.IsMinor H' := by
    let B (u : Fin n) : Set (Fin (2 * H.edgeFinset.card)) :=
      {w | (eDart.symm w).1.1 = u}
    refine ⟨B, ?_, ?_, ?_, ?_⟩
    · intro u
      have hne : (H.neighborFinset u).Nonempty :=
        Finset.card_pos.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg u)
      obtain ⟨v, hv⟩ := hne
      let d : Dart := ⟨(u, v), (SimpleGraph.mem_neighborFinset H u v).mp hv⟩
      exact ⟨eDart d, by simp [B, d]⟩
    · intro u
      rw [SimpleGraph.connected_iff]
      have hne : (H.neighborFinset u).Nonempty :=
        Finset.card_pos.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg u)
      obtain ⟨v₀, hv₀⟩ := hne
      let d₀ : Dart := ⟨(u, v₀), (SimpleGraph.mem_neighborFinset H u v₀).mp hv₀⟩
      refine ⟨?_, ⟨⟨eDart d₀, by simp [B, d₀]⟩⟩⟩
      -- Every vertex in `B u` is reachable from the `0`-th neighbor of `u` along the path!
      let wOf (k : Fin (H.degree u)) : B u :=
        let v := (nbrEquiv u).symm k
        let d : Dart := ⟨(u, v.1), (SimpleGraph.mem_neighborFinset H u v.1).mp v.2⟩
        ⟨eDart d, by simp [B, d]⟩
      have hreach_zero : ∀ k : Fin (H.degree u),
          (H'.induce (B u)).Reachable (wOf ⟨0, hdeg u⟩) (wOf k) := by
        rintro ⟨k, hk⟩
        induction k with
        | zero => exact SimpleGraph.Reachable.refl _
        | succ k ih =>
          have hprev := ih (by omega)
          have hadj : (H'.induce (B u)).Adj (wOf ⟨k, by omega⟩) (wOf ⟨k + 1, hk⟩) := by
            change H'.Adj (wOf ⟨k, by omega⟩).1 (wOf ⟨k + 1, hk⟩).1
            dsimp only [wOf]
            rw [hH'_adj, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
            refine Or.inr ⟨rfl, Or.inl ?_⟩
            simp [idxOf]
          exact hprev.trans hadj.reachable
      have hEq_wOf : ∀ x : B u, ∃ k : Fin (H.degree u), x = wOf k := by
        rintro ⟨w, hw⟩
        have hx_eq : (eDart.symm w).1.1 = u := hw
        have h1 : ∀ (d : Dart) (hd : d.1.1 = u),
            ∃ k : Fin (H.degree u), d =
              ⟨(u, ((nbrEquiv u).symm k).1),
               (SimpleGraph.mem_neighborFinset H _ _).mp ((nbrEquiv u).symm k).2⟩ := by
          rintro ⟨⟨u', v'⟩, hadj⟩ rfl
          refine ⟨nbrEquiv u' ⟨v', (SimpleGraph.mem_neighborFinset H u' v').mpr hadj⟩, ?_⟩
          apply Subtype.ext
          simp
        obtain ⟨k, hk⟩ := h1 (eDart.symm w) hx_eq
        refine ⟨k, Subtype.ext ?_⟩
        dsimp only [wOf]
        have h2 := congrArg eDart hk
        simpa using h2
      intro x y
      obtain ⟨kx, rfl⟩ := hEq_wOf x
      obtain ⟨ky, rfl⟩ := hEq_wOf y
      exact (hreach_zero kx).symm.trans (hreach_zero ky)
    · intro u v huv
      rw [Set.disjoint_left]
      intro w hwu hwv
      exact huv (hwu.symm.trans hwv)
    · intro u v huv
      let d₁ : Dart := ⟨(u, v), huv⟩
      let d₂ : Dart := ⟨(v, u), huv.symm⟩
      refine ⟨eDart d₁, by simp [B, d₁], eDart d₂, by simp [B, d₂], ?_⟩
      rw [hH'_adj, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact Or.inl ⟨rfl, rfl⟩
  -- Edge count bound from handshaking: `2 |E(H')| = ∑ deg ≤ 3 * 2 m`, so `|E(H')| ≤ 3 m`.
  have hedges_H' : H'.edgeFinset.card ≤ 3 * H.edgeFinset.card := by
    have hhs := H'.sum_degrees_eq_twice_card_edges
    have hsum : ∑ w : Fin (2 * H.edgeFinset.card), H'.degree w ≤ 6 * H.edgeFinset.card := by
      calc ∑ w : Fin (2 * H.edgeFinset.card), H'.degree w
          ≤ ∑ _w : Fin (2 * H.edgeFinset.card), 3 := by
            refine Finset.sum_le_sum fun w _ => ?_
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            have heq : H'.neighborFinset w = Finset.univ.filter (fun w' => H'.Adj w w') := by
              ext w'; simp [SimpleGraph.mem_neighborFinset]
            rw [heq]
            exact hdeg_H' w
        _ = (2 * H.edgeFinset.card) * 3 := by simp
        _ = 6 * H.edgeFinset.card := by ring
    omega
  exact ⟨H', inferInstance, hminor, hdeg_H', hedges_H'⟩

private def valiantBranchSet {d q : ℕ} {W E : Type*} [DecidableEq W] [Fintype E]
    (home : W → (Fin d → Fin q)) (fstE sndE : E → W) (z : E → (Fin d → Fin q)) (w : W) :
    Finset (Fin d → Fin q) :=
  {home w} ∪
  ((Finset.univ.filter fun e : E => fstE e = w).biUnion fun e =>
    bitFixPathSet (home (fstE e)) (z e)) ∪
  ((Finset.univ.filter fun e : E => sndE e = w).biUnion fun e =>
    bitFixPathSet (home (sndE e)) (z e))

private lemma valiantBranchSet_nonempty {d q : ℕ} {W E : Type*} [DecidableEq W] [Fintype E]
    (home : W → (Fin d → Fin q)) (fstE sndE : E → W) (z : E → (Fin d → Fin q)) (w : W) :
    (valiantBranchSet home fstE sndE z w).Nonempty :=
  ⟨home w, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))⟩

private lemma valiantBranchSet_connected {d q : ℕ} {W E : Type*} [DecidableEq W] [Fintype E]
    (home : W → (Fin d → Fin q)) (fstE sndE : E → W) (z : E → (Fin d → Fin q)) (w : W) :
    ((uniformHammingGraph d q).induce (valiantBranchSet home fstE sndE z w : Set _)).Connected := by
  let S : Finset (Fin d → Fin q) := valiantBranchSet home fstE sndE z w
  have hhome_mem : home w ∈ S :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, ⟨⟨home w, hhome_mem⟩⟩⟩
  have hreach_home : ∀ x : (S : Set (Fin d → Fin q)),
      ((uniformHammingGraph d q).induce (S : Set (Fin d → Fin q))).Reachable
        ⟨home w, hhome_mem⟩ x := by
    rintro ⟨x, hx⟩
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · rcases Finset.mem_union.mp hx1 with hx0 | hx1'
      · rw [Finset.mem_singleton] at hx0
        subst hx0
        exact SimpleGraph.Reachable.refl _
      · obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx1'
        have hfw : fstE e = w := (Finset.mem_filter.mp he).2
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hxe
        have hsub : bitFixPathSet (home (fstE e)) (z e) ⊆ S :=
          Finset.Subset.trans
            (Finset.subset_biUnion_of_mem (fun e => bitFixPathSet (home (fstE e)) (z e)) he)
            (Finset.subset_union_right.trans Finset.subset_union_left)
        have hr := reachable_start_bitFixPathSet (home (fstE e)) (z e) hsub t
        have hstart : (⟨home w, hhome_mem⟩ : (S : Set _)) =
            ⟨home (fstE e), hsub (start_mem_bitFixPathSet (home (fstE e)) (z e))⟩ :=
          Subtype.ext (congrArg home hfw.symm)
        rw [hstart]
        exact hr
    · obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx2
      have hsw : sndE e = w := (Finset.mem_filter.mp he).2
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hxe
      have hsub : bitFixPathSet (home (sndE e)) (z e) ⊆ S :=
        Finset.Subset.trans
          (Finset.subset_biUnion_of_mem (fun e => bitFixPathSet (home (sndE e)) (z e)) he)
          Finset.subset_union_right
      have hr := reachable_start_bitFixPathSet (home (sndE e)) (z e) hsub t
      have hstart : (⟨home w, hhome_mem⟩ : (S : Set _)) =
          ⟨home (sndE e), hsub (start_mem_bitFixPathSet (home (sndE e)) (z e))⟩ :=
        Subtype.ext (congrArg home hsw.symm)
      rw [hstart]
      exact hr
  intro x y
  exact (hreach_home x).symm.trans (hreach_home y)

private lemma valiantBranchSet_touch {d q : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (H' : SimpleGraph W) [DecidableRel H'.Adj]
    (home : W → (Fin d → Fin q))
    (fstE sndE : H'.edgeFinset → W)
    (hmkE : ∀ e : H'.edgeFinset, s(fstE e, sndE e) = e.1)
    (z : H'.edgeFinset → (Fin d → Fin q)) (u v : W) (huv : H'.Adj u v) :
    (∃ x ∈ valiantBranchSet home fstE sndE z u, x ∈ valiantBranchSet home fstE sndE z v) ∨
      (∃ x ∈ valiantBranchSet home fstE sndE z u,
        ∃ y ∈ valiantBranchSet home fstE sndE z v, (uniformHammingGraph d q).Adj x y) := by
  left
  let e : H'.edgeFinset := ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr huv⟩
  refine ⟨z e, ?_, ?_⟩
  · have hmem : s(fstE e, sndE e) = s(u, v) := hmkE e
    rw [Sym2.eq_iff] at hmem
    rcases hmem with ⟨h1, _⟩ | ⟨_, h2⟩
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
        end_mem_bitFixPathSet _ _⟩
    · refine Finset.mem_union_right _ ?_
      exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩,
        end_mem_bitFixPathSet _ _⟩
  · have hmem : s(fstE e, sndE e) = s(u, v) := hmkE e
    rw [Sym2.eq_iff] at hmem
    rcases hmem with ⟨_, h2⟩ | ⟨h1, _⟩
    · refine Finset.mem_union_right _ ?_
      exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩,
        end_mem_bitFixPathSet _ _⟩
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
        end_mem_bitFixPathSet _ _⟩

private lemma bitFix_step_count {d q : ℕ} (a x : Fin d → Fin q) (t : Fin (d + 1)) :
    (Finset.univ.filter fun y : Fin d → Fin q => bitFixStep a y t = x).card ≤
      if (∀ j : Fin d, t.val ≤ j.val → a j = x j) then q ^ (d - t.val) else 0 := by
  classical
  by_cases hmatch : ∀ j : Fin d, t.val ≤ j.val → a j = x j
  · rw [ite_eq_left_iff.mpr fun h => (h hmatch).elim]
    let allowed (j : Fin d) : Finset (Fin q) :=
      if j.val < t.val then {x j} else Finset.univ
    have hsub : Finset.univ.filter (fun y : Fin d → Fin q => bitFixStep a y t = x) ⊆
        Fintype.piFinset allowed := by
      intro y hy
      rw [Fintype.mem_piFinset]
      intro j
      dsimp only [allowed]
      split_ifs with hj
      · have h1 := congrFun (Finset.mem_filter.mp hy).2 j
        simp only [bitFixStep, hj, ↓reduceIte] at h1
        exact Finset.mem_singleton.mpr h1
      · exact Finset.mem_univ _
    calc (Finset.univ.filter fun y : Fin d → Fin q => bitFixStep a y t = x).card
        ≤ (Fintype.piFinset allowed).card := Finset.card_le_card hsub
      _ = ∏ j : Fin d, (allowed j).card := Fintype.card_piFinset allowed
      _ = ∏ j : Fin d, if j.val < t.val then 1 else q := by
          refine Finset.prod_congr rfl fun j _ => ?_
          dsimp only [allowed]; split_ifs <;> simp
      _ = q ^ (Finset.univ.filter fun j : Fin d => ¬ j.val < t.val).card := by
          rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
      _ = q ^ (d - t.val) := by
          congr 1
          have h1 : (Finset.univ.filter fun j : Fin d => j.val < t.val).card = t.val := by
            have hbij : (Finset.univ.filter fun j : Fin d => j.val < t.val).card =
                (Finset.range t.val).card := by
              refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
              · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
              · intro j₁ _ j₂ _ h; exact Fin.ext h
              · intro k hk
                have hkt : k < t.val := Finset.mem_range.mp hk
                exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkt⟩, rfl⟩
            rw [hbij, Finset.card_range]
          have h2 := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin d))) (fun j : Fin d => j.val < t.val)
          simp only [Finset.card_univ, Fintype.card_fin] at h2
          omega
  · rw [ite_eq_right_iff.mpr fun h => (hmatch h).elim]
    have hemp : Finset.univ.filter (fun y : Fin d → Fin q => bitFixStep a y t = x) = ∅ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hEq
      apply hmatch
      intro j hj
      have h1 := congrFun hEq j
      have hnot : ¬ j.val < t.val := by omega
      simpa [bitFixStep, hnot] using h1
    rw [hemp, Finset.card_empty]

private lemma bitFix_match_count {d q : ℕ} (x : Fin d → Fin q) (t : Fin (d + 1)) :
    (Finset.univ.filter fun a : Fin d → Fin q => ∀ j : Fin d, t.val ≤ j.val → a j = x j).card
      ≤ q ^ t.val := by
  classical
  let allowed (j : Fin d) : Finset (Fin q) :=
    if t.val ≤ j.val then {x j} else Finset.univ
  have hsub : Finset.univ.filter
        (fun a : Fin d → Fin q => ∀ j : Fin d, t.val ≤ j.val → a j = x j) ⊆
      Fintype.piFinset allowed := by
    intro a ha
    rw [Fintype.mem_piFinset]
    intro j
    dsimp only [allowed]
    split_ifs with hj
    · exact Finset.mem_singleton.mpr ((Finset.mem_filter.mp ha).2 j hj)
    · exact Finset.mem_univ _
  calc (Finset.univ.filter
          fun a : Fin d → Fin q => ∀ j : Fin d, t.val ≤ j.val → a j = x j).card
      ≤ (Fintype.piFinset allowed).card := Finset.card_le_card hsub
    _ = ∏ j : Fin d, (allowed j).card := Fintype.card_piFinset allowed
    _ = ∏ j : Fin d, if t.val ≤ j.val then 1 else q := by
        refine Finset.prod_congr rfl fun j _ => ?_
        dsimp only [allowed]; split_ifs <;> simp
    _ = q ^ (Finset.univ.filter fun j : Fin d => ¬ t.val ≤ j.val).card := by
        rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    _ = q ^ t.val := by
        congr 1
        have hbij : (Finset.univ.filter fun j : Fin d => ¬ t.val ≤ j.val).card =
            (Finset.range t.val).card := by
          refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
          · intro j hj
            have hj' := (Finset.mem_filter.mp hj).2
            exact Finset.mem_range.mpr (by omega)
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro k hk
            have hkt : k < t.val := Finset.mem_range.mp hk
            have hkd : k < d := lt_of_lt_of_le hkt (Nat.le_of_lt_succ t.isLt)
            exact ⟨⟨k, hkd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
        rw [hbij, Finset.card_range]

private noncomputable def valiantScore {d q : ℕ} {W E : Type*}
    (home : W → (Fin d → Fin q)) (fstE sndE : E → W)
    (x : Fin d → Fin q) (e : E) (y : Fin d → Fin q) : ℝ :=
  ((if x ∈ bitFixPathSet (home (fstE e)) y then (1 : ℝ) else 0) +
   (if x ∈ bitFixPathSet (home (sndE e)) y then (1 : ℝ) else 0)) / 2

private lemma valiantScore_mem_Icc {d q : ℕ} {W E : Type*}
    (home : W → (Fin d → Fin q)) (fstE sndE : E → W)
    (x : Fin d → Fin q) (e : E) (y : Fin d → Fin q) :
    valiantScore home fstE sndE x e y ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [valiantScore]
  split_ifs <;> constructor <;> norm_num

private lemma valiant_congestion_le_score {d q Q : ℕ} {W E : Type*}
    [Fintype W] [DecidableEq W] [Fintype E]
    (home : W → (Fin d → Fin q)) (fstE sndE : E → W)
    (hhome_card : ∀ y : Fin d → Fin q, (Finset.univ.filter fun w : W => home w = y).card ≤ Q)
    (z : E → (Fin d → Fin q)) (x : Fin d → Fin q) :
    ((Finset.univ.filter fun w : W => x ∈ valiantBranchSet home fstE sndE z w).card : ℝ) ≤
      (Q : ℝ) + 2 * ∑ e : E, valiantScore home fstE sndE x e (z e) := by
  classical
  let S0 : Finset W := Finset.univ.filter fun w : W => home w = x
  let S1 : Finset E := Finset.univ.filter fun e : E => x ∈ bitFixPathSet (home (fstE e)) (z e)
  let S2 : Finset E := Finset.univ.filter fun e : E => x ∈ bitFixPathSet (home (sndE e)) (z e)
  have hsub : Finset.univ.filter (fun w : W => x ∈ valiantBranchSet home fstE sndE z w) ⊆
      S0 ∪ (S1.image fstE ∪ S2.image sndE) := by
    intro w hw
    have hxB := (Finset.mem_filter.mp hw).2
    dsimp only [valiantBranchSet] at hxB
    rcases Finset.mem_union.mp hxB with hx1 | hx2
    · rcases Finset.mem_union.mp hx1 with hx0 | hx1'
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_singleton.mp hx0).symm⟩)
      · obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx1'
        exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hxe⟩,
            (Finset.mem_filter.mp he).2⟩))
    · obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx2
      exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hxe⟩,
          (Finset.mem_filter.mp he).2⟩))
  have hnat : (Finset.univ.filter fun w : W => x ∈ valiantBranchSet home fstE sndE z w).card ≤
      Q + (S1.card + S2.card) := by
    calc (Finset.univ.filter fun w : W => x ∈ valiantBranchSet home fstE sndE z w).card
        ≤ (S0 ∪ (S1.image fstE ∪ S2.image sndE)).card := Finset.card_le_card hsub
      _ ≤ S0.card + (S1.image fstE ∪ S2.image sndE).card := Finset.card_union_le _ _
      _ ≤ S0.card + ((S1.image fstE).card + (S2.image sndE).card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ Q + (S1.card + S2.card) :=
          Nat.add_le_add (hhome_card x)
            (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  have hsum_eq : 2 * ∑ e : E, valiantScore home fstE sndE x e (z e) =
      (S1.card : ℝ) + (S2.card : ℝ) := by
    rw [Finset.mul_sum]
    have hterm : ∀ e : E,
        2 * valiantScore home fstE sndE x e (z e) =
        (if x ∈ bitFixPathSet (home (fstE e)) (z e) then (1 : ℝ) else 0) +
          (if x ∈ bitFixPathSet (home (sndE e)) (z e) then (1 : ℝ) else 0) :=
      fun _ => by dsimp only [valiantScore]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have h1 : ∑ e : E, (if x ∈ bitFixPathSet (home (fstE e)) (z e) then (1 : ℝ) else 0) =
        (S1.card : ℝ) := by
      rw [Finset.sum_boole]
    have h2 : ∑ e : E, (if x ∈ bitFixPathSet (home (sndE e)) (z e) then (1 : ℝ) else 0) =
        (S2.card : ℝ) := by
      rw [Finset.sum_boole]
    rw [h1, h2]
  rw [hsum_eq]
  exact_mod_cast hnat

private lemma bddAbove_isAdmissibleEmb_uniformHammingGraph (d q : ℕ) (hq : 2 ≤ q) :
    BddAbove {s : ℝ | IsAdmissibleEmb (uniformHammingGraph d q) s} := by
  classical
  let N : ℕ := q ^ d
  have hN_pos : 0 < N := pow_pos (by omega) d
  refine ⟨(N : ℝ), fun s hs => ?_⟩
  by_contra hgt
  push Not at hgt
  have hs' : IsAdmissibleEmb (uniformHammingGraph d q) s := hs
  rw [isAdmissibleEmb_iff] at hs'
  obtain ⟨hs0, M₀, hM₀⟩ := hs'
  let m : ℕ := max M₀ (N + 1)
  have hm_ge : M₀ ≤ m := le_max_left _ _
  have hm_gtN : N < m := Nat.lt_of_succ_le (le_max_right _ _)
  let M : SimpleGraph (Fin (2 * m)) :=
    { Adj := fun i j => i.val / 2 = j.val / 2 ∧ i ≠ j
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.2 rfl⟩ }
  have hM_deg : ∀ i : Fin (2 * m), M.degree i = 1 := by
    intro i
    have hj_lt : (if i.val % 2 = 0 then i.val + 1 else i.val - 1) < 2 * m := by
      have hi : i.val < 2 * m := i.isLt
      split_ifs <;> omega
    let j : Fin (2 * m) := ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, hj_lt⟩
    have hfin : M.neighborFinset i = {j} := by
      ext k
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, M]
      constructor
      · rintro ⟨hd, hne⟩
        apply Fin.ext
        have hkne : k.val ≠ i.val := fun h => hne (Fin.ext h).symm
        dsimp only [j]
        by_cases hmod : i.val % 2 = 0
        · simp only [hmod, ↓reduceIte]; omega
        · simp only [hmod, ↓reduceIte]; omega
      · rintro rfl
        refine ⟨?_, ?_⟩
        · dsimp only [j]
          by_cases hmod : i.val % 2 = 0
          · simp only [hmod, ↓reduceIte]; omega
          · simp only [hmod, ↓reduceIte]; omega
        · intro h
          have hv := congrArg Fin.val h
          dsimp only [j] at hv
          by_cases hmod : i.val % 2 = 0
          · simp only [hmod, ↓reduceIte] at hv; omega
          · simp only [hmod, ↓reduceIte] at hv; omega
    rw [SimpleGraph.degree, hfin, Finset.card_singleton]
  have hM_edges : M.edgeFinset.card = m := by
    have h2 := M.sum_degrees_eq_twice_card_edges
    have hsum : ∑ i : Fin (2 * m), M.degree i = 2 * m := by
      simp [hM_deg]
    omega
  have hmin := hM₀ (2 * m) M (by rw [hM_edges]; exact hm_ge) (fun i => by rw [hM_deg i]; omega)
  rw [hM_edges] at hmin
  have hcard_le : Fintype.card (Fin (2 * m)) ≤
      Fintype.card ((Fin d → Fin q) × Fin (Nat.ceil ((m : ℝ) / s))) := by
    rcases hmin with ⟨B, hBne, _, hBdisj, _⟩
    let pick : Fin (2 * m) → (Fin d → Fin q) × Fin (Nat.ceil ((m : ℝ) / s)) :=
      fun v => (hBne v).choose
    have hinj : Function.Injective pick := fun u v huv => by
      by_contra hne
      have hu : pick u ∈ B u := (hBne u).choose_spec
      have hv : pick v ∈ B v := (hBne v).choose_spec
      rw [← huv] at hv
      exact Set.disjoint_left.mp (hBdisj hne) hu hv
    exact Fintype.card_le_of_injective pick hinj
  simp only [Fintype.card_fin, Fintype.card_prod] at hcard_le
  have hcardN : Fintype.card (Fin d → Fin q) = N := by
    dsimp only [N]; simp [Fintype.card_fin]
  rw [hcardN] at hcard_le
  have hceil_lt : (Nat.ceil ((m : ℝ) / s) : ℝ) < (m : ℝ) / s + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hcardR : (2 * (m : ℝ)) ≤ (N : ℝ) * (Nat.ceil ((m : ℝ) / s) : ℝ) := by
    exact_mod_cast hcard_le
  have h1 : (2 * (m : ℝ)) < (N : ℝ) * ((m : ℝ) / s + 1) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    nlinarith
  have h2 : (N : ℝ) * ((m : ℝ) / s) < (m : ℝ) := by
    rw [mul_div_assoc', div_lt_iff₀ hs0]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith
  have hm_gtNR : (N : ℝ) < (m : ℝ) := by exact_mod_cast hm_gtN
  linarith

/-- **Alon–Marx Lower Bound (`emb(K_q^d) ≥ (1 / 144) · q^d / d`)**:
for every `d ≥ 1` and `q ≥ 2`, `(1 / 144) · q^d / d ≤ emb(K_q^d)`.
Proved unconditionally via degree-3 half-edge splitting, Valiant randomized bit-fixing routing,
and the multiplicative Chernoff bound `Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one`. -/
theorem emb_uniformHammingGraph_ge (d q : ℕ) (hd : 1 ≤ d) (hq : 2 ≤ q) :
    (1 / 144 : ℝ) * (q : ℝ) ^ d / (d : ℝ) ≤ emb (uniformHammingGraph d q) := by
  classical
  let G := uniformHammingGraph d q
  let N : ℕ := q ^ d
  have hN_pos : 0 < N := pow_pos (by omega) d
  have hN_card : Fintype.card (Fin d → Fin q) = N := by simp [N]
  have : Nonempty (Fin d → Fin q) := ⟨fun _ => ⟨0, by omega⟩⟩
  let r : ℝ := (1 / 144 : ℝ) * (q : ℝ) ^ d / (d : ℝ)
  have hr_pos : 0 < r := by
    have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hadm : IsAdmissibleEmb G r := by
    rw [isAdmissibleEmb_iff]
    let M₀ : ℕ := max 1 (N * (Nat.ceil (Real.log (N : ℝ)) + 2))
    refine ⟨hr_pos, M₀, fun n H _ hm hdeg => ?_⟩
    have hm_pos : 1 ≤ H.edgeFinset.card := le_trans (le_max_left _ _) hm
    obtain ⟨H', hdecH', hH_minor_H', hdeg_H', _⟩ := exists_maxDegree_three_minor H hdeg
    let _ : DecidableRel H'.Adj := hdecH'
    let m : ℕ := H.edgeFinset.card
    let p : ℕ := ⌈(m : ℝ) / r⌉₊
    suffices hH'_minor : H'.IsMinor (blowup G p) from hH_minor_H'.trans hH'_minor
    let vEquiv : Fin N ≃ (Fin d → Fin q) :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin, hN_card])
    let home (w : Fin (2 * m)) : Fin d → Fin q :=
      vEquiv ⟨w.val % N, Nat.mod_lt w.val hN_pos⟩
    let Q : ℕ := (2 * m + N - 1) / N
    have hhome_card : ∀ y : Fin d → Fin q,
        (Finset.univ.filter fun w : Fin (2 * m) => home w = y).card ≤ Q := by
      intro y
      let j := vEquiv.symm y
      have hsub : Finset.univ.filter (fun w : Fin (2 * m) => home w = y) ⊆
          (Finset.range Q).image (fun k =>
            if h : k * N + j.val < 2 * m then ⟨k * N + j.val, h⟩
            else ⟨0, by omega⟩) := by
        intro w hw
        have hmod : w.val % N = j.val := by
          have h1 := (Finset.mem_filter.mp hw).2
          have h2 : (⟨w.val % N, Nat.mod_lt w.val hN_pos⟩ : Fin N) = j :=
            vEquiv.injective (by simpa [j, home] using h1)
          exact congrArg Fin.val h2
        have hlt_Q : w.val / N < Q := by
          dsimp only [Q]
          have hwlt : w.val < 2 * m := w.isLt
          have hQ : (2 * m + N - 1) / N * N + (2 * m + N - 1) % N = 2 * m + N - 1 := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod (2 * m + N - 1) N
          have hmodQ : (2 * m + N - 1) % N < N := Nat.mod_lt _ hN_pos
          exact (Nat.div_lt_iff_lt_mul hN_pos).mpr (by omega)
        refine Finset.mem_image.mpr ⟨w.val / N, Finset.mem_range.mpr hlt_Q, ?_⟩
        have heq : (w.val / N) * N + j.val = w.val := by
          rw [← hmod, mul_comm]; exact Nat.div_add_mod w.val N
        have hlt : (w.val / N) * N + j.val < 2 * m := by
          have hlt0 : w.val < 2 * m := w.isLt
          omega
        simp only [hlt, ↓reduceDIte]
        exact Fin.ext heq
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    let E := H'.edgeFinset
    let fstE (e : E) : Fin (2 * m) := (Quot.out e.1).1
    let sndE (e : E) : Fin (2 * m) := (Quot.out e.1).2
    have hmkE : ∀ e : E, s(fstE e, sndE e) = e.1 := fun e => Quot.out_eq e.1
    let B := valiantBranchSet home fstE sndE
    let μ : ℝ := 3 * ((d + 1 : ℕ) : ℝ) * (Q : ℝ)
    let score := valiantScore home fstE sndE
    let unif : PMF (Fin d → Fin q) := PMF.ofFintype (fun _ : Fin d → Fin q => (N : ENNReal)⁻¹) (by
      rw [Finset.sum_const, Finset.card_univ, hN_card, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hN_pos.ne') (ENNReal.natCast_ne_top N))
    have hunif_toReal : ∀ y : Fin d → Fin q, (unif y).toReal = 1 / (N : ℝ) := by
      intro y
      simp only [unif, PMF.ofFintype_apply]
      rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
    have hinc_le : ∀ w : Fin (2 * m),
        (Finset.univ.filter fun e : E => fstE e = w).card +
          (Finset.univ.filter fun e : E => sndE e = w).card ≤ 3 := by
      intro w
      have hdisj : Disjoint (Finset.univ.filter fun e : E => fstE e = w)
          (Finset.univ.filter fun e : E => sndE e = w) := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        have heH' : H'.Adj (fstE e) (sndE e) := by
          have := SimpleGraph.mem_edgeFinset.mp e.2
          rwa [← hmkE e] at this
        exact heH'.ne ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
      rw [← Finset.card_union_of_disjoint hdisj]
      let toNbr (e : E) : Fin (2 * m) := if fstE e = w then sndE e else fstE e
      have hsub : ((Finset.univ.filter fun e : E => fstE e = w) ∪
          (Finset.univ.filter fun e : E => sndE e = w)).image toNbr ⊆
          Finset.univ.filter fun w' => H'.Adj w w' := by
        intro w' hw'
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hw'
        have heH' : H'.Adj (fstE e) (sndE e) := by
          have := SimpleGraph.mem_edgeFinset.mp e.2
          rwa [← hmkE e] at this
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only [toNbr]
        rcases Finset.mem_union.mp he with h1 | h2
        · have hf := (Finset.mem_filter.mp h1).2
          rw [ite_eq_left_iff.mpr fun h => (h hf).elim, ← hf]
          exact heH'
        · have hs := (Finset.mem_filter.mp h2).2
          have hne : fstE e ≠ w := fun hf => heH'.ne (hf.trans hs.symm)
          rw [ite_eq_right_iff.mpr fun h => (hne h).elim, ← hs]
          exact heH'.symm
      have hinj : Set.InjOn toNbr
          (((Finset.univ.filter fun e : E => fstE e = w) ∪
            (Finset.univ.filter fun e : E => sndE e = w) : Finset E) : Set E) := by
        intro e₁ he₁ e₂ he₂ hEq
        rw [Finset.mem_coe] at he₁ he₂
        have he1 : s(w, toNbr e₁) = e₁.1 := by
          rw [← hmkE e₁]
          dsimp only [toNbr]
          rcases Finset.mem_union.mp he₁ with h1 | h2
          · have hf := (Finset.mem_filter.mp h1).2
            rw [ite_eq_left_iff.mpr fun h => (h hf).elim, hf]
          · have hs := (Finset.mem_filter.mp h2).2
            have heH' : H'.Adj (fstE e₁) (sndE e₁) := by
              have := SimpleGraph.mem_edgeFinset.mp e₁.2
              rwa [← hmkE e₁] at this
            have hne : fstE e₁ ≠ w := fun hf => heH'.ne (hf.trans hs.symm)
            rw [ite_eq_right_iff.mpr fun h => (hne h).elim, Sym2.eq_swap, hs]
        have he2 : s(w, toNbr e₂) = e₂.1 := by
          rw [← hmkE e₂]
          dsimp only [toNbr]
          rcases Finset.mem_union.mp he₂ with h1 | h2
          · have hf := (Finset.mem_filter.mp h1).2
            rw [ite_eq_left_iff.mpr fun h => (h hf).elim, hf]
          · have hs := (Finset.mem_filter.mp h2).2
            have heH' : H'.Adj (fstE e₂) (sndE e₂) := by
              have := SimpleGraph.mem_edgeFinset.mp e₂.2
              rwa [← hmkE e₂] at this
            have hne : fstE e₂ ≠ w := fun hf => heH'.ne (hf.trans hs.symm)
            rw [ite_eq_right_iff.mpr fun h => (hne h).elim, Sym2.eq_swap, hs]
        exact Subtype.ext (he1.symm.trans (congrArg (fun u => s(w, u)) hEq |>.trans he2))
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card hsub).trans (hdeg_H' w)
    have hmu_bound : ∀ x : Fin d → Fin q,
        ∑ e : E, ∑ y : Fin d → Fin q, (unif y).toReal * score x e y ≤ μ := by
      intro x
      have hpath_exp : ∀ a : Fin d → Fin q,
          ∑ y : Fin d → Fin q, (unif y).toReal *
              (if x ∈ bitFixPathSet a y then (1 : ℝ) else 0) ≤
            (1 / (N : ℝ)) * ∑ t : Fin (d + 1),
              if (∀ j : Fin d, t.val ≤ j.val →
                a j = x j) then ((q ^ (d - t.val) : ℕ) : ℝ) else 0 := by
        intro a
        simp_rw [hunif_toReal, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hpt : ∀ y : Fin d → Fin q,
            (if x ∈ bitFixPathSet a y then (1 : ℝ) else 0) ≤
              ∑ t : Fin (d + 1), if bitFixStep a y t = x then (1 : ℝ) else 0 := by
          intro y
          split_ifs with hmem
          · obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hmem
            have hsingle := Finset.single_le_sum
              (f := fun t₀ : Fin (d + 1) => if bitFixStep a y t₀ = x then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ t)
            simpa only [ht, ↓reduceIte] using hsingle
          · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        calc ∑ y : Fin d → Fin q, (if x ∈ bitFixPathSet a y then (1 : ℝ) else 0)
            ≤ ∑ y : Fin d → Fin q, ∑ t : Fin (d + 1), if bitFixStep a y t = x then (1 : ℝ) else 0 :=
              Finset.sum_le_sum fun y _ => hpt y
          _ = ∑ t : Fin (d + 1), ∑ y : Fin d → Fin q, if bitFixStep a y t = x then (1 : ℝ) else 0 :=
              Finset.sum_comm
          _ ≤ ∑ t : Fin (d + 1),
                if (∀ j : Fin d, t.val ≤ j.val →
                  a j = x j) then ((q ^ (d - t.val) : ℕ) : ℝ) else 0 := by
              refine Finset.sum_le_sum fun t _ => ?_
              rw [Finset.sum_boole]
              have hsc := bitFix_step_count a x t
              split_ifs at hsc ⊢ <;> exact_mod_cast hsc
      have hexpand : ∑ e : E, ∑ y : Fin d → Fin q, (unif y).toReal * score x e y =
          (1 / 2 : ℝ) * ((∑ e : E, ∑ y : Fin d → Fin q, (unif y).toReal *
              (if x ∈ bitFixPathSet (home (fstE e)) y then (1 : ℝ) else 0)) +
            (∑ e : E, ∑ y : Fin d → Fin q, (unif y).toReal *
              (if x ∈ bitFixPathSet (home (sndE e)) y then (1 : ℝ) else 0))) := by
        have hterm : ∀ e : E, ∑ y : Fin d → Fin q, (unif y).toReal * score x e y =
            (1 / 2 : ℝ) * ((∑ y : Fin d → Fin q, (unif y).toReal *
                (if x ∈ bitFixPathSet (home (fstE e)) y then (1 : ℝ) else 0)) +
              (∑ y : Fin d → Fin q, (unif y).toReal *
                (if x ∈ bitFixPathSet (home (sndE e)) y then (1 : ℝ) else 0))) := by
          intro e
          have hy : ∀ y : Fin d → Fin q, (unif y).toReal * score x e y =
              (1 / 2 : ℝ) * ((unif y).toReal *
                  (if x ∈ bitFixPathSet (home (fstE e)) y then (1 : ℝ) else 0) +
                (unif y).toReal *
                  (if x ∈ bitFixPathSet (home (sndE e)) y then (1 : ℝ) else 0)) := by
            intro y; dsimp only [score, valiantScore]; ring
          simp_rw [hy, ← Finset.mul_sum, Finset.sum_add_distrib]
        simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
      rw [hexpand]
      let F (a : Fin d → Fin q) : ℝ :=
        (1 / (N : ℝ)) * ∑ t : Fin (d + 1),
          if (∀ j : Fin d, t.val ≤ j.val → a j = x j) then ((q ^ (d - t.val) : ℕ) : ℝ) else 0
      have hF_nn : ∀ a, 0 ≤ F a := fun a =>
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
      have hsum_F : ∑ e : E, F (home (fstE e)) + ∑ e : E, F (home (sndE e)) ≤
          3 * (Q : ℝ) * ∑ a : Fin d → Fin q, F a := by
        have h1 : ∑ e : E, F (home (fstE e)) =
            ∑ w : Fin (2 * m), ((Finset.univ.filter fun e : E => fstE e =
              w).card : ℝ) * F (home w) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fstE) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_congr rfl (fun e he => by rw [(Finset.mem_filter.mp he).2]),
            Finset.sum_const, nsmul_eq_mul]
        have h2 : ∑ e : E, F (home (sndE e)) =
            ∑ w : Fin (2 * m), ((Finset.univ.filter fun e : E => sndE e =
              w).card : ℝ) * F (home w) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := sndE) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_congr rfl (fun e he => by rw [(Finset.mem_filter.mp he).2]),
            Finset.sum_const, nsmul_eq_mul]
        rw [h1, h2, ← Finset.sum_add_distrib]
        calc ∑ w : Fin (2 * m),
                (((Finset.univ.filter fun e : E => fstE e = w).card : ℝ) * F (home w) +
                 ((Finset.univ.filter fun e : E => sndE e = w).card : ℝ) * F (home w))
            ≤ ∑ w : Fin (2 * m), 3 * F (home w) := by
              refine Finset.sum_le_sum fun w _ => ?_
              rw [← add_mul]
              refine mul_le_mul_of_nonneg_right ?_ (hF_nn _)
              exact_mod_cast hinc_le w
          _ = 3 * ∑ w : Fin (2 * m), F (home w) := (Finset.mul_sum _ _ _).symm
          _ = 3 * ∑ a : Fin d → Fin q,
                ((Finset.univ.filter fun w : Fin (2 * m) => home w = a).card : ℝ) * F a := by
              congr 1
              rw [← Finset.sum_fiberwise_of_maps_to (g := home) (t := Finset.univ)
                (fun _ _ => Finset.mem_univ _)]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_congr rfl (fun w hw => by rw [(Finset.mem_filter.mp hw).2]),
                Finset.sum_const, nsmul_eq_mul]
          _ ≤ 3 * ∑ a : Fin d → Fin q, (Q : ℝ) * F a := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by norm_num)
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hhome_card a) (hF_nn a)
          _ = 3 * (Q : ℝ) * ∑ a : Fin d → Fin q, F a := by rw [← Finset.mul_sum, mul_assoc]
      have htotal_F : ∑ a : Fin d → Fin q, F a ≤ ((d + 1 : ℕ) : ℝ) := by
        simp only [F, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        have hinner : ∀ t : Fin (d + 1),
            ∑ a : Fin d → Fin q,
              (if (∀ j : Fin d, t.val ≤ j.val →
                a j = x j) then ((q ^ (d - t.val) : ℕ) : ℝ) else 0) ≤
              (N : ℝ) := by
          intro t
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hmc : ((Finset.univ.filter fun a : Fin d → Fin q =>
              ∀ j : Fin d, t.val ≤ j.val → a j = x j).card : ℝ) ≤ ((q ^ t.val : ℕ) : ℝ) := by
            exact_mod_cast bitFix_match_count x t
          calc ((Finset.univ.filter fun a : Fin d → Fin q =>
                  ∀ j : Fin d, t.val ≤ j.val → a j = x j).card : ℝ) * ((q ^ (d - t.val) : ℕ) : ℝ)
              ≤ ((q ^ t.val : ℕ) : ℝ) * ((q ^ (d - t.val) : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_right hmc (by positivity)
            _ = (N : ℝ) := by
                have hadd : t.val + (d - t.val) = d := Nat.add_sub_of_le (Nat.le_of_lt_succ t.isLt)
                dsimp only [N]
                rw [← Nat.cast_mul, ← pow_add, hadd]
        calc (1 / (N : ℝ)) * ∑ t : Fin (d + 1), ∑ a : Fin d → Fin q,
                (if (∀ j : Fin d, t.val ≤ j.val →
                  a j = x j) then ((q ^ (d - t.val) : ℕ) : ℝ) else 0)
            ≤ (1 / (N : ℝ)) * ∑ _t : Fin (d + 1), (N : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hinner t) (by positivity)
          _ = ((d + 1 : ℕ) : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN_pos).ne'
              field_simp [hNne]
      have h12 : (∑ e : E, ∑ y : Fin d → Fin q, (unif y).toReal *
              (if x ∈ bitFixPathSet (home (fstE e)) y then (1 : ℝ) else 0)) +
            (∑ e : E, ∑ y : Fin d → Fin q, (unif y).toReal *
              (if x ∈ bitFixPathSet (home (sndE e)) y then (1 : ℝ) else 0)) ≤
          ∑ e : E, F (home (fstE e)) + ∑ e : E, F (home (sndE e)) :=
        add_le_add (Finset.sum_le_sum fun e _ => hpath_exp _)
          (Finset.sum_le_sum fun e _ => hpath_exp _)
      have hbound : (1 / 2 : ℝ) * (3 * (Q : ℝ) * ((d + 1 : ℕ) : ℝ)) ≤ μ := by
        dsimp only [μ]; nlinarith
      calc (1 / 2 : ℝ) * ((∑ e : E, ∑ y : Fin d → Fin q, (unif y).toReal *
              (if x ∈ bitFixPathSet (home (fstE e)) y then (1 : ℝ) else 0)) +
            (∑ e : E, ∑ y : Fin d → Fin q, (unif y).toReal *
              (if x ∈ bitFixPathSet (home (sndE e)) y then (1 : ℝ) else 0)))
          ≤ (1 / 2 : ℝ) * (∑ e : E, F (home (fstE e)) + ∑ e : E, F (home (sndE e))) :=
            mul_le_mul_of_nonneg_left h12 (by norm_num)
        _ ≤ (1 / 2 : ℝ) * (3 * (Q : ℝ) * ∑ a : Fin d → Fin q, F a) :=
            mul_le_mul_of_nonneg_left hsum_F (by norm_num)
        _ ≤ (1 / 2 : ℝ) * (3 * (Q : ℝ) * ((d + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left htotal_F (by positivity)) (by norm_num)
        _ ≤ μ := hbound
    let prodPMF : PMF (E → (Fin d → Fin q)) := Cslib.Probability.PMF.pi (fun _ : E => unif)
    have hQ_ge : Nat.ceil (Real.log (N : ℝ)) + 2 ≤ Q := by
      have hm2 : N * (Nat.ceil (Real.log (N : ℝ)) + 2) ≤ m := le_trans (le_max_right _ _) hm
      dsimp only [Q]
      have h1 : N * (Nat.ceil (Real.log (N : ℝ)) + 2) ≤ 2 * m + N - 1 := by omega
      exact (Nat.le_div_iff_mul_le hN_pos).mpr (by rw [mul_comm]; exact h1)
    have hmu_ge : 3 * (Real.log (N : ℝ) + 1) < μ := by
      have h1 : Real.log (N : ℝ) + 2 ≤ (Q : ℝ) := by
        have hc : Real.log (N : ℝ) ≤ (Nat.ceil (Real.log (N : ℝ)) : ℝ) := Nat.le_ceil _
        have hqR : ((Nat.ceil (Real.log (N : ℝ)) + 2 : ℕ) : ℝ) ≤ (Q : ℝ) := by
          exact_mod_cast hQ_ge
        push_cast at hqR
        linarith
      have hd2 : (2 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ d + 1 by omega)
      dsimp only [μ]
      have hQ_pos : (0 : ℝ) < (Q : ℝ) := by
        have hln_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN_pos)
        linarith
      nlinarith
    have hexp_lt : Real.exp (-(1 ^ 2 * μ / 3)) < 1 / (N : ℝ) := by
      have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      rw [one_div, ← Real.exp_log hNposR, ← Real.exp_neg]
      exact Real.exp_lt_exp.mpr (by linarith)
    have hbad_x : ∀ x : Fin d → Fin q,
        ∑ z ∈ Finset.univ.filter (fun z : E → (Fin d → Fin q) =>
            2 * μ ≤ ∑ e : E, score x e (z e)),
          (prodPMF z).toReal < 1 / (N : ℝ) := by
      intro x
      have hch := Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one
        (fun _ : E => unif) (score x) (fun e a _ => valiantScore_mem_Icc home fstE sndE x e a)
        (hmu_bound x) (δ := 1) zero_le_one le_rfl
      have h11 : (1 + 1 : ℝ) * μ = 2 * μ := by ring
      rw [h11] at hch
      let bad : Set (E → (Fin d → Fin q)) :=
        {z : E → (Fin d → Fin q) | 2 * μ ≤ ∑ e : E, score x e (z e)}
      have houter : (prodPMF.toOuterMeasure bad).toReal =
          ∑ z ∈ Finset.univ.filter (fun z : E → (Fin d → Fin q) =>
              2 * μ ≤ ∑ e : E, score x e (z e)),
            (prodPMF z).toReal := by
        rw [PMF.toOuterMeasure_apply, tsum_fintype, ENNReal.toReal_sum (fun z _ => by
          by_cases h : z ∈ bad
          · rw [Set.indicator_of_mem h]; exact PMF.apply_ne_top prodPMF z
          · rw [Set.indicator_of_notMem h]; exact ENNReal.zero_ne_top)]
        have hind : ∀ z : E → (Fin d → Fin q),
            (bad.indicator (⇑prodPMF) z).toReal =
              if 2 * μ ≤ ∑ e : E, score x e (z e) then (prodPMF z).toReal else 0 := by
          intro z
          by_cases h : 2 * μ ≤ ∑ e : E, score x e (z e)
          · have hb : z ∈ bad := h
            have hR : (if 2 * μ ≤ ∑ e : E, score x e (z e) then (prodPMF z).toReal else 0) =
                (prodPMF z).toReal := ite_eq_left_iff.mpr fun hc => (hc h).elim
            rw [Set.indicator_of_mem hb, hR]
          · have hb : z ∉ bad := h
            have hR : (if 2 * μ ≤ ∑ e : E, score x e (z e) then (prodPMF z).toReal else 0) = 0 :=
              ite_eq_right_iff.mpr fun hp => (h hp).elim
            rw [Set.indicator_of_notMem hb, ENNReal.toReal_zero, hR]
        simp_rw [hind]
        exact (Finset.sum_filter (s := Finset.univ)
          (p := fun z : E → (Fin d → Fin q) => 2 * μ ≤ ∑ e : E, score x e (z e))
          (f := fun z => (prodPMF z).toReal)).symm
      rw [← houter]
      exact hch.trans_lt hexp_lt
    have hex_z : ∃ z : E → (Fin d → Fin q),
        ∀ x : Fin d → Fin q, ∑ e : E, score x e (z e) < 2 * μ := by
      by_contra hall
      push Not at hall
      have hcover : (Finset.univ : Finset (E → (Fin d → Fin q))) ⊆
          Finset.univ.biUnion fun x : Fin d → Fin q =>
            Finset.univ.filter fun z : E → (Fin d → Fin q) =>
              2 * μ ≤ ∑ e : E, score x e (z e) := by
        intro z _
        obtain ⟨x, hx⟩ := hall z
        exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x,
          Finset.mem_filter.mpr ⟨Finset.mem_univ z, hx⟩⟩
      have hsum1 : ∑ z : E → (Fin d → Fin q), (prodPMF z).toReal = 1 := by
        have h := prodPMF.tsum_coe
        rw [tsum_fintype] at h
        rw [← ENNReal.toReal_sum (fun z _ => PMF.apply_ne_top prodPMF z), h, ENNReal.toReal_one]
      have hbiUnion_le : ∀ (s : Finset (Fin d → Fin q))
          (t : (Fin d → Fin q) → Finset (E → (Fin d → Fin q))),
          ∑ z ∈ s.biUnion t, (prodPMF z).toReal ≤
            ∑ x ∈ s, ∑ z ∈ t x, (prodPMF z).toReal := by
        intro s t
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s' hnot ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert hnot]
          have hEq : t a ∪ s'.biUnion t = t a ∪ (s'.biUnion t \ t a) := by
            ext z; simp [or_iff_not_imp_left]
          rw [hEq, Finset.sum_union Finset.disjoint_sdiff]
          have hsub_le := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun z : E → (Fin d → Fin q) => (prodPMF z).toReal)
            (Finset.sdiff_subset (s := s'.biUnion t) (t := t a))
            (fun _ _ _ => ENNReal.toReal_nonneg)
          linarith
      have hlt1 : ∑ z : E → (Fin d → Fin q), (prodPMF z).toReal < 1 := by
        calc ∑ z : E → (Fin d → Fin q), (prodPMF z).toReal
            ≤ ∑ z ∈ Finset.univ.biUnion (fun x : Fin d → Fin q =>
                Finset.univ.filter fun z : E → (Fin d → Fin q) =>
                  2 * μ ≤ ∑ e : E, score x e (z e)),
                (prodPMF z).toReal :=
              Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => ENNReal.toReal_nonneg)
          _ ≤ ∑ x : Fin d → Fin q,
                ∑ z ∈ Finset.univ.filter (fun z : E → (Fin d → Fin q) =>
                  2 * μ ≤ ∑ e : E, score x e (z e)),
                (prodPMF z).toReal := hbiUnion_le _ _
          _ < ∑ _x : Fin d → Fin q, (1 / (N : ℝ)) :=
              Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ => hbad_x x
          _ = 1 := by
              rw [Finset.sum_const, Finset.card_univ, hN_card, nsmul_eq_mul,
                mul_one_div_cancel (Nat.cast_pos.mpr hN_pos).ne']
      linarith
    obtain ⟨z₀, hz₀⟩ := hex_z
    have hQ_le : (Q : ℝ) ≤ 3 * (m : ℝ) / (N : ℝ) := by
      have hmN : N ≤ m := by
        have h1 : N * (Nat.ceil (Real.log (N : ℝ)) + 2) ≤ m := le_trans (le_max_right _ _) hm
        have h2 : 1 ≤ Nat.ceil (Real.log (N : ℝ)) + 2 := by omega
        calc N = N * 1 := (mul_one N).symm
          _ ≤ N * (Nat.ceil (Real.log (N : ℝ)) + 2) := Nat.mul_le_mul_left N h2
          _ ≤ m := h1
      have hQnat : Q * N ≤ 2 * m + N - 1 := Nat.div_mul_le_self _ _
      have hQR : (Q : ℝ) * (N : ℝ) ≤ 3 * (m : ℝ) := by
        have h1 : Q * N ≤ 3 * m := by omega
        exact_mod_cast h1
      exact (le_div_iff₀ (Nat.cast_pos.mpr hN_pos)).mpr hQR
    have hp_ge : (Q : ℝ) + 4 * μ ≤ (p : ℝ) := by
      have hp1 : (m : ℝ) / r ≤ (p : ℝ) := Nat.le_ceil _
      have hm_r_eq : (m : ℝ) / r = 144 * (d : ℝ) * (m : ℝ) / (N : ℝ) := by
        have hN_eq : (N : ℝ) = (q : ℝ) ^ d := by simp [N]
        have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
        have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN_pos).ne'
        dsimp only [r]
        rw [← hN_eq]
        field_simp [hd_ne, hN_ne]
      have hd_le : ((d + 1 : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by
        have : d + 1 ≤ 2 * d := by omega
        exact_mod_cast this
      have hQ_nn : 0 ≤ (Q : ℝ) := Nat.cast_nonneg Q
      have hmu_le : μ ≤ 6 * (d : ℝ) * (Q : ℝ) := by
        dsimp only [μ]; nlinarith
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hcomb : (Q : ℝ) + 4 * μ ≤ 25 * (d : ℝ) * (Q : ℝ) := by nlinarith
      have h25 : 25 * (d : ℝ) * (Q : ℝ) ≤ 75 * (d : ℝ) * (m : ℝ) / (N : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hQ_le (by positivity : (0 : ℝ) ≤ 25 * (d : ℝ))
        have hring : 25 * (d : ℝ) * (3 * (m : ℝ) / (N : ℝ)) =
            75 * (d : ℝ) * (m : ℝ) / (N : ℝ) := by ring
        linarith
      have h75 : 75 * (d : ℝ) * (m : ℝ) / (N : ℝ) ≤ 144 * (d : ℝ) * (m : ℝ) / (N : ℝ) := by
        have hdm : 0 ≤ (d : ℝ) * (m : ℝ) / (N : ℝ) := by positivity
        have hring1 : 75 * (d : ℝ) * (m : ℝ) / (N : ℝ) = 75 * ((d : ℝ) * (m : ℝ) / (N : ℝ)) := by
          ring
        have hring2 : 144 * (d : ℝ) * (m : ℝ) / (N : ℝ) = 144 * ((d : ℝ) * (m : ℝ) / (N : ℝ)) := by
          ring
        linarith
      linarith
    refine isMinor_blowup_of_congestion (B z₀)
      (valiantBranchSet_nonempty home fstE sndE z₀)
      (valiantBranchSet_connected home fstE sndE z₀)
      (valiantBranchSet_touch H' home fstE sndE hmkE z₀) fun x => ?_
    have h1 := valiant_congestion_le_score home fstE sndE hhome_card z₀ x
    have h2 := hz₀ x
    have hR : ((Finset.univ.filter fun w : Fin (2 * m) => x ∈ B z₀ w).card : ℝ) ≤ (p : ℝ) := by
      linarith
    exact_mod_cast hR
  rw [emb_def]
  exact le_csSup (bddAbove_isAdmissibleEmb_uniformHammingGraph d q hq) hadm

/-- **Tight Alon–Marx embeddability of Hamming graphs (`emb(K_q^d) = Θ(q^d / d)`)**:
combining `emb_uniformHammingGraph_ge` (Valiant bit-fixing routing) with Theorem 1.5
(`emb_le_const_mul_max_kappa`) and Theorem 1.4 (`kappa_uniformHammingGraph_theta`). -/
theorem emb_uniformHammingGraph_theta :
    ∃ C : ℝ, 0 < C ∧ ∀ d q : ℕ, 1 ≤ d → 2 ≤ q → 3 ≤ q ^ d →
      (1 / 144 : ℝ) * (q : ℝ) ^ d / (d : ℝ) ≤ emb (uniformHammingGraph d q) ∧
        emb (uniformHammingGraph d q) ≤ C * ((q : ℝ) ^ d / (d : ℝ)) := by
  refine ⟨31104000000 * 4, by positivity, fun d q hd hq h3 => ?_⟩
  refine ⟨emb_uniformHammingGraph_ge d q hd hq, ?_⟩
  have hnoiso : ∀ v : Fin d → Fin q, 0 < (uniformHammingGraph d q).degree v := fun v => by
    rw [SimpleGraph.degree_uniformHammingGraph]
    exact Nat.mul_pos (by omega) hd
  have : Nonempty (Fin d → Fin q) := ⟨fun _ => ⟨0, by omega⟩⟩
  have h1 := emb_le_const_mul_max_kappa (uniformHammingGraph d q) hnoiso
  have h2 := (kappa_uniformHammingGraph_theta d q hd hq h3).2
  have h3_le : (2 : ℝ) ≤ 4 * ((q : ℝ) ^ d / (d : ℝ)) := by
    have hq_ge : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow : (d : ℝ) ≤ (q : ℝ) ^ d := by
      have hnat : d ≤ 2 ^ d := le_of_lt (Nat.lt_two_pow_self)
      have hpow2 : 2 ^ d ≤ q ^ d := Nat.pow_le_pow_left hq d
      exact_mod_cast hnat.trans hpow2
    rw [le_div_iff₀ hd_pos] at *
    have : (1 : ℝ) ≤ (q : ℝ) ^ d / (d : ℝ) := (one_le_div hd_pos).mpr hpow
    linarith
  have hmax : max (kappa (uniformHammingGraph d q)) 2 ≤ 4 * ((q : ℝ) ^ d / (d : ℝ)) := by
    refine max_le ?_ h3_le
    linarith [h2, mul_div_assoc (4 : ℝ) ((q : ℝ) ^ d) (d : ℝ)]
  calc emb (uniformHammingGraph d q)
      ≤ 31104000000 * max (kappa (uniformHammingGraph d q)) 2 := h1
    _ ≤ 31104000000 * (4 * ((q : ℝ) ^ d / (d : ℝ))) :=
        mul_le_mul_of_nonneg_left hmax (by positivity)
    _ = (31104000000 * 4) * ((q : ℝ) ^ d / (d : ℝ)) := by ring

end ValiantRouting

end

end Papers.lipics_ipec_2019_24
