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

public import Papers.arxiv_1911_07154.CongestedCliqueMSSP
public import Papers.arxiv_1911_07154.HopsetMath
public import Papers.arxiv_1911_07154.LenzenRouting

import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Congested Clique Sub-Protocols for Algorithm 1 (LDD, Broadcast, Small Clusters, Stars, Big Clique)

This module constructs the sequential product PMF combinators and the five Congested Clique
sub-protocols assembled in `HopsetConstruction.lean` to implement Algorithm 1 of Yasamin Nazari,
*Sparse Hopsets in Congested Clique* (`arXiv:1911.07154`, `main.tex:249-296`):

## Main definitions

* `prodPMF`, `seqPMF`: independent product and sequential multi-scale `PMF` combinators.
* `cliqueMultiRunLDD`: `T * M`-round Congested Clique simulation of `multiRunLDD` using each
  node's local adjacency row `A u` and local random radii.
* `broadcastOutProto`: `T`-round `O(log n)`-bit protocol broadcasting all `T` LDD cluster labels.
* `smallClusterAllRunsProto`: `2726 * T`-round Lenzen-routing protocol gathering small clusters
  (`K = 1`), computing local Huang–Pettie hopsets (`canonicalHP`), and scattering hopset edges
  back to their endpoints (`K = 14`).
* `scaleStarProto`: `(3 * T) * (32 + 13 * ℓ) + 1`-round Source Detection protocol computing
  big-cluster `(2β + 1)`-hop star edges.
* `scaleBigCliqueProto`: `msspRounds n C h + 1`-round MSSP protocol computing `(1 + ε'/4)`-stretch
  edges between big cluster centers.

## Main results

* `prodPMF_bad_le`, `seqPMF_adaptive_union_bound`: adaptive sequential union bounds on `seqPMF`.
* `cliqueMultiRunLDD_run_eq`, `broadcastOutProto_run`, `smallClusterAllRunsProto_run`,
  `scaleStarProto_run`, `scaleBigCliqueProto_run`: exact functional characterizations of all five
  Congested Clique sub-protocols of Algorithm 1.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_1911_07154

universe u

/-! ### Independent Product and Sequential Multi-Scale PMFs -/

/-- Independent product of two `PMF`s via `PMF.bind` and `PMF.map`. -/
noncomputable def prodPMF {α β : Type*} (p : PMF α) (q : PMF β) : PMF (α × β) :=
  p.bind fun a ↦ q.map fun b ↦ (a, b)

/-- Sequential product of `s` independent copies of `q : PMF Ω` indexed by `Fin s`. -/
noncomputable def seqPMF {Ω : Type*} (q : PMF Ω) : ∀ (s : ℕ), PMF (Fin s → Ω)
  | 0 => PMF.pure Fin.elim0
  | s + 1 => (seqPMF q s).bind fun prev ↦ q.map fun cur ↦ Fin.snoc prev cur

private theorem pmf_toOuterMeasure_bind_le {α β : Type*} [Finite α]
    (p : PMF α) (f : α → PMF β) (A : Set α) (B : Set β) (δ : ℝ≥0∞)
    (hstep : ∀ a ∉ A, (f a).toOuterMeasure B ≤ δ) :
    (p.bind f).toOuterMeasure B ≤ p.toOuterMeasure A + δ := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [PMF.toOuterMeasure_bind_apply]
  have h1 : ∑' a : α, p a * (f a).toOuterMeasure B =
      ∑ a : α, p a * (f a).toOuterMeasure B := tsum_fintype _
  rw [h1]
  have hterm : ∀ a : α, p a * (f a).toOuterMeasure B ≤
      (if a ∈ A then p a else 0) + p a * δ := by
    intro a
    by_cases ha : a ∈ A
    · simp only [ha, ↓reduceIte]
      have hle1 : (f a).toOuterMeasure B ≤ 1 := by
        calc (f a).toOuterMeasure B ≤ (f a).toOuterMeasure Set.univ :=
              (f a).toOuterMeasure.mono (Set.subset_univ _)
          _ = 1 := by rw [PMF.toOuterMeasure_apply, Set.indicator_univ]; exact (f a).tsum_coe
      calc p a * (f a).toOuterMeasure B ≤ p a * 1 := mul_le_mul_right hle1 (p a)
        _ = p a := mul_one _
        _ ≤ p a + p a * δ := le_self_add
    · simp only [ha, ↓reduceIte, zero_add]
      exact mul_le_mul_right (hstep a ha) (p a)
  calc ∑ a : α, p a * (f a).toOuterMeasure B
      ≤ ∑ a : α, ((if a ∈ A then p a else 0) + p a * δ) :=
        Finset.sum_le_sum fun a _ ↦ hterm a
    _ = (∑ a : α, if a ∈ A then p a else 0) + (∑ a : α, p a) * δ := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ = p.toOuterMeasure A + 1 * δ := by
        have hA : p.toOuterMeasure A = ∑ a : α, if a ∈ A then p a else 0 := by
          rw [PMF.toOuterMeasure_apply, tsum_fintype]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          by_cases ha : a ∈ A <;> simp [Set.indicator, ha]
        have hsum1 : ∑ a : α, p a = 1 := (tsum_fintype _).symm.trans p.tsum_coe
        rw [hA, hsum1]
    _ = p.toOuterMeasure A + δ := by rw [one_mul]

/-- Two-stage adaptive union bound for `prodPMF p q`. -/
theorem prodPMF_bad_le {α β : Type*} [Finite α]
    (p : PMF α) (q : PMF β) (BadA : Set α) (BadAB : Set (α × β)) (δB : ℝ≥0∞)
    (hB : ∀ a ∉ BadA, q.toOuterMeasure { b | (a, b) ∈ BadAB } ≤ δB) :
    (prodPMF p q).toOuterMeasure BadAB ≤ p.toOuterMeasure BadA + δB := by
  unfold prodPMF
  refine pmf_toOuterMeasure_bind_le p (fun a ↦ q.map fun b ↦ (a, b)) BadA BadAB δB fun a ha ↦ ?_
  rw [PMF.toOuterMeasure_map_apply]
  exact hB a ha

/-- Adaptive sequential union bound across `s ≤ S_lim` independent draws from `seqPMF q`. -/
theorem seqPMF_adaptive_union_bound {Ω : Type*} [Finite Ω] (q : PMF Ω)
    (Good : ∀ s : ℕ, (Fin s → Ω) → Prop) (δ : ℝ≥0∞) (S_lim : ℕ)
    (h0 : Good 0 Fin.elim0)
    (hstep : ∀ (s : ℕ), s < S_lim → ∀ (prev : Fin s → Ω), Good s prev →
      q.toOuterMeasure { cur | ¬ Good (s + 1) (Fin.snoc prev cur) } ≤ δ) :
    ∀ s ≤ S_lim, (seqPMF q s).toOuterMeasure { ω | ¬ Good s ω } ≤ (s : ℝ≥0∞) * δ := by
  intro s
  induction s with
  | zero =>
    intro _
    simp only [seqPMF, Nat.cast_zero, zero_mul, nonpos_iff_eq_zero]
    rw [PMF.toOuterMeasure_pure_apply]
    have hnot : Fin.elim0 ∉ { ω : Fin 0 → Ω | ¬ Good 0 ω } := fun h ↦ h h0
    simp [hnot]
  | succ s ih =>
    intro hsS
    simp only [seqPMF]
    have hle := pmf_toOuterMeasure_bind_le (seqPMF q s)
      (fun prev ↦ q.map fun cur ↦ Fin.snoc prev cur)
      { prev | ¬ Good s prev } { ω | ¬ Good (s + 1) ω } δ fun prev hprev ↦ by
        rw [PMF.toOuterMeasure_map_apply]
        have hg : Good s prev := by
          by_contra hn; exact hprev hn
        exact hstep s (by omega) prev hg
    calc ((seqPMF q s).bind fun prev ↦ q.map fun cur ↦ Fin.snoc prev cur).toOuterMeasure
            { ω | ¬ Good (s + 1) ω }
        ≤ (seqPMF q s).toOuterMeasure { prev | ¬ Good s prev } + δ := hle
      _ ≤ (s : ℝ≥0∞) * δ + δ := add_le_add (ih (by omega)) le_rfl
      _ = ((s + 1 : ℕ) : ℝ≥0∞) * δ := by push_cast; ring

/-! ### Sub-Protocol 1: Congested Clique Simulation of Multi-Run LDD -/

/-- Local edge-weight oracle reconstructed at vertex `u` solely from `u`'s own adjacency row
`row : V → ℝ≥0∞` and rounding parameter `η`. -/
private noncomputable def localRoundedWInt {V : Type u} [DecidableEq V]
    (row : V → ℝ≥0∞) (η : ℝ) (u : V) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun x y ↦
    if x = u then Nat.ceil ((row y).toReal / η)
    else if y = u then Nat.ceil ((row x).toReal / η)
    else 0, fun x y ↦ by
      dsimp only
      by_cases hx : x = u <;> by_cases hy : y = u
      · subst hx; subst hy; simp
      · simp [hx, hy]
      · simp [hx, hy]
      · simp [hx, hy]⟩

private theorem localRoundedWInt_eq {V : Type u} [DecidableEq V]
    {A : V → V → ℝ≥0∞} (hAsym : ∀ u v, A u v = A v u) (η : ℝ) (u w : V) :
    localRoundedWInt (A u) η u s(w, u) = roundedIntWeight (weightOfAdj A) η s(w, u) := by
  unfold localRoundedWInt
  simp only [Sym2.lift_mk]
  have hval : (A u w).toReal = weightOfAdj A s(w, u) := by
    rw [weightOfAdj_mk, hAsym w u, min_self]
  by_cases hwu : w = u
  · subst hwu; simp [roundedIntWeight_eq_ceil, hval]
  · simp [hwu, roundedIntWeight_eq_ceil, hval]

/-- Congested Clique protocol simulating `multiRunLDD` on the graph stored across local adjacency
rows `A u`, parameterized by a scale-indexed rounding function `ηFn : ℕ → ℝ`. Every node uses only
its own local scale index `κ`, row `A u`, and random radii `Fin T → Fin (M + 1)`. -/
noncomputable def cliqueMultiRunLDD (V : Type u) [Fintype V] [LinearOrder V]
    (ηFn : ℕ → ℝ) (M T : ℕ) :
    CongestedCliqueProtocol V (ℕ × (V → ℝ≥0∞) × (Fin T → Fin (M + 1)))
      ((ℕ × (V → ℝ≥0∞)) × MultiRunLDDState V T M) (V × Fin (M + 1)) (Fin T → V) where
  init u inp :=
    ((inp.1, inp.2.1), (multiRunLDD (localRoundedWInt inp.2.1 (ηFn inp.1) u) M T).init u inp.2.2)
  send r u st v :=
    (multiRunLDD (localRoundedWInt st.1.2 (ηFn st.1.1) u) M T).send r u st.2 v
  recv r u st inbox := by
    classical
    let filtInbox : V → Option (V × Fin (M + 1)) := fun w ↦
      if w ≠ u ∧ st.1.2 w < ⊤ then inbox w else none
    exact (st.1, (multiRunLDD (localRoundedWInt st.1.2 (ηFn st.1.1) u) M T).recv r u st.2 filtInbox)
  output u st :=
    (multiRunLDD (localRoundedWInt st.1.2 (ηFn st.1.1) u) M T).output u st.2

/-- Exact simulation equivalence: on any symmetric matrix `A`, running `cliqueMultiRunLDD` for
`T * M` Congested Clique rounds matches `multiRunLDD` on `(graphOfAdj A, roundedIntWeight ...)`. -/
theorem cliqueMultiRunLDD_run_eq {V : Type u} [Fintype V] [LinearOrder V]
    (ηFn : ℕ → ℝ) (M T κ : ℕ) {A : V → V → ℝ≥0∞} (hAsym : ∀ u v, A u v = A v u)
    (rs : Fin T → V → Fin (M + 1)) (u : V) :
    (cliqueMultiRunLDD V ηFn M T).runClique (fun v ↦ (κ, A v, fun i ↦ rs i v)) (T * M) u =
      (multiRunLDD (roundedIntWeight (weightOfAdj A) (ηFn κ)) M T).run (graphOfAdj A)
        (fun v i ↦ rs i v) (T * M) u := by
  classical
  let wInt := roundedIntWeight (weightOfAdj A) (ηFn κ)
  let Gκ := graphOfAdj A
  let P_cl := cliqueMultiRunLDD V ηFn M T
  let P_cg := multiRunLDD wInt M T
  let x_cl : V → ℕ × (V → ℝ≥0∞) × (Fin T → Fin (M + 1)) := fun v ↦ (κ, A v, fun i ↦ rs i v)
  let x_cg : V → Fin T → Fin (M + 1) := fun v i ↦ rs i v
  have hst : ∀ (r : ℕ) (v : V),
      P_cl.state ⊤ x_cl r v = ((κ, A v), P_cg.state Gκ x_cg r v) := by
    intro r
    induction r with
    | zero =>
      intro v
      rw [CongestProtocol.state_zero, CongestProtocol.state_zero]
      exact Prod.ext rfl ((multiRunLDD_local_sim (w₁ := localRoundedWInt (A v) (ηFn κ) v)
        (w₂ := wInt) M T 0 v).1 (x_cg v))
    | succ r ih =>
      intro v
      rw [CongestProtocol.state_succ, CongestProtocol.state_succ, ih v]
      have hinbox : (fun w ↦ if w ≠ v ∧ A v w < ⊤ then
            if (⊤ : SimpleGraph V).Adj v w then
              some (P_cl.send r w (P_cl.state ⊤ x_cl r w) v)
            else none
          else none) =
          (fun w ↦ if Gκ.Adj v w then some (P_cg.send r w (P_cg.state Gκ x_cg r w) v) else none)
            := by
        funext w
        rw [ih w]
        by_cases hne : w ≠ v
        · have htop_adj : (⊤ : SimpleGraph V).Adj v w := Ne.symm hne
          by_cases hfin : A v w < ⊤
          · have hadj : Gκ.Adj v w := graphOfAdj_adj_iff.mpr ⟨Ne.symm hne, hfin, hAsym v w ▸ hfin⟩
            have hcond : w ≠ v ∧ A v w < ⊤ := ⟨hne, hfin⟩
            rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim,
              ite_eq_left_iff.mpr fun h ↦ (h htop_adj).elim,
              ite_eq_left_iff.mpr fun h ↦ (h hadj).elim]
            exact congrArg some ((multiRunLDD_local_sim (w₁ := localRoundedWInt (A w) (ηFn κ) w)
              (w₂ := wInt) M T r w).2.1 _ _)
          · have hnadj : ¬ Gκ.Adj v w := fun h ↦ hfin (graphOfAdj_adj_iff.mp h).2.1
            simp only [hfin, and_false, ↓reduceIte, hnadj]
        · have hv : v = w := (not_ne_iff.mp hne).symm
          subst hv
          simp [SimpleGraph.irrefl]
      refine Prod.ext rfl ?_
      change (multiRunLDD (localRoundedWInt (A v) (ηFn κ) v) M T).recv r v (P_cg.state Gκ x_cg r v)
        (fun w ↦ if w ≠ v ∧ A v w < ⊤ then
          if (⊤ : SimpleGraph V).Adj v w then some (P_cl.send r w (P_cl.state ⊤ x_cl r w) v)
          else none
        else none) = _
      rw [hinbox]
      exact (multiRunLDD_local_sim (w₁ := localRoundedWInt (A v) (ηFn κ) v)
        (w₂ := wInt) M T r v).2.2.2 _ _ fun w _ ↦ localRoundedWInt_eq hAsym (ηFn κ) v w
  rw [CongestedCliqueProtocol.runClique_eq, CongestProtocol.run_eq, CongestProtocol.run_eq]
  change P_cl.output u (P_cl.state ⊤ x_cl (T * M) u) = P_cg.output u (P_cg.state Gκ x_cg (T * M) u)
  rw [hst (T * M) u]
  exact (multiRunLDD_local_sim (w₁ := localRoundedWInt (A u) (ηFn κ) u)
    (w₂ := wInt) M T 0 u).2.2.1 _

/-! ### Sub-Protocol 2: `T`-Round Broadcast of Cluster Assignments (`O(log n)`-Bit Messages) -/

/-- `T`-round Congested Clique protocol with message alphabet `V` (`O(log n)` bits) in which every
node learns the full cluster-assignment table `out : V → Fin T → V`. -/
def broadcastOutProto (V : Type u) [DecidableEq V] (T : ℕ) :
    CongestedCliqueProtocol V (Fin T → V) ((Fin T → V) × (V → Fin T → V)) V (V → Fin T → V) :=
  wrapIterClique
    (fun u out_u ↦ (out_u, fun _ _ ↦ u))
    (fun r u st _ ↦ if h : r < T then st.1 ⟨r, h⟩ else u)
    (fun r _ st inbox ↦
      (st.1, fun w i ↦ if i.val = r then inbox w else st.2 w i))
    (fun _ st ↦ st.2)

/-- Exactness of `broadcastOutProto`: after `T` rounds every node holds the exact table `out`. -/
theorem broadcastOutProto_run {V : Type u} [DecidableEq V] (T : ℕ) (out : V → Fin T → V) (u : V) :
    (broadcastOutProto V T).runClique out T u = out := by
  let st := (broadcastOutProto V T).state ⊤ out
  have hinv : ∀ k ≤ T, ∀ x : V,
      (st k x).1 = out x ∧ ∀ (w : V) (i : Fin T), i.val < k → (st k x).2 w i = out w i := by
    intro k
    induction k with
    | zero =>
      intro _ x
      dsimp only [st, broadcastOutProto]
      rw [wrapIterClique_state_zero]
      exact ⟨rfl, fun _ i hi ↦ (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      intro hkT x
      obtain ⟨hx1, hx2⟩ := ih (by omega) x
      dsimp only [st, broadcastOutProto]
      rw [wrapIterClique_state_succ]
      refine ⟨hx1, fun w i hi ↦ ?_⟩
      by_cases hik : i.val = k
      · have hk_lt : k < T := by omega
        have hi_eq : i = ⟨k, hk_lt⟩ := Fin.ext hik
        have hw1 : (st k w).1 = out w := (ih (by omega) w).1
        simp only [↓reduceIte, hk_lt, ↓reduceDIte, hi_eq]
        exact congrFun hw1 ⟨k, hk_lt⟩
      · simp only [hik, ↓reduceIte]
        exact hx2 w i (by omega)
  dsimp only [broadcastOutProto]
  rw [wrapIterClique_run]
  funext w i
  exact (hinv T le_rfl u).2 w i i.isLt

/-! ### Sub-Protocol 3: Small-Cluster Gather, Local Huang–Pettie, and Scatter via Lenzen Routing -/

private theorem self_mem_runCluster {V : Type u} [Fintype V] [DecidableEq V] {T : ℕ}
    (out : V → Fin T → V) (t : Fin T) (u : V) : u ∈ runCluster out t (out u t) :=
  mem_runCluster_iff.mpr rfl

private theorem mem_finset_sum_multiset {α β : Type*}
    {s : Finset α} {f : α → Multiset β} {b : β} :
    b ∈ ∑ x ∈ s, f x ↔ ∃ x ∈ s, b ∈ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.mem_add, ih]
    constructor
    · rintro (h | ⟨x, hx, hbx⟩)
      · exact ⟨a, Finset.mem_insert_self a s, h⟩
      · exact ⟨x, Finset.mem_insert_of_mem hx, hbx⟩
    · rintro ⟨x, hx, hbx⟩
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Or.inl hbx
      · exact Or.inr ⟨x, hx', hbx⟩

/-- Reconstruct a cluster adjacency matrix from a gathered list of `(u, v, A u v)` entries. -/
private def reconClusterAdj {V : Type u} [DecidableEq V]
    (L : List (V × V × ℝ≥0∞)) (u v : V) : ℝ≥0∞ :=
  match L.find? (fun e ↦ decide (e.1 = u ∧ e.2.1 = v)) with
  | some e => e.2.2
  | none => if u = v then 0 else ⊤

/-- Fold a received list of `(v, weight)` pairs into a row `V → ℝ≥0∞` by taking pointwise minima. -/
private def foldRowMin {V : Type u} [DecidableEq V] (L : List (V × ℝ≥0∞)) (v : V) : ℝ≥0∞ :=
  L.foldl (fun acc p ↦ if p.1 = v then min acc p.2 else acc) ⊤

private theorem foldRowMin_eq_iInf {V : Type u} [DecidableEq V] (L : List (V × ℝ≥0∞)) (v : V) :
    foldRowMin L v = ⨅ (p : V × ℝ≥0∞) (_ : p ∈ L) (_ : p.1 = v), p.2 := by
  have hgen : ∀ (L : List (V × ℝ≥0∞)) (acc : ℝ≥0∞),
      L.foldl (fun a p ↦ if p.1 = v then min a p.2 else a) acc =
        min acc (⨅ (p : V × ℝ≥0∞) (_ : p ∈ L) (_ : p.1 = v), p.2) := by
    intro L
    induction L with
    | nil => intro acc; simp
    | cons x rest ih =>
      intro acc
      rw [List.foldl_cons, ih]
      have hcons : (⨅ (p : V × ℝ≥0∞) (_ : p ∈ x :: rest) (_ : p.1 = v), p.2) =
          min (if x.1 = v then x.2 else ⊤)
            (⨅ (p : V × ℝ≥0∞) (_ : p ∈ rest) (_ : p.1 = v), p.2) := by
        refine le_antisymm ?_ ?_
        · refine le_min ?_ ?_
          · split_ifs with hx
            · exact iInf₂_le_of_le x (by simp) (iInf_le _ hx)
            · exact le_top
          · refine le_iInf fun p ↦ le_iInf fun hp ↦ le_iInf fun hpv ↦
              iInf₂_le_of_le p (by simp [hp]) (iInf_le _ hpv)
        · refine le_iInf fun p ↦ le_iInf fun hp ↦ le_iInf fun hpv ↦ ?_
          rcases List.mem_cons.mp hp with rfl | hrest
          · exact (min_le_left _ _).trans (by simp [hpv])
          · exact (min_le_right _ _).trans (iInf₂_le_of_le p hrest (iInf_le _ hpv))
      rw [hcons]
      by_cases hx : x.1 = v
      · simp [hx, min_assoc]
      · simp [hx]
  unfold foldRowMin
  rw [hgen L ⊤, min_eq_right le_top]

/-- Gather projection for `smallClusterSingleRunProto`: each vertex in a small cluster sends all
incident cluster entries `(u, v, A u v)` to its canonical cluster center. -/
private noncomputable def smallGatherProj {V : Type u} [Fintype V] [LinearOrder V] (T : ℕ)
    (u : V) (inp : ℕ × (V → ℝ≥0∞) × (V → Fin T → V) × (V → ℝ≥0∞)) :
    List (V × (V × V × ℝ≥0∞)) :=
  if ht : inp.1 < T then
    let t : Fin T := ⟨inp.1, ht⟩
    let C := runCluster inp.2.2.1 t (inp.2.2.1 u t)
    if C.card < Nat.sqrt (Fintype.card V) then
      let z := canonicalCenter C ⟨u, self_mem_runCluster inp.2.2.1 t u⟩
      C.toList.map fun v ↦ (z, (u, v, inp.2.1 v))
    else []
  else []

/-- Scatter projection for `smallClusterSingleRunProto`: each small-cluster canonical center runs
`canonicalHP` locally on its gathered cluster topology and emits capped hopset edges. -/
private noncomputable def smallScatterProj {V : Type u} [Fintype V] [LinearOrder V]
    (T k : ℕ) (ε_hp Wcap : ℝ) (z : V)
    (st : (ℕ × (V → ℝ≥0∞) × (V → Fin T → V) × (V → ℝ≥0∞)) × List (V × V × ℝ≥0∞)) :
    List (V × (V × ℝ≥0∞)) := by
  classical
  exact if ht : st.1.1 < T then
    let t : Fin T := ⟨st.1.1, ht⟩
    let out := st.1.2.2.1
    let C := runCluster out t (out z t)
    if C.card < Nat.sqrt (Fintype.card V) ∧
        z = canonicalCenter C ⟨z, self_mem_runCluster out t z⟩ then
      let A_rec := reconClusterAdj st.2
      let G_C := (graphOfAdj A_rec).induce (C : Set V)
      let w_C := inducedWeight (C := (C : Set V)) (weightOfAdj A_rec)
      let res := canonicalHP G_C w_C k ε_hp
      let pairs : Finset (V × V) := (C ×ˢ C).filter fun p ↦
        if hp : p.1 ∈ C ∧ p.2 ∈ C then
          p.1 ≠ p.2 ∧ res.1.Adj ⟨p.1, hp.1⟩ ⟨p.2, hp.2⟩ ∧
            res.2 s(⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩) ≤ Wcap
        else False
      pairs.toList.map fun p ↦
        if hp : p.1 ∈ C ∧ p.2 ∈ C then
          (p.1, (p.2, ENNReal.ofReal (res.2 s(⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩))))
        else (p.1, (p.2, ⊤))
    else []
  else []

/-- Single-run small-cluster Congested Clique protocol (`193 + 2533 = 2726` rounds):
gathers every small cluster's induced topology to its canonical center via Lenzen routing
(`K = 1`), runs local `canonicalHP`, and scatters the capped hopset edges back via Lenzen routing
(`K = 14`). -/
noncomputable def smallClusterSingleRunProto (V : Type u) [Fintype V] [LinearOrder V]
    (hn1 : 1 ≤ Fintype.card V) (T k : ℕ) (ε_hp Wcap : ℝ) :=
  let gatherStage := carryClique (smallGatherProj (V := V) T)
    (lenzenRoute V 1 hn1 (V × V × ℝ≥0∞)) (fun _ inp L ↦ (inp, L))
  let scatterStage := carryClique (smallScatterProj (V := V) T k ε_hp Wcap)
    (lenzenRoute V 14 hn1 (V × ℝ≥0∞))
    (fun u st L ↦
      let inp := st.1
      let Hnew : V → ℝ≥0∞ := fun v ↦
        if u = v then 0 else min (inp.2.2.2 v) (foldRowMin L v)
      (inp.1 + 1, inp.2.1, inp.2.2.1, Hnew))
  seqClique gatherStage 193 scatterStage

/-- Multi-run small-cluster protocol executing `smallClusterSingleRunProto` sequentially across all
`T` repetitions in `T * 2726` Congested Clique rounds. -/
noncomputable def smallClusterAllRunsProto (V : Type u) [Fintype V] [LinearOrder V]
    (hn1 : 1 ≤ Fintype.card V) (T k : ℕ) (ε_hp Wcap : ℝ) :=
  let initWrap := localClique (V := V)
    (fun (u : V) (inp : (V → ℝ≥0∞) × (V → Fin T → V)) ↦ (0, inp.1, inp.2, botAdj V u))
  let body := repeatClique (smallClusterSingleRunProto V hn1 T k ε_hp Wcap) 2726
  let outWrap := localClique (V := V)
    (fun (_ : V) (st : ℕ × (V → ℝ≥0∞) × (V → Fin T → V) × (V → ℝ≥0∞)) ↦ st.2.2.2)
  seqClique initWrap 0 (seqClique body (T * 2726) outWrap)

private theorem smallClusterSingleRun_correct {V : Type u} [Fintype V] [LinearOrder V]
    (hn1 : 1 ≤ Fintype.card V) {T k : ℕ} (hk : 2 ≤ k) {ε_hp Wcap : ℝ}
    (hε0 : 0 < ε_hp) (hε1 : ε_hp ≤ 1)
    {A : V → V → ℝ≥0∞} (hwA : ∀ ⦃a b : V⦄, (graphOfAdj A).Adj a b → 0 < weightOfAdj A s(a, b))
    (out : V → Fin T → V) (Hprev : V → V → ℝ≥0∞) {t : ℕ} (ht : t < T) (u : V) :
    (smallClusterSingleRunProto V hn1 T k ε_hp Wcap).runClique
        (fun x ↦ (t, A x, out, Hprev x)) 2726 u =
      (t + 1, A u, out, fun v ↦ if u = v then 0 else
        min (Hprev u v)
          (⨅ c : V, smallClusterHPAdj A (runCluster out ⟨t, ht⟩ c) k ε_hp Wcap u v)) := by
  classical
  let n := Fintype.card V
  let tF : Fin T := ⟨t, ht⟩
  let inp : V → ℕ × (V → ℝ≥0∞) × (V → Fin T → V) × (V → ℝ≥0∞) := fun x ↦ (t, A x, out, Hprev x)
  let gatherMsgs : V → List (V × (V × V × ℝ≥0∞)) := fun x ↦
    let C := runCluster out tF (out x tF)
    if C.card < Nat.sqrt n then
      let z := canonicalCenter C ⟨x, self_mem_runCluster out tF x⟩
      C.toList.map fun v ↦ (z, (x, v, A x v))
    else []
  -- Verify Lenzen routing load bounds (`K = 1`) for the gather phase.
  have hgather_send : ∀ x : V, (gatherMsgs x).length ≤ 1 * n := by
    intro x
    dsimp only [gatherMsgs]
    split_ifs with hsm
    · rw [List.length_map, Finset.length_toList, one_mul]
      exact Finset.card_le_univ _
    · simp
  have hgather_recv : ∀ z : V, (routedMultiset gatherMsgs z).card ≤ 1 * n := by
    intro z
    let Cz := runCluster out tF (out z tF)
    have hcard_src : ∀ x : V,
        (Multiset.ofList (((gatherMsgs x).filter fun p ↦ decide (p.1 = z)).map Prod.snd)).card ≤
          if Cz.card < Nat.sqrt n ∧ x ∈ Cz then Cz.card else 0 := by
      intro x
      dsimp only [gatherMsgs]
      split_ifs with hsm hcond
      · have hxCz : out x tF = out z tF := (Finset.mem_filter.mp hcond.2).2
        simp only [Multiset.coe_card, List.length_map]
        exact (List.length_filter_le _ _).trans (by
          rw [List.length_map, Finset.length_toList, hxCz])
      · have hnil : ((runCluster out tF (out x tF)).toList.map fun v ↦
            (canonicalCenter (runCluster out tF (out x tF)) ⟨x, self_mem_runCluster out tF x⟩,
              (x, v, A x v))).filter (fun p ↦ decide (p.1 = z)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro p hp hdec
          rcases List.mem_map.mp hp with ⟨v, _, rfl⟩
          have hz_eq : canonicalCenter (runCluster out tF (out x tF))
              ⟨x, self_mem_runCluster out tF x⟩ = z :=
            decide_eq_true_eq.mp hdec
          have hz_in : z ∈ runCluster out tF (out x tF) :=
            hz_eq ▸ canonicalCenter_mem ⟨x, self_mem_runCluster out tF x⟩
          have hlab : out z tF = out x tF := (Finset.mem_filter.mp hz_in).2
          have hx_in : x ∈ Cz := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hlab.symm⟩
          have hCz_lt : Cz.card < Nat.sqrt n := by dsimp only [Cz]; rw [hlab]; exact hsm
          exact hcond ⟨hCz_lt, hx_in⟩
        rw [hnil]; simp
      · simp
      · simp
    rw [routedMultiset_eq_sum]
    rw [multiset_card_finset_sum]
    calc ∑ x : V, (Multiset.ofList
            (((gatherMsgs x).filter fun p ↦ decide (p.1 = z)).map Prod.snd)).card
        ≤ ∑ x : V, if Cz.card < Nat.sqrt n ∧ x ∈ Cz then Cz.card else 0 :=
          Finset.sum_le_sum fun x _ ↦ hcard_src x
      _ ≤ 1 * n := by
          by_cases hsm : Cz.card < Nat.sqrt n
          · simp only [hsm, true_and, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
              smul_eq_mul, one_mul]
            exact (Nat.mul_le_mul hsm.le hsm.le).trans (Nat.sqrt_le n)
          · simp [hsm]
  -- Evaluate the gather stage (`193 = 13 + 180 * 1` rounds).
  unfold smallClusterSingleRunProto
  rw [show (2726 : ℕ) = 193 + 2533 by norm_num, seqClique_run]
  let L_gath : V → List (V × V × ℝ≥0∞) := fun z ↦
    (lenzenRoute V 1 hn1 (V × V × ℝ≥0∞)).runClique gatherMsgs 193 z
  have hgath_step : ∀ x : V,
      (carryClique (smallGatherProj (V := V) T) (lenzenRoute V 1 hn1 (V × V × ℝ≥0∞))
        (fun _ i L ↦ (i, L))).runClique inp 193 x = (inp x, L_gath x) := by
    intro x
    rw [carryClique_run]
    have hfun : (fun w ↦ smallGatherProj T w (inp w)) = gatherMsgs := by
      funext w; unfold smallGatherProj; dsimp only [inp, gatherMsgs]
      rw [dite_eq_left_of_eq_true (eq_true ht)]
    rw [hfun]
  have hgath_ms : ∀ z : V, Multiset.ofList (L_gath z) = routedMultiset gatherMsgs z := fun z ↦
    lenzen_routing hn1 le_rfl gatherMsgs hgather_send hgather_recv z
  -- For every canonical center `z` of a small cluster `Cz`, `reconClusterAdj (L_gath z)` agrees
  -- identically with `A` on `Cz × Cz`!
  have hrecon_eq : ∀ z : V,
      let Cz := runCluster out tF (out z tF)
      ∀ (hzC : z ∈ Cz), Cz.card < Nat.sqrt n → z = canonicalCenter Cz ⟨z, hzC⟩ →
      ∀ x ∈ Cz, ∀ y ∈ Cz, reconClusterAdj (L_gath z) x y = A x y := by
    intro z Cz hzC hsm hzc x hx y hy
    have hmem_in : (x, y, A x y) ∈ L_gath z := by
      rw [← Multiset.mem_coe, hgath_ms z]
      rw [routedMultiset_eq_sum]
      rw [mem_finset_sum_multiset]
      refine ⟨x, Finset.mem_univ x, ?_⟩
      rw [Multiset.mem_coe, List.mem_map]
      have hlab : out x tF = out z tF := (Finset.mem_filter.mp hx).2
      have hCx : runCluster out tF (out x tF) = Cz := by dsimp only [Cz]; rw [hlab]
      have hsm_x : (runCluster out tF (out x tF)).card < Nat.sqrt n := hCx ▸ hsm
      have hcz_x : canonicalCenter (runCluster out tF (out x tF))
          ⟨x, self_mem_runCluster out tF x⟩ = z := by
        rw [hzc]; congr 1
      refine ⟨(z, (x, y, A x y)), List.mem_filter.mpr ⟨?_, by simp⟩, rfl⟩
      dsimp only [gatherMsgs]
      simp only [hsm_x, ↓reduceIte]
      exact List.mem_map.mpr ⟨y, Finset.mem_toList.mpr (hCx.symm ▸ hy), by rw [hcz_x]⟩
    have hall_A : ∀ e ∈ L_gath z, e.2.2 = A e.1 e.2.1 := by
      intro e he
      rw [← Multiset.mem_coe, hgath_ms z] at he
      rw [routedMultiset_eq_sum] at he
      rcases mem_finset_sum_multiset.mp he with ⟨w, _, hw⟩
      rw [Multiset.mem_coe, List.mem_map] at hw
      rcases hw with ⟨pair, hpair, rfl⟩
      have hp_mem := (List.mem_filter.mp hpair).1
      dsimp only [gatherMsgs] at hp_mem
      split_ifs at hp_mem with hsm_w
      · rcases List.mem_map.mp hp_mem with ⟨v, _, rfl⟩; rfl
      · simp at hp_mem
    unfold reconClusterAdj
    cases hfind : (L_gath z).find? (fun e ↦ decide (e.1 = x ∧ e.2.1 = y)) with
    | none =>
      exfalso
      have hfalse := List.find?_eq_none.mp hfind (x, y, A x y) hmem_in
      simp at hfalse
    | some e =>
      dsimp only
      have he_mem := List.mem_of_find?_eq_some hfind
      have he_pred : e.1 = x ∧ e.2.1 = y := by
        simpa only [decide_eq_true_eq] using List.find?_some hfind
      rw [hall_A e he_mem, he_pred.1, he_pred.2]
  -- Define the exact scatter message list sent by each vertex `z`.
  let scatterMsgs : V → List (V × (V × ℝ≥0∞)) := fun z ↦
    let Cz := runCluster out tF (out z tF)
    if Cz.card < Nat.sqrt n ∧ z = canonicalCenter Cz ⟨z, self_mem_runCluster out tF z⟩ then
      let G_C := (graphOfAdj A).induce (Cz : Set V)
      let w_C := inducedWeight (C := (Cz : Set V)) (weightOfAdj A)
      let res := canonicalHP G_C w_C k ε_hp
      let pairs : Finset (V × V) := (Cz ×ˢ Cz).filter fun p ↦
        if hp : p.1 ∈ Cz ∧ p.2 ∈ Cz then
          p.1 ≠ p.2 ∧ res.1.Adj ⟨p.1, hp.1⟩ ⟨p.2, hp.2⟩ ∧
            res.2 s(⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩) ≤ Wcap
        else False
      pairs.toList.map fun p ↦
        if hp : p.1 ∈ Cz ∧ p.2 ∈ Cz then
          (p.1, (p.2, ENNReal.ofReal (res.2 s(⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩))))
        else (p.1, (p.2, ⊤))
    else []
  -- Prove the protocol's scatter message function equals `scatterMsgs` using `hrecon_eq`!
  have hscatter_eq : ∀ z : V, smallScatterProj T k ε_hp Wcap z (inp z, L_gath z) =
      scatterMsgs z := by
    intro z
    unfold smallScatterProj
    dsimp only [inp, scatterMsgs]
    rw [dite_eq_left_of_eq_true (eq_true ht)]
    split_ifs with hcz
    · have hA_eq := hrecon_eq z (self_mem_runCluster out tF z) hcz.1 hcz.2
      let Cz := runCluster out tF (out z tF)
      have hG_eq : (graphOfAdj (reconClusterAdj (L_gath z))).induce (Cz : Set V) =
          (graphOfAdj A).induce (Cz : Set V) := by
        ext a b
        simp only [SimpleGraph.induce_adj, graphOfAdj_adj_iff, hA_eq a.1 a.2 b.1 b.2,
          hA_eq b.1 b.2 a.1 a.2]
      have hw_eq : inducedWeight (C := (Cz : Set V)) (weightOfAdj (reconClusterAdj (L_gath z))) =
          inducedWeight (C := (Cz : Set V)) (weightOfAdj A) := by
        funext e
        induction e using Sym2.ind with
        | _ a b =>
          rw [inducedWeight_mk, inducedWeight_mk, weightOfAdj_mk, weightOfAdj_mk,
            hA_eq a.1 a.2 b.1 b.2, hA_eq b.1 b.2 a.1 a.2]
      dsimp only [Cz] at hG_eq hw_eq
      rw [hG_eq, hw_eq]
    · rfl
  -- Verify Lenzen routing load bounds (`K = 14`) for the scatter phase!
  have hscatter_send : ∀ z : V, (scatterMsgs z).length ≤ 14 * n := by
    intro z
    dsimp only [scatterMsgs]
    split_ifs with hcz
    · let Cz := runCluster out tF (out z tF)
      let G_C := (graphOfAdj A).induce (Cz : Set V)
      let w_C := inducedWeight (C := (Cz : Set V)) (weightOfAdj A)
      have hwC : ∀ ⦃a b : (Cz : Set V)⦄, G_C.Adj a b → 0 < w_C s(a, b) :=
        fun _ _ h ↦ by dsimp only [w_C]; rw [inducedWeight_mk]; exact hwA h
      have hspec := canonicalHP_spec G_C w_C hwC hk hε0 hε1
      let res := canonicalHP G_C w_C k ε_hp
      rw [List.length_map, Finset.length_toList]
      -- Each undirected edge `{a, b}` of `res.1` produces at most 2 directed pairs `(a, b), (b,
      -- a)`.
      have hcard_pairs : ((Cz ×ˢ Cz).filter fun p ↦
          if hp : p.1 ∈ Cz ∧ p.2 ∈ Cz then
            p.1 ≠ p.2 ∧ res.1.Adj ⟨p.1, hp.1⟩ ⟨p.2, hp.2⟩ ∧
              res.2 s(⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩) ≤ Wcap
          else False).card ≤ 2 * edgeCount res.1 := by
        let f : V × V → Sym2 (Cz : Set V) := fun p ↦
          if hp : p.1 ∈ Cz ∧ p.2 ∈ Cz then s(⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
          else s(⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, rfl⟩⟩,
            ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, rfl⟩⟩)
        let Pset := (Cz ×ˢ Cz).filter fun p ↦
          if hp : p.1 ∈ Cz ∧ p.2 ∈ Cz then
            p.1 ≠ p.2 ∧ res.1.Adj ⟨p.1, hp.1⟩ ⟨p.2, hp.2⟩ ∧
              res.2 s(⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩) ≤ Wcap
          else False
        have hmaps : ∀ p ∈ Pset, f p ∈ res.1.edgeFinset := by
          intro p hp
          have hp_f := Finset.mem_filter.mp hp
          have hmem : p.1 ∈ Cz ∧ p.2 ∈ Cz := Finset.mem_product.mp hp_f.1
          have hcond := hp_f.2
          rw [dite_eq_left_of_eq_true (eq_true hmem)] at hcond
          dsimp only [f]
          rw [dite_eq_left_of_eq_true (eq_true hmem), SimpleGraph.mem_edgeFinset]
          exact hcond.2.1
        have hfiber : ∀ e ∈ res.1.edgeFinset, (Pset.filter fun p ↦ f p = e).card ≤ 2 := by
          intro e _
          induction e using Sym2.ind with
          | _ a b =>
            have hsub : Pset.filter (fun p ↦ f p = s(a, b)) ⊆ {(a.1, b.1), (b.1, a.1)} := by
              intro p hp
              rw [Finset.mem_filter] at hp
              have hmem : p.1 ∈ Cz ∧ p.2 ∈ Cz := Finset.mem_product.mp (Finset.mem_filter.mp hp.1).1
              have hfp := hp.2
              dsimp only [f] at hfp
              rw [dite_eq_left_of_eq_true (eq_true hmem), Sym2.eq_iff] at hfp
              rcases hfp with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Finset.mem_insert.mpr (Or.inl (Prod.ext (congrArg Subtype.val h1)
                  (congrArg Subtype.val h2)))
              · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr
                  (Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2)))
            exact (Finset.card_le_card hsub).trans Finset.card_le_two
        have heq_ec : edgeCount res.1 = res.1.edgeFinset.card := by
          have h1 : (res.1.edgeFinset : Set (Sym2 (Cz : Set V))) = res.1.edgeSet := by ext e; simp
          rw [edgeCount_eq, ← h1, Set.ncard_coe_finset]
        rw [heq_ec]
        calc Pset.card = ∑ e ∈ res.1.edgeFinset, (Pset.filter fun p ↦ f p = e).card := by
              rw [← Finset.card_biUnion]
              · congr 1; ext p
                simp only [Finset.mem_biUnion, Finset.mem_filter]
                exact ⟨fun hp ↦ ⟨f p, hmaps p hp, hp, rfl⟩, fun ⟨_, _, hp, _⟩ ↦ hp⟩
              · intro e₁ _ e₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
                intro p h1 h2
                exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          _ ≤ ∑ _e ∈ res.1.edgeFinset, 2 := Finset.sum_le_sum hfiber
          _ = 2 * res.1.edgeFinset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hedge_le : edgeCount res.1 ≤ 7 * n := by
        have hcardC : Fintype.card (Cz : Set V) = Cz.card := Fintype.card_coe Cz
        have hCz_pos : 1 ≤ Cz.card :=
          Finset.one_le_card.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, rfl⟩⟩
        have hCz_ge1 : (1 : ℝ) ≤ (Cz.card : ℝ) := by exact_mod_cast hCz_pos
        have hexp_le : 1 + 1 / (k : ℝ) ≤ (2 : ℝ) := by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
          have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ hk1 (by positivity)
          linarith
        have hpow_le : (Cz.card : ℝ) ^ (1 + 1 / (k : ℝ)) ≤ (n : ℝ) := by
          calc (Cz.card : ℝ) ^ (1 + 1 / (k : ℝ))
              ≤ (Cz.card : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hCz_ge1 hexp_le
            _ = ((Cz.card * Cz.card : ℕ) : ℝ) := by
                rw [Real.rpow_two, sq]; push_cast; rfl
            _ ≤ (n : ℝ) := by
                exact_mod_cast (Nat.mul_le_mul hcz.1.le hcz.1.le).trans (Nat.sqrt_le n)
        have hR : (edgeCount res.1 : ℝ) ≤ (7 * n : ℕ) := by
          have h2 := hspec.2
          rw [hcardC] at h2
          push_cast; linarith
        exact_mod_cast hR
      exact hcard_pairs.trans (by omega)
    · simp
  have hscatter_recv : ∀ v : V, (routedMultiset scatterMsgs v).card ≤ 14 * n := by
    intro v
    let Cv := runCluster out tF (out v tF)
    have hvC : v ∈ Cv := Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩
    let zv := canonicalCenter Cv ⟨v, hvC⟩
    have hzero : ∀ z : V, z ≠ zv →
        ((scatterMsgs z).filter fun p ↦ decide (p.1 = v)) = [] := by
      intro z hzne
      rw [List.filter_eq_nil_iff]
      intro p hp hdec
      have hp1 : p.1 = v := decide_eq_true_eq.mp hdec
      dsimp only [scatterMsgs] at hp
      split_ifs at hp with hcz
      · rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
        rw [Finset.mem_toList, Finset.mem_filter, Finset.mem_product] at hq
        have hq1 : q.1 = v := by
          rw [dite_eq_left_of_eq_true (eq_true hq.1)] at hp1
          exact hp1
        have hv_in_z : v ∈ runCluster out tF (out z tF) := hq1 ▸ hq.1.1
        have hlab : out v tF = out z tF := (Finset.mem_filter.mp hv_in_z).2
        have hCv_eq : runCluster out tF (out z tF) = Cv := by dsimp only [Cv]; rw [hlab]
        apply hzne
        rw [hcz.2]
        dsimp only [zv]
        congr 1
      · simp at hp
    rw [routedMultiset_eq_sum]
    rw [multiset_card_finset_sum, Finset.sum_eq_single zv]
    · simp only [Multiset.coe_card, List.length_map]
      exact (List.length_filter_le _ _).trans (hscatter_send zv)
    · intro z _ hzne; rw [hzero z hzne]; simp
    · intro h; exact absurd (Finset.mem_univ zv) h
  -- Evaluate the scatter stage (`2533 = 13 + 180 * 14` rounds)!
  rw [show (carryClique (smallGatherProj (V := V) T) (lenzenRoute V 1 hn1 (V × V × ℝ≥0∞))
      (fun _ i L ↦ (i, L))).runClique inp 193 =
      fun x ↦ (inp x, L_gath x) from funext hgath_step]
  rw [carryClique_run]
  rw [show (fun z ↦ smallScatterProj T k ε_hp Wcap z (inp z, L_gath z)) = scatterMsgs from
    funext hscatter_eq]
  have hL_ms : Multiset.ofList ((lenzenRoute V 14 hn1 (V × ℝ≥0∞)).runClique scatterMsgs 2533 u) =
      routedMultiset scatterMsgs u :=
    lenzen_routing hn1 (by omega) scatterMsgs hscatter_send hscatter_recv u
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  funext v
  by_cases huv : u = v
  · simp [huv]
  · simp only [huv, ↓reduceIte]
    congr 1
    rw [foldRowMin_eq_iInf]
    let Cu := runCluster out tF (out u tF)
    have huC : u ∈ Cu := Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩
    let zu := canonicalCenter Cu ⟨u, huC⟩
    have hzu_in : zu ∈ Cu := canonicalCenter_mem ⟨u, huC⟩
    have hzu_lab : out zu tF = out u tF := (Finset.mem_filter.mp hzu_in).2
    have hCzu : runCluster out tF (out zu tF) = Cu := by dsimp only [Cu]; rw [hzu_lab]
    -- Show the infimum over received messages equals `smallClusterHPAdj A Cu ... u v`, which
    -- in turn equals `⨅ c : V, smallClusterHPAdj A (runCluster out tF c) ... u v`!
    have hiInf_c : (⨅ c : V, smallClusterHPAdj A (runCluster out tF c) k ε_hp Wcap u v) =
        smallClusterHPAdj A Cu k ε_hp Wcap u v := by
      refine le_antisymm (iInf_le _ (out u tF)) (le_iInf fun c ↦ ?_)
      by_cases hc : c = out u tF
      · subst hc; exact le_rfl
      · have hnu : ¬ ((runCluster out tF c).card < Nat.sqrt (Fintype.card V) ∧
            u ∈ runCluster out tF c ∧ v ∈ runCluster out tF c) := by
          intro h; exact hc (Finset.mem_filter.mp h.2.1).2.symm
        rw [smallClusterHPAdj_eq_top_of_not_mem A (runCluster out tF c) k ε_hp Wcap huv hnu]
        exact le_top
    rw [hiInf_c]
    have hmem_L_iff : ∀ p : V × ℝ≥0∞,
        p ∈ (lenzenRoute V 14 hn1 (V × ℝ≥0∞)).runClique scatterMsgs 2533 u ↔
          p ∈ routedMultiset scatterMsgs u := fun p ↦ by
      rw [← Multiset.mem_coe, hL_ms]
    refine le_antisymm ?_ ?_
    · by_cases hc : Cu.card < Nat.sqrt (Fintype.card V) ∧ u ∈ Cu ∧ v ∈ Cu
      · by_cases hres :
            let res := canonicalHP ((graphOfAdj A).induce (Cu : Set V))
              (inducedWeight (C := (Cu : Set V)) (weightOfAdj A)) k ε_hp
            res.1.Adj ⟨u, hc.2.1⟩ ⟨v, hc.2.2⟩ ∧ res.2 s(⟨u, hc.2.1⟩, ⟨v, hc.2.2⟩) ≤ Wcap
        · rw [smallClusterHPAdj_of_adj A Cu k ε_hp Wcap huv hc hres]
          refine iInf₂_le_of_le (v, ENNReal.ofReal _) ?_ (iInf_le _ rfl)
          rw [hmem_L_iff]
          rw [routedMultiset_eq_sum]
          rw [mem_finset_sum_multiset]
          refine ⟨zu, Finset.mem_univ zu, ?_⟩
          rw [Multiset.mem_coe, List.mem_map]
          have hcz : (runCluster out tF (out zu tF)).card < Nat.sqrt n ∧
              zu = canonicalCenter (runCluster out tF (out zu tF))
                ⟨zu, self_mem_runCluster out tF zu⟩ := by
            refine ⟨hCzu.symm ▸ hc.1, ?_⟩
            dsimp only [zu]; congr 1; exact hCzu.symm
          have hmem_pair : (u, v) ∈ ((runCluster out tF (out zu tF)) ×ˢ
              (runCluster out tF (out zu tF))).filter (fun p ↦
                if hp : p.1 ∈ runCluster out tF (out zu tF) ∧ p.2 ∈ runCluster out tF (out zu tF)
                then p.1 ≠ p.2 ∧
                  (canonicalHP ((graphOfAdj A).induce _)
                    (inducedWeight (weightOfAdj A)) k ε_hp).1.Adj
                    ⟨p.1, hp.1⟩ ⟨p.2, hp.2⟩ ∧
                  (canonicalHP ((graphOfAdj A).induce _) (inducedWeight (weightOfAdj A)) k ε_hp).2
                    s(⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩) ≤ Wcap
                else False) := by
            rw [Finset.mem_filter, Finset.mem_product]
            have huv_in : u ∈ runCluster out tF (out zu tF) ∧ v ∈ runCluster out tF (out zu tF) :=
              ⟨hCzu.symm ▸ hc.2.1, hCzu.symm ▸ hc.2.2⟩
            refine ⟨huv_in, ?_⟩
            rw [dite_eq_left_of_eq_true (eq_true huv_in)]
            refine ⟨huv, ?_⟩
            have hgoal : ∀ (C' : Finset V) (hEq : C' = Cu) (hu' : u ∈ C') (hv' : v ∈ C'),
                (canonicalHP ((graphOfAdj A).induce (C' : Set V))
                  (inducedWeight (weightOfAdj A)) k ε_hp).1.Adj ⟨u, hu'⟩ ⟨v, hv'⟩ ∧
                (canonicalHP ((graphOfAdj A).induce (C' : Set V))
                  (inducedWeight (weightOfAdj A)) k ε_hp).2 s(⟨u, hu'⟩, ⟨v, hv'⟩) ≤ Wcap := by
              rintro C' rfl hu' hv'; exact hres
            exact hgoal _ hCzu huv_in.1 huv_in.2
          refine ⟨(u, (v, ENNReal.ofReal _)), List.mem_filter.mpr ⟨?_, by simp⟩, rfl⟩
          dsimp only [scatterMsgs]
          rw [ite_eq_left_iff.mpr fun h ↦ (h hcz).elim]
          refine List.mem_map.mpr ⟨(u, v), Finset.mem_toList.mpr hmem_pair, ?_⟩
          have huv_in : u ∈ runCluster out tF (out zu tF) ∧ v ∈ runCluster out tF (out zu tF) :=
            ⟨hCzu.symm ▸ hc.2.1, hCzu.symm ▸ hc.2.2⟩
          rw [dite_eq_left_of_eq_true (eq_true huv_in)]
          have hval_eq : ∀ (C' : Finset V) (hEq : C' = Cu) (hu' : u ∈ C') (hv' : v ∈ C'),
              (canonicalHP ((graphOfAdj A).induce (C' : Set V))
                (inducedWeight (weightOfAdj A)) k ε_hp).2 s(⟨u, hu'⟩, ⟨v, hv'⟩) =
              (canonicalHP ((graphOfAdj A).induce (Cu : Set V))
                (inducedWeight (weightOfAdj A)) k ε_hp).2 s(⟨u, hc.2.1⟩, ⟨v, hc.2.2⟩) := by
            rintro C' rfl _ _; rfl
          rw [hval_eq _ hCzu huv_in.1 huv_in.2]
        · rw [smallClusterHPAdj_eq_top_of_not_adj A Cu k ε_hp Wcap huv hc hres]; exact le_top
      · rw [smallClusterHPAdj_eq_top_of_not_mem A Cu k ε_hp Wcap huv hc]; exact le_top
    · refine le_iInf fun p ↦ le_iInf fun hp ↦ le_iInf fun hpv ↦ ?_
      rw [hmem_L_iff] at hp
      rw [routedMultiset_eq_sum] at hp
      rcases mem_finset_sum_multiset.mp hp with ⟨z, _, hz⟩
      rw [Multiset.mem_coe, List.mem_map] at hz
      rcases hz with ⟨pair, hpair, rfl⟩
      have hpair_f := List.mem_filter.mp hpair
      have hpair1 : pair.1 = u := decide_eq_true_eq.mp hpair_f.2
      have hp_sc := hpair_f.1
      dsimp only [scatterMsgs] at hp_sc
      split_ifs at hp_sc with hcz
      · rcases List.mem_map.mp hp_sc with ⟨⟨q1, q2⟩, hq, hq_eq⟩
        rw [Finset.mem_toList, Finset.mem_filter, Finset.mem_product] at hq
        have hq_mem : q1 ∈ runCluster out tF (out z tF) ∧ q2 ∈ runCluster out tF (out z tF) :=
          hq.1
        have hq_cond := hq.2
        rw [dite_eq_left_of_eq_true (eq_true hq_mem)] at hq_cond
        rw [dite_eq_left_of_eq_true (eq_true hq_mem)] at hq_eq
        have hq1 : q1 = u := by rw [← hq_eq] at hpair1; exact hpair1
        have hq2 : q2 = v := by rw [← hq_eq] at hpv; exact hpv
        have hval : pair.2.2 = ENNReal.ofReal
            ((canonicalHP ((graphOfAdj A).induce (runCluster out tF (out z tF) : Set V))
              (inducedWeight (weightOfAdj A)) k ε_hp).2
              s(⟨q1, hq_mem.1⟩, ⟨q2, hq_mem.2⟩)) := by rw [← hq_eq]
        rcases hq1.symm with rfl
        rcases hq2.symm with rfl
        have hlab_z : out u tF = out z tF := (Finset.mem_filter.mp hq_mem.1).2
        have hCz_eq : Cu = runCluster out tF (out z tF) := by dsimp only [Cu]; rw [hlab_z]
        rw [hval]
        have hstep : ∀ (C' : Finset V) (hEq : Cu = C')
            (hm : u ∈ C' ∧ v ∈ C')
            (hsz : C'.card < Nat.sqrt (Fintype.card V))
            (hcnd : (canonicalHP ((graphOfAdj A).induce (C' : Set V))
                (inducedWeight (weightOfAdj A)) k ε_hp).1.Adj ⟨u, hm.1⟩ ⟨v, hm.2⟩ ∧
              (canonicalHP ((graphOfAdj A).induce (C' : Set V))
                (inducedWeight (weightOfAdj A)) k ε_hp).2 s(⟨u, hm.1⟩, ⟨v, hm.2⟩) ≤ Wcap),
            smallClusterHPAdj A Cu k ε_hp Wcap u v ≤
              ENNReal.ofReal ((canonicalHP ((graphOfAdj A).induce (C' : Set V))
                (inducedWeight (weightOfAdj A)) k ε_hp).2 s(⟨u, hm.1⟩, ⟨v, hm.2⟩)) := by
          rintro C' rfl hm hsz hcnd
          have hc_all : Cu.card < Nat.sqrt (Fintype.card V) ∧ u ∈ Cu ∧ v ∈ Cu :=
            ⟨hsz, hm.1, hm.2⟩
          rw [smallClusterHPAdj_of_adj A Cu k ε_hp Wcap huv hc_all hcnd]
        exact hstep _ hCz_eq hq_mem hcz.1 hq_cond.2
      · simp at hp_sc

/-- Exactness of `smallClusterAllRunsProto`: in `T * 2726` Congested Clique rounds, every node `u`
computes the exact row `scaleSmallAdj A out k ε_hp Wcap u`. -/
theorem smallClusterAllRunsProto_run {V : Type u} [Fintype V] [LinearOrder V]
    (hn1 : 1 ≤ Fintype.card V) (T : ℕ) {k : ℕ} (hk : 2 ≤ k) {ε_hp Wcap : ℝ}
    (hε0 : 0 < ε_hp) (hε1 : ε_hp ≤ 1)
    {A : V → V → ℝ≥0∞} (hwA : ∀ ⦃a b : V⦄, (graphOfAdj A).Adj a b → 0 < weightOfAdj A s(a, b))
    (out : V → Fin T → V) (u : V) :
    (smallClusterAllRunsProto V hn1 T k ε_hp Wcap).runClique (fun x ↦ (A x, out)) (T * 2726) u =
      scaleSmallAdj A out k ε_hp Wcap u := by
  unfold smallClusterAllRunsProto
  trans ((seqClique (localClique (V := V) (fun (u : V) (inp : (V → ℝ≥0∞) × (V → Fin T → V)) ↦
      (0, inp.1, inp.2, botAdj V u))) 0
      (seqClique (repeatClique (smallClusterSingleRunProto V hn1 T k ε_hp Wcap) 2726) (T * 2726)
        (localClique (V := V) (fun (_ : V) (st : ℕ × (V → ℝ≥0∞) × (V → Fin T → V) × (V → ℝ≥0∞)) ↦
          st.2.2.2)))).runClique (fun x ↦ (A x, out)) (0 + (T * 2726 + 0)) u)
  · congr 1; omega
  rw [seqClique_run, seqClique_run]
  simp only [localClique_run]
  rw [repeatClique_run _ (by omega)]
  let step := fun f ↦ (smallClusterSingleRunProto V hn1 T k ε_hp Wcap).runClique f 2726
  have hiter : ∀ m ≤ T, ∀ x : V,
      (step^[m] (fun y ↦ (0, A y, out, botAdj V y))) x =
        (m, A x, out, fun v ↦ if x = v then 0 else
          ⨅ (t : Fin T) (_ : t.val < m) (c : V),
            smallClusterHPAdj A (runCluster out t c) k ε_hp Wcap x v) := by
    intro m
    induction m with
    | zero =>
      intro _ x
      rw [Function.iterate_zero_apply]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
      funext v
      by_cases hxv : x = v
      · subst hxv; simp [botAdj_self]
      · simp [hxv, botAdj_ne hxv]
    | succ m ih =>
      intro hmT x
      rw [Function.iterate_succ_apply']
      have hprev : step^[m] (fun y ↦ (0, A y, out, botAdj V y)) =
          fun y ↦ (m, A y, out, fun v ↦ if y = v then 0 else
            ⨅ (t : Fin T) (_ : t.val < m) (c : V),
              smallClusterHPAdj A (runCluster out t c) k ε_hp Wcap y v) :=
        funext (ih (by omega))
      rw [hprev]
      dsimp only [step]
      rw [smallClusterSingleRun_correct hn1 hk hε0 hε1 hwA out _ (by omega) x]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
      funext v
      by_cases hxv : x = v
      · simp [hxv]
      · simp only [hxv, ↓reduceIte]
        refine le_antisymm ?_ ?_
        · refine le_iInf fun t ↦ le_iInf fun htm ↦ le_iInf fun c ↦ ?_
          by_cases htm' : t.val < m
          · exact (min_le_left _ _).trans (iInf_le_of_le t (iInf_le_of_le htm' (iInf_le _ c)))
          · have ht_eq : t = ⟨m, by omega⟩ := Fin.ext (show t.val = m by omega)
            rw [ht_eq]
            exact (min_le_right _ _).trans (iInf_le _ c)
        · refine le_min ?_ ?_
          · refine le_iInf fun t ↦ le_iInf fun htm ↦ le_iInf fun c ↦
              iInf_le_of_le t (iInf_le_of_le (Nat.lt_succ_of_lt htm) (iInf_le _ c))
          · refine le_iInf fun c ↦
              iInf_le_of_le ⟨m, by omega⟩ (iInf_le_of_le (Nat.lt_succ_self m) (iInf_le _ c))
  have hinit_eq : (localClique (V := V) (fun (u : V) (inp : (V → ℝ≥0∞) × (V → Fin T → V)) ↦
      (0, inp.1, inp.2, botAdj V u))).runClique (fun x ↦ (A x, out)) 0 =
      fun y ↦ (0, A y, out, botAdj V y) := funext fun y ↦ localClique_run _ _ y
  rw [hinit_eq]
  change (step^[T] (fun y ↦ (0, A y, out, botAdj V y)) u).2.2.2 = _
  rw [hiter T le_rfl u]
  funext v
  by_cases huv : u = v
  · subst huv; simp [scaleSmallAdj_self]
  · rw [scaleSmallAdj_of_ne A out k ε_hp Wcap huv]
    simp only [huv, ↓reduceIte]
    refine iInf_congr fun t ↦ ?_
    simp [t.isLt]

/-! ### Sub-Protocol 4: Big-Cluster Stars via Source Detection (`multiBatchMinPlus`) -/

/-- Canonical rank-based slot assignment of a subset `B : Finset V` into `Fin C × Fin ⌊√n⌋` using
`[LinearOrder V]`. -/
def rankSubsetIdx {V : Type u} [Fintype V] [LinearOrder V]
    (C : ℕ) (B : Finset V) (u : V) : Option (Fin C × Fin (Nat.sqrt (Fintype.card V))) :=
  let rk := (B.filter fun v ↦ v < u).card
  if h : u ∈ B ∧ rk < C * Nat.sqrt (Fintype.card V) then
    some (finProdFinEquiv.symm ⟨rk, h.2⟩)
  else none

/-- Injectivity of `rankSubsetIdx` on assigned slots. -/
theorem rankSubsetIdx_inj {V : Type u} [Fintype V] [LinearOrder V] (C : ℕ) (B : Finset V)
    {u₁ u₂ : V} {p : Fin C × Fin (Nat.sqrt (Fintype.card V))}
    (h1 : rankSubsetIdx C B u₁ = some p) (h2 : rankSubsetIdx C B u₂ = some p) : u₁ = u₂ := by
  unfold rankSubsetIdx at h1 h2
  dsimp only at h1 h2
  split_ifs at h1 with hc1
  split_ifs at h2 with hc2
  have heq := finProdFinEquiv.symm.injective ((Option.some.inj h1).trans (Option.some.inj h2).symm)
  have hrk : (B.filter fun v ↦ v < u₁).card = (B.filter fun v ↦ v < u₂).card :=
    congrArg Fin.val heq
  rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
  · have hltc : (B.filter fun v ↦ v < u₁).card < (B.filter fun v ↦ v < u₂).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun v hv ↦ ?_, fun hEq ↦ ?_⟩)
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1,
          lt_trans (Finset.mem_filter.mp hv).2 hlt⟩
      · have hm : u₁ ∈ B.filter fun v ↦ v < u₂ := Finset.mem_filter.mpr ⟨hc1.1, hlt⟩
        rw [← hEq] at hm
        exact lt_irrefl u₁ (Finset.mem_filter.mp hm).2
    omega
  · rfl
  · have hltc : (B.filter fun v ↦ v < u₂).card < (B.filter fun v ↦ v < u₁).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun v hv ↦ ?_, fun hEq ↦ ?_⟩)
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1,
          lt_trans (Finset.mem_filter.mp hv).2 hgt⟩
      · have hm : u₂ ∈ B.filter fun v ↦ v < u₁ := Finset.mem_filter.mpr ⟨hc2.1, hgt⟩
        rw [← hEq] at hm
        exact lt_irrefl u₂ (Finset.mem_filter.mp hm).2
    omega

/-- Every member of `B` receives a valid slot under `rankSubsetIdx` whenever `|B| ≤ C * ⌊√n⌋`. -/
theorem rankSubsetIdx_some_of_card_le {V : Type u} [Fintype V] [LinearOrder V]
    (C : ℕ) (B : Finset V) (hcard : B.card ≤ C * Nat.sqrt (Fintype.card V))
    {u : V} (hu : u ∈ B) : ∃ p, rankSubsetIdx C B u = some p := by
  have hlt : (B.filter fun v ↦ v < u).card < B.card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
    intro hEq
    have hm : u ∈ B.filter fun v ↦ v < u := hEq.symm ▸ hu
    exact lt_irrefl u (Finset.mem_filter.mp hm).2
  have hc : u ∈ B ∧ (B.filter fun v ↦ v < u).card < C * Nat.sqrt (Fintype.card V) :=
    ⟨hu, lt_of_lt_of_le hlt hcard⟩
  unfold rankSubsetIdx
  dsimp only
  exact ⟨finProdFinEquiv.symm ⟨_, hc.2⟩, by rw [dite_eq_left_of_eq_true (eq_true hc)]⟩

/-- Congested Clique protocol computing `scaleStarAdj A out ℓ_bf Wcap` in
`(3 * T) * (32 + 13 * ℓ_bf) + 1` rounds via `multiBatchMinPlus` plus 1 symmetrization round. -/
noncomputable def scaleStarProto (V : Type u) [Fintype V] [LinearOrder V]
    (hn1 : 1 ≤ Fintype.card V) (T ℓ_bf : ℕ) (Wcap : ℝ) :=
  let stage1 := carryClique
    (fun (u : V) (inp : (V → ℝ≥0∞) × (V → Fin T → V)) ↦
      (inp.1, fun b i ↦ if rankSubsetIdx (3 * T) (bigCentersOf inp.2) u = some (b, i)
        then (0 : ℝ≥0∞) else ⊤))
    (multiBatchMinPlus V hn1 MinPlusAlg.ennreal (3 * T) ℓ_bf)
    (fun _ inp dists ↦
      (inp.2, fun v ↦ match rankSubsetIdx (3 * T) (bigCentersOf inp.2) v with
        | some (b, i) => dists b i
        | none => ⊤))
  let stage2 := oneRoundClique
    (fun (_ : V) (st : (V → Fin T → V) × (V → ℝ≥0∞)) (v : V) ↦ st.2 v)
    (fun (u : V) (st : (V → Fin T → V) × (V → ℝ≥0∞)) (inbox : V → ℝ≥0∞) (v : V) ↦ by
      classical
      let out := st.1
      let d := min (st.2 v) (inbox v)
      exact if u = v then 0
        else if (∃ (t : Fin T) (c : V) (h : (runCluster out t c).Nonempty),
            Nat.sqrt (Fintype.card V) ≤ (runCluster out t c).card ∧
            ((u = canonicalCenter _ h ∧ v ∈ runCluster out t c) ∨
             (v = canonicalCenter _ h ∧ u ∈ runCluster out t c))) ∧
            d ≤ ENNReal.ofReal Wcap then d else ⊤)
  seqClique stage1 ((3 * T) * (32 + 13 * ℓ_bf)) stage2

/-- Exactness of `scaleStarProto`: computes `scaleStarAdj A out ℓ_bf Wcap` at every node `u`. -/
theorem scaleStarProto_run {V : Type u} [Fintype V] [LinearOrder V]
    (hn1 : 1 ≤ Fintype.card V) (T ℓ_bf : ℕ) (Wcap : ℝ)
    {A : V → V → ℝ≥0∞} (hAsym : ∀ u v, A u v = A v u) (hAdiag : ∀ u, A u u = 0)
    (out : V → Fin T → V) (u : V) :
    (scaleStarProto V hn1 T ℓ_bf Wcap).runClique (fun x ↦ (A x, out))
        ((3 * T) * (32 + 13 * ℓ_bf) + 1) u =
      scaleStarAdj A out ℓ_bf Wcap u := by
  classical
  let Gκ := graphOfAdj A
  let wκ := weightOfAdj A
  have hwκ0 : ∀ ⦃a b : V⦄, Gκ.Adj a b → 0 ≤ wκ s(a, b) := fun _ _ _ ↦ by
    dsimp only [wκ]; rw [weightOfAdj_mk]; exact ENNReal.toReal_nonneg
  have hA_eq : adjWeight Gκ wκ = A := adjWeight_graphOfAdj hAsym hAdiag
  have hBcard : (bigCentersOf out).card ≤ (3 * T) * Nat.sqrt (Fintype.card V) :=
    card_bigCentersOf_le hn1 out
  -- Every vertex `x` computes `hopDist Gκ wκ ℓ_bf x z` for every `z ∈ bigCentersOf out`.
  have hdist_eq : ∀ (x z : V), z ∈ bigCentersOf out →
      (match rankSubsetIdx (3 * T) (bigCentersOf out) z with
        | some (b, i) =>
          (multiBatchMinPlus V hn1 MinPlusAlg.ennreal (3 * T) ℓ_bf).runClique
            (fun y ↦ (A y, fun b' i' ↦ if rankSubsetIdx (3 * T) (bigCentersOf out) y = some (b', i')
              then (0 : ℝ≥0∞) else ⊤))
            ((3 * T) * (32 + 13 * ℓ_bf)) x b i
        | none => ⊤) =
      hopDist Gκ wκ ℓ_bf x z := by
    intro x z hz
    obtain ⟨⟨b, i⟩, hbi⟩ := rankSubsetIdx_some_of_card_le (3 * T) (bigCentersOf out) hBcard hz
    rw [hbi]
    dsimp only
    rw [multiBatchMinPlus_correct hn1 MinPlusAlg.ennreal (3 * T) ℓ_bf]
    have hiter : ∀ h y,
        ((minPlusStep MinPlusAlg.ennreal A)^[h]
          (fun v' ↦ if rankSubsetIdx (3 * T) (bigCentersOf out) v' = some (b, i)
            then (0 : ℝ≥0∞) else ⊤)) y =
        hopDist Gκ wκ h y z := by
      intro h
      induction h with
      | zero =>
        intro y
        rw [Function.iterate_zero_apply, hopDist_zero Gκ wκ]
        by_cases hyz : y = z
        · subst hyz; simp [hbi]
        · have hne : rankSubsetIdx (3 * T) (bigCentersOf out) y ≠ some (b, i) :=
            fun hy ↦ hyz (rankSubsetIdx_inj (3 * T) (bigCentersOf out) hy hbi)
          simp [hyz, hne]
      | succ h ih =>
        intro y
        rw [Function.iterate_succ_apply', minPlusStep_ennreal hn1, hopDist_succ hwκ0]
        refine iInf_congr fun w ↦ ?_
        rw [ih w, hA_eq]
    exact hiter ℓ_bf x
  have hdist_ge : ∀ (x z : V),
      hopDist Gκ wκ ℓ_bf x z ≤
        (match rankSubsetIdx (3 * T) (bigCentersOf out) z with
          | some (b, i) =>
            (multiBatchMinPlus V hn1 MinPlusAlg.ennreal (3 * T) ℓ_bf).runClique
              (fun y ↦ (A y, fun b' i' ↦
                if rankSubsetIdx (3 * T) (bigCentersOf out) y = some (b', i')
                then (0 : ℝ≥0∞) else ⊤))
              ((3 * T) * (32 + 13 * ℓ_bf)) x b i
          | none => ⊤) := by
    intro x z
    by_cases hz : z ∈ bigCentersOf out
    · rw [hdist_eq x z hz]
    · have hnone : rankSubsetIdx (3 * T) (bigCentersOf out) z = none := by
        unfold rankSubsetIdx; dsimp only; simp [hz]
      rw [hnone]; exact le_top
  unfold scaleStarProto
  rw [seqClique_run, oneRoundClique_run]
  simp only [carryClique_run]
  funext v
  by_cases huv : u = v
  · subst huv; simp [scaleStarAdj_self]
  · simp only [huv, ↓reduceIte]
    by_cases hex : ∃ (t : Fin T) (c : V) (h : (runCluster out t c).Nonempty),
        Nat.sqrt (Fintype.card V) ≤ (runCluster out t c).card ∧
        ((u = canonicalCenter _ h ∧ v ∈ runCluster out t c) ∨
         (v = canonicalCenter _ h ∧ u ∈ runCluster out t c))
    · have hd_eq : min
          (match rankSubsetIdx (3 * T) (bigCentersOf out) v with
            | some (b, i) =>
              (multiBatchMinPlus V hn1 MinPlusAlg.ennreal (3 * T) ℓ_bf).runClique
                (fun y ↦ (A y, fun b' i' ↦
                  if rankSubsetIdx (3 * T) (bigCentersOf out) y = some (b', i')
                  then (0 : ℝ≥0∞) else ⊤))
                ((3 * T) * (32 + 13 * ℓ_bf)) u b i
            | none => ⊤)
          (match rankSubsetIdx (3 * T) (bigCentersOf out) u with
            | some (b, i) =>
              (multiBatchMinPlus V hn1 MinPlusAlg.ennreal (3 * T) ℓ_bf).runClique
                (fun y ↦ (A y, fun b' i' ↦
                  if rankSubsetIdx (3 * T) (bigCentersOf out) y = some (b', i')
                  then (0 : ℝ≥0∞) else ⊤))
                ((3 * T) * (32 + 13 * ℓ_bf)) v b i
            | none => ⊤) =
          hopDist Gκ wκ ℓ_bf u v := by
        rcases hex with ⟨t, c, hne, hbig, ⟨hu_eq, _⟩ | ⟨hv_eq, _⟩⟩
        · have hu_big : u ∈ bigCentersOf out :=
            mem_bigCentersOf_iff.mpr ⟨t, c, hne, hbig, hu_eq.symm⟩
          rw [hdist_eq v u hu_big, hopDist_comm Gκ wκ ℓ_bf v u]
          exact min_eq_right (hdist_ge u v)
        · have hv_big : v ∈ bigCentersOf out :=
            mem_bigCentersOf_iff.mpr ⟨t, c, hne, hbig, hv_eq.symm⟩
          rw [hdist_eq u v hv_big]
          exact min_eq_left (hopDist_comm Gκ wκ ℓ_bf v u ▸ hdist_ge v u)
      simp only [hex, true_and, hd_eq]
      by_cases hcap : hopDist Gκ wκ ℓ_bf u v ≤ ENNReal.ofReal Wcap
      · simp only [hcap, ↓reduceIte]
        exact (scaleStarAdj_eq_hopDist A out ℓ_bf Wcap huv hex hcap).symm
      · simp only [hcap, ↓reduceIte]
        exact (scaleStarAdj_eq_top_of_not A out ℓ_bf Wcap huv (fun h ↦ hcap h.2)).symm
    · simp only [hex, false_and, ↓reduceIte]
      exact (scaleStarAdj_eq_top_of_not A out ℓ_bf Wcap huv (fun h ↦ hex h.1)).symm

/-! ### Sub-Protocol 5: Big-Center Clique via Congested Clique MSSP -/

/-- Congested Clique protocol computing `scaleBigCliqueAdj out est Wcap` in
`msspRounds n C_mssp h_mssp + 1` rounds via `msspCliqueProto` plus 1 symmetrization round. -/
noncomputable def scaleBigCliqueProto (V : Type u) [Fintype V] [LinearOrder V]
    (hn1 : 1 ≤ Fintype.card V) (T C_mssp : ℕ) (hC : 1 ≤ C_mssp) (h_mssp : ℕ) (Wcap : ℝ) :=
  let stage1 := carryClique
    (fun (u : V) (inp : (V → ℝ≥0∞) × (V → Fin T → V) × Bool) ↦
      (inp.1, inp.2.2, decide (u ∈ bigCentersOf inp.2.1)))
    (msspCliqueProto V hn1 C_mssp hC h_mssp)
    (fun _ inp est ↦ (inp.2.1, est))
  let stage2 := oneRoundClique
    (fun (_ : V) (st : (V → Fin T → V) × (V → ℝ≥0∞)) (v : V) ↦ st.2 v)
    (fun (u : V) (st : (V → Fin T → V) × (V → ℝ≥0∞)) (inbox : V → ℝ≥0∞) (v : V) ↦
      if u = v then 0
      else if u ∈ bigCentersOf st.1 ∧ v ∈ bigCentersOf st.1 ∧
          min (st.2 v) (inbox v) ≤ ENNReal.ofReal Wcap then
        min (st.2 v) (inbox v)
      else ⊤)
  seqClique stage1 (msspRounds (Fintype.card V) C_mssp h_mssp) stage2

/-- Exactness of `scaleBigCliqueProto`: outputs `scaleBigCliqueAdj out est Wcap` at every node. -/
theorem scaleBigCliqueProto_run {V : Type u} [Fintype V] [LinearOrder V]
    (hn1 : 1 ≤ Fintype.card V) (T C_mssp : ℕ) (hC : 1 ≤ C_mssp) (h_mssp : ℕ) (Wcap : ℝ)
    (A : V → V → ℝ≥0∞) (out : V → Fin T → V) (o : V → Bool) (u : V) :
    let est := (msspCliqueProto V hn1 C_mssp hC h_mssp).runClique
      (fun v ↦ (A v, o v, decide (v ∈ bigCentersOf out)))
      (msspRounds (Fintype.card V) C_mssp h_mssp)
    (scaleBigCliqueProto V hn1 T C_mssp hC h_mssp Wcap).runClique
        (fun v ↦ (A v, out, o v)) (msspRounds (Fintype.card V) C_mssp h_mssp + 1) u =
      scaleBigCliqueAdj out est Wcap u := by
  intro est
  unfold scaleBigCliqueProto
  rw [seqClique_run, oneRoundClique_run]
  simp only [carryClique_run]
  rfl


end Papers.arxiv_1911_07154

end
