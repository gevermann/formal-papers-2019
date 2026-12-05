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

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_1911_07154.SourceDetection

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial `m`-Nearest-Neighbor Distance Squaring and Repetition Combinator

This module establishes the combinatorial foundation for Phase 1 of the Congested Clique
`(1 + ε)`-approximate multi-source shortest path (`MSSP`) algorithm (`lem:MSSP`, `main.tex:179-181`,
Censor-Hillel et al. 2019) in Yasamin Nazari, *Sparse Hopsets in Congested Clique*
(`arXiv:1911.07154`):

* `repeatClique`: repeat any `R`-round `CongestedCliqueProtocol` `T` times in `T * R` rounds
  without enlarging the message alphabet.
* `topM`: deterministic tie-broken `m`-nearest-vertex selection (`|topM d m| ≤ m`).
* `sqStep`: one combinatorial `m`-nearest distance-squaring update, reaching exact shortest-path
  distances on all rank-`≤ m` pairs after `Nat.clog 2 n` iterations (`sqStep_clog_exact`).
* `sqAugGraph`, `sqAugWeight`: the symmetrized augmented graph `G₁ = G ⊔ H_small` in which every
  vertex `v ∈ topM (graphDist G w u) m` is reached in at most `2` hops with exact distance
  (`sqAug_two_hop_eq_of_mem_topM`), even under arbitrary distance ties.

## Main definitions

* `repeatClique`: fixed-round protocol repetition combinator.
* `distLt`, `distRank`, `topM`: deterministic tie-broken `m`-nearest selection.
* `sqStep`, `sqSymEntry`, `sqAugGraph`, `sqAugWeight`: distance squaring and augmented graph.

## Main results

* `repeatClique_run`: exact `T * R`-round semantics of `repeatClique`.
* `card_topM_eq_min`: exact cardinality `|topM d m| = min m |{y | d y < ⊤}|`.
* `sqStep_clog_exact`: exactness after `Nat.clog 2 |V|` squaring iterations.
* `sqAug_two_hop_eq_of_mem_topM`: 2-hop exactness on `topM (graphDist G w u) m` under positive
  edge weights.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_1911_07154

universe u

/-! ### Fixed-Round Protocol Repetition Combinator -/

/-- Repeat an `R`-round `CongestedCliqueProtocol` (`1 ≤ R`) sequentially without enlarging the
message alphabet `M`: after `T * R` rounds, the output equals the `T`-fold iterate of
`fun x ↦ P.runClique x R`. -/
@[expose, simps]
def repeatClique {V I S M : Type*}
    (P : CongestedCliqueProtocol V I S M I) (R : ℕ) :
    CongestedCliqueProtocol V I (S × I) M I where
  init u x := (P.init u x, x)
  send r u st v := P.send (r % R) u st.1 v
  recv r u st inbox :=
    let st' := P.recv (r % R) u st.1 inbox
    if r % R + 1 = R then
      let out := P.output u st'
      (P.init u out, out)
    else (st', st.2)
  output _ st := st.2

/-- Exact semantics of `repeatClique`: running `T * R` rounds executes `T` back-to-back runs of
`P` for `R` rounds each. -/
theorem repeatClique_run {V I S M : Type*}
    (P : CongestedCliqueProtocol V I S M I) {R : ℕ} (hR : 1 ≤ R)
    (x : V → I) (T : ℕ) (u : V) :
    (repeatClique P R).runClique x (T * R) u = ((fun f ↦ P.runClique f R)^[T] x) u := by
  classical
  let stM : ℕ → V → S × I := (repeatClique P R).state ⊤ x
  let iterFn : ℕ → V → I := fun k ↦ (fun f ↦ P.runClique f R)^[k] x
  have hinv : ∀ k : ℕ, ∀ w : V,
      stM (k * R) w = (P.init w (iterFn k w), iterFn k w) := by
    intro k
    induction k with
    | zero =>
      intro w
      dsimp only [stM]
      rw [Nat.zero_mul, CongestProtocol.state_zero]
      rfl
    | succ k ih =>
      have hinner : ∀ t < R, ∀ w : V,
          (stM (k * R + t) w).1 = P.state ⊤ (iterFn k) t w := by
        intro t
        induction t with
        | zero =>
          intro _ w
          rw [Nat.add_zero, ih w, CongestProtocol.state_zero]
        | succ t iht =>
          intro htR w
          have hpt := iht (by omega)
          have hmod : (k * R + t) % R = t := by
            rw [mul_comm k R, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hne : ¬ (t + 1 = R) := by omega
          dsimp only [stM]
          rw [show k * R + (t + 1) = (k * R + t) + 1 by omega,
            CongestProtocol.state_succ, CongestProtocol.state_succ]
          simp only [repeatClique_recv, repeatClique_send, hmod, hne, ↓reduceIte]
          change P.recv t w (stM (k * R + t) w).1 _ = _
          rw [hpt w]
          congr 1
          funext z
          by_cases hadj : (⊤ : SimpleGraph V).Adj w z
          · simp only [hadj, ↓reduceIte]
            exact congrArg (fun s ↦ some (P.send t z s w)) (hpt z)
          · simp [hadj]
      intro w
      have hlast : (k + 1) * R = (k * R + (R - 1)) + 1 := by
        have hkr : (k + 1) * R = k * R + R := by ring
        omega
      have hmod : (k * R + (R - 1)) % R = R - 1 := by
        rw [mul_comm k R, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hend : (R - 1) + 1 = R := by omega
      have hpt := hinner (R - 1) (by omega)
      have hstep : P.recv (R - 1) w (stM (k * R + (R - 1)) w).1
          (fun z ↦ if (⊤ : SimpleGraph V).Adj w z then
            some (P.send (R - 1) z (stM (k * R + (R - 1)) z).1 w) else none) =
          P.state ⊤ (iterFn k) R w := by
        conv_rhs => rw [show R = (R - 1) + 1 by omega, CongestProtocol.state_succ]
        rw [hpt w]
        congr 1
        funext z
        by_cases hadj : (⊤ : SimpleGraph V).Adj w z
        · simp only [hadj, ↓reduceIte]
          exact congrArg (fun s ↦ some (P.send (R - 1) z s w)) (hpt z)
        · simp [hadj]
      dsimp only [stM]
      rw [hlast, CongestProtocol.state_succ]
      simp only [repeatClique_recv, repeatClique_send, hmod, hend, ↓reduceIte]
      have hstep' : P.recv (R - 1) w
          ((CongestProtocol.state (repeatClique P R) ⊤ x (k * R + (R - 1)) w).1)
          (fun z ↦ if (⊤ : SimpleGraph V).Adj w z then
            some (P.send (R - 1) z
              (CongestProtocol.state (repeatClique P R) ⊤ x (k * R + (R - 1)) z).1 w) else none) =
          P.state ⊤ (iterFn k) R w := hstep
      rw [hstep']
      have hout : P.output w (P.state ⊤ (iterFn k) R w) = iterFn (k + 1) w := by
        dsimp only [iterFn]
        rw [Function.iterate_succ_apply', CongestedCliqueProtocol.runClique_eq,
          CongestProtocol.run_eq]
      rw [hout]
  rw [CongestedCliqueProtocol.runClique_eq, CongestProtocol.run_eq]
  change (stM (T * R) u).2 = iterFn T u
  rw [hinv T u]

/-! ### Deterministic Tie-Broken `m`-Nearest Vertex Selection -/

/-- Strict tie-broken order on vertices according to distance estimates `d : V → ℝ≥0∞` and the
canonical enumeration `Fintype.equivFin V`. -/
def distLt {V : Type u} [Fintype V] (d : V → ℝ≥0∞) (x y : V) : Prop :=
  d x < d y ∨ (d x = d y ∧ ((Fintype.equivFin V) x).val < ((Fintype.equivFin V) y).val)

theorem distLt_irrefl {V : Type u} [Fintype V] (d : V → ℝ≥0∞) (x : V) : ¬ distLt d x x := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

theorem distLt_trans {V : Type u} [Fintype V] {d : V → ℝ≥0∞} {x y z : V}
    (h1 : distLt d x y) (h2 : distLt d y z) : distLt d x z := by
  rcases h1 with hxy | ⟨hxy, hixy⟩
  · rcases h2 with hyz | ⟨hyz, _⟩
    · exact Or.inl (lt_trans hxy hyz)
    · exact Or.inl (hyz ▸ hxy)
  · rcases h2 with hyz | ⟨hyz, hiyz⟩
    · exact Or.inl (hxy.symm ▸ hyz)
    · exact Or.inr ⟨hxy.trans hyz, lt_trans hixy hiyz⟩

theorem distLt_trichotomous {V : Type u} [Fintype V] (d : V → ℝ≥0∞) (x y : V) :
    distLt d x y ∨ x = y ∨ distLt d y x := by
  rcases lt_trichotomy (d x) (d y) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_trichotomy ((Fintype.equivFin V) x).val ((Fintype.equivFin V) y).val with hi | hi | hi
    · exact Or.inl (Or.inr ⟨heq, hi⟩)
    · exact Or.inr (Or.inl ((Fintype.equivFin V).injective (Fin.ext hi)))
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, hi⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

theorem le_of_distLt {V : Type u} [Fintype V] {d : V → ℝ≥0∞} {x y : V} (h : distLt d x y) :
    d x ≤ d y := by
  rcases h with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

/-- Strict rank of `y` under `distLt d`: the number of vertices strictly preceding `y`. -/
noncomputable def distRank {V : Type u} [Fintype V] (d : V → ℝ≥0∞) (y : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun x : V ↦ distLt d x y).card

theorem distRank_lt_of_distLt {V : Type u} [Fintype V] {d : V → ℝ≥0∞} {x y : V}
    (h : distLt d x y) : distRank d x < distRank d y := by
  classical
  unfold distRank
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, distLt_trans (Finset.mem_filter.mp hz).2 h⟩
  · have hmem : x ∈ Finset.univ.filter fun z : V ↦ distLt d z y :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩
    rw [← heq] at hmem
    exact distLt_irrefl d x (Finset.mem_filter.mp hmem).2

theorem distRank_injective {V : Type u} [Fintype V] (d : V → ℝ≥0∞) :
    Function.Injective (distRank d) := by
  intro x y h
  rcases distLt_trichotomous d x y with hlt | rfl | hgt
  · exact absurd h (ne_of_lt (distRank_lt_of_distLt hlt))
  · rfl
  · exact absurd h (ne_of_gt (distRank_lt_of_distLt hgt))

/-- The `m` closest finite-distance vertices under `d` with canonical tie-breaking. -/
noncomputable def topM {V : Type u} [Fintype V] (d : V → ℝ≥0∞) (m : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter fun y : V ↦ d y < ⊤ ∧ distRank d y < m

theorem mem_topM_iff {V : Type u} [Fintype V] {d : V → ℝ≥0∞} {m : ℕ} {y : V} :
    y ∈ topM d m ↔ d y < ⊤ ∧ distRank d y < m := by
  classical
  simp [topM]

theorem lt_top_of_mem_topM {V : Type u} [Fintype V] {d : V → ℝ≥0∞} {m : ℕ} {y : V}
    (hy : y ∈ topM d m) : d y < ⊤ :=
  (mem_topM_iff.mp hy).1

theorem card_topM_le {V : Type u} [Fintype V] (d : V → ℝ≥0∞) (m : ℕ) :
    (topM d m).card ≤ m := by
  classical
  have hinj : Set.InjOn (distRank d) (topM d m : Set V) :=
    fun _ _ _ _ h ↦ distRank_injective d h
  calc (topM d m).card = ((topM d m).image (distRank d)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range m).card := Finset.card_le_card fun r hr ↦ by
        rcases Finset.mem_image.mp hr with ⟨y, hy, rfl⟩
        exact Finset.mem_range.mpr (mem_topM_iff.mp hy).2
    _ = m := Finset.card_range m

theorem mem_topM_of_le_card {V : Type u} [Fintype V] {d : V → ℝ≥0∞} {m : ℕ} {y : V}
    (hfin : d y < ⊤) (hcard : (Finset.univ.filter fun x : V ↦ d x ≤ d y).card ≤ m) :
    y ∈ topM d m := by
  classical
  rw [mem_topM_iff]
  refine ⟨hfin, ?_⟩
  have hlt : distRank d y < (Finset.univ.filter fun x : V ↦ d x ≤ d y).card := by
    unfold distRank
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_of_distLt (Finset.mem_filter.mp hx).2⟩
    · have hy : y ∈ Finset.univ.filter fun x : V ↦ d x ≤ d y :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ y, le_rfl⟩
      rw [← heq] at hy
      exact distLt_irrefl d y (Finset.mem_filter.mp hy).2
  omega

/-- Exact cardinality of `topM d m`: equals `min m |{y | d y < ⊤}|`. -/
theorem card_topM_eq_min {V : Type u} [Fintype V] (d : V → ℝ≥0∞) (m : ℕ) :
    (topM d m).card = min m (Finset.univ.filter fun y : V ↦ d y < ⊤).card := by
  classical
  let F := Finset.univ.filter fun y : V ↦ d y < ⊤
  have hF_sub : F.image (distRank d) ⊆ Finset.range F.card := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨y, hy, rfl⟩
    rw [Finset.mem_range]
    have hyfin : d y < ⊤ := (Finset.mem_filter.mp hy).2
    unfold distRank
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩)
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ x, lt_of_le_of_lt (le_of_distLt (Finset.mem_filter.mp hx).2) hyfin⟩
    · rw [← heq] at hy
      exact distLt_irrefl d y (Finset.mem_filter.mp hy).2
  have hF_img : F.image (distRank d) = Finset.range F.card := by
    refine Finset.eq_of_subset_of_card_le hF_sub ?_
    rw [Finset.card_range, Finset.card_image_of_injective _ (distRank_injective d)]
  have htop_img : (topM d m).image (distRank d) = Finset.range (min m F.card) := by
    ext r
    simp only [Finset.mem_image, mem_topM_iff, Finset.mem_range, lt_min_iff]
    constructor
    · rintro ⟨y, ⟨hyfin, hym⟩, rfl⟩
      have hrF : distRank d y ∈ F.image (distRank d) :=
        Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyfin⟩, rfl⟩
      rw [hF_img, Finset.mem_range] at hrF
      exact ⟨hym, hrF⟩
    · rintro ⟨hrm, hrF⟩
      have hrimg : r ∈ F.image (distRank d) := by rw [hF_img, Finset.mem_range]; exact hrF
      rcases Finset.mem_image.mp hrimg with ⟨y, hy, hrEq⟩
      exact ⟨y, ⟨(Finset.mem_filter.mp hy).2, hrEq.symm ▸ hrm⟩, hrEq⟩
  rw [← Finset.card_image_of_injective (topM d m) (distRank_injective d), htop_img,
    Finset.card_range]

/-- Every vertex in `topM d m` is at least as close as any finite-distance vertex outside
`topM d m`. -/
theorem dist_le_of_mem_topM_of_not_mem {V : Type u} [Fintype V] {d : V → ℝ≥0∞} {m : ℕ}
    {y z : V} (hy : y ∈ topM d m) (hz : z ∉ topM d m) (hzfin : d z < ⊤) :
    d y ≤ d z := by
  have hyr : distRank d y < m := (mem_topM_iff.mp hy).2
  have hzr : m ≤ distRank d z := by
    by_contra hlt
    exact hz (mem_topM_iff.mpr ⟨hzfin, Nat.lt_of_not_le hlt⟩)
  rcases distLt_trichotomous d y z with hlt | rfl | hgt
  · exact le_of_distLt hlt
  · exact le_rfl
  · exact absurd (distRank_lt_of_distLt hgt) (by omega)

/-! ### Combinatorial `m`-Nearest Distance Squaring -/

/-- One combinatorial `m`-nearest distance-squaring update on a distance matrix `D`. -/
noncomputable def sqStep {V : Type u} [Fintype V] (m : ℕ) (D : V → V → ℝ≥0∞) (u v : V) :
    ℝ≥0∞ := by
  classical
  exact min (D u v) (⨅ x ∈ topM (D u) m, if v ∈ topM (D x) m then D u x + D x v else ⊤)

theorem sqStep_le_self {V : Type u} [Fintype V] (m : ℕ) (D : V → V → ℝ≥0∞) (u v : V) :
    sqStep m D u v ≤ D u v := by
  classical
  exact min_le_left _ _

theorem sqStep_le_via {V : Type u} [Fintype V] (m : ℕ) (D : V → V → ℝ≥0∞) {u x v : V}
    (hx : x ∈ topM (D u) m) (hv : v ∈ topM (D x) m) :
    sqStep m D u v ≤ D u x + D x v := by
  classical
  refine (min_le_right _ _).trans ?_
  refine iInf₂_le_of_le x hx ?_
  simp [hv]

theorem le_sqStep {V : Type u} [Fintype V] {m : ℕ} {D : V → V → ℝ≥0∞} {u v : V} {c : ℝ≥0∞}
    (h1 : c ≤ D u v) (h2 : ∀ x ∈ topM (D u) m, v ∈ topM (D x) m → c ≤ D u x + D x v) :
    c ≤ sqStep m D u v := by
  classical
  unfold sqStep
  refine le_min h1 (le_iInf₂ fun x hx ↦ ?_)
  split_ifs with hv
  · exact h2 x hx hv
  · exact le_top

theorem graphDist_le_adjWeight {V : Type u} (G : SimpleGraph V) (w : Sym2 V → ℝ) (u v : V) :
    graphDist G w u v ≤ adjWeight G w u v := by
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hadj : G.Adj u v
    · rw [adjWeight_of_adj hadj]; exact graphDist_adj_le hadj
    · rw [adjWeight_of_not_adj huv hadj]; exact le_top

/-- Soundness: iterated `sqStep` never underestimates true shortest-path distances. -/
theorem graphDist_le_sqStep_iter {V : Type u} [Fintype V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    (m t : ℕ) (u v : V) :
    graphDist G w u v ≤ ((sqStep m)^[t] (adjWeight G w)) u v := by
  induction t generalizing u v with
  | zero =>
    rw [Function.iterate_zero_apply]
    exact graphDist_le_adjWeight G w u v
  | succ t ih =>
    classical
    rw [Function.iterate_succ_apply']
    unfold sqStep
    refine le_min (ih u v) (le_iInf₂ fun x _ ↦ ?_)
    split_ifs
    · exact (graphDist_triangle hw u x v).trans (add_le_add (ih u x) (ih x v))
    · exact le_top

/-- Monotonicity of `sqStep` iterations: distances only decrease over iterations. -/
theorem sqStep_iter_le_adjWeight {V : Type u} [Fintype V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (m t : ℕ) (u v : V) :
    ((sqStep m)^[t] (adjWeight G w)) u v ≤ adjWeight G w u v := by
  induction t with
  | zero => rw [Function.iterate_zero_apply]
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact (sqStep_le_self m _ u v).trans ih

private theorem walk_split_at {V : Type u} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : ∀ k ≤ p.length,
      ∃ (x : V) (p₁ : G.Walk u x) (p₂ : G.Walk x v),
        p₁.length = k ∧ p₂.length = p.length - k ∧ p = p₁.append p₂ := by
  induction p with
  | nil =>
    intro k hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    exact ⟨_, .nil, .nil, rfl, rfl, rfl⟩
  | cons hadj q ih =>
    intro k hk
    cases k with
    | zero => exact ⟨_, .nil, .cons hadj q, rfl, by simp, rfl⟩
    | succ k' =>
      have hk' : k' ≤ q.length := by simp at hk; omega
      obtain ⟨x, q₁, q₂, h1, h2, heq⟩ := ih k' hk'
      refine ⟨x, .cons hadj q₁, q₂, by simp [h1], ?_, by simp [heq]⟩
      simp only [SimpleGraph.Walk.length_cons]
      omega

/-- Exactness after `t` squaring steps for all pairs `(u, v)` connected by a shortest walk of
at most `2 ^ t` hops whose closed distance ball from `u` has size at most `m`. -/
theorem sqStep_iter_eq_of_walk {V : Type u} [Fintype V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    (m t : ℕ) :
    ∀ {u v : V} (p : G.Walk u v), p.length ≤ 2 ^ t →
      ENNReal.ofReal (SimpleGraph.walkLength w p) = graphDist G w u v →
      (Finset.univ.filter fun y : V ↦ graphDist G w u y ≤ graphDist G w u v).card ≤ m →
      ((sqStep m)^[t] (adjWeight G w)) u v = graphDist G w u v ∧
        v ∈ topM (((sqStep m)^[t] (adjWeight G w)) u) m := by
  classical
  induction t with
  | zero =>
    intro u v p hp hpeq hcard
    have hlen : p.length ≤ 1 := by simpa using hp
    have hle : adjWeight G w u v ≤ graphDist G w u v := by
      cases p with
      | nil => rw [adjWeight_self, graphDist_self]
      | cons hadj q =>
        cases q with
        | nil =>
          rw [adjWeight_of_adj hadj, ← hpeq]
          simp [SimpleGraph.walkLength_cons]
        | cons _ _ => simp at hlen
    have heq : ((sqStep m)^[0] (adjWeight G w)) u v = graphDist G w u v := by
      rw [Function.iterate_zero_apply]
      exact le_antisymm hle (graphDist_le_adjWeight G w u v)
    refine ⟨heq, mem_topM_of_le_card ?_ ?_⟩
    · rw [heq, ← hpeq]; exact ENNReal.ofReal_lt_top
    · refine (Finset.card_le_card fun y hy ↦ ?_).trans hcard
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨Finset.mem_univ y, ?_⟩
      exact (graphDist_le_sqStep_iter G w hw m 0 u y).trans (heq ▸ hy.2)
  | succ t ih =>
    intro u v p hp hpeq hcard
    have hfin_uv : graphDist G w u v < ⊤ := hpeq ▸ ENNReal.ofReal_lt_top
    let k := min (2 ^ t) p.length
    have hk_le : k ≤ p.length := min_le_right _ _
    obtain ⟨x, p₁, p₂, hp₁, hp₂, hp_eq⟩ := walk_split_at p k hk_le
    have hp₁_le : p₁.length ≤ 2 ^ t := hp₁ ▸ min_le_left _ _
    have hp₂_le : p₂.length ≤ 2 ^ t := by
      rw [hp₂]
      by_cases hle : 2 ^ t ≤ p.length
      · have hk : k = 2 ^ t := min_eq_left hle
        rw [hk]
        have : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by ring
        omega
      · have hk : k = p.length := min_eq_right (le_of_not_ge hle)
        omega
    have hsum_walk : ENNReal.ofReal (SimpleGraph.walkLength w p₁) +
        ENNReal.ofReal (SimpleGraph.walkLength w p₂) = graphDist G w u v := by
      rw [← ENNReal.ofReal_add (SimpleGraph.walkLength_nonneg w hw p₁)
        (SimpleGraph.walkLength_nonneg w hw p₂), ← SimpleGraph.walkLength_append, ← hp_eq, hpeq]
    have hd1_le : graphDist G w u x ≤ ENNReal.ofReal (SimpleGraph.walkLength w p₁) :=
      graphDist_le_of_walk p₁
    have hd2_le : graphDist G w x v ≤ ENNReal.ofReal (SimpleGraph.walkLength w p₂) :=
      graphDist_le_of_walk p₂
    have htri : graphDist G w u v ≤ graphDist G w u x + graphDist G w x v :=
      graphDist_triangle hw u x v
    have hfin1 : ENNReal.ofReal (SimpleGraph.walkLength w p₁) < ⊤ := ENNReal.ofReal_lt_top
    have hfin2 : ENNReal.ofReal (SimpleGraph.walkLength w p₂) < ⊤ := ENNReal.ofReal_lt_top
    have hd1_eq : ENNReal.ofReal (SimpleGraph.walkLength w p₁) = graphDist G w u x := by
      by_contra hne
      have hlt : graphDist G w u x < ENNReal.ofReal (SimpleGraph.walkLength w p₁) :=
        lt_of_le_of_ne hd1_le (Ne.symm hne)
      have hstrict : graphDist G w u x + graphDist G w x v <
          ENNReal.ofReal (SimpleGraph.walkLength w p₁) +
            ENNReal.ofReal (SimpleGraph.walkLength w p₂) :=
        lt_of_lt_of_le (ENNReal.add_lt_add_right (lt_of_le_of_lt hd2_le hfin2).ne hlt)
          (add_le_add le_rfl hd2_le)
      rw [hsum_walk] at hstrict
      exact not_lt_of_ge htri hstrict
    have hd2_eq : ENNReal.ofReal (SimpleGraph.walkLength w p₂) = graphDist G w x v := by
      by_contra hne
      have hlt : graphDist G w x v < ENNReal.ofReal (SimpleGraph.walkLength w p₂) :=
        lt_of_le_of_ne hd2_le (Ne.symm hne)
      have hstrict : graphDist G w u x + graphDist G w x v <
          ENNReal.ofReal (SimpleGraph.walkLength w p₁) +
            ENNReal.ofReal (SimpleGraph.walkLength w p₂) :=
        lt_of_lt_of_le (ENNReal.add_lt_add_left (lt_of_le_of_lt hd1_le hfin1).ne hlt)
          (add_le_add hd1_le le_rfl)
      rw [hsum_walk] at hstrict
      exact not_lt_of_ge htri hstrict
    have hsum_d : graphDist G w u x + graphDist G w x v = graphDist G w u v := by
      rw [← hd1_eq, ← hd2_eq, hsum_walk]
    have hcard1 : (Finset.univ.filter fun y : V ↦ graphDist G w u y ≤ graphDist G w u x).card ≤
        m := by
      refine (Finset.card_le_card fun y hy ↦ ?_).trans hcard
      rw [Finset.mem_filter] at hy ⊢
      exact ⟨Finset.mem_univ y, hy.2.trans (hsum_d ▸ le_self_add)⟩
    have hcard2 : (Finset.univ.filter fun y : V ↦ graphDist G w x y ≤ graphDist G w x v).card ≤
        m := by
      refine (Finset.card_le_card fun y hy ↦ ?_).trans hcard
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨Finset.mem_univ y, ?_⟩
      calc graphDist G w u y ≤ graphDist G w u x + graphDist G w x y := graphDist_triangle hw u x y
        _ ≤ graphDist G w u x + graphDist G w x v := add_le_add le_rfl hy.2
        _ = graphDist G w u v := hsum_d
    obtain ⟨hD1, hmem1⟩ := ih p₁ hp₁_le hd1_eq hcard1
    obtain ⟨hD2, hmem2⟩ := ih p₂ hp₂_le hd2_eq hcard2
    have hle : ((sqStep m)^[t + 1] (adjWeight G w)) u v ≤ graphDist G w u v := by
      rw [Function.iterate_succ_apply']
      calc sqStep m ((sqStep m)^[t] (adjWeight G w)) u v
          ≤ ((sqStep m)^[t] (adjWeight G w)) u x + ((sqStep m)^[t] (adjWeight G w)) x v :=
            sqStep_le_via m _ hmem1 hmem2
        _ = graphDist G w u x + graphDist G w x v := by rw [hD1, hD2]
        _ = graphDist G w u v := hsum_d
    have heq : ((sqStep m)^[t + 1] (adjWeight G w)) u v = graphDist G w u v :=
      le_antisymm hle (graphDist_le_sqStep_iter G w hw m (t + 1) u v)
    refine ⟨heq, mem_topM_of_le_card (heq.symm ▸ hfin_uv) ?_⟩
    refine (Finset.card_le_card fun y hy ↦ ?_).trans hcard
    rw [Finset.mem_filter] at hy ⊢
    exact ⟨Finset.mem_univ y,
      (graphDist_le_sqStep_iter G w hw m (t + 1) u y).trans (heq ▸ hy.2)⟩

/-- After `T = Nat.clog 2 |V|` squaring steps, `D_T u v = graphDist G w u v` and
`v ∈ topM (D_T u) m` for every reachable pair `(u, v)` whose closed distance ball from `u` has
cardinality at most `m`. -/
theorem sqStep_clog_exact {V : Type u} [Fintype V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    (m : ℕ) {u v : V} (hr : G.Reachable u v)
    (hcard : (Finset.univ.filter fun y : V ↦ graphDist G w u y ≤ graphDist G w u v).card ≤ m) :
    ((sqStep m)^[Nat.clog 2 (Fintype.card V)] (adjWeight G w)) u v = graphDist G w u v ∧
      v ∈ topM (((sqStep m)^[Nat.clog 2 (Fintype.card V)] (adjWeight G w)) u) m := by
  obtain ⟨p, hp, hpeq⟩ := exists_isPath_eq_graphDist hw hr
  have hplen : p.length ≤ 2 ^ Nat.clog 2 (Fintype.card V) := by
    have hlt : p.length < Fintype.card V := hp.length_lt
    have hpow : Fintype.card V ≤ 2 ^ Nat.clog 2 (Fintype.card V) :=
      Nat.le_pow_clog (by omega) _
    omega
  exact sqStep_iter_eq_of_walk G w hw m (Nat.clog 2 (Fintype.card V)) p hplen hpeq hcard

/-! ### Symmetrized `⌊√n⌋`-Nearest Augmented Graph -/

/-- Symmetrized distance-matrix entry produced after 1 round of exchanging `topM` lists. -/
noncomputable def sqSymEntry {V : Type u} [Fintype V]
    (m : ℕ) (A D : V → V → ℝ≥0∞) (u v : V) : ℝ≥0∞ := by
  classical
  exact min (A u v)
    (min (if v ∈ topM (D u) m then D u v else ⊤) (if u ∈ topM (D v) m then D v u else ⊤))

theorem sqSymEntry_eq_min {V : Type u} [Fintype V]
    (m : ℕ) (A D : V → V → ℝ≥0∞) (u v : V)
    [Decidable (v ∈ topM (D u) m)] [Decidable (u ∈ topM (D v) m)] :
    min (A u v)
      (min (if v ∈ topM (D u) m then D u v else ⊤) (if u ∈ topM (D v) m then D v u else ⊤)) =
      sqSymEntry m A D u v := by
  classical
  unfold sqSymEntry
  congr 1; congr 1 <;> split_ifs <;> rfl

/-- Undirected augmented graph `G₁ = G ⊔ H_small` formed by adding all undirected edges `{u, v}`
(`u ≠ v`) where `v ∈ topM (D u) m` or `u ∈ topM (D v) m`. -/
noncomputable def sqAugGraph {V : Type u} [Fintype V]
    (G : SimpleGraph V) (m : ℕ) (D : V → V → ℝ≥0∞) : SimpleGraph V where
  Adj u v := G.Adj u v ∨ (u ≠ v ∧ (v ∈ topM (D u) m ∨ u ∈ topM (D v) m))
  symm := ⟨fun _ _ h ↦ by
    rcases h with hG | ⟨hne, h1 | h2⟩
    · exact Or.inl hG.symm
    · exact Or.inr ⟨hne.symm, Or.inr h1⟩
    · exact Or.inr ⟨hne.symm, Or.inl h2⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases h with hG | ⟨hne, _⟩
    · exact G.loopless.irrefl u hG
    · exact hne rfl⟩

/-- Symmetric edge weights `w₁` on `sqAugGraph G m D`. -/
noncomputable def sqAugWeight {V : Type u} [Fintype V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (m : ℕ) (D : V → V → ℝ≥0∞) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ (sqSymEntry m (adjWeight G w) D u v).toReal, fun u v ↦ by
    classical
    dsimp only
    unfold sqSymEntry
    rw [adjWeight_comm G w u v, min_comm (if v ∈ topM (D u) m then D u v else ⊤)]⟩

theorem sqAugGraph_ge {V : Type u} [Fintype V]
    (G : SimpleGraph V) (m : ℕ) (D : V → V → ℝ≥0∞) : G ≤ sqAugGraph G m D :=
  fun _ _ h ↦ Or.inl h

theorem sqAugEntry_eq_adjWeight {V : Type u} [Fintype V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (m : ℕ) (D : V → V → ℝ≥0∞) (u v : V) :
    sqSymEntry m (adjWeight G w) D u v =
      adjWeight (sqAugGraph G m D) (sqAugWeight G w m D) u v := by
  classical
  by_cases huv : u = v
  · subst huv
    rw [adjWeight_self]
    unfold sqSymEntry
    rw [adjWeight_self, min_eq_left zero_le]
  · by_cases hadj : (sqAugGraph G m D).Adj u v
    · rw [adjWeight_of_adj hadj]
      unfold sqAugWeight
      simp only [Sym2.lift_mk]
      have hfin : sqSymEntry m (adjWeight G w) D u v ≠ ⊤ := by
        unfold sqSymEntry
        rcases hadj with hG | ⟨_, h1 | h2⟩
        · have : adjWeight G w u v < ⊤ := by rw [adjWeight_of_adj hG]; exact ENNReal.ofReal_lt_top
          exact (lt_of_le_of_lt (min_le_left _ _) this).ne
        · have : (if v ∈ topM (D u) m then D u v else ⊤) < ⊤ := by
            simp [h1, lt_top_of_mem_topM h1]
          exact (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) this).ne
        · have : (if u ∈ topM (D v) m then D v u else ⊤) < ⊤ := by
            simp [h2, lt_top_of_mem_topM h2]
          exact (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) this).ne
      exact (ENNReal.ofReal_toReal hfin).symm
    · rw [adjWeight_of_not_adj huv hadj]
      have hnotG : ¬ G.Adj u v := fun h ↦ hadj (Or.inl h)
      have hnot1 : v ∉ topM (D u) m := fun h ↦ hadj (Or.inr ⟨huv, Or.inl h⟩)
      have hnot2 : u ∉ topM (D v) m := fun h ↦ hadj (Or.inr ⟨huv, Or.inr h⟩)
      unfold sqSymEntry
      rw [adjWeight_of_not_adj huv hnotG]
      simp [hnot1, hnot2]

theorem sqAugWeight_nonneg {V : Type u} [Fintype V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (m : ℕ) (D : V → V → ℝ≥0∞)
    ⦃u v : V⦄ (_ : (sqAugGraph G m D).Adj u v) :
    0 ≤ sqAugWeight G w m D s(u, v) := by
  unfold sqAugWeight
  simp only [Sym2.lift_mk]
  exact ENNReal.toReal_nonneg

theorem sqAugWeight_le_orig {V : Type u} [Fintype V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    (m : ℕ) (D : V → V → ℝ≥0∞) ⦃u v : V⦄ (hG : G.Adj u v) :
    sqAugWeight G w m D s(u, v) ≤ w s(u, v) := by
  have hle : sqSymEntry m (adjWeight G w) D u v ≤ ENNReal.ofReal (w s(u, v)) := by
    rw [← adjWeight_of_adj hG]
    exact min_le_left _ _
  unfold sqAugWeight
  simp only [Sym2.lift_mk]
  exact (ENNReal.toReal_le_toReal (lt_of_le_of_lt hle ENNReal.ofReal_lt_top).ne
    ENNReal.ofReal_ne_top).mpr hle |>.trans (by rw [ENNReal.toReal_ofReal (hw hG)])

theorem graphDist_le_sqAugWeight {V : Type u} [Fintype V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (m : ℕ) (D : V → V → ℝ≥0∞)
    (hD : ∀ a b, graphDist G w a b ≤ D a b)
    ⦃u v : V⦄ (h : (sqAugGraph G m D).Adj u v) :
    graphDist G w u v ≤ ENNReal.ofReal (sqAugWeight G w m D s(u, v)) := by
  classical
  have heq : ENNReal.ofReal (sqAugWeight G w m D s(u, v)) =
      sqSymEntry m (adjWeight G w) D u v := by
    have h1 := sqAugEntry_eq_adjWeight G w m D u v
    rw [adjWeight_of_adj h] at h1
    exact h1.symm
  rw [heq]
  unfold sqSymEntry
  refine le_min (graphDist_le_adjWeight G w u v) (le_min ?_ ?_)
  · split_ifs
    · exact hD u v
    · exact le_top
  · split_ifs
    · rw [graphDist_comm]; exact hD v u
    · exact le_top

/-- Adding `sqAugGraph` shortcut edges never decreases true graph distances. -/
theorem graphDist_le_sqAug_hopDist {V : Type u} [Fintype V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    (m : ℕ) (D : V → V → ℝ≥0∞) (hD : ∀ a b, graphDist G w a b ≤ D a b)
    (ℓ : ℕ) (u v : V) :
    graphDist G w u v ≤ hopDist (sqAugGraph G m D) (sqAugWeight G w m D) ℓ u v := by
  have hwalk : ∀ {a b : V} (p : (sqAugGraph G m D).Walk a b),
      graphDist G w a b ≤ ENNReal.ofReal (SimpleGraph.walkLength (sqAugWeight G w m D) p) := by
    intro a b p
    induction p with
    | nil => simp
    | cons hadj q ih =>
      rename_i a b c
      rw [SimpleGraph.walkLength_cons,
        ENNReal.ofReal_add (sqAugWeight_nonneg G w m D hadj)
          (SimpleGraph.walkLength_nonneg _ (sqAugWeight_nonneg G w m D) q)]
      exact (graphDist_triangle hw a b c).trans
        (add_le_add (graphDist_le_sqAugWeight G w m D hD hadj) ih)
  by_cases htop : hopDist (sqAugGraph G m D) (sqAugWeight G w m D) ℓ u v = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨p, -, hpeq⟩ := exists_walk_eq_hopDist (lt_top_iff_ne_top.mpr htop)
    rw [← hpeq]
    exact hwalk p

/-- **Two-Hop Exactness on `topM (graphDist G w u) m`**: under strictly positive edge weights
(even with arbitrary distance ties), after `T = Nat.clog 2 |V|` squaring steps, EVERY vertex
`v ∈ topM (graphDist G w u) m` is reached in at most `2` hops in the symmetrized augmented graph
`(G₁, w₁)` with exact distance `graphDist G w u v`. -/
theorem sqAug_two_hop_eq_of_mem_topM {V : Type u} [Fintype V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (hpos : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b))
    (m : ℕ) :
    let D := (sqStep m)^[Nat.clog 2 (Fintype.card V)] (adjWeight G w)
    ∀ u v : V, v ∈ topM (graphDist G w u) m →
      hopDist (sqAugGraph G m D) (sqAugWeight G w m D) 2 u v = graphDist G w u v := by
  classical
  intro D u v hv
  have hw0 : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b) := fun a b h ↦ (hpos h).le
  have hD_sound : ∀ a b, graphDist G w a b ≤ D a b := fun a b ↦
    graphDist_le_sqStep_iter G w hw0 m (Nat.clog 2 (Fintype.card V)) a b
  refine le_antisymm ?_ (graphDist_le_sqAug_hopDist G w hw0 m D hD_sound 2 u v)
  by_cases huv : u = v
  · subst huv; simp
  · have hfin : graphDist G w u v < ⊤ := lt_top_of_mem_topM hv
    have hr : G.Reachable u v := by
      by_contra hnr
      exact hfin.ne (graphDist_eq_top_of_not_reachable hnr)
    obtain ⟨p, -, hpeq⟩ := exists_isPath_eq_graphDist hw0 hr
    cases hrev : p.reverse with
    | nil => exact absurd rfl huv
    | cons hadj q =>
      rename_i z
      have hzv : G.Adj z v := hadj.symm
      have hp_eq : p = q.reverse.append hzv.toWalk := by
        have h1 := congrArg SimpleGraph.Walk.reverse hrev
        simp only [SimpleGraph.Walk.reverse_reverse, SimpleGraph.Walk.reverse_cons] at h1
        exact h1
      have hsum : ENNReal.ofReal (SimpleGraph.walkLength w q.reverse) +
          ENNReal.ofReal (w s(z, v)) = graphDist G w u v := by
        rw [← hpeq, hp_eq, SimpleGraph.walkLength_append, SimpleGraph.walkLength_toWalk,
          ENNReal.ofReal_add (SimpleGraph.walkLength_nonneg w hw0 q.reverse) (hw0 hzv)]
      have hdz_le : graphDist G w u z ≤ ENNReal.ofReal (SimpleGraph.walkLength w q.reverse) :=
        graphDist_le_of_walk q.reverse
      have hwzv_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (w s(z, v)) :=
        ENNReal.ofReal_pos.mpr (hpos hzv)
      have hdz_lt : graphDist G w u z < graphDist G w u v := by
        have h1 : ENNReal.ofReal (SimpleGraph.walkLength w q.reverse) <
            ENNReal.ofReal (SimpleGraph.walkLength w q.reverse) + ENNReal.ofReal (w s(z, v)) :=
          ENNReal.lt_add_right ENNReal.ofReal_ne_top hwzv_pos.ne'
        exact lt_of_le_of_lt hdz_le (hsum ▸ h1)
      have hcard_z : (Finset.univ.filter fun y : V ↦ graphDist G w u y ≤ graphDist G w u z).card ≤
          m := by
        have hsub : (Finset.univ.filter fun y : V ↦ graphDist G w u y ≤ graphDist G w u z) ⊆
            (Finset.univ.filter fun y : V ↦ distLt (graphDist G w u) y v) := by
          intro y hy
          rw [Finset.mem_filter] at hy ⊢
          exact ⟨Finset.mem_univ y, Or.inl (lt_of_le_of_lt hy.2 hdz_lt)⟩
        have hrank_lt : distRank (graphDist G w u) v < m := (mem_topM_iff.mp hv).2
        have : (Finset.univ.filter fun y : V ↦ distLt (graphDist G w u) y v).card =
            distRank (graphDist G w u) v := rfl
        exact (Finset.card_le_card hsub).trans (by omega)
      have hrz : G.Reachable u z := ⟨q.reverse⟩
      obtain ⟨hDz, hmemz⟩ := sqStep_clog_exact G w hw0 m hrz hcard_z
      have hstep_zv : hopDist (sqAugGraph G m D) (sqAugWeight G w m D) 1 z v ≤
          ENNReal.ofReal (w s(z, v)) := by
        refine (hopDist_adj_le (ℓ := 1) le_rfl (Or.inl hzv)).trans ?_
        exact ENNReal.ofReal_le_ofReal (sqAugWeight_le_orig G w hw0 m D hzv)
      have hstep_uz : hopDist (sqAugGraph G m D) (sqAugWeight G w m D) 1 u z ≤
          graphDist G w u z := by
        by_cases huz : u = z
        · subst huz; simp
        · have hadj1 : (sqAugGraph G m D).Adj u z := Or.inr ⟨huz, Or.inl hmemz⟩
          refine (hopDist_adj_le (ℓ := 1) le_rfl hadj1).trans ?_
          have h1 := sqAugEntry_eq_adjWeight G w m D u z
          rw [adjWeight_of_adj hadj1] at h1
          rw [← h1]
          have hmemz' : z ∈ topM (D u) m := hmemz
          calc sqSymEntry m (adjWeight G w) D u z
              ≤ if z ∈ topM (D u) m then D u z else ⊤ :=
                (min_le_right _ _).trans (min_le_left _ _)
            _ = D u z := by simp [hmemz']
            _ = graphDist G w u z := hDz
      have hdz_eq : graphDist G w u z = ENNReal.ofReal (SimpleGraph.walkLength w q.reverse) := by
        have htri : graphDist G w u v ≤ graphDist G w u z + ENNReal.ofReal (w s(z, v)) :=
          (graphDist_triangle hw0 u z v).trans (add_le_add le_rfl (graphDist_adj_le hzv))
        by_contra hne
        have hlt := lt_of_le_of_ne hdz_le hne
        have hstrict : graphDist G w u z + ENNReal.ofReal (w s(z, v)) <
            ENNReal.ofReal (SimpleGraph.walkLength w q.reverse) + ENNReal.ofReal (w s(z, v)) :=
          ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hlt
        rw [hsum] at hstrict
        exact not_lt_of_ge htri hstrict
      calc hopDist (sqAugGraph G m D) (sqAugWeight G w m D) 2 u v
          ≤ hopDist (sqAugGraph G m D) (sqAugWeight G w m D) 1 u z +
            hopDist (sqAugGraph G m D) (sqAugWeight G w m D) 1 z v :=
            hopDist_triangle_add (sqAugWeight_nonneg G w m D) 1 1 u z v
        _ ≤ graphDist G w u z + ENNReal.ofReal (w s(z, v)) := add_le_add hstep_uz hstep_zv
        _ = graphDist G w u v := by rw [hdz_eq, hsum]

end Papers.arxiv_1911_07154
