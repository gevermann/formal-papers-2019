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

public import Papers.arxiv_1911_07154.CliqueCombinators

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Source Detection in Congested Clique (Censor-Hillel et al. 2019)

This module formalizes deterministic `O(ℓ)`-round Congested Clique Source Detection from
`O(√n)` sources (`main.tex:183-185`) in Yasamin Nazari, *Sparse Hopsets in Congested Clique*
(`arXiv:1911.07154`), using a 2D block matrix-vector min-plus Bellman-Ford protocol on an
embedded `m × m` leader grid (`m = ⌊√n⌋`, `m² ≤ n < 4 m²`).

Every round sends a single weight value `W` along every clique edge: instantiated with `W = ℝ≥0∞`
it computes exact `ℓ`-hop limited distances on arbitrary nonnegative real-weighted graphs, and
instantiated with `W = Option (Fin (B + 1))` on integer-weighted graphs bounded by `B` it achieves
explicit `O(log n)`-bit message alphabet size `Fintype.card W = B + 2`.

## Main definitions

* `adjWeight`: weighted adjacency matrix entry in `ℝ≥0∞`.
* `MinPlusAlg`: min-plus algebra interface supporting both `ℝ≥0∞` and bounded integers
  `Option (Fin (B + 1))`.
* `minPlusBatchProto`: deterministic `(32 + 13 * ℓ)`-round Congested Clique protocol computing
  `ℓ`-hop min-plus products from `m = ⌊√n⌋` sources.
* `multiBatchMinPlus`: deterministic `C * (32 + 13 * ℓ)`-round Congested Clique protocol for
  `C * ⌊√n⌋` sources.

## Main results

* `hopDist_zero` and `hopDist_succ`: exact Bellman-Ford recurrence for `hopDist`.
* `source_detection`: deterministic `O(C * ℓ)`-round Congested Clique Source Detection from
  `≤ C * ⌊√n⌋` sources (`main.tex:183-185`).
* `source_detection_bounded_int`: `O(C * ℓ)`-round Source Detection on integer-weighted graphs
  with explicit `Fintype.card M = ℓ * Wmax + 2` (`O(log n)`-bit) message alphabet.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_1911_07154

universe u v

/-! ### Bellman-Ford Recurrence for `hopDist` -/

/-- Weighted adjacency matrix entry in `ℝ≥0∞` (`0` on diagonal, `ofReal (w s(u, v))` on edges,
`⊤` otherwise). -/
noncomputable def adjWeight {V : Type u} (G : SimpleGraph V) (w : Sym2 V → ℝ) (u v : V) : ℝ≥0∞ :=
  by
    classical
    exact if u = v then 0 else if G.Adj u v then ENNReal.ofReal (w s(u, v)) else ⊤

@[simp]
theorem adjWeight_self {V : Type u} (G : SimpleGraph V) (w : Sym2 V → ℝ) (u : V) :
    adjWeight G w u u = 0 := by
  classical simp [adjWeight]

theorem adjWeight_of_adj {V : Type u} {G : SimpleGraph V} {w : Sym2 V → ℝ} {u v : V}
    (h : G.Adj u v) : adjWeight G w u v = ENNReal.ofReal (w s(u, v)) := by
  classical simp [adjWeight, G.ne_of_adj h, h]

theorem adjWeight_of_not_adj {V : Type u} {G : SimpleGraph V} {w : Sym2 V → ℝ} {u v : V}
    (hne : u ≠ v) (h : ¬ G.Adj u v) : adjWeight G w u v = ⊤ := by
  classical simp [adjWeight, hne, h]

theorem adjWeight_comm {V : Type u} (G : SimpleGraph V) (w : Sym2 V → ℝ) (u v : V) :
    adjWeight G w u v = adjWeight G w v u := by
  classical
  by_cases huv : u = v
  · subst huv; simp [adjWeight]
  · simp [adjWeight, huv, Ne.symm huv, SimpleGraph.adj_comm, Sym2.eq_swap]

/-- Nonnegative edge weights yield nonnegative walk lengths. -/
theorem walkLength_nonneg {V : Type u} {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) {u v : V} (p : G.Walk u v) :
    0 ≤ SimpleGraph.walkLength w p := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    rw [SimpleGraph.walkLength_cons]
    exact add_nonneg (hw hadj) ih

/-- Exact `0`-hop distance on a finite graph: `0` on the diagonal and `⊤` off the diagonal. -/
theorem hopDist_zero {V : Type u} [Finite V] [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (u v : V) :
    hopDist G w 0 u v = if u = v then 0 else ⊤ := by
  by_cases h : u = v
  · subst h; simp [hopDist_self]
  · simp only [h, ↓reduceIte]
    by_contra hne
    obtain ⟨p, hp, -⟩ := exists_walk_eq_hopDist (lt_top_iff_ne_top.mpr hne)
    cases p with
    | nil => exact h rfl
    | cons _ _ => simp at hp

/-- Exact Bellman-Ford recurrence for `(h + 1)`-hop limited distances on any finite graph with
nonnegative edge weights. -/
theorem hopDist_succ {V : Type u} [Finite V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) (h : ℕ) (u s : V) :
    hopDist G w (h + 1) u s = ⨅ x : V, (adjWeight G w u x + hopDist G w h x s) := by
  classical
  refine le_antisymm ?_ ?_
  · refine le_iInf fun x ↦ ?_
    unfold adjWeight
    by_cases hux : u = x
    · subst hux
      simp only [↓reduceIte, zero_add]
      exact hopDist_anti_hops (Nat.le_succ h) u s
    · simp only [hux, ↓reduceIte]
      by_cases hadj : G.Adj u x
      · simp only [hadj, ↓reduceIte]
        have h1 : hopDist G w 1 u x ≤ ENNReal.ofReal (w s(u, x)) :=
          hopDist_adj_le (G := G) (w := w) le_rfl hadj
        calc hopDist G w (h + 1) u s
            = hopDist G w (1 + h) u s := by rw [Nat.add_comm]
          _ ≤ hopDist G w 1 u x + hopDist G w h x s := hopDist_triangle_add hw 1 h u x s
          _ ≤ ENNReal.ofReal (w s(u, x)) + hopDist G w h x s := add_le_add h1 le_rfl
      · simp only [hadj, ↓reduceIte, top_add, le_top]
  · by_cases htop : hopDist G w (h + 1) u s = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨p, hp, hpeq⟩ := exists_walk_eq_hopDist (lt_top_iff_ne_top.mpr htop)
      rw [← hpeq]
      cases p with
      | nil =>
        refine iInf_le_of_le u ?_
        simp [adjWeight, hopDist_self]
      | cons hadj q =>
        rename_i b
        have hq : q.length ≤ h := by simp at hp; omega
        have hne : u ≠ b := G.ne_of_adj hadj
        calc ⨅ x : V, (adjWeight G w u x + hopDist G w h x s)
            ≤ adjWeight G w u b + hopDist G w h b s :=
              iInf_le (fun x ↦ adjWeight G w u x + hopDist G w h x s) b
          _ ≤ ENNReal.ofReal (w s(u, b)) + ENNReal.ofReal (SimpleGraph.walkLength w q) :=
              add_le_add (by simp [adjWeight, hne, hadj]) (hopDist_le_of_walk q hq)
          _ = ENNReal.ofReal (SimpleGraph.walkLength w (.cons hadj q)) := by
              rw [SimpleGraph.walkLength_cons,
                ENNReal.ofReal_add (hw hadj) (walkLength_nonneg hw q)]

/-! ### Generic Finite Min-Plus Algebra and Bounded Integer Realization -/

/-- A min-plus semiring-like algebra `(W, zero, top, minOp, addOp)` used to parameterize
block matrix-vector Bellman-Ford in Congested Clique. -/
structure MinPlusAlg (W : Type v) where
  /-- Additive identity (`0`). -/
  zero : W
  /-- Infinity element (`∞`). -/
  top : W
  /-- Binary minimum operation. -/
  minOp : W → W → W
  /-- Binary addition operation. -/
  addOp : W → W → W
  /-- Associativity of `minOp`. -/
  minOp_assoc : ∀ a b c, minOp (minOp a b) c = minOp a (minOp b c)
  /-- Commutativity of `minOp`. -/
  minOp_comm : ∀ a b, minOp a b = minOp b a
  /-- `top` is neutral for `minOp`. -/
  minOp_top : ∀ a, minOp a top = a
  /-- `top` absorbs `addOp` on the left. -/
  top_addOp : ∀ a, addOp top a = top

namespace MinPlusAlg

/-- Finite fold of `minOp` over `Fin k`. -/
def finMin {W : Type v} (A : MinPlusAlg W) (k : ℕ) (f : Fin k → W) : W :=
  (List.finRange k).foldl (fun acc i ↦ A.minOp acc (f i)) A.top

/-- Exact `ℝ≥0∞` min-plus algebra. -/
noncomputable def ennreal : MinPlusAlg ℝ≥0∞ where
  zero := 0
  top := ⊤
  minOp := min
  addOp := (· + ·)
  minOp_assoc := min_assoc
  minOp_comm := min_comm
  minOp_top := fun _ ↦ min_eq_left le_top
  top_addOp := top_add

/-- On `ℝ≥0∞`, `finMin` equals `⨅ i : Fin k, f i`. -/
theorem finMin_ennreal (k : ℕ) (f : Fin k → ℝ≥0∞) :
    MinPlusAlg.ennreal.finMin k f = ⨅ i : Fin k, f i := by
  have haux : ∀ (L : List (Fin k)) (init : ℝ≥0∞),
      L.foldl (fun acc i ↦ min acc (f i)) init = min init (⨅ i ∈ L, f i) := by
    intro L
    induction L with
    | nil => intro init; simp
    | cons a rest ih =>
      intro init
      rw [List.foldl_cons, ih]
      have hinf : (⨅ i ∈ a :: rest, f i) = min (f a) (⨅ i ∈ rest, f i) := by
        refine le_antisymm ?_ ?_
        · refine le_min (iInf_le_of_le a (iInf_le_of_le (by simp) le_rfl)) ?_
          refine le_iInf fun i ↦ le_iInf fun hi ↦
            iInf_le_of_le i (iInf_le_of_le (by simp [hi]) le_rfl)
        · refine le_iInf fun i ↦ le_iInf fun hi ↦ ?_
          rcases List.mem_cons.mp hi with rfl | hrest
          · exact min_le_left _ _
          · exact (min_le_right _ _).trans (iInf_le_of_le i (iInf_le_of_le hrest le_rfl))
      rw [hinf, min_assoc]
  unfold finMin
  change (List.finRange k).foldl (fun acc i ↦ min acc (f i)) ⊤ = _
  rw [haux, min_eq_right le_top]
  refine le_antisymm ?_ ?_
  · exact le_iInf fun i ↦ iInf_le_of_le i (iInf_le_of_le (List.mem_finRange i) le_rfl)
  · exact le_iInf fun i ↦ le_iInf fun _ ↦ iInf_le f i

/-- Bounded nonnegative integer min-plus algebra `Option (Fin (B + 1))` (`none = ∞`,
`some k = k ≤ B`), with finite message alphabet cardinality `B + 2`. -/
def boundedInt (B : ℕ) : MinPlusAlg (Option (Fin (B + 1))) where
  zero := some ⟨0, Nat.zero_lt_succ B⟩
  top := none
  minOp
    | none, y => y
    | x, none => x
    | some x, some y => some (min x y)
  addOp
    | none, _ => none
    | _, none => none
    | some x, some y => if h : x.val + y.val < B + 1 then some ⟨x.val + y.val, h⟩ else none
  minOp_assoc a b c := by
    cases a <;> cases b <;> cases c <;> simp [min_assoc]
  minOp_comm a b := by
    cases a <;> cases b <;> simp [min_comm]
  minOp_top a := by cases a <;> rfl
  top_addOp _ := rfl

/-- Embed `Option (Fin (B + 1))` into `ℝ≥0∞`. -/
def boundedToENNReal {B : ℕ} : Option (Fin (B + 1)) → ℝ≥0∞
  | none => ⊤
  | some k => (k.val : ℝ≥0∞)

/-- `boundedToENNReal` preserves binary minima. -/
theorem boundedToENNReal_min {B : ℕ} (a b : Option (Fin (B + 1))) :
    boundedToENNReal ((boundedInt B).minOp a b) =
      min (boundedToENNReal a) (boundedToENNReal b) := by
  cases a with
  | none => simp [boundedInt, boundedToENNReal]
  | some x =>
    cases b with
    | none => simp [boundedInt, boundedToENNReal]
    | some y =>
      simp only [boundedInt, boundedToENNReal]
      by_cases h : x ≤ y
      · have hval : (x.val : ℝ≥0∞) ≤ (y.val : ℝ≥0∞) := Nat.cast_le.mpr h
        rw [min_eq_left h, min_eq_left hval]
      · have hle : y ≤ x := le_of_not_ge h
        have hval : (y.val : ℝ≥0∞) ≤ (x.val : ℝ≥0∞) := Nat.cast_le.mpr hle
        rw [min_eq_right hle, min_eq_right hval]

/-- `boundedToENNReal` preserves `finMin`. -/
theorem boundedToENNReal_finMin {B : ℕ} (k : ℕ) (f : Fin k → Option (Fin (B + 1))) :
    boundedToENNReal ((boundedInt B).finMin k f) = ⨅ i : Fin k, boundedToENNReal (f i) := by
  have haux : ∀ (L : List (Fin k)) (init : Option (Fin (B + 1))),
      boundedToENNReal (L.foldl (fun acc i ↦ (boundedInt B).minOp acc (f i)) init) =
        L.foldl (fun acc i ↦ min acc (boundedToENNReal (f i))) (boundedToENNReal init) := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons a rest ih =>
      intro init
      rw [List.foldl_cons, List.foldl_cons, ih, boundedToENNReal_min]
  unfold finMin
  rw [haux]
  exact finMin_ennreal k (fun i ↦ boundedToENNReal (f i))

/-- `boundedToENNReal` preserves addition whenever the sum does not overflow `B`. -/
theorem boundedToENNReal_add_of_le {B : ℕ} {a b : Option (Fin (B + 1))}
    (h : boundedToENNReal a + boundedToENNReal b ≤ (B : ℝ≥0∞)) :
    boundedToENNReal ((boundedInt B).addOp a b) = boundedToENNReal a + boundedToENNReal b := by
  cases a with
  | none =>
    simp only [boundedToENNReal, top_add, top_le_iff] at h
    exact absurd h (ENNReal.natCast_ne_top B)
  | some x =>
    cases b with
    | none =>
      simp only [boundedToENNReal, add_top, top_le_iff] at h
      exact absurd h (ENNReal.natCast_ne_top B)
    | some y =>
      simp only [boundedToENNReal] at h ⊢
      have hle : x.val + y.val ≤ B := by
        have hcast : ((x.val + y.val : ℕ) : ℝ≥0∞) ≤ (B : ℝ≥0∞) := by
          simpa only [Nat.cast_add] using h
        exact Nat.cast_le.mp hcast
      have hlt : x.val + y.val < B + 1 := Nat.lt_succ_of_le hle
      simp only [boundedInt, hlt, ↓reduceDIte, Nat.cast_add]

/-- Saturated bounded addition never underestimates exact addition in `ℝ≥0∞`. -/
theorem boundedToENNReal_add_ge {B : ℕ} (a b : Option (Fin (B + 1))) :
    boundedToENNReal a + boundedToENNReal b ≤ boundedToENNReal ((boundedInt B).addOp a b) := by
  cases a with
  | none => simp [boundedInt, boundedToENNReal]
  | some x =>
    cases b with
    | none => simp [boundedInt, boundedToENNReal]
    | some y =>
      simp only [boundedInt]
      split_ifs with h
      · simp [boundedToENNReal]
      · simp [boundedToENNReal]

end MinPlusAlg

/-! ### Grid Coordinate and Modular Arithmetic Helpers -/

private def sdFinSub (m : ℕ) (hm : 0 < m) (a b : Fin m) : Fin m :=
  ⟨(a.val + m - b.val) % m, Nat.mod_lt _ hm⟩

private def sdFinAdd (m : ℕ) (hm : 0 < m) (a b : Fin m) : Fin m :=
  ⟨(a.val + b.val) % m, Nat.mod_lt _ hm⟩

private theorem sdFinSub_add_right {m : ℕ} (hm : 0 < m) (r j : Fin m) :
    sdFinSub m hm (sdFinAdd m hm r j) j = r := by
  ext
  simp only [sdFinSub, sdFinAdd]
  have hr := r.isLt; have hj := j.isLt
  by_cases h : r.val + j.val < m
  · rw [Nat.mod_eq_of_lt h, show r.val + j.val + m - j.val = r.val + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  · have hmod : (r.val + j.val) % m = r.val + j.val - m := by
      have h1 : r.val + j.val = (r.val + j.val - m) + m := by omega
      conv_lhs => rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, show r.val + j.val - m + m - j.val = r.val by omega, Nat.mod_eq_of_lt hr]

private theorem sdFinSub_add_left {m : ℕ} (hm : 0 < m) (r j : Fin m) :
    sdFinSub m hm (sdFinAdd m hm r j) r = j := by
  have hcomm : sdFinAdd m hm r j = sdFinAdd m hm j r := by
    ext; simp [sdFinAdd, add_comm]
  rw [hcomm]
  exact sdFinSub_add_right hm j r

private theorem lt_four_mul_sqrt_sq_sd {n : ℕ} (hn : 1 ≤ n) :
    n < 4 * (Nat.sqrt n * Nat.sqrt n) := by
  have hm : 1 ≤ Nat.sqrt n := Nat.sqrt_pos.mpr hn
  have hlt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  nlinarith

private noncomputable def sdSlotOf {V : Type u} [Fintype V] (hn : 1 ≤ Fintype.card V) (x : V) :
    Fin 4 :=
  let m := Nat.sqrt (Fintype.card V)
  have hn4 : Fintype.card V < m * m * 4 := by
    have := lt_four_mul_sqrt_sq_sd hn; linarith
  ⟨((Fintype.equivFin V) x).val / (m * m),
    Nat.div_lt_of_lt_mul (lt_trans ((Fintype.equivFin V) x).isLt hn4)⟩

private noncomputable def sdCellOf {V : Type u} [Fintype V] (hn : 1 ≤ Fintype.card V) (x : V) :
    Fin (Nat.sqrt (Fintype.card V)) × Fin (Nat.sqrt (Fintype.card V)) :=
  let m := Nat.sqrt (Fintype.card V)
  have hm : 0 < m := Nat.sqrt_pos.mpr hn
  let rem := ((Fintype.equivFin V) x).val % (m * m)
  (⟨rem / m, Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos hm hm))⟩,
   ⟨rem % m, Nat.mod_lt _ hm⟩)

private noncomputable def sdGridInv {V : Type u} [Fintype V] (a : Fin 4)
    (p : Fin (Nat.sqrt (Fintype.card V)) × Fin (Nat.sqrt (Fintype.card V))) : Option V :=
  let m := Nat.sqrt (Fintype.card V)
  let idx := a.val * (m * m) + (p.1.val * m + p.2.val)
  if h : idx < Fintype.card V then some ((Fintype.equivFin V).symm ⟨idx, h⟩) else none

private noncomputable def sdLeaderOf {V : Type u} [Fintype V] (_hn : 1 ≤ Fintype.card V)
    (p : Fin (Nat.sqrt (Fintype.card V)) × Fin (Nat.sqrt (Fintype.card V))) : V :=
  let m := Nat.sqrt (Fintype.card V)
  have hm2 : m * m ≤ Fintype.card V := Nat.sqrt_le _
  (Fintype.equivFin V).symm ⟨p.1.val * m + p.2.val, by
    have h1 := p.1.isLt; have h2 := p.2.isLt
    have hlt : p.1.val * m + p.2.val < m * m := by
      calc p.1.val * m + p.2.val < p.1.val * m + m := Nat.add_lt_add_left h2 _
        _ = (p.1.val + 1) * m := by ring
        _ ≤ m * m := Nat.mul_le_mul_right m h1
    exact lt_of_lt_of_le hlt hm2⟩

private noncomputable def sdLeaderInv {V : Type u} [Fintype V] (hn : 1 ≤ Fintype.card V)
    (x : V) : Option (Fin (Nat.sqrt (Fintype.card V)) × Fin (Nat.sqrt (Fintype.card V))) :=
  let m := Nat.sqrt (Fintype.card V)
  have hm : 0 < m := Nat.sqrt_pos.mpr hn
  if h : ((Fintype.equivFin V) x).val < m * m then
    some (⟨((Fintype.equivFin V) x).val / m, Nat.div_lt_of_lt_mul h⟩,
      ⟨((Fintype.equivFin V) x).val % m, Nat.mod_lt _ hm⟩)
  else none

private theorem sdLeaderInv_of {V : Type u} [Fintype V] (hn : 1 ≤ Fintype.card V)
    (p : Fin (Nat.sqrt (Fintype.card V)) × Fin (Nat.sqrt (Fintype.card V))) :
    sdLeaderInv hn (sdLeaderOf hn p) = some p := by
  let m := Nat.sqrt (Fintype.card V)
  have hm : 0 < m := Nat.sqrt_pos.mpr hn
  rcases p with ⟨a, b⟩
  have hlt : a.val * m + b.val < m * m := by
    calc a.val * m + b.val < a.val * m + m := Nat.add_lt_add_left b.isLt _
      _ = (a.val + 1) * m := by ring
      _ ≤ m * m := Nat.mul_le_mul_right m a.isLt
  simp only [sdLeaderInv, sdLeaderOf, Equiv.apply_symm_apply]
  have hlt' : a.val * Nat.sqrt (Fintype.card V) + b.val <
      Nat.sqrt (Fintype.card V) * Nat.sqrt (Fintype.card V) := hlt
  simp only [hlt', ↓reduceDIte]
  congr 1
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · dsimp only
    rw [mul_comm a.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt b.isLt]; omega
  · dsimp only
    rw [mul_comm a.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]

private theorem sdGridInv_self {V : Type u} [Fintype V] (hn : 1 ≤ Fintype.card V) (x : V) :
    sdGridInv (sdSlotOf hn x) (sdCellOf hn x) = some x := by
  let m := Nat.sqrt (Fintype.card V)
  have hidx : (sdSlotOf hn x).val * (m * m) +
      ((sdCellOf hn x).1.val * m + (sdCellOf hn x).2.val) = ((Fintype.equivFin V) x).val := by
    simp only [sdSlotOf, sdCellOf]
    dsimp only [m]
    have h1 := Nat.div_add_mod ((Fintype.equivFin V) x).val
      (Nat.sqrt (Fintype.card V) * Nat.sqrt (Fintype.card V))
    have h2 := Nat.div_add_mod
      (((Fintype.equivFin V) x).val % (Nat.sqrt (Fintype.card V) * Nat.sqrt (Fintype.card V)))
      (Nat.sqrt (Fintype.card V))
    nlinarith
  have hlt : (sdSlotOf hn x).val * (Nat.sqrt (Fintype.card V) * Nat.sqrt (Fintype.card V)) +
      ((sdCellOf hn x).1.val * Nat.sqrt (Fintype.card V) + (sdCellOf hn x).2.val) <
      Fintype.card V :=
    hidx ▸ ((Fintype.equivFin V) x).isLt
  unfold sdGridInv
  simp only [hlt, ↓reduceDIte]
  congr 1
  have hfin : (⟨(sdSlotOf hn x).val * (Nat.sqrt (Fintype.card V) * Nat.sqrt (Fintype.card V)) +
      ((sdCellOf hn x).1.val * Nat.sqrt (Fintype.card V) + (sdCellOf hn x).2.val), hlt⟩ :
      Fin (Fintype.card V)) = (Fintype.equivFin V) x := Fin.ext hidx
  rw [hfin, Equiv.symm_apply_apply]

private theorem sdGridInv_some {V : Type u} [Fintype V] (hn : 1 ≤ Fintype.card V)
    (a : Fin 4) (p : Fin (Nat.sqrt (Fintype.card V)) × Fin (Nat.sqrt (Fintype.card V))) (x : V)
    (h : sdGridInv a p = some x) :
    sdSlotOf hn x = a ∧ sdCellOf hn x = p := by
  let m := Nat.sqrt (Fintype.card V)
  have hm : 0 < m := Nat.sqrt_pos.mpr hn
  dsimp only [sdGridInv] at h
  split_ifs at h with hlt
  have hx : x = (Fintype.equivFin V).symm ⟨a.val * (m * m) + (p.1.val * m + p.2.val), hlt⟩ :=
    (Option.some.inj h).symm
  have hevx : ((Fintype.equivFin V) x).val = a.val * (m * m) + (p.1.val * m + p.2.val) := by
    rw [hx, Equiv.apply_symm_apply]
  have hp_lt : p.1.val * m + p.2.val < m * m := by
    calc p.1.val * m + p.2.val < p.1.val * m + m := Nat.add_lt_add_left p.2.isLt _
      _ = (p.1.val + 1) * m := by ring
      _ ≤ m * m := Nat.mul_le_mul_right m p.1.isLt
  refine ⟨Fin.ext ?_, Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
  · simp only [sdSlotOf]
    rw [hevx, mul_comm a.val (m * m), Nat.mul_add_div (Nat.mul_pos hm hm), Nat.div_eq_of_lt hp_lt]
    omega
  · simp only [sdCellOf]
    rw [hevx, mul_comm a.val (m * m), Nat.mul_add_mod, Nat.mod_eq_of_lt hp_lt,
      mul_comm p.1.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt p.2.isLt]
    omega
  · simp only [sdCellOf]
    rw [hevx, mul_comm a.val (m * m), Nat.mul_add_mod, Nat.mod_eq_of_lt hp_lt,
      mul_comm p.1.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]

/-! ### 2D Block Min-Plus Bellman-Ford Protocol (`32 + 13 * ℓ` Rounds per `⌊√n⌋` Sources) -/

/-- Local state of `minPlusBatchProto`. -/
structure MinPlusBatchState (V : Type u) [Fintype V] (W : Type v) where
  /-- Node's own row of the adjacency matrix. -/
  rowA : V → W
  /-- Current distance vector to the `m = ⌊√n⌋` sources in the batch. -/
  dist : Fin (Nat.sqrt (Fintype.card V)) → W
  /-- Setup relay buffer storing `A((a, i, r), (b, (z - r) mod m, c))`. -/
  setupBuf : Fin (Nat.sqrt (Fintype.card V)) → Fin (Nat.sqrt (Fintype.card V)) → W
  /-- Stored `m × m` matrix blocks `A((a, i, r), (b, j, c))` at leader `(i, j)`. -/
  blockA : Fin 4 → Fin 4 → Fin (Nat.sqrt (Fintype.card V)) → Fin (Nat.sqrt (Fintype.card V)) → W
  /-- Hop relay buffer `D((b, j, c), s)` at leader `(c, s)`. -/
  hopBuf : Fin 4 → Fin (Nat.sqrt (Fintype.card V)) → W
  /-- Hop column buffer `D((b, j, c), s)` at leader `(i, j)`. -/
  colD : Fin 4 → Fin (Nat.sqrt (Fintype.card V)) → Fin (Nat.sqrt (Fintype.card V)) → W
  /-- Next-hop distance buffer `D_{h+1}((a, i, r), s)` at leader `(r, s)`. -/
  nextD : Fin 4 → Fin (Nat.sqrt (Fintype.card V)) → W

private def batchInit {V : Type u} [Fintype V] {W : Type v} (alg : MinPlusAlg W)
    (_ : V) (inp : (V → W) × (Fin (Nat.sqrt (Fintype.card V)) → W)) :
    MinPlusBatchState V W where
  rowA := inp.1
  dist := inp.2
  setupBuf := fun _ _ ↦ alg.top
  blockA := fun _ _ _ _ ↦ alg.top
  hopBuf := fun _ _ ↦ alg.top
  colD := fun _ _ _ ↦ alg.top
  nextD := fun _ _ ↦ alg.top

private noncomputable def batchSend {V : Type u} [Fintype V] (hn : 1 ≤ Fintype.card V)
    {W : Type v} (alg : MinPlusAlg W) (r : ℕ) (u : V) (st : MinPlusBatchState V W) (dst : V) : W :=
  let m := Nat.sqrt (Fintype.card V)
  have hm : 0 < m := Nat.sqrt_pos.mpr hn
  if r < 32 then
    let k := r / 2
    let a : Fin 4 := ⟨(k / 4) % 4, Nat.mod_lt _ (by omega)⟩
    let b : Fin 4 := ⟨k % 4, Nat.mod_lt _ (by omega)⟩
    if r % 2 = 0 then
      match sdLeaderInv hn dst with
      | none => alg.top
      | some zc =>
        if sdSlotOf hn u = a then
          match sdGridInv b (sdFinSub m hm zc.1 (sdCellOf hn u).2, zc.2) with
          | none => alg.top
          | some y => st.rowA y
        else alg.top
    else
      match sdLeaderInv hn u, sdLeaderInv hn dst with
      | some zc, some ij => st.setupBuf ij.1 (sdFinSub m hm zc.1 ij.2)
      | _, _ => alg.top
  else
    let t := (r - 32) % 13
    if ht4 : t < 4 then
      let b : Fin 4 := ⟨t, ht4⟩
      match sdLeaderInv hn dst with
      | none => alg.top
      | some cs =>
        if sdSlotOf hn u = b ∧ (sdCellOf hn u).2 = cs.1 then st.dist cs.2 else alg.top
    else if ht8 : t < 8 then
      let b : Fin 4 := ⟨t - 4, by omega⟩
      match sdLeaderInv hn u, sdLeaderInv hn dst with
      | some _, some ij => st.hopBuf b ij.2
      | _, _ => alg.top
    else if ht12 : t < 12 then
      let a : Fin 4 := ⟨t - 8, by omega⟩
      match sdLeaderInv hn u, sdLeaderInv hn dst with
      | some _, some rs =>
        alg.finMin 4 fun b ↦ alg.finMin m fun c ↦
          alg.addOp (st.blockA a b rs.1 c) (st.colD b c rs.2)
      | _, _ => alg.top
    else
      match sdLeaderInv hn u with
      | none => alg.top
      | some _ => st.nextD (sdSlotOf hn dst) (sdCellOf hn dst).1

private noncomputable def batchUpd {V : Type u} [Fintype V] (hn : 1 ≤ Fintype.card V)
    {W : Type v} (alg : MinPlusAlg W) (r : ℕ) (u : V) (st : MinPlusBatchState V W)
    (inbox : V → W) : MinPlusBatchState V W :=
  let m := Nat.sqrt (Fintype.card V)
  have hm : 0 < m := Nat.sqrt_pos.mpr hn
  if r < 32 then
    let k := r / 2
    let a : Fin 4 := ⟨(k / 4) % 4, Nat.mod_lt _ (by omega)⟩
    let b : Fin 4 := ⟨k % 4, Nat.mod_lt _ (by omega)⟩
    if r % 2 = 0 then
      match sdLeaderInv hn u with
      | none => st
      | some _ =>
        { st with
          setupBuf := fun i rIdx ↦
            match sdGridInv a (i, rIdx) with
            | none => alg.top
            | some src => inbox src }
    else
      match sdLeaderInv hn u with
      | none => st
      | some ij =>
        { st with
          blockA := fun a' b' rIdx cIdx ↦
            if a' = a ∧ b' = b then inbox (sdLeaderOf hn (sdFinAdd m hm rIdx ij.2, cIdx))
            else st.blockA a' b' rIdx cIdx }
  else
    let t := (r - 32) % 13
    if ht4 : t < 4 then
      let b : Fin 4 := ⟨t, ht4⟩
      match sdLeaderInv hn u with
      | none => st
      | some cs =>
        { st with
          hopBuf := Function.update st.hopBuf b fun j ↦
            match sdGridInv b (j, cs.1) with
            | none => alg.top
            | some y => inbox y }
    else if ht8 : t < 8 then
      let b : Fin 4 := ⟨t - 4, by omega⟩
      match sdLeaderInv hn u with
      | none => st
      | some _ =>
        { st with
          colD := Function.update st.colD b fun c s ↦ inbox (sdLeaderOf hn (c, s)) }
    else if ht12 : t < 12 then
      let a : Fin 4 := ⟨t - 8, by omega⟩
      match sdLeaderInv hn u with
      | none => st
      | some _ =>
        { st with
          nextD := Function.update st.nextD a fun i ↦
            alg.finMin m fun j ↦ inbox (sdLeaderOf hn (i, j)) }
    else
      { st with
        dist := fun s ↦ inbox (sdLeaderOf hn ((sdCellOf hn u).2, s)) }

/-- Deterministic `(32 + 13 * ℓ)`-round Congested Clique protocol computing `ℓ`-hop min-plus
products `A^ℓ ⋆ D₀` for a batch of `m = ⌊√n⌋` sources on any finite nonempty vertex set `V`.
Every round transmits exactly one element of `W` per clique edge (`main.tex:183-185`). -/
noncomputable def minPlusBatchProto (V : Type u) [Fintype V] [DecidableEq V]
    (hn : 1 ≤ Fintype.card V) {W : Type v} (alg : MinPlusAlg W) :
    CongestedCliqueProtocol V ((V → W) × (Fin (Nat.sqrt (Fintype.card V)) → W))
      (MinPlusBatchState V W) W (Fin (Nat.sqrt (Fintype.card V)) → W) :=
  wrapIterClique (batchInit alg) (batchSend hn alg) (batchUpd hn alg) (fun _ st ↦ st.dist)

/-- Algebraic min-plus Bellman-Ford step over `V` in `MinPlusAlg W`. -/
noncomputable def minPlusStep {V : Type u} [Fintype V] {W : Type v}
    (alg : MinPlusAlg W) (rowA : V → V → W) (D : V → W) (u : V) : W :=
  let m := Nat.sqrt (Fintype.card V)
  alg.finMin m fun j ↦ alg.finMin 4 fun b ↦ alg.finMin m fun c ↦
    match sdGridInv b (j, c) with
    | none => alg.top
    | some y => alg.addOp (rowA u y) (D y)

/-- On `ℝ≥0∞`, `minPlusStep` equals the exact min-plus matrix-vector product
`⨅ y : V, (rowA u y + D y)`. -/
theorem minPlusStep_ennreal {V : Type u} [Fintype V] (hn : 1 ≤ Fintype.card V)
    (rowA : V → V → ℝ≥0∞) (D : V → ℝ≥0∞) (u : V) :
    minPlusStep MinPlusAlg.ennreal rowA D u = ⨅ y : V, (rowA u y + D y) := by
  unfold minPlusStep
  simp only [MinPlusAlg.finMin_ennreal]
  change (⨅ j, ⨅ b, ⨅ c,
    match sdGridInv b (j, c) with | none => (⊤ : ℝ≥0∞) | some y => rowA u y + D y) = _
  refine le_antisymm ?_ ?_
  · refine le_iInf fun y ↦ ?_
    refine iInf_le_of_le (sdCellOf hn y).1
      (iInf_le_of_le (sdSlotOf hn y) (iInf_le_of_le (sdCellOf hn y).2 ?_))
    rw [Prod.mk.eta, sdGridInv_self hn y]
  · refine le_iInf fun j ↦ le_iInf fun b ↦ le_iInf fun c ↦ ?_
    cases h : sdGridInv b (j, c) with
    | none => exact le_top
    | some y => exact iInf_le _ y

/-- On `Option (Fin (B + 1))`, `boundedToENNReal (minPlusStep ...)` equals the exact `ℝ≥0∞`
min-plus step whenever no finite pair overflows `B`. -/
theorem boundedToENNReal_minPlusStep {V : Type u} [Fintype V] (hn : 1 ≤ Fintype.card V)
    {B : ℕ} (rowA : V → V → Option (Fin (B + 1))) (D : V → Option (Fin (B + 1))) (u : V)
    (hle : ∀ y : V,
      MinPlusAlg.boundedToENNReal (rowA u y) + MinPlusAlg.boundedToENNReal (D y) ≤ (B : ℝ≥0∞) ∨
        MinPlusAlg.boundedToENNReal (rowA u y) + MinPlusAlg.boundedToENNReal (D y) = ⊤) :
    MinPlusAlg.boundedToENNReal (minPlusStep (MinPlusAlg.boundedInt B) rowA D u) =
      ⨅ y : V, (MinPlusAlg.boundedToENNReal (rowA u y) + MinPlusAlg.boundedToENNReal (D y)) := by
  unfold minPlusStep
  simp only [MinPlusAlg.boundedToENNReal_finMin]
  have hterm : ∀ j b c,
      MinPlusAlg.boundedToENNReal
        (match sdGridInv b (j, c) with
          | none => (MinPlusAlg.boundedInt B).top
          | some y => (MinPlusAlg.boundedInt B).addOp (rowA u y) (D y)) =
      match sdGridInv b (j, c) with
        | none => (⊤ : ℝ≥0∞)
        | some y => MinPlusAlg.boundedToENNReal (rowA u y) + MinPlusAlg.boundedToENNReal (D y) := by
    intro j b c
    cases sdGridInv b (j, c) with
    | none => rfl
    | some y =>
      rcases hle y with hfin | htop
      · exact MinPlusAlg.boundedToENNReal_add_of_le hfin
      · have hge := MinPlusAlg.boundedToENNReal_add_ge (rowA u y) (D y)
        rw [htop] at hge
        exact (top_unique hge).trans htop.symm
  simp_rw [hterm]
  have hstep := minPlusStep_ennreal hn
    (fun x y ↦ MinPlusAlg.boundedToENNReal (rowA x y))
    (fun x ↦ MinPlusAlg.boundedToENNReal (D x)) u
  unfold minPlusStep at hstep
  simp only [MinPlusAlg.finMin_ennreal] at hstep
  exact hstep

/-- Exact correctness of `minPlusBatchProto`: after `32 + 13 * ℓ` rounds, every node `u : V`
holds the `ℓ`-th iterated `minPlusStep` applied to `(rowA, D0 · s)` for all `s : Fin m`. -/
theorem minPlusBatchProto_correct {V : Type u} [Fintype V] [DecidableEq V]
    (hn : 1 ≤ Fintype.card V) {W : Type v} (alg : MinPlusAlg W)
    (rowA : V → V → W) (D0 : V → Fin (Nat.sqrt (Fintype.card V)) → W)
    (ℓ : ℕ) (u : V) (s : Fin (Nat.sqrt (Fintype.card V))) :
    (minPlusBatchProto V hn alg).runClique (fun y ↦ (rowA y, D0 y)) (32 + 13 * ℓ) u s =
      ((minPlusStep alg rowA)^[ℓ] (fun y ↦ D0 y s)) u := by
  let m := Nat.sqrt (Fintype.card V)
  have hm : 0 < m := Nat.sqrt_pos.mpr hn
  let inp : V → (V → W) × (Fin m → W) := fun y ↦ (rowA y, D0 y)
  let stAt : ℕ → V → MinPlusBatchState V W := (minPlusBatchProto V hn alg).state ⊤ inp
  have hst_zero : ∀ x, stAt 0 x = batchInit alg x (inp x) := fun x ↦
    wrapIterClique_state_zero _ _ _ _ inp x
  have hst_succ : ∀ r x, stAt (r + 1) x =
      batchUpd hn alg r x (stAt r x) (fun w ↦ batchSend hn alg r w (stAt r w) x) := fun r x ↦
    wrapIterClique_state_succ _ _ _ _ inp r x
  have hsetup : ∀ k ≤ 16,
      (∀ x, (stAt (2 * k) x).rowA = rowA x ∧ (stAt (2 * k) x).dist = D0 x) ∧
      (∀ (i j rIdx cIdx : Fin m) (a b : Fin 4), a.val * 4 + b.val < k →
        (stAt (2 * k) (sdLeaderOf hn (i, j))).blockA a b rIdx cIdx =
          match sdGridInv a (i, rIdx), sdGridInv b (j, cIdx) with
          | some x, some y => rowA x y
          | _, _ => alg.top) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun x ↦ ?_, fun _ _ _ _ _ _ h ↦ (Nat.not_lt_zero _ h).elim⟩
      rw [Nat.mul_zero, hst_zero x]; exact ⟨rfl, rfl⟩
    | succ k ih =>
      intro hk16
      have hprev := ih (by omega)
      have hlt32_even : 2 * k < 32 := by omega
      have hlt32_odd : 2 * k + 1 < 32 := by omega
      have hdiv_even : (2 * k) / 2 = k := by omega
      have hdiv_odd : (2 * k + 1) / 2 = k := by omega
      have hmod_even : (2 * k) % 2 = 0 := by omega
      have hmod_odd : ¬ ((2 * k + 1) % 2 = 0) := by omega
      let a₀ : Fin 4 := ⟨(k / 4) % 4, Nat.mod_lt _ (by omega)⟩
      let b₀ : Fin 4 := ⟨k % 4, Nat.mod_lt _ (by omega)⟩
      have hk_eq : a₀.val * 4 + b₀.val = k := by
        have hklt : k < 16 := by omega
        have : k / 4 < 4 := by omega
        simp only [a₀, b₀, Nat.mod_eq_of_lt this]
        omega
      have hstep1 : (∀ x, (stAt (2 * k + 1) x).rowA = rowA x ∧
            (stAt (2 * k + 1) x).dist = D0 x ∧
            (stAt (2 * k + 1) x).blockA = (stAt (2 * k) x).blockA) ∧
          (∀ (z c i rIdx : Fin m),
            (stAt (2 * k + 1) (sdLeaderOf hn (z, c))).setupBuf i rIdx =
              match sdGridInv a₀ (i, rIdx), sdGridInv b₀ (sdFinSub m hm z rIdx, c) with
              | some x, some y => rowA x y
              | _, _ => alg.top) := by
        refine ⟨fun x ↦ ?_, fun z c i rIdx ↦ ?_⟩
        · rw [hst_succ (2 * k) x]
          unfold batchUpd
          simp only [hlt32_even, ↓reduceIte, hmod_even]
          cases sdLeaderInv hn x <;> exact ⟨(hprev.1 x).1, (hprev.1 x).2, rfl⟩
        · rw [hst_succ (2 * k) (sdLeaderOf hn (z, c))]
          unfold batchUpd batchSend
          simp only [hlt32_even, ↓reduceIte, hmod_even, hdiv_even, sdLeaderInv_of hn (z, c)]
          cases hg : sdGridInv a₀ (i, rIdx) with
          | none => rfl
          | some x =>
            obtain ⟨hsx, hcx⟩ := sdGridInv_some hn a₀ (i, rIdx) x hg
            dsimp only [a₀, b₀] at hsx ⊢
            simp only [hsx, ↓reduceIte, (hprev.1 x).1]
            rw [hcx]
            cases sdGridInv ⟨k % 4, Nat.mod_lt _ (by omega)⟩ (sdFinSub m hm z rIdx, c) <;> rfl
      have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h2k]
      refine ⟨fun x ↦ ?_, fun i j rIdx cIdx a b hab ↦ ?_⟩
      · rw [hst_succ (2 * k + 1) x]
        unfold batchUpd
        simp only [hlt32_odd, ↓reduceIte, hmod_odd]
        cases sdLeaderInv hn x <;> exact ⟨(hstep1.1 x).1, (hstep1.1 x).2.1⟩
      · rw [hst_succ (2 * k + 1) (sdLeaderOf hn (i, j))]
        unfold batchUpd batchSend
        simp only [hlt32_odd, ↓reduceIte, hmod_odd, hdiv_odd, sdLeaderInv_of hn (i, j)]
        by_cases hpair : a = a₀ ∧ b = b₀
        · rcases hpair with ⟨rfl, rfl⟩
          dsimp only [a₀, b₀]
          simp only [and_self, ↓reduceIte, sdLeaderInv_of]
          have hst1 := hstep1.2 (sdFinAdd m hm rIdx j) cIdx i
            (sdFinSub m hm (sdFinAdd m hm rIdx j) j)
          dsimp only [a₀, b₀, m] at hst1
          rw [hst1, sdFinSub_add_right hm rIdx j, sdFinSub_add_left hm rIdx j]
        · have hpair' : ¬ (a = ⟨(k / 4) % 4, Nat.mod_lt _ (by omega)⟩ ∧
              b = ⟨k % 4, Nat.mod_lt _ (by omega)⟩) := hpair
          simp only [hpair', ↓reduceIte]
          rw [(hstep1.1 (sdLeaderOf hn (i, j))).2.2]
          have hlt_k : a.val * 4 + b.val < k := by
            have hne : a.val * 4 + b.val ≠ k := by
              intro heq
              have ha : a = a₀ := Fin.ext (by omega)
              have hb : b = b₀ := Fin.ext (by omega)
              exact hpair ⟨ha, hb⟩
            omega
          exact hprev.2 i j rIdx cIdx a b hlt_k
  have hhop : ∀ h : ℕ,
      (∀ (i j rIdx cIdx : Fin m) (a b : Fin 4),
        (stAt (32 + 13 * h) (sdLeaderOf hn (i, j))).blockA a b rIdx cIdx =
          match sdGridInv a (i, rIdx), sdGridInv b (j, cIdx) with
          | some x, some y => rowA x y
          | _, _ => alg.top) ∧
      (∀ x s', (stAt (32 + 13 * h) x).dist s' =
        ((minPlusStep alg rowA)^[h] (fun y ↦ D0 y s')) x) := by
    intro h
    induction h with
    | zero =>
      have h16 := hsetup 16 le_rfl
      refine ⟨fun i j rIdx cIdx a b ↦ ?_, fun x s' ↦ ?_⟩
      · exact h16.2 i j rIdx cIdx a b (by have := a.isLt; have := b.isLt; omega)
      · rw [Nat.mul_zero, Nat.add_zero]
        exact congrFun (h16.1 x).2 s'
    | succ h ih =>
      let base := 32 + 13 * h
      let Dcur : V → Fin m → W := fun x s' ↦ ((minPlusStep alg rowA)^[h] (fun y ↦ D0 y s')) x
      have ht_mod : ∀ t < 13, ¬ (base + t < 32) ∧ (base + t - 32) % 13 = t := by
        intro t ht
        refine ⟨by omega, ?_⟩
        rw [show base + t - 32 = t + 13 * h by omega, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt ht]
      have hA : ∀ k ≤ 4,
          (∀ x, (stAt (base + k) x).blockA = (stAt base x).blockA ∧
            (stAt (base + k) x).dist = (stAt base x).dist) ∧
          (∀ (c s' j : Fin m) (b : Fin 4), b.val < k →
            (stAt (base + k) (sdLeaderOf hn (c, s'))).hopBuf b j =
              match sdGridInv b (j, c) with
              | none => alg.top
              | some y => Dcur y s') := by
        intro k
        induction k with
        | zero =>
          intro _
          exact ⟨fun x ↦ ⟨rfl, rfl⟩, fun _ _ _ _ hb ↦ (Nat.not_lt_zero _ hb).elim⟩
        | succ k ihk =>
          intro hk4
          have hpk := ihk (by omega)
          have hmod := ht_mod k (by omega)
          have hklt4 : k < 4 := by omega
          refine ⟨fun x ↦ ?_, fun c s' j b hb ↦ ?_⟩
          · rw [show base + (k + 1) = (base + k) + 1 by omega, hst_succ (base + k) x]
            unfold batchUpd
            simp only [hmod.1, ↓reduceIte, hmod.2, hklt4, ↓reduceDIte]
            cases sdLeaderInv hn x <;> exact hpk.1 x
          · rw [show base + (k + 1) = (base + k) + 1 by omega,
              hst_succ (base + k) (sdLeaderOf hn (c, s'))]
            unfold batchUpd batchSend
            simp only [hmod.1, ↓reduceIte, hmod.2, hklt4, ↓reduceDIte, sdLeaderInv_of hn (c, s')]
            by_cases hbk : b = ⟨k, hklt4⟩
            · subst hbk
              simp only [Function.update_self]
              cases hg : sdGridInv ⟨k, hklt4⟩ (j, c) with
              | none => rfl
              | some y =>
                obtain ⟨hsy, hcy⟩ := sdGridInv_some hn ⟨k, hklt4⟩ (j, c) y hg
                simp only [hsy, hcy, and_self, ↓reduceIte, (hpk.1 y).2]
                exact ih.2 y s'
            · simp only [Function.update_of_ne hbk]
              have hlt : b.val < k := by
                have hne : b.val ≠ k := fun heq ↦ hbk (Fin.ext heq)
                omega
              exact hpk.2 c s' j b hlt
      have hB : ∀ k ≤ 4,
          (∀ x, (stAt (base + 4 + k) x).blockA = (stAt base x).blockA ∧
            (stAt (base + 4 + k) x).hopBuf = (stAt (base + 4) x).hopBuf) ∧
          (∀ (i j c s' : Fin m) (b : Fin 4), b.val < k →
            (stAt (base + 4 + k) (sdLeaderOf hn (i, j))).colD b c s' =
              match sdGridInv b (j, c) with
              | none => alg.top
              | some y => Dcur y s') := by
        intro k
        induction k with
        | zero =>
          intro _
          exact ⟨fun x ↦ ⟨((hA 4 le_rfl).1 x).1, rfl⟩,
            fun _ _ _ _ _ hb ↦ (Nat.not_lt_zero _ hb).elim⟩
        | succ k ihk =>
          intro hk4
          have hpk := ihk (by omega)
          have hmod := ht_mod (4 + k) (by omega)
          have hnot4 : ¬ (4 + k < 4) := by omega
          have hlt8 : 4 + k < 8 := by omega
          have hm' : ¬ (base + 4 + k < 32) ∧ (base + 4 + k - 32) % 13 = 4 + k := by
            simpa [Nat.add_assoc] using hmod
          refine ⟨fun x ↦ ?_, fun i j c s' b hb ↦ ?_⟩
          · rw [show base + 4 + (k + 1) = (base + 4 + k) + 1 by omega, hst_succ (base + 4 + k) x]
            unfold batchUpd
            simp only [hm'.1, ↓reduceIte, hm'.2, hnot4, hlt8, ↓reduceDIte]
            cases sdLeaderInv hn x <;> exact hpk.1 x
          · rw [show base + 4 + (k + 1) = (base + 4 + k) + 1 by omega,
              hst_succ (base + 4 + k) (sdLeaderOf hn (i, j))]
            unfold batchUpd batchSend
            simp only [hm'.1, ↓reduceIte, hm'.2, hnot4, hlt8, ↓reduceDIte,
              sdLeaderInv_of hn (i, j)]
            by_cases hbk : b = ⟨(4 + k) - 4, by omega⟩
            · rw [hbk]
              simp only [Function.update_self, sdLeaderInv_of hn (c, s'),
                (hpk.1 (sdLeaderOf hn (c, s'))).2]
              exact (hA 4 le_rfl).2 c s' j ⟨(4 + k) - 4, by omega⟩ (by omega)
            · simp only [Function.update_of_ne hbk]
              have hlt : b.val < k := by
                have hne : b.val ≠ (4 + k) - 4 := fun heq ↦ hbk (Fin.ext heq)
                omega
              exact hpk.2 i j c s' b hlt
      have hC : ∀ k ≤ 4,
          (∀ x, (stAt (base + 8 + k) x).blockA = (stAt base x).blockA ∧
            (stAt (base + 8 + k) x).colD = (stAt (base + 8) x).colD) ∧
          (∀ (rIdx s' i : Fin m) (a : Fin 4), a.val < k →
            (stAt (base + 8 + k) (sdLeaderOf hn (rIdx, s'))).nextD a i =
              match sdGridInv a (i, rIdx) with
              | none =>
                alg.finMin m fun _ ↦ alg.finMin 4 fun _ ↦ alg.finMin m fun _ ↦ alg.top
              | some x => minPlusStep alg rowA (fun y ↦ Dcur y s') x) := by
        intro k
        induction k with
        | zero =>
          intro _
          exact ⟨fun x ↦ ⟨((hB 4 le_rfl).1 x).1, rfl⟩,
            fun _ _ _ _ ha ↦ (Nat.not_lt_zero _ ha).elim⟩
        | succ k ihk =>
          intro hk4
          have hpk := ihk (by omega)
          have hmod := ht_mod (8 + k) (by omega)
          have hnot4 : ¬ (8 + k < 4) := by omega
          have hnot8 : ¬ (8 + k < 8) := by omega
          have hlt12 : 8 + k < 12 := by omega
          have hm' : ¬ (base + 8 + k < 32) ∧ (base + 8 + k - 32) % 13 = 8 + k := by
            simpa [Nat.add_assoc] using hmod
          refine ⟨fun x ↦ ?_, fun rIdx s' i a ha ↦ ?_⟩
          · rw [show base + 8 + (k + 1) = (base + 8 + k) + 1 by omega, hst_succ (base + 8 + k) x]
            unfold batchUpd
            simp only [hm'.1, ↓reduceIte, hm'.2, hnot4, hnot8, hlt12, ↓reduceDIte]
            cases sdLeaderInv hn x <;> exact hpk.1 x
          · rw [show base + 8 + (k + 1) = (base + 8 + k) + 1 by omega,
              hst_succ (base + 8 + k) (sdLeaderOf hn (rIdx, s'))]
            unfold batchUpd batchSend
            simp only [hm'.1, ↓reduceIte, hm'.2, hnot4, hnot8, hlt12, ↓reduceDIte,
              sdLeaderInv_of hn (rIdx, s')]
            by_cases hak : a = ⟨(8 + k) - 8, by omega⟩
            · rw [hak]
              simp only [Function.update_self]
              have hinner : ∀ j : Fin m,
                  (match sdLeaderInv hn (sdLeaderOf hn (i, j)),
                      sdLeaderInv hn (sdLeaderOf hn (rIdx, s')) with
                    | some _, some rs =>
                      alg.finMin 4 fun b ↦ alg.finMin m fun c ↦
                        alg.addOp
                          ((stAt (base + 8 + k) (sdLeaderOf hn (i, j))).blockA ⟨8 + k - 8, by omega⟩
                            b rs.1 c)
                          ((stAt (base + 8 + k) (sdLeaderOf hn (i, j))).colD b c rs.2)
                    | _, _ => alg.top) =
                  match sdGridInv ⟨8 + k - 8, by omega⟩ (i, rIdx) with
                  | none => alg.finMin 4 fun _ ↦ alg.finMin m fun _ ↦ alg.top
                  | some x => alg.finMin 4 fun b ↦ alg.finMin m fun c ↦
                      match sdGridInv b (j, c) with
                      | none => alg.top
                      | some y => alg.addOp (rowA x y) (Dcur y s') := by
                intro j
                simp only [sdLeaderInv_of hn (i, j), sdLeaderInv_of hn (rIdx, s'),
                  (hpk.1 (sdLeaderOf hn (i, j))).1, (hpk.1 (sdLeaderOf hn (i, j))).2]
                have hblk := fun b c ↦ ih.1 i j rIdx c ⟨8 + k - 8, by omega⟩ b
                have hcd := fun b c ↦ (hB 4 le_rfl).2 i j c s' b b.isLt
                cases hg : sdGridInv ⟨8 + k - 8, by omega⟩ (i, rIdx) with
                | none =>
                  congr 1; funext b; congr 1; funext c
                  rw [hblk b c, hg, alg.top_addOp]
                | some x =>
                  congr 1; funext b; congr 1; funext c
                  rw [hblk b c, hcd b c, hg]
                  cases sdGridInv b (j, c) with
                  | none => rw [alg.top_addOp]
                  | some y => rfl
              cases hg : sdGridInv ⟨8 + k - 8, by omega⟩ (i, rIdx) with
              | none =>
                congr 1; funext j
                have hj := hinner j
                rw [hg] at hj
                simpa [sdLeaderInv_of hn (rIdx, s')] using hj
              | some x =>
                unfold minPlusStep
                congr 1; funext j
                have hj := hinner j
                rw [hg] at hj
                simpa [sdLeaderInv_of hn (rIdx, s')] using hj
            · simp only [Function.update_of_ne hak]
              have hlt : a.val < k := by
                have hne : a.val ≠ (8 + k) - 8 := fun heq ↦ hak (Fin.ext heq)
                omega
              exact hpk.2 rIdx s' i a hlt
      have hm12 := ht_mod 12 (by omega)
      have h13 : 32 + 13 * (h + 1) = (base + 12) + 1 := by omega
      rw [h13]
      refine ⟨fun i j rIdx cIdx a b ↦ ?_, fun x s' ↦ ?_⟩
      · rw [hst_succ (base + 12) (sdLeaderOf hn (i, j))]
        unfold batchUpd
        simp only [hm12.1, ↓reduceIte, hm12.2, show ¬ (12 < 4) by omega,
          show ¬ (12 < 8) by omega, show ¬ (12 < 12) by omega, ↓reduceDIte]
        rw [((hC 4 le_rfl).1 (sdLeaderOf hn (i, j))).1]
        exact ih.1 i j rIdx cIdx a b
      · rw [hst_succ (base + 12) x]
        unfold batchUpd batchSend
        simp only [hm12.1, ↓reduceIte, hm12.2, show ¬ (12 < 4) by omega,
          show ¬ (12 < 8) by omega, show ¬ (12 < 12) by omega, ↓reduceDIte,
          sdLeaderInv_of hn ((sdCellOf hn x).2, s')]
        have hres := (hC 4 le_rfl).2 (sdCellOf hn x).2 s' (sdCellOf hn x).1
          (sdSlotOf hn x) (sdSlotOf hn x).isLt
        rw [sdGridInv_self hn x] at hres
        rw [hres, Function.iterate_succ_apply']
  have hrun : (minPlusBatchProto V hn alg).runClique inp (32 + 13 * ℓ) u s =
      (stAt (32 + 13 * ℓ) u).dist s :=
    congrFun (wrapIterClique_run _ _ _ _ inp (32 + 13 * ℓ) u) s
  rw [hrun]
  exact (hhop ℓ).2 u s

/-! ### Multi-Batch Source Detection (`main.tex:183-185`) -/

/-- State type of `multiBatchMinPlus`. -/
abbrev MultiBatchState (V : Type u) [Fintype V] (W : Type v) (C : ℕ) :=
  ((V → W) × (Fin C → Fin (Nat.sqrt (Fintype.card V)) → W)) ×
    MinPlusBatchState V W × (Fin C → Fin (Nat.sqrt (Fintype.card V)) → W)

private def multiInit {V : Type u} [Fintype V] {W : Type v} (alg : MinPlusAlg W) (C : ℕ)
    (u : V) (inp : (V → W) × (Fin C → Fin (Nat.sqrt (Fintype.card V)) → W)) :
    MultiBatchState V W C :=
  let s0 := if hC : 0 < C then batchInit alg u (inp.1, inp.2 ⟨0, hC⟩)
    else batchInit alg u (inp.1, fun _ ↦ alg.top)
  (inp, s0, fun _ _ ↦ alg.top)

private noncomputable def multiSend {V : Type u} [Fintype V] (hn : 1 ≤ Fintype.card V)
    {W : Type v} (alg : MinPlusAlg W) (C ℓ : ℕ) (r : ℕ) (u : V)
    (st : MultiBatchState V W C) (dst : V) : W :=
  let R := 32 + 13 * ℓ
  if r / R < C then batchSend hn alg (r % R) u st.2.1 dst else alg.top

private noncomputable def multiUpd {V : Type u} [Fintype V] (hn : 1 ≤ Fintype.card V)
    {W : Type v} (alg : MinPlusAlg W) (C ℓ : ℕ) (r : ℕ) (u : V)
    (st : MultiBatchState V W C) (inbox : V → W) : MultiBatchState V W C :=
  let R := 32 + 13 * ℓ
  let b := r / R
  if hb : b < C then
    let st' := batchUpd hn alg (r % R) u st.2.1 inbox
    if r % R + 1 = R then
      let out' := Function.update st.2.2 ⟨b, hb⟩ st'.dist
      let nextSt :=
        if hb1 : b + 1 < C then batchInit alg u (st.1.1, st.1.2 ⟨b + 1, hb1⟩) else st'
      (st.1, nextSt, out')
    else
      (st.1, st', st.2.2)
  else st

/-- Run `C` sequential batches of `minPlusBatchProto` to handle up to `C * ⌊√n⌋` sources in
`C * (32 + 13 * ℓ)` deterministic Congested Clique rounds using message alphabet `W`. -/
noncomputable def multiBatchMinPlus (V : Type u) [Fintype V] [DecidableEq V]
    (hn : 1 ≤ Fintype.card V) {W : Type v} (alg : MinPlusAlg W) (C ℓ : ℕ) :
    CongestedCliqueProtocol V ((V → W) × (Fin C → Fin (Nat.sqrt (Fintype.card V)) → W))
      (MultiBatchState V W C) W (Fin C → Fin (Nat.sqrt (Fintype.card V)) → W) :=
  wrapIterClique (multiInit alg C) (multiSend hn alg C ℓ) (multiUpd hn alg C ℓ) (fun _ st ↦ st.2.2)

/-- Exact correctness of `multiBatchMinPlus` across all `C` batches (`C * (32 + 13 * ℓ)` rounds). -/
theorem multiBatchMinPlus_correct {V : Type u} [Fintype V] [DecidableEq V]
    (hn : 1 ≤ Fintype.card V) {W : Type v} (alg : MinPlusAlg W) (C ℓ : ℕ)
    (rowA : V → V → W) (D0 : V → Fin C → Fin (Nat.sqrt (Fintype.card V)) → W)
    (u : V) (b : Fin C) (s : Fin (Nat.sqrt (Fintype.card V))) :
    (multiBatchMinPlus V hn alg C ℓ).runClique (fun y ↦ (rowA y, D0 y)) (C * (32 + 13 * ℓ)) u b s =
      ((minPlusStep alg rowA)^[ℓ] (fun y ↦ D0 y b s)) u := by
  let P := minPlusBatchProto V hn alg
  let R := 32 + 13 * ℓ
  have hRpos : 0 < R := by omega
  let inp : V → (V → W) × (Fin C → Fin (Nat.sqrt (Fintype.card V)) → W) := fun y ↦ (rowA y, D0 y)
  let stM : ℕ → V → MultiBatchState V W C := (multiBatchMinPlus V hn alg C ℓ).state ⊤ inp
  have hM_zero : ∀ x, stM 0 x = multiInit alg C x (inp x) := fun x ↦
    wrapIterClique_state_zero _ _ _ _ inp x
  have hM_succ : ∀ r x, stM (r + 1) x =
      multiUpd hn alg C ℓ r x (stM r x) (fun w ↦ multiSend hn alg C ℓ r w (stM r w) x) :=
    fun r x ↦ wrapIterClique_state_succ _ _ _ _ inp r x
  have hP_zero : ∀ (D : V → Fin (Nat.sqrt (Fintype.card V)) → W) x,
      P.state ⊤ (fun y ↦ (rowA y, D y)) 0 x = batchInit alg x (rowA x, D x) := fun D x ↦
    wrapIterClique_state_zero _ _ _ _ (fun y ↦ (rowA y, D y)) x
  have hP_succ : ∀ (D : V → Fin (Nat.sqrt (Fintype.card V)) → W) r x,
      P.state ⊤ (fun y ↦ (rowA y, D y)) (r + 1) x =
        batchUpd hn alg r x (P.state ⊤ (fun y ↦ (rowA y, D y)) r x)
          (fun w ↦ batchSend hn alg r w (P.state ⊤ (fun y ↦ (rowA y, D y)) r w) x) := fun D r x ↦
    wrapIterClique_state_succ _ _ _ _ (fun y ↦ (rowA y, D y)) r x
  have hP_run : ∀ (D : V → Fin (Nat.sqrt (Fintype.card V)) → W) x,
      P.runClique (fun y ↦ (rowA y, D y)) R x = (P.state ⊤ (fun y ↦ (rowA y, D y)) R x).dist :=
    fun D x ↦ wrapIterClique_run _ _ _ _ (fun y ↦ (rowA y, D y)) R x
  have hbatch : ∀ k ≤ C, ∀ x,
      (stM (k * R) x).1 = inp x ∧
      (∀ hk : k < C, (stM (k * R) x).2.1 = batchInit alg x (rowA x, D0 x ⟨k, hk⟩)) ∧
      (∀ b' : Fin C, b'.val < k →
        (stM (k * R) x).2.2 b' = P.runClique (fun y ↦ (rowA y, D0 y b')) R x) := by
    intro k
    induction k with
    | zero =>
      intro _ x
      rw [Nat.zero_mul, hM_zero x]
      refine ⟨rfl, fun hk ↦ ?_, fun b' hb' ↦ (Nat.not_lt_zero _ hb').elim⟩
      simp [multiInit, hk, inp]
    | succ k ih =>
      intro hkC
      have hklt : k < C := by omega
      have hprev := ih (by omega)
      have hinner : ∀ t < R, ∀ x,
          (stM (k * R + t) x).1 = inp x ∧
          (stM (k * R + t) x).2.1 = P.state ⊤ (fun y ↦ (rowA y, D0 y ⟨k, hklt⟩)) t x ∧
          (stM (k * R + t) x).2.2 = (stM (k * R) x).2.2 := by
        intro t
        induction t with
        | zero =>
          intro _ x
          rw [Nat.add_zero, hP_zero]
          exact ⟨(hprev x).1, (hprev x).2.1 hklt, rfl⟩
        | succ t iht =>
          intro htR x
          have hpt := iht (by omega)
          have hdiv : (k * R + t) / R = k := by
            rw [mul_comm k R, Nat.mul_add_div hRpos, Nat.div_eq_of_lt (by omega)]; omega
          have hmod : (k * R + t) % R = t := by
            rw [mul_comm k R, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hnot_end : ¬ (t + 1 = R) := by omega
          rw [show k * R + (t + 1) = (k * R + t) + 1 by omega, hM_succ (k * R + t) x]
          dsimp only [multiUpd, multiSend]
          simp only [show (k * R + t) / (32 + 13 * ℓ) = k from hdiv, hklt, ↓reduceDIte,
            show (k * R + t) % (32 + 13 * ℓ) = t from hmod,
            show ¬ (t + 1 = 32 + 13 * ℓ) from hnot_end, ↓reduceIte,
            (hpt x).1, (hpt x).2.2]
          refine ⟨trivial, ?_, trivial⟩
          rw [hP_succ]
          have hfn : (fun w ↦ batchSend hn alg t w (stM (k * R + t) w).2.1 x) =
              fun w ↦ batchSend hn alg t w
                (P.state ⊤ (fun y ↦ (rowA y, D0 y ⟨k, hklt⟩)) t w) x := by
            funext w; rw [(hpt w).2.1]
          rw [(hpt x).2.1, hfn]
      intro x
      have hlast_eq : (k + 1) * R = (k * R + (R - 1)) + 1 := by
        have hkr : (k + 1) * R = k * R + R := by ring
        omega
      have hdiv : (k * R + (R - 1)) / R = k := by
        rw [mul_comm k R, Nat.mul_add_div hRpos, Nat.div_eq_of_lt (by omega)]; omega
      have hmod : (k * R + (R - 1)) % R = R - 1 := by
        rw [mul_comm k R, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hend : (R - 1) + 1 = R := by omega
      have hpt := hinner (R - 1) (by omega)
      have hP_final : batchUpd hn alg (R - 1) x (stM (k * R + (R - 1)) x).2.1
          (fun w ↦ batchSend hn alg (R - 1) w (stM (k * R + (R - 1)) w).2.1 x) =
          P.state ⊤ (fun y ↦ (rowA y, D0 y ⟨k, hklt⟩)) R x := by
        conv_rhs => rw [show R = (R - 1) + 1 by omega, hP_succ]
        have hfn : (fun w ↦ batchSend hn alg (R - 1) w (stM (k * R + (R - 1)) w).2.1 x) =
            fun w ↦ batchSend hn alg (R - 1) w
              (P.state ⊤ (fun y ↦ (rowA y, D0 y ⟨k, hklt⟩)) (R - 1) w) x := by
          funext w; rw [(hpt w).2.1]
        rw [(hpt x).2.1, hfn]
      rw [hlast_eq, hM_succ (k * R + (R - 1)) x]
      dsimp only [multiUpd, multiSend]
      simp only [show (k * R + (R - 1)) / (32 + 13 * ℓ) = k from hdiv, hklt, ↓reduceDIte,
        show (k * R + (R - 1)) % (32 + 13 * ℓ) = R - 1 from hmod,
        show R - 1 + 1 = 32 + 13 * ℓ from hend, ↓reduceIte, (hpt x).1, (hpt x).2.2]
      refine ⟨trivial, fun hk1 ↦ ?_, fun b' hb' ↦ ?_⟩
      · simp [hk1, inp]
      · by_cases hbk : b' = ⟨k, hklt⟩
        · subst hbk
          simp only [Function.update_self]
          rw [hP_final]
          exact (hP_run _ x).symm
        · simp only [Function.update_of_ne hbk]
          have hlt : b'.val < k := by
            have hne : b'.val ≠ k := fun heq ↦ hbk (Fin.ext heq)
            omega
          exact (hprev x).2.2 b' hlt
  have hrun : (multiBatchMinPlus V hn alg C ℓ).runClique inp (C * R) u = (stM (C * R) u).2.2 :=
    wrapIterClique_run _ _ _ _ inp (C * R) u
  have hout := (hbatch C le_rfl u).2.2 b b.isLt
  rw [hrun, hout]
  exact minPlusBatchProto_correct hn alg rowA (fun y ↦ D0 y b) ℓ u s

/-! ### Source Detection Theorems (`main.tex:183-185`) -/

/-- **Source Detection in Congested Clique (`main.tex:183-185`, Censor-Hillel et al. 2019)**:
Given any weighted undirected graph `G = (V, E, w)` with nonnegative edge weights (`n = |V| ≥ 1`),
any hop parameter `ℓ`, and any set of `|S| ≤ C * ⌊√n⌋` sources `S : Finset V`, there is a
deterministic Congested Clique protocol running in `C * (32 + 13 * ℓ)` rounds (`O(C * ℓ)`) in which
every node `u : V` starts knowing only its own incident edge weights and whether `u ∈ S`, and
outputs the exact `ℓ`-hop limited distance `hopDist G w ℓ u s` to every source `s ∈ S`. -/
theorem source_detection {V : Type u} [Fintype V] [DecidableEq V]
    (hn : 1 ≤ Fintype.card V) (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    (C ℓ : ℕ) (S : Finset V) (hS : S.card ≤ C * Nat.sqrt (Fintype.card V)) :
    ∃ (srcIdx : V → Option (Fin C × Fin (Nat.sqrt (Fintype.card V)))),
      (∀ s ∈ S, ∃ b i, srcIdx s = some (b, i)) ∧
      (∀ u s b i, srcIdx s = some (b, i) →
        (multiBatchMinPlus V hn MinPlusAlg.ennreal C ℓ).runClique
          (fun y ↦ (adjWeight G w y,
            fun b' i' ↦ if srcIdx y = some (b', i') then (0 : ℝ≥0∞) else ⊤))
          (C * (32 + 13 * ℓ)) u b i =
        hopDist G w ℓ u s) := by
  let m := Nat.sqrt (Fintype.card V)
  let eS : S ≃ Fin S.card := (Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))
  let eCm : Fin (C * m) ≃ Fin C × Fin m := finProdFinEquiv.symm
  let srcIdx : V → Option (Fin C × Fin m) := fun y ↦
    if hy : y ∈ S then
      some (eCm ⟨(eS ⟨y, hy⟩).val, Nat.lt_of_lt_of_le (eS ⟨y, hy⟩).isLt hS⟩)
    else none
  have hsrc_inj : ∀ v₁ v₂ p, srcIdx v₁ = some p → srcIdx v₂ = some p → v₁ = v₂ := by
    intro v₁ v₂ p h1 h2
    dsimp only [srcIdx] at h1 h2
    split_ifs at h1 with hv1
    split_ifs at h2 with hv2
    have heq := eCm.injective ((Option.some.inj h1).trans (Option.some.inj h2).symm)
    have hval : (eS ⟨v₁, hv1⟩).val = (eS ⟨v₂, hv2⟩).val := congrArg (Fin.val (n := C * m)) heq
    exact congrArg Subtype.val (eS.injective (Fin.ext hval))
  refine ⟨srcIdx, fun s hs ↦ ?_, fun u s b i hsi ↦ ?_⟩
  · exact ⟨(eCm ⟨(eS ⟨s, hs⟩).val, Nat.lt_of_lt_of_le (eS ⟨s, hs⟩).isLt hS⟩).1,
      (eCm ⟨(eS ⟨s, hs⟩).val, Nat.lt_of_lt_of_le (eS ⟨s, hs⟩).isLt hS⟩).2,
      by simp [srcIdx, hs]⟩
  · rw [multiBatchMinPlus_correct hn MinPlusAlg.ennreal C ℓ]
    have hiter : ∀ h y,
        ((minPlusStep MinPlusAlg.ennreal (adjWeight G w))^[h]
          (fun v' ↦ if srcIdx v' = some (b, i) then (0 : ℝ≥0∞) else ⊤)) y =
        hopDist G w h y s := by
      intro h
      induction h with
      | zero =>
        intro y
        rw [Function.iterate_zero_apply, hopDist_zero G w]
        by_cases hys : y = s
        · subst hys; simp [hsi]
        · have hne : srcIdx y ≠ some (b, i) := fun hy ↦ hys (hsrc_inj y s (b, i) hy hsi)
          simp [hys, hne]
      | succ h ih =>
        intro y
        rw [Function.iterate_succ_apply', minPlusStep_ennreal hn, hopDist_succ hw]
        refine iInf_congr fun x ↦ ?_
        rw [ih x]
    exact hiter ℓ u

/-- **Bounded-Bandwidth Integer Source Detection (`main.tex:183-185`)**:
On an integer-weighted graph whose edges satisfy `w(e) ∈ {1, ..., Wmax}` (so every `≤ ℓ`-hop
distance is bounded by `B = ℓ * Wmax`), Source Detection from `|S| ≤ C * ⌊√n⌋` sources runs in
`C * (32 + 13 * ℓ)` deterministic Congested Clique rounds with explicit finite message alphabet
`M = Option (Fin (ℓ * Wmax + 1))` of cardinality `Fintype.card M = ℓ * Wmax + 2` (`O(log n)` bits
when `ℓ, Wmax ≤ poly(n)`). -/
theorem source_detection_bounded_int {V : Type u} [Fintype V] [DecidableEq V]
    (hn : 1 ≤ Fintype.card V) (G : SimpleGraph V) (w : Sym2 V → ℝ) (Wmax : ℕ)
    (hint : ∀ ⦃a b : V⦄, G.Adj a b → ∃ k : ℕ, 1 ≤ k ∧ k ≤ Wmax ∧ w s(a, b) = (k : ℝ))
    (C ℓ : ℕ) (S : Finset V) (hS : S.card ≤ C * Nat.sqrt (Fintype.card V)) :
    let B := ℓ * Wmax
    ∃ (srcIdx : V → Option (Fin C × Fin (Nat.sqrt (Fintype.card V))))
      (rowA : V → V → Option (Fin (B + 1))),
      Fintype.card (Option (Fin (B + 1))) = B + 2 ∧
      (∀ s ∈ S, ∃ b i, srcIdx s = some (b, i)) ∧
      (∀ u s b i, srcIdx s = some (b, i) →
        MinPlusAlg.boundedToENNReal
          ((multiBatchMinPlus V hn (MinPlusAlg.boundedInt B) C ℓ).runClique
            (fun y ↦ (rowA y,
              fun b' i' ↦ if srcIdx y = some (b', i') then (MinPlusAlg.boundedInt B).zero
                else (MinPlusAlg.boundedInt B).top))
            (C * (32 + 13 * ℓ)) u b i) =
        hopDist G w ℓ u s) := by
  classical
  intro B
  have hw0 : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b) := fun a b hab ↦ by
    obtain ⟨k, _, _, hk⟩ := hint hab; rw [hk]; exact Nat.cast_nonneg k
  let m := Nat.sqrt (Fintype.card V)
  let eS : S ≃ Fin S.card := (Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))
  let eCm : Fin (C * m) ≃ Fin C × Fin m := finProdFinEquiv.symm
  let srcIdx : V → Option (Fin C × Fin m) := fun y ↦
    if hy : y ∈ S then
      some (eCm ⟨(eS ⟨y, hy⟩).val, Nat.lt_of_lt_of_le (eS ⟨y, hy⟩).isLt hS⟩)
    else none
  have hsrc_inj : ∀ v₁ v₂ p, srcIdx v₁ = some p → srcIdx v₂ = some p → v₁ = v₂ := by
    intro v₁ v₂ p h1 h2
    dsimp only [srcIdx] at h1 h2
    split_ifs at h1 with hv1
    split_ifs at h2 with hv2
    have heq := eCm.injective ((Option.some.inj h1).trans (Option.some.inj h2).symm)
    have hval : (eS ⟨v₁, hv1⟩).val = (eS ⟨v₂, hv2⟩).val := congrArg (Fin.val (n := C * m)) heq
    exact congrArg Subtype.val (eS.injective (Fin.ext hval))
  let rowA : V → V → Option (Fin (B + 1)) := fun u y ↦
    if u = y then some ⟨0, Nat.zero_lt_succ B⟩
    else if hab : G.Adj u y then
      let k := (hint hab).choose
      if hk : k < B + 1 then some ⟨k, hk⟩ else none
    else none
  have hrowA_eq : ∀ (hℓ : 1 ≤ ℓ) (u y : V),
      MinPlusAlg.boundedToENNReal (rowA u y) = adjWeight G w u y := by
    intro hℓ u y
    dsimp only [rowA, adjWeight]
    by_cases huy : u = y
    · simp [huy, MinPlusAlg.boundedToENNReal]
    · simp only [huy, ↓reduceIte]
      by_cases hab : G.Adj u y
      · simp only [hab, ↓reduceDIte, ↓reduceIte]
        have hspec := (hint hab).choose_spec
        have hlt : (hint hab).choose < B + 1 := by
          have : Wmax ≤ ℓ * Wmax := Nat.le_mul_of_pos_left Wmax hℓ
          omega
        simp only [hlt, ↓reduceDIte, MinPlusAlg.boundedToENNReal]
        conv_rhs => rw [hspec.2.2, ENNReal.ofReal_natCast]
      · simp [hab, MinPlusAlg.boundedToENNReal]
  have hwalk_le : ∀ {h : ℕ} {x y : V} (p : G.Walk x y), p.length ≤ h →
      ENNReal.ofReal (SimpleGraph.walkLength w p) ≤ ((h * Wmax : ℕ) : ℝ≥0∞) := by
    intro h x y p
    induction p generalizing h with
    | nil => intro _; simp
    | @cons a b c hab q ih =>
      intro hp
      have hlen : q.length + 1 ≤ h := by simpa using hp
      have hpos : 1 ≤ h := by omega
      obtain ⟨k, _, hkW, hkw⟩ := hint hab
      rw [SimpleGraph.walkLength_cons, hkw,
        ENNReal.ofReal_add (Nat.cast_nonneg k) (walkLength_nonneg hw0 q),
        ENNReal.ofReal_natCast]
      calc (k : ℝ≥0∞) + ENNReal.ofReal (SimpleGraph.walkLength w q)
          ≤ (Wmax : ℝ≥0∞) + (((h - 1) * Wmax : ℕ) : ℝ≥0∞) :=
            add_le_add (Nat.cast_le.mpr hkW) (ih (by omega))
        _ = ((Wmax + (h - 1) * Wmax : ℕ) : ℝ≥0∞) := by rw [Nat.cast_add]
        _ = ((h * Wmax : ℕ) : ℝ≥0∞) := by
            congr 1
            cases h with
            | zero => omega
            | succ h' => simp [Nat.add_mul, Nat.add_comm]
  have hhop_le_or_top : ∀ (h : ℕ) (x y : V),
      hopDist G w h x y ≤ ((h * Wmax : ℕ) : ℝ≥0∞) ∨ hopDist G w h x y = ⊤ := by
    intro h x y
    by_cases htop : hopDist G w h x y = ⊤
    · exact Or.inr htop
    · left
      obtain ⟨p, hplen, hpeq⟩ := exists_walk_eq_hopDist (lt_top_iff_ne_top.mpr htop)
      rw [← hpeq]
      exact hwalk_le p hplen
  refine ⟨srcIdx, rowA, by simp, fun s hs ↦ ?_, fun u s b i hsi ↦ ?_⟩
  · exact ⟨(eCm ⟨(eS ⟨s, hs⟩).val, Nat.lt_of_lt_of_le (eS ⟨s, hs⟩).isLt hS⟩).1,
      (eCm ⟨(eS ⟨s, hs⟩).val, Nat.lt_of_lt_of_le (eS ⟨s, hs⟩).isLt hS⟩).2,
      by simp [srcIdx, hs]⟩
  · rw [multiBatchMinPlus_correct hn (MinPlusAlg.boundedInt B) C ℓ]
    by_cases hℓ0 : ℓ = 0
    · subst hℓ0
      rw [Function.iterate_zero_apply, hopDist_zero G w]
      by_cases hus : u = s
      · subst hus; simp [hsi, MinPlusAlg.boundedInt, MinPlusAlg.boundedToENNReal]
      · have hne : srcIdx u ≠ some (b, i) := fun hu ↦ hus (hsrc_inj u s (b, i) hu hsi)
        simp [hus, hne, MinPlusAlg.boundedInt, MinPlusAlg.boundedToENNReal]
    · have hℓpos : 1 ≤ ℓ := Nat.pos_of_ne_zero hℓ0
      have hiter : ∀ h ≤ ℓ, ∀ y : V,
          MinPlusAlg.boundedToENNReal
            (((minPlusStep (MinPlusAlg.boundedInt B) rowA)^[h]
              (fun v' ↦ if srcIdx v' = some (b, i) then (MinPlusAlg.boundedInt B).zero
                else (MinPlusAlg.boundedInt B).top)) y) =
          hopDist G w h y s := by
        intro h
        induction h with
        | zero =>
          intro _ y
          rw [Function.iterate_zero_apply, hopDist_zero G w]
          by_cases hys : y = s
          · subst hys; simp [hsi, MinPlusAlg.boundedInt, MinPlusAlg.boundedToENNReal]
          · have hne : srcIdx y ≠ some (b, i) := fun hy ↦ hys (hsrc_inj y s (b, i) hy hsi)
            simp [hys, hne, MinPlusAlg.boundedInt, MinPlusAlg.boundedToENNReal]
        | succ h ih =>
          intro hhℓ y
          have hprev := ih (by omega)
          rw [Function.iterate_succ_apply']
          rw [boundedToENNReal_minPlusStep hn rowA _ y]
          · rw [hopDist_succ hw0]
            refine iInf_congr fun x ↦ ?_
            rw [hrowA_eq hℓpos y x, hprev x]
          · intro x
            rw [hrowA_eq hℓpos y x, hprev x]
            rcases hhop_le_or_top h x s with hfin | htop
            · by_cases hyx : y = x
              · subst hyx
                left
                simp only [adjWeight, ↓reduceIte, zero_add]
                exact hfin.trans (Nat.cast_le.mpr (Nat.mul_le_mul_right Wmax (by omega)))
              · by_cases hab : G.Adj y x
                · left
                  obtain ⟨k, _, hkW, hkw⟩ := hint hab
                  have hadj : adjWeight G w y x = (k : ℝ≥0∞) := by
                    simp [adjWeight, hyx, hab, hkw]
                  rw [hadj]
                  calc (k : ℝ≥0∞) + hopDist G w h x s
                      ≤ (Wmax : ℝ≥0∞) + ((h * Wmax : ℕ) : ℝ≥0∞) :=
                        add_le_add (Nat.cast_le.mpr hkW) hfin
                    _ = (((h + 1) * Wmax : ℕ) : ℝ≥0∞) := by
                        rw [← Nat.cast_add]; congr 1; ring
                    _ ≤ (B : ℝ≥0∞) := Nat.cast_le.mpr (Nat.mul_le_mul_right Wmax hhℓ)
                · right
                  simp [adjWeight, hyx, hab]
            · right; rw [htop, add_top]
      exact hiter ℓ le_rfl u

end Papers.arxiv_1911_07154
