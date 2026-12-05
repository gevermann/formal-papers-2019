module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, Aritra Banik, Sujoy
   Bhore, Martin Nöllenburg, "Geometric Planar Networks on Bichromatic Points",
   arXiv:1911.08924, https://arxiv.org/abs/1911.08924, DOI:
   https://doi.org/10.1016/j.tcs.2021.09.035. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_1911_08924.Defs
public import Papers.arxiv_1911_08924.HamiltonianPath
import Mathlib.Tactic.Linarith

/-!
# Section 2.2: Linear-Time Non-Crossing Hamiltonian Path Algorithm

This module formalizes Section 2.2 of *Geometric Planar Networks on Bichromatic Points*
(`arXiv:1911.08924`, `main.tex:254-309`):

- Formalization of the literal static-successor algorithm (`origLinearHamPathPreCheck`,
  `origLinearHamPathEndCheck`) together with compiling counterexamples on 6 points (`R B B R R B`)
  refuting the literal statement of the Section 2.2 Lemma (`main.tex:289-291`), a 4-point
  counterexample (`R B R B`) refuting the literal nesting claim of Observation 2
  (`main.tex:299-301`), and a 6-point counterexample (`B R R B B R`) showing that different-color
  arcs skipping inactive vertices must select the halfplane side matching the color of `p`.
- Repaired linear-time three-pointer algorithm (`linearHamPathM : TimeM ℕ ...`) proving
  **Observation 1** (`obs:markers`, `linearHamPath_markers_inv`), **Repaired Observation 2**
  (`linearHamPath_sameSide_nonInterleaving`), and the **Section 2.2 Theorem**
  (`linearHamPath_theorem`, running in `≤ 3 * N` steps in `TimeM ℕ`).
-/

namespace Papers.arxiv_1911_08924

open Cslib.Algorithms.Lean

public section

/-! ### Section 2.2: Literal static-successor algorithm counterexamples (`main.tex:254-301`) -/

/-- Rightmost active point of color `c` given an activity predicate `act`. -/
def rightmostActive {N : ℕ} (P : CollinearBichromatic N) (act : Fin N → Bool)
    (c : PointColor) : Option (Fin N) :=
  ((List.finRange N).reverse).find? fun i => act i && decide (P.color i = c)

/-- One iteration of the literal static-successor algorithm (`main.tex:260-274`) at vertex `p`
with static successor `q = S(p)`. -/
def origStep {N : ℕ} (P : CollinearBichromatic N) (act : Fin N → Bool)
    (p q : Fin N) : (Fin N → Bool) × List (ArcEdge N) :=
  if P.color p ≠ P.color q then
    (fun i => if i = p then false else act i, [⟨p, q, .above⟩])
  else
    match P.color p with
    | .red =>
      match rightmostActive P act .blue with
      | some lb =>
        (fun i => if i = p || i = lb then false else act i,
          [⟨p, lb, .above⟩, ⟨lb, q, .above⟩])
      | none => (fun i => if i = p then false else act i, [])
    | .blue =>
      match rightmostActive P act .red with
      | some lr =>
        (fun i => if i = p || i = lr then false else act i,
          [⟨p, lr, .below⟩, ⟨lr, q, .below⟩])
      | none => (fun i => if i = p then false else act i, [])

/-- Literal Section 2.2 algorithm (`main.tex:260-274`), checking `S(p)` active at the end of
each iteration (as literally written on `main.tex:273`). -/
def origLinearHamPathEndCheckAux {N : ℕ} (P : CollinearBichromatic N) :
    ℕ → ℕ → (Fin N → Bool) → List (ArcEdge N) → List (ArcEdge N)
  | 0, _, _, acc => acc
  | fuel + 1, k, act, acc =>
    if hk : k + 1 < N then
      let p : Fin N := ⟨k, by omega⟩
      let q : Fin N := ⟨k + 1, hk⟩
      let res := origStep P act p q
      let acc' := acc ++ res.2
      if res.1 q then
        origLinearHamPathEndCheckAux P fuel (k + 1) res.1 acc'
      else
        acc'
    else acc

/-- Literal Section 2.2 algorithm (end-of-loop check on `S(p)` active). -/
def origLinearHamPathEndCheck {N : ℕ} (P : CollinearBichromatic N) : List (ArcEdge N) :=
  origLinearHamPathEndCheckAux P N 0 (fun _ => true) []

/-- Literal Section 2.2 algorithm checking `S(p)` active before processing `p`. -/
def origLinearHamPathPreCheckAux {N : ℕ} (P : CollinearBichromatic N) :
    ℕ → ℕ → (Fin N → Bool) → List (ArcEdge N) → List (ArcEdge N)
  | 0, _, _, acc => acc
  | fuel + 1, k, act, acc =>
    if hk : k + 1 < N then
      let p : Fin N := ⟨k, by omega⟩
      let q : Fin N := ⟨k + 1, hk⟩
      if act q then
        let res := origStep P act p q
        origLinearHamPathPreCheckAux P fuel (k + 1) res.1 (acc ++ res.2)
      else acc
    else acc

/-- Literal Section 2.2 algorithm (pre-check on `S(p)` active). -/
def origLinearHamPathPreCheck {N : ℕ} (P : CollinearBichromatic N) : List (ArcEdge N) :=
  origLinearHamPathPreCheckAux P N 0 (fun _ => true) []

/-- Concrete 6-point balanced configuration `R B B R R B` (`|R| = |B| = 3`) refuting the literal
static-successor Section 2.2 Lemma (`main.tex:289-291`). -/
def cexStaticSuccConfig : CollinearBichromatic 6 where
  coord i := (i.val : ℝ)
  coord_strictMono _ _ h := Nat.cast_lt.mpr h
  color
    | ⟨0, _⟩ => .red
    | ⟨1, _⟩ => .blue
    | ⟨2, _⟩ => .blue
    | ⟨3, _⟩ => .red
    | ⟨4, _⟩ => .red
    | ⟨5, _⟩ => .blue

theorem cexStaticSuccConfig_isBalanced : cexStaticSuccConfig.IsBalanced := by
  rw [CollinearBichromatic.isBalanced_iff, CollinearBichromatic.redFinset_eq_filter,
    CollinearBichromatic.blueFinset_eq_filter]
  decide

/-- **Formalization Note disproof (`main.tex:289-291`)**: on the balanced 6-point instance
`R B B R R B`, the literal static-successor algorithm of Section 2.2 fails under both loop
interpretations:
- With pre-check termination (`S(p)` inactive), it outputs only 4 edges and leaves vertex `5`
  isolated (degree 0), so no vertex order realizes a Hamiltonian path.
- With end-check termination (`main.tex:273`), it outputs 6 edges (rather than `6 - 1 = 5`),
  giving vertex `4` degree 3, so no vertex order realizes a Hamiltonian path. -/
theorem origLinearHamPath_counterexample_n3 :
    cexStaticSuccConfig.IsBalanced ∧
    (¬ ∃ vs, IsNonCrossingHamPath cexStaticSuccConfig vs
      (origLinearHamPathPreCheck cexStaticSuccConfig)) ∧
    (¬ ∃ vs, IsNonCrossingHamPath cexStaticSuccConfig vs
      (origLinearHamPathEndCheck cexStaticSuccConfig)) := by
  refine ⟨cexStaticSuccConfig_isBalanced, ?_, ?_⟩
  · rintro ⟨vs, h⟩
    have hvs_len : vs.length = 6 := by
      have hcard : vs.toFinset = Finset.univ := by ext x; simp [h.mem_all x]
      have h1 : vs.toFinset.card = vs.length := List.toFinset_card_of_nodup h.nodup
      rw [hcard, Finset.card_univ, Fintype.card_fin] at h1
      exact h1.symm
    have hlen := h.realizes.length_add_one
    have he_len : (origLinearHamPathPreCheck cexStaticSuccConfig).length = 4 := by decide
    omega
  · rintro ⟨vs, h⟩
    have hvs_len : vs.length = 6 := by
      have hcard : vs.toFinset = Finset.univ := by ext x; simp [h.mem_all x]
      have h1 : vs.toFinset.card = vs.length := List.toFinset_card_of_nodup h.nodup
      rw [hcard, Finset.card_univ, Fintype.card_fin] at h1
      exact h1.symm
    have hlen := h.realizes.length_add_one
    have he_len : (origLinearHamPathEndCheck cexStaticSuccConfig).length = 6 := by decide
    omega

/-- Concrete 4-point alternating balanced configuration `R B R B` (`|R| = |B| = 2`) showing that
two small arcs drawn above `H` in different iterations can be disjoint rather than nested
(`main.tex:299-301`). -/
def cexAlternating4Config : CollinearBichromatic 4 where
  coord i := (i.val : ℝ)
  coord_strictMono _ _ h := Nat.cast_lt.mpr h
  color
    | ⟨0, _⟩ => .red
    | ⟨1, _⟩ => .blue
    | ⟨2, _⟩ => .red
    | ⟨3, _⟩ => .blue

/-- **Formalization Note disproof (`main.tex:299-301`)**: on `R B R B`, both `(0, 1)` and
`(2, 3)` are added above `H` in different iterations (iterations 1 and 3), yet neither arc's
endpoints lie between the other's (`0 < 1 < 2 < 3`). -/
theorem obs_sameSide_nested_counterexample_n2 :
    cexAlternating4Config.IsBalanced ∧
    ∃ e₁ ∈ origLinearHamPathPreCheck cexAlternating4Config,
    ∃ e₂ ∈ origLinearHamPathPreCheck cexAlternating4Config,
      e₁.side = .above ∧ e₂.side = .above ∧ e₁.toSym2 ≠ e₂.toSym2 ∧
      ¬ (min e₁.u e₁.v ≤ min e₂.u e₂.v ∧ max e₂.u e₂.v ≤ max e₁.u e₁.v) ∧
      ¬ (min e₂.u e₂.v ≤ min e₁.u e₁.v ∧ max e₁.u e₁.v ≤ max e₂.u e₂.v) := by
  have hbal : cexAlternating4Config.IsBalanced := by
    rw [CollinearBichromatic.isBalanced_iff, CollinearBichromatic.redFinset_eq_filter,
      CollinearBichromatic.blueFinset_eq_filter]
    decide
  have hlist : origLinearHamPathPreCheck cexAlternating4Config =
      [⟨⟨0, by omega⟩, ⟨1, by omega⟩, .above⟩,
       ⟨⟨1, by omega⟩, ⟨2, by omega⟩, .above⟩,
       ⟨⟨2, by omega⟩, ⟨3, by omega⟩, .above⟩] := rfl
  refine ⟨hbal, ⟨⟨0, by omega⟩, ⟨1, by omega⟩, .above⟩, ?_,
    ⟨⟨2, by omega⟩, ⟨3, by omega⟩, .above⟩, ?_, rfl, rfl, by decide, by decide, by decide⟩
  · rw [hlist]; exact List.mem_cons_self ..
  · rw [hlist]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))

/-- Concrete 6-point balanced configuration `B R R B B R` (`|R| = |B| = 3`) showing that skipping
inactive points while always drawing `(p, S'(p))` above `H` creates a crossing above `H`. -/
def cexFlipColorConfig : CollinearBichromatic 6 where
  coord i := (i.val : ℝ)
  coord_strictMono _ _ h := Nat.cast_lt.mpr h
  color
    | ⟨0, _⟩ => .blue
    | ⟨1, _⟩ => .red
    | ⟨2, _⟩ => .red
    | ⟨3, _⟩ => .blue
    | ⟨4, _⟩ => .blue
    | ⟨5, _⟩ => .red

/-- **Formalization Note disproof (`main.tex:263-264`)**: on `B R R B B R`, after red-red step
`(1, 4), (4, 2)` above `H` deactivates `4`, drawing the skipped edge `(3, 5)` above `H` causes
the open upper semicircles `(1, 4)` and `(3, 5)` to intersect in `EuclideanSpace ℝ (Fin 2)`. -/
theorem skipInactive_alwaysAbove_crosses_n3 :
    cexFlipColorConfig.IsBalanced ∧
    ¬ Disjoint (cexFlipColorConfig.arcSet ⟨1, by omega⟩ ⟨4, by omega⟩ .above)
      (cexFlipColorConfig.arcSet ⟨3, by omega⟩ ⟨5, by omega⟩ .above) := by
  have hbal : cexFlipColorConfig.IsBalanced := by
    rw [CollinearBichromatic.isBalanced_iff, CollinearBichromatic.redFinset_eq_filter,
      CollinearBichromatic.blueFinset_eq_filter]
    decide
  refine ⟨hbal, ?_⟩
  rw [cexFlipColorConfig.arcSet_disjoint_iff_not_interleaves (by decide) (by decide)
    (by decide) .above]
  push Not
  left
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-! ### Section 2.2: Repaired linear-time three-pointer algorithm (`main.tex:254-308`) -/

/-- Activity predicate in the 3-pointer representation: a vertex `i` is active iff `p ≤ i` and
`i < lrBound` (when red) or `i < lbBound` (when blue). -/
@[expose] def isActive3 {N : ℕ} (P : CollinearBichromatic N) (p lrBound lbBound : ℕ)
    (i : Fin N) : Bool :=
  decide (p ≤ i.val) &&
    match P.color i with
    | .red => decide (i.val < lrBound)
    | .blue => decide (i.val < lbBound)

/-- Scan rightward from `k` to find the next active vertex `< N`, charging `1` tick per step
in `TimeM ℕ`. -/
def scanNextActiveM {N : ℕ} (P : CollinearBichromatic N) (lrBound lbBound : ℕ) :
    (fuel : ℕ) → (k : ℕ) → TimeM ℕ (Option (Fin N))
  | 0, _ => pure none
  | fuel + 1, k =>
    if hk : k < N then
      let i : Fin N := ⟨k, hk⟩
      if (match P.color i with
          | .red => decide (k < lrBound)
          | .blue => decide (k < lbBound)) then
        TimeM.tick 1 *> pure (some i)
      else
        TimeM.tick 1 *> scanNextActiveM P lrBound lbBound fuel (k + 1)
    else
      pure none

/-- Scan leftward from `bound` to find the rightmost active vertex of color `c`, charging `1`
tick per step in `TimeM ℕ`. -/
def scanPrevColorM {N : ℕ} (P : CollinearBichromatic N) (c : PointColor) :
    (bound : ℕ) → TimeM ℕ (Option (Fin N))
  | 0 => pure none
  | b + 1 =>
    if hb : b < N then
      if P.color ⟨b, hb⟩ = c then
        TimeM.tick 1 *> pure (some ⟨b, hb⟩)
      else
        TimeM.tick 1 *> scanPrevColorM P c b
    else
      TimeM.tick 1 *> scanPrevColorM P c b

private theorem scanNextActiveM_spec {N : ℕ} (P : CollinearBichromatic N) (lrB lbB : ℕ) :
    ∀ (fuel k : ℕ), N - k ≤ fuel →
      ((scanNextActiveM P lrB lbB fuel k).ret = none →
        (∀ i : Fin N, k ≤ i.val → isActive3 P k lrB lbB i = false) ∧
        (scanNextActiveM P lrB lbB fuel k).time ≤ N - k) ∧
      (∀ q : Fin N, (scanNextActiveM P lrB lbB fuel k).ret = some q →
        k ≤ q.val ∧ isActive3 P k lrB lbB q = true ∧
        (∀ i : Fin N, k ≤ i.val → i.val < q.val → isActive3 P k lrB lbB i = false) ∧
        (scanNextActiveM P lrB lbB fuel k).time ≤ q.val - k + 1)
  | 0, k, hfuel => by
    have hkN : N ≤ k := by omega
    refine ⟨fun _ => ⟨fun i hi => by omega, by simp [scanNextActiveM]⟩,
      fun q hq => by simp [scanNextActiveM] at hq⟩
  | fuel + 1, k, hfuel => by
    simp only [scanNextActiveM]
    by_cases hk : k < N
    · simp only [hk, ↓reduceDIte]
      split_ifs with hcond
      · refine ⟨fun h => by simp [TimeM.ret_seqRight, TimeM.ret_pure] at h, fun q hq => ?_⟩
        simp only [TimeM.ret_seqRight, TimeM.ret_pure, Option.some.injEq] at hq
        subst hq
        refine ⟨le_rfl, ?_, fun i hi1 hi2 => by dsimp only at hi2; omega,
          by simp [TimeM.time_seqRight]⟩
        simp only [isActive3, le_rfl, decide_true, Bool.true_and]
        exact hcond
      · have hrec := scanNextActiveM_spec P lrB lbB fuel (k + 1) (by omega)
        have hfalse_k : isActive3 P k lrB lbB ⟨k, hk⟩ = false := by
          simp only [isActive3, le_rfl, decide_true, Bool.true_and]
          exact Bool.eq_false_iff.mpr hcond
        refine ⟨fun hnone => ?_, fun q hq => ?_⟩
        · simp only [TimeM.ret_seqRight] at hnone
          obtain ⟨hall, htime⟩ := hrec.1 hnone
          refine ⟨fun i hi => ?_, ?_⟩
          · rcases Nat.eq_or_lt_of_le hi with heq | hlt
            · have hi_eq : i = ⟨k, hk⟩ := Fin.ext heq.symm
              rw [hi_eq]; exact hfalse_k
            · have hnext := hall i (by omega)
              simp only [isActive3, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hnext ⊢
              rcases hnext with h1 | h2
              · omega
              · exact Or.inr h2
          · simp only [TimeM.time_seqRight, TimeM.time_tick]
            omega
        · simp only [TimeM.ret_seqRight] at hq
          obtain ⟨hq1, hq2, hq3, htime⟩ := hrec.2 q hq
          refine ⟨by omega, ?_, fun i hi1 hi2 => ?_, ?_⟩
          · simp only [isActive3, Bool.and_eq_true, decide_eq_true_eq] at hq2 ⊢
            exact ⟨by omega, hq2.2⟩
          · rcases Nat.eq_or_lt_of_le hi1 with heq | hlt
            · have hi_eq : i = ⟨k, hk⟩ := Fin.ext heq.symm
              rw [hi_eq]; exact hfalse_k
            · have hnext := hq3 i (by omega) hi2
              simp only [isActive3, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hnext ⊢
              rcases hnext with h1 | h2
              · omega
              · exact Or.inr h2
          · simp only [TimeM.time_seqRight, TimeM.time_tick]
            omega
    · simp only [hk, ↓reduceDIte]
      refine ⟨fun _ => ⟨fun i hi => by omega, by simp⟩, fun q hq => by simp at hq⟩

private theorem scanPrevColorM_spec {N : ℕ} (P : CollinearBichromatic N) (c : PointColor) :
    ∀ (bound : ℕ),
      ((scanPrevColorM P c bound).ret = none →
        (∀ i : Fin N, i.val < bound → P.color i ≠ c) ∧
        (scanPrevColorM P c bound).time ≤ bound) ∧
      (∀ q : Fin N, (scanPrevColorM P c bound).ret = some q →
        q.val < bound ∧ P.color q = c ∧
        (∀ i : Fin N, q.val < i.val → i.val < bound → P.color i ≠ c) ∧
        (scanPrevColorM P c bound).time ≤ bound - q.val)
  | 0 => ⟨fun _ => ⟨fun _ hi => by omega, by simp [scanPrevColorM]⟩,
      fun _ hq => by simp [scanPrevColorM] at hq⟩
  | b + 1 => by
    simp only [scanPrevColorM]
    by_cases hb : b < N
    · simp only [hb, ↓reduceDIte]
      by_cases hc : P.color ⟨b, hb⟩ = c
      · simp only [hc, ↓reduceIte]
        refine ⟨fun h => by simp [TimeM.ret_seqRight, TimeM.ret_pure] at h, fun q hq => ?_⟩
        simp only [TimeM.ret_seqRight, TimeM.ret_pure, Option.some.injEq] at hq
        subst hq
        exact ⟨Nat.lt_succ_self b, hc, fun _ h1 h2 => by dsimp only at h1; omega,
          by simp [TimeM.time_seqRight]⟩
      · simp only [hc, ↓reduceIte]
        have hrec := scanPrevColorM_spec P c b
        refine ⟨fun hnone => ?_, fun q hq => ?_⟩
        · simp only [TimeM.ret_seqRight] at hnone
          obtain ⟨hall, htime⟩ := hrec.1 hnone
          refine ⟨fun i hi => ?_, ?_⟩
          · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with heq | hlt
            · have hi_eq : i = ⟨b, hb⟩ := Fin.ext heq
              rw [hi_eq]; exact hc
            · exact hall i hlt
          · simp only [TimeM.time_seqRight, TimeM.time_tick]; omega
        · simp only [TimeM.ret_seqRight] at hq
          obtain ⟨hq1, hq2, hq3, htime⟩ := hrec.2 q hq
          refine ⟨by omega, hq2, fun i h1 h2 => ?_, ?_⟩
          · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp h2) with heq | hlt
            · have hi_eq : i = ⟨b, hb⟩ := Fin.ext heq
              rw [hi_eq]; exact hc
            · exact hq3 i h1 hlt
          · simp only [TimeM.time_seqRight, TimeM.time_tick]; omega
    · simp only [hb, ↓reduceDIte]
      have hrec := scanPrevColorM_spec P c b
      refine ⟨fun hnone => ?_, fun q hq => ?_⟩
      · simp only [TimeM.ret_seqRight] at hnone
        obtain ⟨hall, htime⟩ := hrec.1 hnone
        refine ⟨fun i hi => hall i (by omega), ?_⟩
        simp only [TimeM.time_seqRight, TimeM.time_tick]; omega
      · simp only [TimeM.ret_seqRight] at hq
        obtain ⟨hq1, hq2, hq3, htime⟩ := hrec.2 q hq
        refine ⟨by omega, hq2, fun i h1 h2 => hq3 i h1 (by omega), ?_⟩
        simp only [TimeM.time_seqRight, TimeM.time_tick]; omega

/-- Loop of the repaired linear-time 3-pointer algorithm (`main.tex:254-308`) instrumented in
`TimeM ℕ`. -/
def linearHamPathLoopM {N : ℕ} (P : CollinearBichromatic N) :
    (fuel : ℕ) → (p : Fin N) → (lrBound lbBound : ℕ) →
    List (Fin N) → List (ArcEdge N) →
    TimeM ℕ (List (Fin N) × List (ArcEdge N))
  | 0, _, _, _, revVs, revEs => pure (revVs.reverse, revEs.reverse)
  | fuel + 1, p, lrBound, lbBound, revVs, revEs => do
    let qOpt ← scanNextActiveM P lrBound lbBound (N - (p.val + 1)) (p.val + 1)
    match qOpt with
    | none => pure (revVs.reverse, revEs.reverse)
    | some q =>
      if P.color p ≠ P.color q then
        let s : ArcSide := match P.color p with | .red => .above | .blue => .below
        linearHamPathLoopM P fuel q lrBound lbBound (q :: revVs) (⟨p, q, s⟩ :: revEs)
      else
        match P.color p with
        | .red =>
          let bOpt ← scanPrevColorM P .blue lbBound
          match bOpt with
          | none => pure (revVs.reverse, revEs.reverse)
          | some b =>
            linearHamPathLoopM P fuel q lrBound b.val
              (q :: b :: revVs) (⟨b, q, .above⟩ :: ⟨p, b, .above⟩ :: revEs)
        | .blue =>
          let rOpt ← scanPrevColorM P .red lrBound
          match rOpt with
          | none => pure (revVs.reverse, revEs.reverse)
          | some r =>
            linearHamPathLoopM P fuel q r.val lbBound
              (q :: r :: revVs) (⟨r, q, .below⟩ :: ⟨p, r, .below⟩ :: revEs)

/-- Repaired linear-time algorithm for Section 2.2 (`main.tex:254-308`): runs in `TimeM ℕ`
with 3 monotone pointers `(p, lrBound, lbBound)`. -/
def linearHamPathM {N : ℕ} (P : CollinearBichromatic N) (hN : 0 < N) :
    TimeM ℕ (List (Fin N) × List (ArcEdge N)) :=
  linearHamPathLoopM P N ⟨0, hN⟩ N N [⟨0, hN⟩] []

/-- Loop invariant for the 3-pointer linear-time algorithm, capturing **Observation 1**
(`obs:markers`, `main.tex:285-287`), the active color-balance invariant, and the non-crossing
halfplane enclosure invariant. -/
structure LinearHamInv {N : ℕ} (P : CollinearBichromatic N) (hN : 0 < N)
    (p : Fin N) (lrB lbB : ℕ) (revVs : List (Fin N)) (revEs : List (ArcEdge N)) : Prop where
  /-- Bounds on the right-to-left pointers. -/
  hlrB : lrB ≤ N
  hlbB : lbB ≤ N
  /-- Current vertex `p` is active. -/
  hp_act : isActive3 P p.val lrB lbB p = true
  /-- `revVs` is nonempty and its head is `p`. -/
  hne : revVs ≠ []
  head_eq : revVs.head hne = p
  /-- `revVs` is duplicate-free. -/
  nodup : revVs.Nodup
  /-- Exact characterization of visited vertices (`obs:markers`, `main.tex:285-287`):
  every inactive vertex (`< p`, red `≥ lrB`, or blue `≥ lbB`) and `p` itself is in `revVs`,
  and no other active vertex is in `revVs`. -/
  mem_iff : ∀ i : Fin N, i ∈ revVs ↔ isActive3 P p.val lrB lbB i = false ∨ i = p
  /-- `revVs.reverse` is a bichromatic chain. -/
  chain : revVs.reverse.IsChain P.bipartiteGraph.Adj
  /-- `revEs.reverse` realizes `revVs.reverse`. -/
  realizes : RealizesArcChain revVs.reverse revEs.reverse
  /-- Non-crossing of all arcs added so far. -/
  nonCrossing : IsNonCrossingArcList P revEs.reverse
  /-- Active color-balance invariant: equal active counts when `color p = color 0`, and one
  extra active vertex of `color p` otherwise. -/
  balance :
    let actR := (Finset.univ.filter fun i : Fin N =>
      isActive3 P p.val lrB lbB i = true ∧ P.color i = .red).card
    let actB := (Finset.univ.filter fun i : Fin N =>
      isActive3 P p.val lrB lbB i = true ∧ P.color i = .blue).card
    (P.color p = P.color ⟨0, hN⟩ ∧ actR = actB) ∨
    (P.color p ≠ P.color ⟨0, hN⟩ ∧
      match P.color p with
      | .red => actR = actB + 1
      | .blue => actB = actR + 1)
  /-- Upper-arc enclosure invariant (`main.tex:299-301`): every upper arc `(a, c)` (`a < c`)
  satisfies `a ≤ p` and either `c ≤ p` or `lbB ≤ c`. -/
  above_encl : ∀ e ∈ revEs, e.side = .above →
    min e.u e.v ≤ p ∧ (max e.u e.v ≤ p ∨ lbB ≤ (max e.u e.v).val)
  /-- Lower-arc enclosure invariant (`main.tex:299-301`): every lower arc `(a, c)` (`a < c`)
  satisfies `a ≤ p` and either `c ≤ p` or `lrB ≤ c`. -/
  below_encl : ∀ e ∈ revEs, e.side = .below →
    min e.u e.v ≤ p ∧ (max e.u e.v ≤ p ∨ lrB ≤ (max e.u e.v).val)

private theorem LinearHamInv.loopless {N : ℕ} {P : CollinearBichromatic N} {hN : 0 < N}
    {p : Fin N} {lrB lbB : ℕ} {revVs : List (Fin N)} {revEs : List (ArcEdge N)}
    (h : LinearHamInv P hN p lrB lbB revVs revEs) :
    ∀ e ∈ revEs.reverse, e.u ≠ e.v := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hsym := h.realizes.edge_eq i hi
  have hlen := h.realizes.length_add_one
  have hadj : P.bipartiteGraph.Adj (revVs.reverse[i]'(by omega))
      (revVs.reverse[i + 1]'(by omega)) :=
    List.isChain_iff_getElem.mp h.chain i (by omega)
  have hne : revVs.reverse[i]'(by omega) ≠ revVs.reverse[i + 1]'(by omega) := hadj.ne
  intro heq
  have : s(revEs.reverse[i].u, revEs.reverse[i].v) =
      s(revEs.reverse[i].u, revEs.reverse[i].u) := by rw [heq]
  rw [← ArcEdge.toSym2_eq, hsym] at this
  rcases Sym2.eq_iff.mp this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hne (h1.trans h2.symm)

private theorem realizesArcChain_cons_rev {N : ℕ} {revVs : List (Fin N)}
    {revEs : List (ArcEdge N)} (hne : revVs ≠ [])
    (h : RealizesArcChain revVs.reverse revEs.reverse) (q : Fin N) (s : ArcSide) :
    RealizesArcChain (q :: revVs).reverse (⟨revVs.head hne, q, s⟩ :: revEs).reverse := by
  simp only [List.reverse_cons]
  have hsing : RealizesArcChain [q] [] := ⟨rfl, fun _ hi => by simp at hi⟩
  have h1 := realizesArcChain_append h hsing (by simpa using hne) (List.cons_ne_nil _ _) s
  simpa [List.getLast_reverse] using h1

private theorem isChain_cons_rev {N : ℕ} {G : SimpleGraph (Fin N)} {revVs : List (Fin N)}
    (hne : revVs ≠ []) (h : revVs.reverse.IsChain G.Adj) {q : Fin N}
    (hadj : G.Adj (revVs.head hne) q) : (q :: revVs).reverse.IsChain G.Adj := by
  simp only [List.reverse_cons]
  refine isChain_append_of_adj h (List.isChain_singleton q) (by simpa using hne)
    (List.cons_ne_nil _ _) ?_
  simpa [List.getLast_reverse] using hadj

private theorem nonCrossing_add_edge {N : ℕ} {P : CollinearBichromatic N}
    {es : List (ArcEdge N)} (hl : ∀ e ∈ es, e.u ≠ e.v) (hnc : IsNonCrossingArcList P es)
    {eNew : ArcEdge N} (hne : eNew.u ≠ eNew.v)
    (hdisj : ∀ e ∈ es, e.side = eNew.side → ¬ Interleaves e.u e.v eNew.u eNew.v) :
    IsNonCrossingArcList P (es ++ [eNew]) := by
  have hl' : ∀ e ∈ es ++ [eNew], e.u ≠ e.v := by
    intro e he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hl e he
    · exact hne
  rw [isNonCrossingArcList_iff_not_interleaves hl']
  rw [isNonCrossingArcList_iff_not_interleaves hl] at hnc
  intro a ha b hb hne_ab hside
  simp only [List.mem_append, List.mem_singleton] at ha hb
  rcases ha with ha | rfl <;> rcases hb with hb | rfl
  · exact hnc a ha b hb hne_ab hside
  · exact hdisj a ha hside
  · exact fun hi => hdisj b hb hside.symm (interleaves_symm.mp hi)
  · exact absurd rfl hne_ab

private theorem card_filter_eq_add_one {α : Type*} [Fintype α]
    {P₁ P₂ : α → Prop} [DecidablePred P₁] [DecidablePred P₂] {a : α}
    (ha : P₁ a) (hiff : ∀ x, P₂ x ↔ P₁ x ∧ x ≠ a) :
    (Finset.univ.filter P₁).card = (Finset.univ.filter P₂).card + 1 := by
  classical
  have heq : Finset.univ.filter P₂ = (Finset.univ.filter P₁).erase a := by
    ext x
    simp [hiff, and_comm]
  rw [heq, Finset.card_erase_of_mem (by simp [ha])]
  have hpos : 0 < (Finset.univ.filter P₁).card := Finset.card_pos.mpr ⟨a, by simp [ha]⟩
  omega

private theorem card_filter_congr_eq {α : Type*} [Fintype α]
    {P₁ P₂ : α → Prop} [DecidablePred P₁] [DecidablePred P₂]
    (hiff : ∀ x, P₁ x ↔ P₂ x) :
    (Finset.univ.filter P₁).card = (Finset.univ.filter P₂).card := by
  congr 1
  ext x
  simp [hiff]

private theorem linearHamInv_step_diff {N : ℕ} {P : CollinearBichromatic N} {hN : 0 < N}
    {p q : Fin N} {lrB lbB : ℕ} {revVs : List (Fin N)} {revEs : List (ArcEdge N)}
    (hinv : LinearHamInv P hN p lrB lbB revVs revEs)
    (hp_lt_q : p < q) (hq_act : isActive3 P p.val lrB lbB q = true)
    (hbetween : ∀ i : Fin N, p.val < i.val → i.val < q.val → isActive3 P p.val lrB lbB i = false)
    (hcol : P.color p ≠ P.color q) :
    let s : ArcSide := match P.color p with | .red => .above | .blue => .below
    LinearHamInv P hN q lrB lbB (q :: revVs) (⟨p, q, s⟩ :: revEs) := by
  intro s
  have hq_not_mem : q ∉ revVs := by
    rw [hinv.mem_iff]
    push Not
    exact ⟨by rw [hq_act]; decide, hp_lt_q.ne'⟩
  have hact_iff : ∀ i : Fin N,
      isActive3 P q.val lrB lbB i = true ↔
        isActive3 P p.val lrB lbB i = true ∧ i ≠ p := by
    intro i
    constructor
    · intro hi
      simp only [isActive3, Bool.and_eq_true, decide_eq_true_eq] at hi ⊢
      have hpq : p.val < q.val := hp_lt_q
      exact ⟨⟨by omega, hi.2⟩, fun heq => by subst heq; omega⟩
    · rintro ⟨hi, hne⟩
      have hge : p.val ≤ i.val := by
        simp only [isActive3, Bool.and_eq_true, decide_eq_true_eq] at hi
        exact hi.1
      have hgt : p.val < i.val := lt_of_le_of_ne hge (fun h => hne (Fin.ext h.symm))
      have hqle : q.val ≤ i.val := by
        by_contra hlt
        push Not at hlt
        have := hbetween i hgt hlt
        rw [this] at hi
        exact Bool.noConfusion hi
      simp only [isActive3, Bool.and_eq_true, decide_eq_true_eq] at hi ⊢
      exact ⟨hqle, hi.2⟩
  have hdisj_new : ∀ e ∈ revEs.reverse, e.side = s → ¬ Interleaves e.u e.v p q := by
    intro e he hse hinter
    have he' : e ∈ revEs := List.mem_reverse.mp he
    cases hcp : P.color p with
    | red =>
      have hse' : e.side = .above := by simpa [s, hcp] using hse
      have ⟨ha, hc⟩ := hinv.above_encl e he' hse'
      have hq_blue : P.color q = .blue := by cases hcq : P.color q <;> simp_all
      have hq_lt_lb : q.val < lbB := by
        simp only [isActive3, hq_blue, Bool.and_eq_true, decide_eq_true_eq] at hq_act
        exact hq_act.2
      rcases hinter with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · simp only [min_eq_left hp_lt_q.le, max_eq_right hp_lt_q.le] at h1 h2 h3
        rcases hc with hc1 | hc2
        · exact not_lt.mpr hc1 h2
        · exact not_lt.mpr (show q.val < (max e.u e.v).val by omega).le h3
      · simp only [min_eq_left hp_lt_q.le, max_eq_right hp_lt_q.le] at h1 h2 h3
        exact not_lt.mpr ha h1
    | blue =>
      have hse' : e.side = .below := by simpa [s, hcp] using hse
      have ⟨ha, hc⟩ := hinv.below_encl e he' hse'
      have hq_red : P.color q = .red := by cases hcq : P.color q <;> simp_all
      have hq_lt_lr : q.val < lrB := by
        simp only [isActive3, hq_red, Bool.and_eq_true, decide_eq_true_eq] at hq_act
        exact hq_act.2
      rcases hinter with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · simp only [min_eq_left hp_lt_q.le, max_eq_right hp_lt_q.le] at h1 h2 h3
        rcases hc with hc1 | hc2
        · exact not_lt.mpr hc1 h2
        · exact not_lt.mpr (show q.val < (max e.u e.v).val by omega).le h3
      · simp only [min_eq_left hp_lt_q.le, max_eq_right hp_lt_q.le] at h1 h2 h3
        exact not_lt.mpr ha h1
  refine ⟨hinv.hlrB, hinv.hlbB, (hact_iff q).mpr ⟨hq_act, hp_lt_q.ne'⟩,
    List.cons_ne_nil _ _, rfl, List.nodup_cons.mpr ⟨hq_not_mem, hinv.nodup⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [List.mem_cons, hinv.mem_iff]
    have hact_f : isActive3 P q.val lrB lbB i = false ↔
        isActive3 P p.val lrB lbB i = false ∨ i = p := by
      have := hact_iff i
      cases h1 : isActive3 P q.val lrB lbB i <;>
        cases h2 : isActive3 P p.val lrB lbB i <;> simp_all
    rw [hact_f]
    tauto
  · exact isChain_cons_rev hinv.hne hinv.chain (q := q)
      (by rw [P.bipartiteGraph_adj, hinv.head_eq]; exact hcol)
  · simpa [hinv.head_eq] using realizesArcChain_cons_rev hinv.hne hinv.realizes q s
  · rw [List.reverse_cons]
    exact nonCrossing_add_edge hinv.loopless hinv.nonCrossing hp_lt_q.ne hdisj_new
  · cases hcp : P.color p with
    | red =>
      have hcq : P.color q = .blue := by cases h : P.color q <;> simp_all
      have hR : (Finset.univ.filter fun i : Fin N =>
            isActive3 P p.val lrB lbB i = true ∧ P.color i = .red).card =
          (Finset.univ.filter fun i : Fin N =>
            isActive3 P q.val lrB lbB i = true ∧ P.color i = .red).card + 1 :=
        card_filter_eq_add_one ⟨hinv.hp_act, hcp⟩ (fun x => by rw [hact_iff x]; tauto)
      have hB : (Finset.univ.filter fun i : Fin N =>
            isActive3 P q.val lrB lbB i = true ∧ P.color i = .blue).card =
          (Finset.univ.filter fun i : Fin N =>
            isActive3 P p.val lrB lbB i = true ∧ P.color i = .blue).card :=
        card_filter_congr_eq fun x => by
          rw [hact_iff x]
          constructor
          · rintro ⟨⟨hx, _⟩, hxb⟩; exact ⟨hx, hxb⟩
          · rintro ⟨hx, hxb⟩
            refine ⟨⟨hx, fun heq => ?_⟩, hxb⟩
            rw [heq, hcp] at hxb
            exact PointColor.noConfusion hxb
      rcases hinv.balance with ⟨heq0, hbal⟩ | ⟨hne0, hbal⟩
      · right
        refine ⟨by rw [hcq, ← heq0, hcp]; decide, ?_⟩
        simp only [hcq]; omega
      · left
        refine ⟨by rw [hcq]; cases hc0 : P.color ⟨0, hN⟩ <;> simp_all, ?_⟩
        simp only [hcp] at hbal; omega
    | blue =>
      have hcq : P.color q = .red := by cases h : P.color q <;> simp_all
      have hB : (Finset.univ.filter fun i : Fin N =>
            isActive3 P p.val lrB lbB i = true ∧ P.color i = .blue).card =
          (Finset.univ.filter fun i : Fin N =>
            isActive3 P q.val lrB lbB i = true ∧ P.color i = .blue).card + 1 :=
        card_filter_eq_add_one ⟨hinv.hp_act, hcp⟩ (fun x => by rw [hact_iff x]; tauto)
      have hR : (Finset.univ.filter fun i : Fin N =>
            isActive3 P q.val lrB lbB i = true ∧ P.color i = .red).card =
          (Finset.univ.filter fun i : Fin N =>
            isActive3 P p.val lrB lbB i = true ∧ P.color i = .red).card :=
        card_filter_congr_eq fun x => by
          rw [hact_iff x]
          constructor
          · rintro ⟨⟨hx, _⟩, hxr⟩; exact ⟨hx, hxr⟩
          · rintro ⟨hx, hxr⟩
            refine ⟨⟨hx, fun heq => ?_⟩, hxr⟩
            rw [heq, hcp] at hxr
            exact PointColor.noConfusion hxr
      rcases hinv.balance with ⟨heq0, hbal⟩ | ⟨hne0, hbal⟩
      · right
        refine ⟨by rw [hcq, ← heq0, hcp]; decide, ?_⟩
        simp only [hcq]; omega
      · left
        refine ⟨by rw [hcq]; cases hc0 : P.color ⟨0, hN⟩ <;> simp_all, ?_⟩
        simp only [hcp] at hbal; omega
  · intro e he hse
    simp only [List.mem_cons] at he
    rcases he with rfl | he'
    · exact ⟨le_trans (min_le_left p q) hp_lt_q.le, Or.inl (by simp [max_eq_right hp_lt_q.le])⟩
    · obtain ⟨ha, hc⟩ := hinv.above_encl e he' hse
      exact ⟨le_trans ha hp_lt_q.le, hc.imp (fun h => le_trans h hp_lt_q.le) id⟩
  · intro e he hse
    simp only [List.mem_cons] at he
    rcases he with rfl | he'
    · exact ⟨le_trans (min_le_left p q) hp_lt_q.le, Or.inl (by simp [max_eq_right hp_lt_q.le])⟩
    · obtain ⟨ha, hc⟩ := hinv.below_encl e he' hse
      exact ⟨le_trans ha hp_lt_q.le, hc.imp (fun h => le_trans h hp_lt_q.le) id⟩

private theorem linearHamInv_step_redRed {N : ℕ} {P : CollinearBichromatic N} {hN : 0 < N}
    {p q b : Fin N} {lrB lbB : ℕ} {revVs : List (Fin N)} {revEs : List (ArcEdge N)}
    (hinv : LinearHamInv P hN p lrB lbB revVs revEs)
    (hp_lt_q : p < q) (hq_act : isActive3 P p.val lrB lbB q = true)
    (hbetween : ∀ i : Fin N, p.val < i.val → i.val < q.val → isActive3 P p.val lrB lbB i = false)
    (hcp : P.color p = .red) (hcq : P.color q = .red)
    (hb_lt_lb : b.val < lbB) (hb_blue : P.color b = .blue)
    (hb_ge_p : p.val ≤ b.val)
    (hb_max : ∀ i : Fin N, b.val < i.val → i.val < lbB → P.color i ≠ .blue) :
    LinearHamInv P hN q lrB b.val
      (q :: b :: revVs) (⟨b, q, .above⟩ :: ⟨p, b, .above⟩ :: revEs) := by
  have hb_act : isActive3 P p.val lrB lbB b = true := by
    simp [isActive3, hb_blue, hb_ge_p, hb_lt_lb]
  have hq_lt_b : q < b := by
    have hne_pb : p ≠ b := fun h => by
      rw [← h, hcp] at hb_blue; exact PointColor.noConfusion hb_blue
    have hne_qb : q ≠ b := fun h => by
      rw [← h, hcq] at hb_blue; exact PointColor.noConfusion hb_blue
    have hp_lt_b : p.val < b.val := lt_of_le_of_ne hb_ge_p (fun h => hne_pb (Fin.ext h))
    have hnot_lt : ¬ b.val < q.val := fun hlt => by
      have := hbetween b hp_lt_b hlt
      rw [this] at hb_act
      exact Bool.noConfusion hb_act
    exact Fin.mk_lt_mk.mpr (by have : q.val ≠ b.val := fun h => hne_qb (Fin.ext h); omega)
  have hp_lt_b : p < b := lt_trans hp_lt_q hq_lt_b
  have hq_not_mem : q ∉ revVs := by
    rw [hinv.mem_iff]; push Not; exact ⟨by rw [hq_act]; decide, hp_lt_q.ne'⟩
  have hb_not_mem : b ∉ revVs := by
    rw [hinv.mem_iff]; push Not; exact ⟨by rw [hb_act]; decide, hp_lt_b.ne'⟩
  have hact_iff : ∀ i : Fin N,
      isActive3 P q.val lrB b.val i = true ↔
        isActive3 P p.val lrB lbB i = true ∧ i ≠ p ∧ i ≠ b := by
    intro i
    constructor
    · intro hi
      simp only [isActive3, Bool.and_eq_true, decide_eq_true_eq] at hi ⊢
      have hpq : p.val < q.val := hp_lt_q
      refine ⟨⟨by omega, ?_⟩, fun heq => by subst heq; omega,
        fun heq => by subst heq; simp [hb_blue] at hi⟩
      cases hci : P.color i
      · simpa [hci] using hi.2
      · simp only [hci, decide_eq_true_eq] at hi ⊢; omega
    · rintro ⟨hi, hnep, hneb⟩
      have hge : p.val ≤ i.val := by
        simp only [isActive3, Bool.and_eq_true, decide_eq_true_eq] at hi; exact hi.1
      have hgt : p.val < i.val := lt_of_le_of_ne hge (fun h => hnep (Fin.ext h.symm))
      have hqle : q.val ≤ i.val := by
        by_contra hlt; push Not at hlt
        have := hbetween i hgt hlt; rw [this] at hi; exact Bool.noConfusion hi
      simp only [isActive3, Bool.and_eq_true, decide_eq_true_eq] at hi ⊢
      refine ⟨hqle, ?_⟩
      cases hci : P.color i
      · simpa [hci] using hi.2
      · simp only [hci, decide_eq_true_eq] at hi ⊢
        have hne_val : i.val ≠ b.val := fun h => hneb (Fin.ext h)
        have hnot_gt : ¬ b.val < i.val := fun hgt' => hb_max i hgt' hi.2 hci
        omega
  have hdisj1 : ∀ e ∈ revEs.reverse, e.side = .above → ¬ Interleaves e.u e.v p b := by
    intro e he hse hinter
    have ⟨ha, hc⟩ := hinv.above_encl e (List.mem_reverse.mp he) hse
    rcases hinter with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · simp only [min_eq_left hp_lt_b.le, max_eq_right hp_lt_b.le] at h1 h2 h3
      rcases hc with hc1 | hc2
      · exact not_lt.mpr hc1 h2
      · exact not_lt.mpr (show b.val < (max e.u e.v).val by omega).le h3
    · simp only [min_eq_left hp_lt_b.le, max_eq_right hp_lt_b.le] at h1 h2 h3
      exact not_lt.mpr ha h1
  have hnc1 := nonCrossing_add_edge (eNew := ⟨p, b, .above⟩)
    hinv.loopless hinv.nonCrossing hp_lt_b.ne hdisj1
  have hl1 : ∀ e ∈ revEs.reverse ++ [⟨p, b, .above⟩], e.u ≠ e.v := by
    intro e he; simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hinv.loopless e he
    · exact hp_lt_b.ne
  have hdisj2 : ∀ e ∈ revEs.reverse ++ [⟨p, b, .above⟩], e.side = .above →
      ¬ Interleaves e.u e.v b q := by
    intro e he hse hinter
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · have ⟨ha, hc⟩ := hinv.above_encl e (List.mem_reverse.mp he) hse
      rcases hinter with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · simp only [min_eq_right hq_lt_b.le, max_eq_left hq_lt_b.le] at h1 h2 h3
        rcases hc with hc1 | hc2
        · exact not_lt.mpr (le_trans hc1 hp_lt_q.le) h2
        · exact not_lt.mpr (show b.val < (max e.u e.v).val by omega).le h3
      · simp only [min_eq_right hq_lt_b.le, max_eq_left hq_lt_b.le] at h1 h2 h3
        exact not_lt.mpr (le_trans ha hp_lt_q.le) h1
    · simp only [interleaves_iff, min_eq_left hp_lt_b.le, max_eq_right hp_lt_b.le,
        min_eq_right hq_lt_b.le, max_eq_left hq_lt_b.le, lt_self_iff_false, and_false,
        not_lt.mpr hp_lt_q.le, or_self] at hinter
  have hnc2 : IsNonCrossingArcList P ((⟨b, q, .above⟩ :: ⟨p, b, .above⟩ :: revEs).reverse) := by
    simpa [List.reverse_cons, List.append_assoc] using
      nonCrossing_add_edge hl1 hnc1 hq_lt_b.ne' hdisj2
  refine ⟨hinv.hlrB, b.isLt.le, (hact_iff q).mpr ⟨hq_act, hp_lt_q.ne', hq_lt_b.ne⟩,
    List.cons_ne_nil _ _, rfl, ?_, ?_, ?_, ?_, hnc2, ?_, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, hq_lt_b.ne, hq_not_mem, hb_not_mem,
      or_self, not_false_eq_true, hinv.nodup, and_self]
  · intro i
    simp only [List.mem_cons, hinv.mem_iff]
    have hact_f : isActive3 P q.val lrB b.val i = false ↔
        isActive3 P p.val lrB lbB i = false ∨ i = p ∨ i = b := by
      have := hact_iff i
      cases h1 : isActive3 P q.val lrB b.val i <;>
        cases h2 : isActive3 P p.val lrB lbB i <;> simp_all; tauto
    rw [hact_f]
    tauto
  · have hch1 := isChain_cons_rev hinv.hne hinv.chain (q := b)
      (by rw [P.bipartiteGraph_adj, hinv.head_eq, hcp, hb_blue]; decide)
    exact isChain_cons_rev (List.cons_ne_nil _ _) hch1 (q := q)
      (by rw [P.bipartiteGraph_adj, List.head_cons, hb_blue, hcq]; decide)
  · have hr1 := realizesArcChain_cons_rev hinv.hne hinv.realizes b .above
    rw [hinv.head_eq] at hr1
    exact realizesArcChain_cons_rev (List.cons_ne_nil _ _) hr1 q .above
  · have hR : (Finset.univ.filter fun i : Fin N =>
          isActive3 P p.val lrB lbB i = true ∧ P.color i = .red).card =
        (Finset.univ.filter fun i : Fin N =>
          isActive3 P q.val lrB b.val i = true ∧ P.color i = .red).card + 1 :=
      card_filter_eq_add_one ⟨hinv.hp_act, hcp⟩ fun x => by
        rw [hact_iff x]
        constructor
        · rintro ⟨⟨hx, hnep, _⟩, hxr⟩; exact ⟨⟨hx, hxr⟩, hnep⟩
        · rintro ⟨⟨hx, hxr⟩, hnep⟩
          refine ⟨⟨hx, hnep, fun heq => ?_⟩, hxr⟩
          rw [heq, hb_blue] at hxr; exact PointColor.noConfusion hxr
    have hB : (Finset.univ.filter fun i : Fin N =>
          isActive3 P p.val lrB lbB i = true ∧ P.color i = .blue).card =
        (Finset.univ.filter fun i : Fin N =>
          isActive3 P q.val lrB b.val i = true ∧ P.color i = .blue).card + 1 :=
      card_filter_eq_add_one ⟨hb_act, hb_blue⟩ fun x => by
        rw [hact_iff x]
        constructor
        · rintro ⟨⟨hx, _, hneb⟩, hxb⟩; exact ⟨⟨hx, hxb⟩, hneb⟩
        · rintro ⟨⟨hx, hxb⟩, hneb⟩
          refine ⟨⟨hx, fun heq => ?_, hneb⟩, hxb⟩
          rw [heq, hcp] at hxb; exact PointColor.noConfusion hxb
    rcases hinv.balance with ⟨heq0, hbal⟩ | ⟨hne0, hbal⟩
    · left; exact ⟨by rw [hcq, ← hcp, heq0], by omega⟩
    · right
      refine ⟨by rw [hcq, ← hcp]; exact hne0, ?_⟩
      simp only [hcq]; simp only [hcp] at hbal; omega
  · intro e he hse
    simp only [List.mem_cons] at he
    rcases he with rfl | rfl | he'
    · refine ⟨by simp only [min_eq_right hq_lt_b.le]; exact le_rfl,
        Or.inr (by simp only [max_eq_left hq_lt_b.le]; exact le_rfl)⟩
    · refine ⟨by simp only [min_eq_left hp_lt_b.le]; exact hp_lt_q.le,
        Or.inr (by simp only [max_eq_right hp_lt_b.le]; exact le_rfl)⟩
    · obtain ⟨ha, hc⟩ := hinv.above_encl e he' hse
      exact ⟨le_trans ha hp_lt_q.le, hc.imp (fun h => le_trans h hp_lt_q.le) (fun h => by omega)⟩
  · intro e he hse
    simp only [List.mem_cons] at he
    rcases he with rfl | rfl | he'
    · cases hse
    · cases hse
    · obtain ⟨ha, hc⟩ := hinv.below_encl e he' hse
      exact ⟨le_trans ha hp_lt_q.le, hc.imp (fun h => le_trans h hp_lt_q.le) id⟩

private theorem linearHamInv_step_blueBlue {N : ℕ} {P : CollinearBichromatic N} {hN : 0 < N}
    {p q r : Fin N} {lrB lbB : ℕ} {revVs : List (Fin N)} {revEs : List (ArcEdge N)}
    (hinv : LinearHamInv P hN p lrB lbB revVs revEs)
    (hp_lt_q : p < q) (hq_act : isActive3 P p.val lrB lbB q = true)
    (hbetween : ∀ i : Fin N, p.val < i.val → i.val < q.val → isActive3 P p.val lrB lbB i = false)
    (hcp : P.color p = .blue) (hcq : P.color q = .blue)
    (hr_lt_lr : r.val < lrB) (hr_red : P.color r = .red)
    (hr_ge_p : p.val ≤ r.val)
    (hr_max : ∀ i : Fin N, r.val < i.val → i.val < lrB → P.color i ≠ .red) :
    LinearHamInv P hN q r.val lbB
      (q :: r :: revVs) (⟨r, q, .below⟩ :: ⟨p, r, .below⟩ :: revEs) := by
  have hr_act : isActive3 P p.val lrB lbB r = true := by
    simp [isActive3, hr_red, hr_ge_p, hr_lt_lr]
  have hq_lt_r : q < r := by
    have hne_pr : p ≠ r := fun h => by
      rw [← h, hcp] at hr_red; exact PointColor.noConfusion hr_red
    have hne_qr : q ≠ r := fun h => by
      rw [← h, hcq] at hr_red; exact PointColor.noConfusion hr_red
    have hp_lt_r : p.val < r.val := lt_of_le_of_ne hr_ge_p (fun h => hne_pr (Fin.ext h))
    have hnot_lt : ¬ r.val < q.val := fun hlt => by
      have := hbetween r hp_lt_r hlt
      rw [this] at hr_act
      exact Bool.noConfusion hr_act
    exact Fin.mk_lt_mk.mpr (by have : q.val ≠ r.val := fun h => hne_qr (Fin.ext h); omega)
  have hp_lt_r : p < r := lt_trans hp_lt_q hq_lt_r
  have hq_not_mem : q ∉ revVs := by
    rw [hinv.mem_iff]; push Not; exact ⟨by rw [hq_act]; decide, hp_lt_q.ne'⟩
  have hr_not_mem : r ∉ revVs := by
    rw [hinv.mem_iff]; push Not; exact ⟨by rw [hr_act]; decide, hp_lt_r.ne'⟩
  have hact_iff : ∀ i : Fin N,
      isActive3 P q.val r.val lbB i = true ↔
        isActive3 P p.val lrB lbB i = true ∧ i ≠ p ∧ i ≠ r := by
    intro i
    constructor
    · intro hi
      simp only [isActive3, Bool.and_eq_true, decide_eq_true_eq] at hi ⊢
      have hpq : p.val < q.val := hp_lt_q
      refine ⟨⟨by omega, ?_⟩, fun heq => by subst heq; omega,
        fun heq => by subst heq; simp [hr_red] at hi⟩
      cases hci : P.color i
      · simp only [hci, decide_eq_true_eq] at hi ⊢; omega
      · simpa [hci] using hi.2
    · rintro ⟨hi, hnep, hner⟩
      have hge : p.val ≤ i.val := by
        simp only [isActive3, Bool.and_eq_true, decide_eq_true_eq] at hi; exact hi.1
      have hgt : p.val < i.val := lt_of_le_of_ne hge (fun h => hnep (Fin.ext h.symm))
      have hqle : q.val ≤ i.val := by
        by_contra hlt; push Not at hlt
        have := hbetween i hgt hlt; rw [this] at hi; exact Bool.noConfusion hi
      simp only [isActive3, Bool.and_eq_true, decide_eq_true_eq] at hi ⊢
      refine ⟨hqle, ?_⟩
      cases hci : P.color i
      · simp only [hci, decide_eq_true_eq] at hi ⊢
        have hne_val : i.val ≠ r.val := fun h => hner (Fin.ext h)
        have hnot_gt : ¬ r.val < i.val := fun hgt' => hr_max i hgt' hi.2 hci
        omega
      · simpa [hci] using hi.2
  have hdisj1 : ∀ e ∈ revEs.reverse, e.side = .below → ¬ Interleaves e.u e.v p r := by
    intro e he hse hinter
    have ⟨ha, hc⟩ := hinv.below_encl e (List.mem_reverse.mp he) hse
    rcases hinter with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · simp only [min_eq_left hp_lt_r.le, max_eq_right hp_lt_r.le] at h1 h2 h3
      rcases hc with hc1 | hc2
      · exact not_lt.mpr hc1 h2
      · exact not_lt.mpr (show r.val < (max e.u e.v).val by omega).le h3
    · simp only [min_eq_left hp_lt_r.le, max_eq_right hp_lt_r.le] at h1 h2 h3
      exact not_lt.mpr ha h1
  have hnc1 := nonCrossing_add_edge (eNew := ⟨p, r, .below⟩)
    hinv.loopless hinv.nonCrossing hp_lt_r.ne hdisj1
  have hl1 : ∀ e ∈ revEs.reverse ++ [⟨p, r, .below⟩], e.u ≠ e.v := by
    intro e he; simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hinv.loopless e he
    · exact hp_lt_r.ne
  have hdisj2 : ∀ e ∈ revEs.reverse ++ [⟨p, r, .below⟩], e.side = .below →
      ¬ Interleaves e.u e.v r q := by
    intro e he hse hinter
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · have ⟨ha, hc⟩ := hinv.below_encl e (List.mem_reverse.mp he) hse
      rcases hinter with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · simp only [min_eq_right hq_lt_r.le, max_eq_left hq_lt_r.le] at h1 h2 h3
        rcases hc with hc1 | hc2
        · exact not_lt.mpr (le_trans hc1 hp_lt_q.le) h2
        · exact not_lt.mpr (show r.val < (max e.u e.v).val by omega).le h3
      · simp only [min_eq_right hq_lt_r.le, max_eq_left hq_lt_r.le] at h1 h2 h3
        exact not_lt.mpr (le_trans ha hp_lt_q.le) h1
    · simp only [interleaves_iff, min_eq_left hp_lt_r.le, max_eq_right hp_lt_r.le,
        min_eq_right hq_lt_r.le, max_eq_left hq_lt_r.le, lt_self_iff_false, and_false,
        not_lt.mpr hp_lt_q.le, or_self] at hinter
  have hnc2 : IsNonCrossingArcList P ((⟨r, q, .below⟩ :: ⟨p, r, .below⟩ :: revEs).reverse) := by
    simpa [List.reverse_cons, List.append_assoc] using
      nonCrossing_add_edge hl1 hnc1 hq_lt_r.ne' hdisj2
  refine ⟨r.isLt.le, hinv.hlbB, (hact_iff q).mpr ⟨hq_act, hp_lt_q.ne', hq_lt_r.ne⟩,
    List.cons_ne_nil _ _, rfl, ?_, ?_, ?_, ?_, hnc2, ?_, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, hq_lt_r.ne, hq_not_mem, hr_not_mem,
      or_self, not_false_eq_true, hinv.nodup, and_self]
  · intro i
    simp only [List.mem_cons, hinv.mem_iff]
    have hact_f : isActive3 P q.val r.val lbB i = false ↔
        isActive3 P p.val lrB lbB i = false ∨ i = p ∨ i = r := by
      have := hact_iff i
      cases h1 : isActive3 P q.val r.val lbB i <;>
        cases h2 : isActive3 P p.val lrB lbB i <;> simp_all; tauto
    rw [hact_f]
    tauto
  · have hch1 := isChain_cons_rev hinv.hne hinv.chain (q := r)
      (by rw [P.bipartiteGraph_adj, hinv.head_eq, hcp, hr_red]; decide)
    exact isChain_cons_rev (List.cons_ne_nil _ _) hch1 (q := q)
      (by rw [P.bipartiteGraph_adj, List.head_cons, hr_red, hcq]; decide)
  · have hr1 := realizesArcChain_cons_rev hinv.hne hinv.realizes r .below
    rw [hinv.head_eq] at hr1
    exact realizesArcChain_cons_rev (List.cons_ne_nil _ _) hr1 q .below
  · have hB : (Finset.univ.filter fun i : Fin N =>
          isActive3 P p.val lrB lbB i = true ∧ P.color i = .blue).card =
        (Finset.univ.filter fun i : Fin N =>
          isActive3 P q.val r.val lbB i = true ∧ P.color i = .blue).card + 1 :=
      card_filter_eq_add_one ⟨hinv.hp_act, hcp⟩ fun x => by
        rw [hact_iff x]
        constructor
        · rintro ⟨⟨hx, hnep, _⟩, hxb⟩; exact ⟨⟨hx, hxb⟩, hnep⟩
        · rintro ⟨⟨hx, hxb⟩, hnep⟩
          refine ⟨⟨hx, hnep, fun heq => ?_⟩, hxb⟩
          rw [heq, hr_red] at hxb; exact PointColor.noConfusion hxb
    have hR : (Finset.univ.filter fun i : Fin N =>
          isActive3 P p.val lrB lbB i = true ∧ P.color i = .red).card =
        (Finset.univ.filter fun i : Fin N =>
          isActive3 P q.val r.val lbB i = true ∧ P.color i = .red).card + 1 :=
      card_filter_eq_add_one ⟨hr_act, hr_red⟩ fun x => by
        rw [hact_iff x]
        constructor
        · rintro ⟨⟨hx, _, hner⟩, hxr⟩; exact ⟨⟨hx, hxr⟩, hner⟩
        · rintro ⟨⟨hx, hxr⟩, hner⟩
          refine ⟨⟨hx, fun heq => ?_, hner⟩, hxr⟩
          rw [heq, hcp] at hxr; exact PointColor.noConfusion hxr
    rcases hinv.balance with ⟨heq0, hbal⟩ | ⟨hne0, hbal⟩
    · left; exact ⟨by rw [hcq, ← hcp, heq0], by omega⟩
    · right
      refine ⟨by rw [hcq, ← hcp]; exact hne0, ?_⟩
      simp only [hcq]; simp only [hcp] at hbal; omega
  · intro e he hse
    simp only [List.mem_cons] at he
    rcases he with rfl | rfl | he'
    · cases hse
    · cases hse
    · obtain ⟨ha, hc⟩ := hinv.above_encl e he' hse
      exact ⟨le_trans ha hp_lt_q.le, hc.imp (fun h => le_trans h hp_lt_q.le) id⟩
  · intro e he hse
    simp only [List.mem_cons] at he
    rcases he with rfl | rfl | he'
    · refine ⟨by simp only [min_eq_right hq_lt_r.le]; exact le_rfl,
        Or.inr (by simp only [max_eq_left hq_lt_r.le]; exact le_rfl)⟩
    · refine ⟨by simp only [min_eq_left hp_lt_r.le]; exact hp_lt_q.le,
        Or.inr (by simp only [max_eq_right hp_lt_r.le]; exact le_rfl)⟩
    · obtain ⟨ha, hc⟩ := hinv.below_encl e he' hse
      exact ⟨le_trans ha hp_lt_q.le, hc.imp (fun h => le_trans h hp_lt_q.le) (fun h => by omega)⟩

private theorem linearHamPathLoopM_spec {N : ℕ} (P : CollinearBichromatic N) (hN : 0 < N) :
    ∀ (fuel : ℕ) (p : Fin N) (lrB lbB : ℕ) (revVs : List (Fin N)) (revEs : List (ArcEdge N)),
      N - p.val ≤ fuel →
      LinearHamInv P hN p lrB lbB revVs revEs →
      let res := linearHamPathLoopM P fuel p lrB lbB revVs revEs
      IsNonCrossingHamPath P res.ret.1 res.ret.2 ∧
      res.time ≤ (N - p.val) + lrB + lbB
  | 0, p, _, _, _, _, hfuel, _ => by omega
  | fuel + 1, p, lrB, lbB, revVs, revEs, hfuel, hinv => by
    simp only [linearHamPathLoopM, TimeM.ret_bind, TimeM.time_bind]
    have hscan := scanNextActiveM_spec P lrB lbB (N - (p.val + 1)) (p.val + 1) le_rfl
    cases hq : (scanNextActiveM P lrB lbB (N - (p.val + 1)) (p.val + 1)).ret with
    | none =>
      obtain ⟨hnone, htime⟩ := hscan.1 hq
      have hcov : ∀ i : Fin N, i ∈ revVs.reverse := by
        intro i
        rw [List.mem_reverse, hinv.mem_iff]
        by_cases hle : p.val + 1 ≤ i.val
        · left
          have h1 := hnone i hle
          simp only [isActive3, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h1 ⊢
          rcases h1 with hA | hB
          · omega
          · exact Or.inr hB
        · rcases Nat.eq_or_lt_of_le (show i.val ≤ p.val by omega) with heq | hlt
          · exact Or.inr (Fin.ext heq)
          · left; simp [isActive3, not_le.mpr hlt]
      refine ⟨⟨by simpa using hinv.hne, List.nodup_reverse.mpr hinv.nodup, hcov,
        hinv.chain, hinv.realizes, hinv.nonCrossing⟩, ?_⟩
      simp only [TimeM.time_pure, add_zero]; omega
    | some q =>
      dsimp only
      obtain ⟨hq_ge, hq_act_next, hskip, htime_scan⟩ := hscan.2 q hq
      have hp_lt_q : p < q := Fin.mk_lt_mk.mpr (by omega)
      have hq_act : isActive3 P p.val lrB lbB q = true := by
        simp only [isActive3, Bool.and_eq_true, decide_eq_true_eq] at hq_act_next ⊢
        exact ⟨by omega, hq_act_next.2⟩
      have hbetween : ∀ i : Fin N, p.val < i.val → i.val < q.val →
          isActive3 P p.val lrB lbB i = false := by
        intro i h1 h2
        have hs := hskip i (by omega) h2
        simp only [isActive3, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hs ⊢
        rcases hs with hA | hB
        · omega
        · exact Or.inr hB
      split_ifs with hcol
      · have hinv' := linearHamInv_step_diff hinv hp_lt_q hq_act hbetween hcol
        have hrec := linearHamPathLoopM_spec P hN fuel q lrB lbB _ _ (by omega) hinv'
        refine ⟨hrec.1, ?_⟩
        have : q.val ≤ N := q.isLt.le
        omega
      · push Not at hcol
        cases hcp : P.color p with
        | red =>
          dsimp only
          have hcq : P.color q = .red := hcol.symm.trans hcp
          have hactR_ge2 : 2 ≤ (Finset.univ.filter fun i : Fin N =>
              isActive3 P p.val lrB lbB i = true ∧ P.color i = .red).card := by
            have hsub : ({p, q} : Finset (Fin N)) ⊆
                Finset.univ.filter (fun i : Fin N =>
                  isActive3 P p.val lrB lbB i = true ∧ P.color i = .red) := by
              intro i hi
              simp only [Finset.mem_insert, Finset.mem_singleton] at hi
              rcases hi with rfl | rfl
              · simp [hinv.hp_act, hcp]
              · simp [hq_act, hcq]
            calc
              2 = ({p, q} : Finset (Fin N)).card := (Finset.card_pair hp_lt_q.ne).symm
              _ ≤ _ := Finset.card_le_card hsub
          have hactB_pos : 0 < (Finset.univ.filter fun i : Fin N =>
              isActive3 P p.val lrB lbB i = true ∧ P.color i = .blue).card := by
            rcases hinv.balance with ⟨_, hbal⟩ | ⟨_, hbal⟩
            · omega
            · simp only [hcp] at hbal; omega
          obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp hactB_pos
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₀
          have hscanB := scanPrevColorM_spec P .blue lbB
          simp only [TimeM.ret_bind, TimeM.time_bind]
          cases hb : (scanPrevColorM P .blue lbB).ret with
          | none =>
            exfalso
            have hlt_lb : b₀.val < lbB := by
              simp only [isActive3, hb₀.2, Bool.and_eq_true, decide_eq_true_eq] at hb₀
              exact hb₀.1.2
            exact (hscanB.1 hb).1 b₀ hlt_lb hb₀.2
          | some b =>
            dsimp only
            obtain ⟨hb_lt_lb, hb_blue, hb_max, htime_b⟩ := hscanB.2 b hb
            have hb_ge_p : p.val ≤ b.val := by
              have hb0_lt_lb : b₀.val < lbB := by
                simp only [isActive3, hb₀.2, Bool.and_eq_true, decide_eq_true_eq] at hb₀
                exact hb₀.1.2
              have hb_ge_b0 : b₀.val ≤ b.val := by
                by_contra hlt; push Not at hlt
                exact hb_max b₀ hlt hb0_lt_lb hb₀.2
              have : p.val ≤ b₀.val := by
                simp only [isActive3, Bool.and_eq_true, decide_eq_true_eq] at hb₀
                exact hb₀.1.1
              omega
            have hinv' := linearHamInv_step_redRed hinv hp_lt_q hq_act hbetween hcp hcq
              hb_lt_lb hb_blue hb_ge_p hb_max
            have hrec := linearHamPathLoopM_spec P hN fuel q lrB b.val _ _ (by omega) hinv'
            refine ⟨hrec.1, ?_⟩
            have : q.val ≤ N := q.isLt.le
            omega
        | blue =>
          dsimp only
          have hcq : P.color q = .blue := hcol.symm.trans hcp
          have hactB_ge2 : 2 ≤ (Finset.univ.filter fun i : Fin N =>
              isActive3 P p.val lrB lbB i = true ∧ P.color i = .blue).card := by
            have hsub : ({p, q} : Finset (Fin N)) ⊆
                Finset.univ.filter (fun i : Fin N =>
                  isActive3 P p.val lrB lbB i = true ∧ P.color i = .blue) := by
              intro i hi
              simp only [Finset.mem_insert, Finset.mem_singleton] at hi
              rcases hi with rfl | rfl
              · simp [hinv.hp_act, hcp]
              · simp [hq_act, hcq]
            calc
              2 = ({p, q} : Finset (Fin N)).card := (Finset.card_pair hp_lt_q.ne).symm
              _ ≤ _ := Finset.card_le_card hsub
          have hactR_pos : 0 < (Finset.univ.filter fun i : Fin N =>
              isActive3 P p.val lrB lbB i = true ∧ P.color i = .red).card := by
            rcases hinv.balance with ⟨_, hbal⟩ | ⟨_, hbal⟩
            · omega
            · simp only [hcp] at hbal; omega
          obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp hactR_pos
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₀
          have hscanR := scanPrevColorM_spec P .red lrB
          simp only [TimeM.ret_bind, TimeM.time_bind]
          cases hr : (scanPrevColorM P .red lrB).ret with
          | none =>
            exfalso
            have hlt_lr : r₀.val < lrB := by
              simp only [isActive3, hr₀.2, Bool.and_eq_true, decide_eq_true_eq] at hr₀
              exact hr₀.1.2
            exact (hscanR.1 hr).1 r₀ hlt_lr hr₀.2
          | some r =>
            dsimp only
            obtain ⟨hr_lt_lr, hr_red, hr_max, htime_r⟩ := hscanR.2 r hr
            have hr_ge_p : p.val ≤ r.val := by
              have hr0_lt_lr : r₀.val < lrB := by
                simp only [isActive3, hr₀.2, Bool.and_eq_true, decide_eq_true_eq] at hr₀
                exact hr₀.1.2
              have hr_ge_r0 : r₀.val ≤ r.val := by
                by_contra hlt; push Not at hlt
                exact hr_max r₀ hlt hr0_lt_lr hr₀.2
              have : p.val ≤ r₀.val := by
                simp only [isActive3, Bool.and_eq_true, decide_eq_true_eq] at hr₀
                exact hr₀.1.1
              omega
            have hinv' := linearHamInv_step_blueBlue hinv hp_lt_q hq_act hbetween hcp hcq
              hr_lt_lr hr_red hr_ge_p hr_max
            have hrec := linearHamPathLoopM_spec P hN fuel q r.val lbB _ _ (by omega) hinv'
            refine ⟨hrec.1, ?_⟩
            have : q.val ≤ N := q.isLt.le
            omega

private theorem linearHamInv_init {N : ℕ} (P : CollinearBichromatic N)
    (hbal : P.IsBalanced) (hN : 0 < N) :
    LinearHamInv P hN ⟨0, hN⟩ N N [⟨0, hN⟩] [] := by
  have hall_act : ∀ i : Fin N, isActive3 P 0 N N i = true := by
    intro i
    simp only [isActive3, Nat.zero_le, decide_true, Bool.true_and]
    cases P.color i <;> simp [i.isLt]
  refine ⟨le_rfl, le_rfl, hall_act ⟨0, hN⟩, List.cons_ne_nil _ _, rfl, List.nodup_singleton _,
    fun i => by simp [hall_act i], List.isChain_singleton _,
    ⟨rfl, fun _ hi => by simp at hi⟩, isNonCrossingArcList_nil P, Or.inl ⟨rfl, ?_⟩,
    fun _ h => by simp at h, fun _ h => by simp at h⟩
  have hR : (Finset.univ.filter fun i : Fin N =>
      isActive3 P 0 N N i = true ∧ P.color i = .red) = P.redFinset := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hall_act i, P.mem_redFinset]
  have hB : (Finset.univ.filter fun i : Fin N =>
      isActive3 P 0 N N i = true ∧ P.color i = .blue) = P.blueFinset := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hall_act i, P.mem_blueFinset]
  rw [hR, hB]
  exact hbal.card_eq

/-- **Observation 1** (`obs:markers`, `main.tex:285-287`) for the repaired 3-pointer linear-time
algorithm: at any invariant state, every red point right of `lrB`, every blue point right of
`lbB`, and every point left of `p` is inactive and already incorporated into the path. -/
theorem linearHamPath_markers_inv {N : ℕ} {P : CollinearBichromatic N} {hN : 0 < N}
    {p : Fin N} {lrB lbB : ℕ} {revVs : List (Fin N)} {revEs : List (ArcEdge N)}
    (hinv : LinearHamInv P hN p lrB lbB revVs revEs) :
    (∀ i : Fin N, P.color i = .red → lrB ≤ i.val →
      isActive3 P p.val lrB lbB i = false ∧ i ∈ revVs) ∧
    (∀ i : Fin N, P.color i = .blue → lbB ≤ i.val →
      isActive3 P p.val lrB lbB i = false ∧ i ∈ revVs) ∧
    (∀ i : Fin N, i < p → isActive3 P p.val lrB lbB i = false ∧ i ∈ revVs) := by
  refine ⟨fun i hc hi => ?_, fun i hc hi => ?_, fun i hi => ?_⟩
  · have hf : isActive3 P p.val lrB lbB i = false := by simp [isActive3, hc, not_lt.mpr hi]
    exact ⟨hf, (hinv.mem_iff i).mpr (Or.inl hf)⟩
  · have hf : isActive3 P p.val lrB lbB i = false := by simp [isActive3, hc, not_lt.mpr hi]
    exact ⟨hf, (hinv.mem_iff i).mpr (Or.inl hf)⟩
  · have hf : isActive3 P p.val lrB lbB i = false := by simp [isActive3, not_le.mpr hi]
    exact ⟨hf, (hinv.mem_iff i).mpr (Or.inl hf)⟩

/-- **Section 2.2 Theorem** (`main.tex:306-308`) and **Repaired Section 2.2 Lemma**
(`main.tex:289-291`): for any balanced collinear point set (`|R| = |B| > 0`) given in sorted
order on `y = 0`, `linearHamPathM` computes a valid 2-page non-crossing bichromatic Hamiltonian
path (with genuine `SimpleGraph.Walk.IsHamiltonian` and pairwise disjoint open semicircles in
`EuclideanSpace ℝ (Fin 2)`) in linear time (`≤ 3 * N` steps in `TimeM ℕ`). -/
theorem linearHamPath_theorem {N : ℕ} (P : CollinearBichromatic N)
    (hbal : P.IsBalanced) (hN : 0 < N) :
    IsNonCrossingHamPath P (linearHamPathM P hN).ret.1 (linearHamPathM P hN).ret.2 ∧
    (linearHamPathM P hN).time ≤ 3 * N := by
  have hspec := linearHamPathLoopM_spec P hN N ⟨0, hN⟩ N N [⟨0, hN⟩] [] le_rfl
    (linearHamInv_init P hbal hN)
  refine ⟨hspec.1, ?_⟩
  simpa [linearHamPathM] using (show (linearHamPathLoopM P N ⟨0, hN⟩ N N [⟨0, hN⟩] []).time ≤
    N - 0 + N + N from hspec.2).trans (by omega)

/-- **Repaired Section 2.2 Observation** (`main.tex:299-301`): any two distinct arcs drawn on
the same side of `y = 0` by `linearHamPathM` are non-interleaving (either disjoint or nested). -/
theorem linearHamPath_sameSide_nonInterleaving {N : ℕ} (P : CollinearBichromatic N)
    (hbal : P.IsBalanced) (hN : 0 < N) :
    ∀ e₁ ∈ (linearHamPathM P hN).ret.2, ∀ e₂ ∈ (linearHamPathM P hN).ret.2,
      e₁.toSym2 ≠ e₂.toSym2 → e₁.side = e₂.side →
      ¬ Interleaves e₁.u e₁.v e₂.u e₂.v := by
  have hspec := (linearHamPath_theorem P hbal hN).1
  have hl : ∀ e ∈ (linearHamPathM P hN).ret.2, e.u ≠ e.v := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hsym := hspec.realizes.edge_eq i hi
    have hlen := hspec.realizes.length_add_one
    have hadj := List.isChain_iff_getElem.mp hspec.chain i (by omega)
    intro heq
    have : s((linearHamPathM P hN).ret.2[i].u, (linearHamPathM P hN).ret.2[i].v) =
        s((linearHamPathM P hN).ret.2[i].u, (linearHamPathM P hN).ret.2[i].u) := by rw [heq]
    rw [← ArcEdge.toSym2_eq, hsym] at this
    rcases Sym2.eq_iff.mp this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hadj.ne (h1.trans h2.symm)
  exact (isNonCrossingArcList_iff_not_interleaves hl).mp hspec.nonCrossing

/-- Joint non-vacuity witness for Section 2 on the non-degenerate 6-point instance `R B B R R B`:
`linearHamPathM` produces a genuine non-crossing bichromatic Hamiltonian path in `≤ 18` steps. -/
theorem hamiltonianPath_nonvacuity_witness :
    cexStaticSuccConfig.IsBalanced ∧
    IsNonCrossingHamPath cexStaticSuccConfig
      (linearHamPathM cexStaticSuccConfig (by omega)).ret.1
      (linearHamPathM cexStaticSuccConfig (by omega)).ret.2 :=
  ⟨cexStaticSuccConfig_isBalanced,
    (linearHamPath_theorem cexStaticSuccConfig cexStaticSuccConfig_isBalanced (by omega)).1⟩

end

end Papers.arxiv_1911_08924
