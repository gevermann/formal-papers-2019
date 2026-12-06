module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumegha Garg and Jon Schneider, "The Space
   Complexity of Mirror Games", lipics-itcs-2019-36, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2019.36. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Streaming.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Defs
public import PaperLib.InformationTheory.Coding.MatchingVectorCode
public import TauCeti.Combinatorics.Enumerative.PerfectMatching

/-!
# Mirror Games: Core Definitions

Core definitions for the `(1, 1)`-mirror game, the generalized `(a, b)`-mirror game, bounded-memory
strategies (weakly computable in `m` bits of memory), randomized strategies with oracle access to a
uniformly random perfect matching on `K_N`, the missing-`k`-numbers streaming problem, and set
family notions (Eventown/Oddtown, `(p, L)`-Modtown, matching vector families, and `(p, r)`-covering
collections).
-/

public section

namespace Papers.lipics_itcs_2019_36

/-! ### Section 2.1: The `(1, 1)`-Mirror Game -/

/-- A deterministic strategy for Alice weakly computable in `m` bits of memory in the
`(1, 1)`-mirror game on `Fin N`. -/
structure AliceStrategy (N m : ℕ) where
  /-- Initial memory state `s₀ ∈ [2^m]`. -/
  init : Fin (2 ^ m)
  /-- Memory transition `f(b, s, t)` given Bob's move `b`, Alice's state `s`, and turn `t`. -/
  transition : Fin N → Fin (2 ^ m) → ℕ → Fin (2 ^ m)
  /-- Move function `g : [2^m] → [N]` (Section 2.1), outputting Alice's next element in `Fin N`
  solely from her current memory state `s ∈ Fin (2 ^ m)` (without turn index `t`). -/
  move : Fin (2 ^ m) → Fin N

/-- A deterministic (possibly adaptive, full-history) strategy for Bob in the `(1, 1)`-mirror
game on `Fin N`, choosing the next move from the history of previously spoken elements. -/
abbrev BobStrategy (N : ℕ) : Type := List (Fin N) → Fin N

/-- Status of a `(1, 1)`-mirror game play against an `m`-bit strategy of Alice. -/
inductive GameStatus (N m : ℕ) where
  /-- The game is ongoing (or completed with all elements spoken) with move history `hist`,
  set of spoken elements `said`, and Alice's memory state `state`. -/
  | ongoing (hist : List (Fin N)) (said : Finset (Fin N)) (state : Fin (2 ^ m))
  /-- Alice repeated a previously spoken element and lost. -/
  | aliceLost
  /-- Bob repeated a previously spoken element and lost (so Alice won). -/
  | bobLost
  deriving DecidableEq

/-- Execute round `r` (0-indexed: Alice's turn `2*r + 1`, then Bob's turn `2*r + 2` if elements
remain) of the `(1, 1)`-mirror game. -/
@[expose] def playRound {N m : ℕ} (A : AliceStrategy N m) (B : BobStrategy N) (r : ℕ) :
    GameStatus N m → GameStatus N m
  | .aliceLost => .aliceLost
  | .bobLost => .bobLost
  | .ongoing hist said st =>
    if said.card = N then
      .ongoing hist said st
    else
      let a := A.move st
      if a ∈ said then
        .aliceLost
      else
        let said₁ := insert a said
        let hist₁ := hist ++ [a]
        if said₁.card = N then
          .ongoing hist₁ said₁ st
        else
          let b := B hist₁
          if b ∈ said₁ then
            .bobLost
          else
            .ongoing (hist₁ ++ [b]) (insert b said₁) (A.transition b st (2 * r + 2))

/-- Play `r` rounds (`2*r` turns) of the `(1, 1)`-mirror game between `A` and `B`. -/
@[expose] def playRounds {N m : ℕ} (A : AliceStrategy N m) (B : BobStrategy N) :
    ℕ → GameStatus N m
  | 0 => .ongoing [] ∅ A.init
  | r + 1 => playRound A B r (playRounds A B r)

@[simp]
theorem playRound_aliceLost {N m : ℕ} (A : AliceStrategy N m) (B : BobStrategy N) (r : ℕ) :
    playRound A B r .aliceLost = .aliceLost := rfl

@[simp]
theorem playRound_bobLost {N m : ℕ} (A : AliceStrategy N m) (B : BobStrategy N) (r : ℕ) :
    playRound A B r .bobLost = .bobLost := rfl

theorem playRound_ongoing {N m : ℕ} (A : AliceStrategy N m) (B : BobStrategy N) (r : ℕ)
    (hist : List (Fin N)) (said : Finset (Fin N)) (st : Fin (2 ^ m)) :
    playRound A B r (.ongoing hist said st) =
      if said.card = N then
        .ongoing hist said st
      else
        let a := A.move st
        if a ∈ said then
          .aliceLost
        else
          let said₁ := insert a said
          let hist₁ := hist ++ [a]
          if said₁.card = N then
            .ongoing hist₁ said₁ st
          else
            let b := B hist₁
            if b ∈ said₁ then
              .bobLost
            else
              .ongoing (hist₁ ++ [b]) (insert b said₁) (A.transition b st (2 * r + 2)) :=
  rfl

theorem playRounds_zero {N m : ℕ} (A : AliceStrategy N m) (B : BobStrategy N) :
    playRounds A B 0 = .ongoing [] ∅ A.init := rfl

theorem playRounds_succ {N m : ℕ} (A : AliceStrategy N m) (B : BobStrategy N) (r : ℕ) :
    playRounds A B (r + 1) = playRound A B r (playRounds A B r) := rfl

/-- Alice's strategy `A` is a winning strategy in the `(1, 1)`-mirror game on `Fin N` if Alice
never loses against any strategy of Bob over the full game (`(N + 1) / 2` rounds). -/
@[expose] def AliceStrategy.IsWinning {N m : ℕ} (A : AliceStrategy N m) : Prop :=
  ∀ B : BobStrategy N, playRounds A B ((N + 1) / 2) ≠ .aliceLost

/-! ### Section 2.2: Eventown, Oddtown, Modtown, and Matching Vector Families -/

/-- Definition 2: an `(Odd, Even)`-town of subsets of `Fin N` has every set of odd cardinality
and every pair of distinct sets intersecting in an even number of elements. -/
@[expose] def IsOddEvenTown {N : ℕ} (ℱ : Finset (Finset (Fin N))) : Prop :=
  (∀ F ∈ ℱ, Odd F.card) ∧
  (∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ≠ F₂ → Even (F₁ ∩ F₂).card)

/-- Definition 2: an `(Even, Odd)`-town of subsets of `Fin N` has every set of even cardinality
and every pair of distinct sets intersecting in an odd number of elements. -/
@[expose] def IsEvenOddTown {N : ℕ} (ℱ : Finset (Finset (Fin N))) : Prop :=
  (∀ F ∈ ℱ, Even F.card) ∧
  (∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ≠ F₂ → Odd (F₁ ∩ F₂).card)

/-- Definition 2: an `(Odd, Odd)`-town of subsets of `Fin N`. -/
@[expose] def IsOddOddTown {N : ℕ} (ℱ : Finset (Finset (Fin N))) : Prop :=
  (∀ F ∈ ℱ, Odd F.card) ∧
  (∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ≠ F₂ → Odd (F₁ ∩ F₂).card)

/-- Definition 2: an `(Even, Even)`-town of subsets of `Fin N`. -/
@[expose] def IsEvenEvenTown {N : ℕ} (ℱ : Finset (Finset (Fin N))) : Prop :=
  (∀ F ∈ ℱ, Even F.card) ∧
  (∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ≠ F₂ → Even (F₁ ∩ F₂).card)

/-- Lemma 5: a `(p, L)`-Modtown of subsets of `Fin N` has `|B| mod p ∉ L` for every `B ∈ ℱ`
and `|B₁ ∩ B₂| mod p ∈ L` for every pair of distinct `B₁, B₂ ∈ ℱ`. -/
@[expose] def IsModtown {N : ℕ} (p : ℕ) (L : Finset (ZMod p)) (ℱ : Finset (Finset (Fin N))) :
    Prop :=
  (∀ B ∈ ℱ, (B.card : ZMod p) ∉ L) ∧
  (∀ B₁ ∈ ℱ, ∀ B₂ ∈ ℱ, B₁ ≠ B₂ → ((B₁ ∩ B₂).card : ZMod p) ∈ L)

/-- Definition 7: a matching vector family over `(ZMod m)^n` of size `t`, directly reusing
`InformationTheory.IsMatchingVectorFamily`. -/
abbrev IsMatchingVectorFamily {m n t : ℕ} (u v : Fin t → Fin n → ZMod m) : Prop :=
  InformationTheory.IsMatchingVectorFamily u v

/-! ### Section 3: Covering Collections -/

/-- Definition 8: a collection `𝒞` of subsets of `Fin N` is `(p, r)`-covering if every `S ∈ 𝒞`
has cardinality `p * r` and every `r`-element subset `T ⊆ Fin N` is contained in some `S ∈ 𝒞`. -/
@[expose] def IsCovering {N : ℕ} (p r : ℕ) (𝒞 : Finset (Finset (Fin N))) : Prop :=
  (∀ S ∈ 𝒞, S.card = p * r) ∧
  (∀ T : Finset (Fin N), T.card = r → ∃ S ∈ 𝒞, T ⊆ S)

/-! ### Section 4: Randomized Oracle Strategies and Missing-`k` Numbers -/

/-- A randomized strategy for Alice in `m` bits of memory with oracle access to a perfect
matching `M` on `Fin N`. Private randomness `ω : Ω` enters solely through the initial `m`-bit
memory state `init ω`. -/
structure OracleAliceStrategy (N m : ℕ) (Ω : Type*) where
  /-- Initial `m`-bit memory state sampled from `ω : Ω`. -/
  init : Ω → Fin (2 ^ m)
  /-- Memory transition with oracle access to the perfect matching `M`. -/
  transition : TauCeti.PerfectMatching (Fin N) → Fin N → Fin (2 ^ m) → ℕ → Fin (2 ^ m)
  /-- Move selection function with oracle access to the perfect matching `M`. -/
  move : TauCeti.PerfectMatching (Fin N) → Fin (2 ^ m) → Fin N

/-- The deterministic `m`-bit strategy obtained by fixing the matching oracle `M` and random
seed `ω`. -/
@[expose] def OracleAliceStrategy.toAliceStrategy {N m : ℕ} {Ω : Type*}
    (S : OracleAliceStrategy N m Ω) (M : TauCeti.PerfectMatching (Fin N)) (ω : Ω) :
    AliceStrategy N m where
  init := S.init ω
  transition := S.transition M
  move := S.move M

@[simp]
theorem OracleAliceStrategy.toAliceStrategy_init {N m : ℕ} {Ω : Type*}
    (S : OracleAliceStrategy N m Ω) (M : TauCeti.PerfectMatching (Fin N)) (ω : Ω) :
    (S.toAliceStrategy M ω).init = S.init ω := rfl

@[simp]
theorem OracleAliceStrategy.toAliceStrategy_transition {N m : ℕ} {Ω : Type*}
    (S : OracleAliceStrategy N m Ω) (M : TauCeti.PerfectMatching (Fin N)) (ω : Ω) :
    (S.toAliceStrategy M ω).transition = S.transition M := rfl

@[simp]
theorem OracleAliceStrategy.toAliceStrategy_move {N m : ℕ} {Ω : Type*}
    (S : OracleAliceStrategy N m Ω) (M : TauCeti.PerfectMatching (Fin N)) (ω : Ω) :
    (S.toAliceStrategy M ω).move = S.move M := rfl

/-- Winning probability of `S` against Bob's strategy `B` under the uniform product distribution
over perfect matchings on `Fin N` and random seeds `ω : Ω`. -/
@[expose] noncomputable def OracleAliceStrategy.winProb {N m : ℕ} {Ω : Type*} [Fintype Ω]
    (S : OracleAliceStrategy N m Ω) (B : BobStrategy N) : ℝ := by
  classical
  exact ((Finset.univ.filter fun p : TauCeti.PerfectMatching (Fin N) × Ω =>
      playRounds (S.toAliceStrategy p.1 p.2) B ((N + 1) / 2) ≠ .aliceLost).card : ℝ) /
    (Fintype.card (TauCeti.PerfectMatching (Fin N) × Ω) : ℝ)

theorem OracleAliceStrategy.winProb_eq {N m : ℕ} {Ω : Type*} [Fintype Ω]
    (S : OracleAliceStrategy N m Ω) (B : BobStrategy N)
    [DecidablePred fun p : TauCeti.PerfectMatching (Fin N) × Ω =>
      playRounds (S.toAliceStrategy p.1 p.2) B ((N + 1) / 2) ≠ .aliceLost] :
    S.winProb B =
      ((Finset.univ.filter fun p : TauCeti.PerfectMatching (Fin N) × Ω =>
        playRounds (S.toAliceStrategy p.1 p.2) B ((N + 1) / 2) ≠ .aliceLost).card : ℝ) /
      (Fintype.card (TauCeti.PerfectMatching (Fin N) × Ω) : ℝ) := by
  show S.winProb B = _
  dsimp only [OracleAliceStrategy.winProb]
  congr 3
  ext p
  simp

/-- Definition 16: a deterministic streaming algorithm `A` solves the missing-`k`-numbers problem
on `Fin N` if on every duplicate-free stream `s` of length `N - k`, it outputs `univ \ s.toFinset`.
-/
@[expose] def SolvesMissingKNumbers {σ : Type*} (N k : ℕ)
    (A : Cslib.Streaming.Algorithm σ (Fin N) (Finset (Fin N))) : Prop :=
  ∀ s : List (Fin N), s.Nodup → s.length = N - k → A.run s = Finset.univ \ s.toFinset

/-! ### Section 5: The `(a, b)`-Mirror Game -/

/-- A deterministic strategy for Bob weakly computable in `m` bits of memory in the
`(a, b)`-mirror game on `Fin N`. -/
structure ABBobStrategy (N a b m : ℕ) where
  /-- Initial memory state `s₀ ∈ [2^m]`. -/
  init : Fin (2 ^ m)
  /-- Memory transition taking Alice's move set, Bob's state, and the turn index. -/
  transition : Finset (Fin N) → Fin (2 ^ m) → ℕ → Fin (2 ^ m)
  /-- Move selection function `g : [2^m] → 𝒫([N])`, outputting Bob's move set for the turn
  solely from his updated memory state `s ∈ Fin (2 ^ m)` (analogous to Section 2.1). -/
  move : Fin (2 ^ m) → Finset (Fin N)

/-- A deterministic (possibly adaptive, full-history) strategy for Alice in the `(a, b)`-mirror
game on `Fin N`. -/
abbrev ABAliceStrategy (N : ℕ) : Type := List (Finset (Fin N)) → Finset (Fin N)

/-- Status of an `(a, b)`-mirror game play against an `m`-bit strategy of Bob. -/
inductive ABGameStatus (N m : ℕ) where
  /-- The game is ongoing (or completed with all elements spoken) with turn-move history `hist`,
  spoken elements `said`, and Bob's memory state `state`. -/
  | ongoing (hist : List (Finset (Fin N))) (said : Finset (Fin N)) (state : Fin (2 ^ m))
  /-- Alice made an invalid move (repeated an element or gave the wrong count) and lost. -/
  | aliceLost
  /-- Bob made an invalid move (repeated an element or gave the wrong count) and lost. -/
  | bobLost
  deriving DecidableEq

/-- Execute round `r` (0-indexed: Alice's turn `2*r + 1`, then Bob's turn `2*r + 2` if elements
remain) of the `(a, b)`-mirror game. On a partial final turn with fewer than `a` (resp. `b`)
unsaid elements remaining, the active player must name all remaining unsaid elements. -/
@[expose] def playABRound {N a b m : ℕ} (B : ABBobStrategy N a b m) (A : ABAliceStrategy N)
    (r : ℕ) : ABGameStatus N m → ABGameStatus N m
  | .aliceLost => .aliceLost
  | .bobLost => .bobLost
  | .ongoing hist said st =>
    if said.card = N then
      .ongoing hist said st
    else
      let remA := N - said.card
      let mvA := A hist
      if mvA.card ≠ min a remA ∨ ¬ Disjoint mvA said then
        .aliceLost
      else
        let said₁ := said ∪ mvA
        let hist₁ := hist ++ [mvA]
        let st' := B.transition mvA st (2 * r + 1)
        if said₁.card = N then
          .ongoing hist₁ said₁ st'
        else
          let remB := N - said₁.card
          let mvB := B.move st'
          if mvB.card ≠ min b remB ∨ ¬ Disjoint mvB said₁ then
            .bobLost
          else
            .ongoing (hist₁ ++ [mvB]) (said₁ ∪ mvB) st'

/-- Play `r` rounds (`2*r` turns) of the `(a, b)`-mirror game between Bob's strategy `B` and
Alice's strategy `A`. -/
@[expose] def playABRounds {N a b m : ℕ} (B : ABBobStrategy N a b m) (A : ABAliceStrategy N) :
    ℕ → ABGameStatus N m
  | 0 => .ongoing [] ∅ B.init
  | r + 1 => playABRound B A r (playABRounds B A r)

@[simp]
theorem playABRound_aliceLost_eq {N a b m : ℕ} (B : ABBobStrategy N a b m) (A : ABAliceStrategy N)
    (r : ℕ) : playABRound B A r .aliceLost = .aliceLost := rfl

@[simp]
theorem playABRound_bobLost_eq {N a b m : ℕ} (B : ABBobStrategy N a b m) (A : ABAliceStrategy N)
    (r : ℕ) : playABRound B A r .bobLost = .bobLost := rfl

theorem playABRound_ongoing_eq {N a b m : ℕ} (B : ABBobStrategy N a b m) (A : ABAliceStrategy N)
    (r : ℕ) (hist : List (Finset (Fin N))) (said : Finset (Fin N)) (st : Fin (2 ^ m)) :
    playABRound B A r (.ongoing hist said st) =
      if said.card = N then
        .ongoing hist said st
      else
        let remA := N - said.card
        let mvA := A hist
        if mvA.card ≠ min a remA ∨ ¬ Disjoint mvA said then
          .aliceLost
        else
          let said₁ := said ∪ mvA
          let hist₁ := hist ++ [mvA]
          let st' := B.transition mvA st (2 * r + 1)
          if said₁.card = N then
            .ongoing hist₁ said₁ st'
          else
            let remB := N - said₁.card
            let mvB := B.move st'
            if mvB.card ≠ min b remB ∨ ¬ Disjoint mvB said₁ then
              .bobLost
            else
              .ongoing (hist₁ ++ [mvB]) (said₁ ∪ mvB) st' :=
  rfl

theorem playABRounds_zero {N a b m : ℕ} (B : ABBobStrategy N a b m) (A : ABAliceStrategy N) :
    playABRounds B A 0 = .ongoing [] ∅ B.init := rfl

theorem playABRounds_succ {N a b m : ℕ} (B : ABBobStrategy N a b m) (A : ABAliceStrategy N)
    (r : ℕ) :
    playABRounds B A (r + 1) = playABRound B A r (playABRounds B A r) := rfl

/-- Bob's strategy `B` is a winning strategy in the `(a, b)`-mirror game on `Fin N` if Bob
never loses against any strategy of Alice over `N` rounds. -/
@[expose] def ABBobStrategy.IsWinning {N a b m : ℕ} (B : ABBobStrategy N a b m) : Prop :=
  ∀ A : ABAliceStrategy N, playABRounds B A N ≠ .bobLost

end Papers.lipics_itcs_2019_36

end
