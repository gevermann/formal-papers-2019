module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Gauwin, Anca Muscholl, Michael
   Raskin, "Minimization of visibly pushdown automata is NP-complete", arXiv:1907.09563,
   https://arxiv.org/abs/1907.09563, DOI: https://doi.org/10.23638/LMCS-16(1:14)2020. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_1907_09563.Immersion
public import Papers.arxiv_1907_09563.UnaryCycles
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Audit of the Literal Section 3 Construction of `arXiv:1907.09563`

Formalizes the literal Section 3 definitions of Gauwin–Muscholl–Raskin (`arXiv:1907.09563`,
`main.tex:504-575`, `700-703`) and establishes three unconditional `0`-sorry counterexample
theorems under standard Lean axioms, documented in `README.md` (`## Formalization Notes`):

1. `not_literalPVertex_of_isZeroCycle` (`main.tex:700-714`): the literal `$p$-vertex` definition
   ("a sub-DFA for `1(0^p)*` with initial state `s`") cannot hold at any state lying on any
   `0`-cycle, so Case 1 of literal Lemma `lem:cycles` is vacuous on every `0`-cycle.
2. `literal_disjointCycles_no_q2_of_empty_edges` (`main.tex:784-792`): on an edgeless graph
   (`n = 2, E = ∅`), no language `L_i` uses `q₂`, and every minimal immersion of size `≤ N` has
   size `m + p₁ + p₂ + p₃ + q₁ < N` and contains no `q₂`-cycle.
3. `literal_lem_red_counterexample` (`main.tex:538-575`, `816-819`): on the 3-colorable graph
   `G₁₀ = (Fin 10, {{0, 1}})` with `m = 182`, `P = {31, 37, 41, 43, 47}`, `N = 745` (satisfying
   all standing hypotheses `3n < p ≤ 5n`, `p ∤ m`, `6n² < N < 9n²`, and `E ≠ ∅`), the literal
   language family `L₁, …, L₁₀` admits NO immersion of size `≤ 745` for any pair bijection
   `⟨j, k⟩`, because sharing a dispatch cycle forces distinct `q₁`-cycles for distinct subsets
   of shared vertices.

Also provides a standing-hypothesis non-vacuity witness (`k3_literal_immersion_witness`) showing
that an immersion of size `N` does exist for `G = K₃` where all color classes are singletons.
-/

public section

namespace Papers.arxiv_1907_09563

/-! ### Discrepancy 1: Literal `$p$-vertex` definition (`main.tex:700-703`) -/

/-- Literal `$p$-vertex` definition from `main.tex:702-703`: `s` admits a sub-DFA of `A` accepting
`1(0^p)*` with initial state `s`. -/
@[expose]
public def LiteralPVertex {Q : Type*} (A : TransitionGraph Bool Q) (p : ℕ) (s : Q) : Prop :=
  ∃ F : Set Q, (SubDFA.mk (A := A) s F).language = oneZeroPeriodLang p

/-- **Disproof 1 (`main.tex:700-714`)**: no vertex lying on any `0`-cycle of a deterministic
transition graph can satisfy the literal `$p$-vertex` predicate, because `0^k 1` reaches the same
state as `1` whereas `0^k 1 ∉ 1(0^p)*` for `k ≥ 1`. -/
public theorem not_literalPVertex_of_isZeroCycle {Q : Type*} {A : TransitionGraph Bool Q}
    {p k : ℕ} {s : Q} (hcyc : IsZeroCycle A s k) :
    ¬ LiteralPVertex A p s := by
  rintro ⟨F, hlang⟩
  have h1 : [true] ∈ (SubDFA.mk (A := A) s F).language := by
    rw [hlang]
    exact ⟨0, by simp⟩
  rcases h1 with ⟨t, ht, htF⟩
  have h2 : List.replicate k false ++ [true] ∈ (SubDFA.mk (A := A) s F).language := by
    refine ⟨t, ?_, htF⟩
    rw [TransitionGraph.evalFrom_append]
    have hz : A.evalFrom s (List.replicate k false) = some s := hcyc.2
    rw [hz, Option.bind_some]
    exact ht
  rw [hlang] at h2
  rcases h2 with ⟨m, hm⟩
  cases k with
  | zero => exact Nat.lt_irrefl 0 hcyc.1
  | succ k' => simp [List.replicate_succ] at hm

/-- Corollary: no vertex in `zeroCycleFinset A s k` of any simple `0`-cycle is a literal
`$p$-vertex`. -/
public theorem not_literalPVertex_on_zeroCycle {Q : Type*} [DecidableEq Q]
    {A : TransitionGraph Bool Q} {p k : ℕ} {s : Q} (hc : IsSimpleZeroCycle A s k)
    {v : Q} (hv : v ∈ zeroCycleFinset A s k) :
    ¬ LiteralPVertex A p v :=
  not_literalPVertex_of_isZeroCycle (hc.of_mem hv).1.toIsZeroCycle

/-! ### Literal Section 3 parameter bundle and language family (`main.tex:504-575`) -/

/-- Exact parameters of the literal Section 3 construction (`main.tex:504-575`): an undirected
loopless graph on `Fin n`, five periods `p₁, p₂, p₃, q₁, q₂`, and a bijection `pairEnc` between
ordered distinct pairs `(j, k)` and `{0, …, n(n-1) - 1}` (encoding the odd 1-indexed vertices
`2t + 3`, i.e. 0-indexed even offsets `2t + 2`). -/
public structure SourceSection3Params (n : ℕ) where
  /-- Symmetric irreflexive adjacency predicate of `G`. -/
  adj : Fin n → Fin n → Bool
  /-- Symmetry of `adj`. -/
  adj_symm : ∀ u v, adj u v = adj v u
  /-- Irreflexivity of `adj` (no self-loops). -/
  adj_irrefl : ∀ u, adj u u = false
  /-- First dispatch-marker prime `p₁`. -/
  p₁ : ℕ
  /-- Second dispatch-marker prime `p₂`. -/
  p₂ : ℕ
  /-- Even-vertex marker prime `p₃`. -/
  p₃ : ℕ
  /-- Non-edge / first-coordinate prime `q₁`. -/
  q₁ : ℕ
  /-- Edge prime `q₂`. -/
  q₂ : ℕ
  /-- Bijection between distinct ordered pairs `(j, k)` and `Fin (n * (n - 1))`. -/
  pairEnc : { p : Fin n × Fin n // p.1 ≠ p.2 } ≃ Fin (n * (n - 1))

namespace SourceSection3Params

variable {n : ℕ}

/-- Dispatch cycle length `m = 2n(n - 1) + 2` (`main.tex:510`). -/
@[expose]
public def m (_ : SourceSection3Params n) : ℕ :=
  2 * n * (n - 1) + 2

/-- Target immersion size bound `N = 3m + p₁ + p₂ + p₃ + q₁ + q₂` (`main.tex:516`). -/
@[expose]
public def N (P : SourceSection3Params n) : ℕ :=
  3 * P.m + P.p₁ + P.p₂ + P.p₃ + P.q₁ + P.q₂

/-- Standing hypotheses of Section 3 (`main.tex:510-517`): `p₁, p₂, p₃, q₁, q₂` are five distinct
primes in `(3n, c·n]`, none dividing `m`, and `6n² < N < 9n²`. -/
@[expose]
public def StandingHyps (P : SourceSection3Params n) (c : ℕ) : Prop :=
  let ps : List ℕ := [P.p₁, P.p₂, P.p₃, P.q₁, P.q₂]
  ps.Nodup ∧
  (∀ p ∈ ps, p.Prime ∧ 3 * n < p ∧ p ≤ c * n ∧ ¬ (p ∣ P.m)) ∧
  6 * n * n < P.N ∧ P.N < 9 * n * n

/-- 3-colorability of the graph encoded by `P`. -/
@[expose]
public def IsThreeColorable (P : SourceSection3Params n) : Prop :=
  ∃ χ : Fin n → Fin 3, ∀ u v, P.adj u v = true → χ u ≠ χ v

/-- Period attached to 0-indexed dispatch position `d` in DFA `A_i` (`main.tex:546-574`). -/
@[expose]
public def posPeriod (P : SourceSection3Params n) (i : Fin n) (d : ℕ) : Option ℕ :=
  let r := d % P.m
  if hr0 : r = 0 then some P.p₁
  else if hr1 : r = 1 then some P.p₂
  else if hrodd : r % 2 = 1 then some P.p₃
  else
    have ht : (r - 2) / 2 < n * (n - 1) := by
      have hr : r < P.m := Nat.mod_lt d (by unfold m; omega)
      unfold m at hr
      rw [Nat.mul_assoc] at hr
      omega
    let pair := (P.pairEnc.symm ⟨(r - 2) / 2, ht⟩).val
    if pair.1 = i then some P.q₁
    else if pair.2 = i then
      if P.adj i pair.1 then some P.q₂ else some P.q₁
    else none

/-- The literal language `L_i ⊆ 0* 1 0*` of DFA `A_i` in Section 3 (`main.tex:538-574`). -/
@[expose]
public def sourceLang (P : SourceSection3Params n) (i : Fin n) : Language Bool :=
  { w | ∃ a b p, P.posPeriod i a = some p ∧ p ∣ b ∧
      w = List.replicate a false ++ true :: List.replicate b false }

public theorem posPeriod_mod (P : SourceSection3Params n) (i : Fin n) (d : ℕ) :
    P.posPeriod i (d % P.m) = P.posPeriod i d := by
  simp only [posPeriod, Nat.mod_mod]

public theorem posPeriod_add_mul_m (P : SourceSection3Params n) (i : Fin n) (k d : ℕ) :
    P.posPeriod i (k * P.m + d) = P.posPeriod i d := by
  simp only [posPeriod, Nat.mul_add_mod_self_right]

public theorem posPeriod_zero (P : SourceSection3Params n) (i : Fin n) :
    P.posPeriod i 0 = some P.p₁ := by
  simp [posPeriod]

public theorem posPeriod_one (P : SourceSection3Params n) (i : Fin n) :
    P.posPeriod i 1 = some P.p₂ := by
  have hm : 1 < P.m := by unfold m; omega
  simp [posPeriod, Nat.mod_eq_of_lt hm]

public theorem posPeriod_odd_ge_three (P : SourceSection3Params n) (i : Fin n) {d : ℕ}
    (hd1 : 3 ≤ d) (hdm : d < P.m) (hodd : d % 2 = 1) :
    P.posPeriod i d = some P.p₃ := by
  simp only [posPeriod, Nat.mod_eq_of_lt hdm]
  have h0 : d ≠ 0 := by omega
  have h1 : d ≠ 1 := by omega
  simp [h0, h1, hodd]

/-- 0-indexed dispatch position `2 * pairEnc (j, k) + 2` encoding ordered pair `(j, k)`. -/
@[expose]
public def pairPos (P : SourceSection3Params n) {j k : Fin n} (hjk : j ≠ k) : ℕ :=
  2 * (P.pairEnc ⟨(j, k), hjk⟩).val + 2

public theorem pairPos_lt_m (P : SourceSection3Params n) {j k : Fin n} (hjk : j ≠ k) :
    P.pairPos hjk < P.m := by
  have hlt := (P.pairEnc ⟨(j, k), hjk⟩).isLt
  unfold pairPos m
  rw [Nat.mul_assoc]
  omega

public theorem posPeriod_pairPos (P : SourceSection3Params n) (i : Fin n)
    {j k : Fin n} (hjk : j ≠ k) :
    P.posPeriod i (P.pairPos hjk) =
      if j = i then some P.q₁
      else if k = i then (if P.adj i j then some P.q₂ else some P.q₁)
      else none := by
  have hlt : P.pairPos hjk < P.m := P.pairPos_lt_m hjk
  unfold posPeriod
  simp only [Nat.mod_eq_of_lt hlt]
  have h0 : P.pairPos hjk ≠ 0 := by unfold pairPos; omega
  have h1 : P.pairPos hjk ≠ 1 := by unfold pairPos; omega
  have hev : P.pairPos hjk % 2 ≠ 1 := by unfold pairPos; omega
  simp only [h0, h1, hev, ↓reduceDIte]
  have hidx : (⟨(P.pairPos hjk - 2) / 2, by unfold pairPos; omega⟩ : Fin (n * (n - 1))) =
      P.pairEnc ⟨(j, k), hjk⟩ := by
    apply Fin.ext
    dsimp only
    unfold pairPos
    omega
  simp only [hidx, Equiv.symm_apply_apply]

end SourceSection3Params

/-! ### Shared structural lemmas for immersions of `SourceSection3Params.sourceLang` -/

private lemma replicate_false_cons_true_inj {a₁ a₂ : ℕ} {w₁ w₂ : List Bool}
    (h : List.replicate a₁ false ++ true :: w₁ = List.replicate a₂ false ++ true :: w₂) :
    a₁ = a₂ ∧ w₁ = w₂ := by
  induction a₁ generalizing a₂ with
  | zero =>
    cases a₂ with
    | zero => simpa using h
    | succ a₂ => simp [List.replicate_succ] at h
  | succ a₁ ih =>
    cases a₂ with
    | zero => simp [List.replicate_succ] at h
    | succ a₂ =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨ha, hw⟩ := ih h
      exact ⟨congrArg Nat.succ ha, hw⟩

private lemma sourceLang_isPeriodVertex {n : ℕ} {P : SourceSection3Params n} {Q : Type*}
    (I : Immersion P.sourceLang Q) (i : Fin n) {a p : ℕ} {s : Q}
    (hs : zeroPow I.graph (I.sub i).init a = some s)
    (hp : P.posPeriod i a = some p) :
    IsPeriodVertex I.graph p s := by
  have hmem0 : List.replicate a false ++ [true] ∈ (I.sub i).language := by
    rw [I.accepts i]
    exact ⟨a, 0, p, hp, dvd_zero p, rfl⟩
  rcases hmem0 with ⟨t, ht, _⟩
  rw [TransitionGraph.evalFrom_append] at ht
  have hs' : I.graph.evalFrom (I.sub i).init (List.replicate a false) = some s := hs
  rw [hs', Option.bind_some] at ht
  simp only [TransitionGraph.evalFrom_cons, TransitionGraph.evalFrom_nil] at ht
  cases hst : I.graph.step s true with
  | none => simp [hst] at ht
  | some t' =>
    simp only [hst, Option.bind_some, Option.some.injEq] at ht
    subst ht
    refine ⟨t', (I.sub i).accept, hst, ?_⟩
    ext w
    change (∃ q, I.graph.evalFrom t' w = some q ∧ q ∈ (I.sub i).accept) ↔
      ∃ k, w = List.replicate (k * p) false
    have hiff : (∃ q, I.graph.evalFrom t' w = some q ∧ q ∈ (I.sub i).accept) ↔
        List.replicate a false ++ true :: w ∈ P.sourceLang i := by
      rw [← I.accepts i, SubDFA.mem_language_iff, TransitionGraph.evalFrom_append, hs',
        Option.bind_some, TransitionGraph.evalFrom_cons, hst]
      rfl
    rw [hiff]
    constructor
    · rintro ⟨a', b, p', hp', hpb, heq⟩
      obtain ⟨rfl, hw⟩ := replicate_false_cons_true_inj heq
      have hpeq : p' = p := Option.some.inj (hp'.symm.trans hp)
      subst hpeq
      rcases hpb with ⟨k, rfl⟩
      exact ⟨k, by rw [hw, Nat.mul_comm]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨a, k * p, p, hp, dvd_mul_left p k, rfl⟩

private lemma sourceLang_cycle_accept_of_some {n : ℕ} {P : SourceSection3Params n} {Q : Type*}
    [Finite Q] [DecidableEq Q] (I : Immersion P.sourceLang Q) (i : Fin n) {a p : ℕ}
    (hp_pos : 0 < p) {s t u : Q} {k : ℕ}
    (hs : zeroPow I.graph (I.sub i).init a = some s)
    (hp : P.posPeriod i a = some p)
    (ht : I.graph.step s true = some t)
    (hreach : ZeroReach I.graph t u) (hcyc : IsSimpleZeroCycle I.graph u k) :
    p ∣ k ∧ ∃ f ∈ zeroCycleFinset I.graph u k, f ∈ (I.sub i).accept := by
  have hmem_iff : ∀ d : ℕ,
      (∃ f, zeroPow I.graph t d = some f ∧ f ∈ (I.sub i).accept) ↔ p ∣ d := by
    intro d
    have h1 : (∃ f, zeroPow I.graph t d = some f ∧ f ∈ (I.sub i).accept) ↔
        List.replicate a false ++ true :: List.replicate d false ∈ P.sourceLang i := by
      have hs' : I.graph.evalFrom (I.sub i).init (List.replicate a false) = some s := hs
      rw [← I.accepts i, SubDFA.mem_language_iff, TransitionGraph.evalFrom_append, hs',
        Option.bind_some, TransitionGraph.evalFrom_cons, ht, Option.bind_some]
      rfl
    rw [h1]
    constructor
    · rintro ⟨a', b, p', hp', hpb, heq⟩
      obtain ⟨rfl, hw⟩ := replicate_false_cons_true_inj heq
      have hpeq : p' = p := Option.some.inj (hp'.symm.trans hp)
      subst hpeq
      have hlen := congrArg List.length hw
      simp only [List.length_replicate] at hlen
      exact hlen ▸ hpb
    · intro hpd
      exact ⟨a, d, p, hp, hpd, rfl⟩
  have hpv := sourceLang_isPeriodVertex I i hs hp
  obtain ⟨r₁, u₁, k₁, hr₁, hcyc₁, hdvd₁⟩ := isPeriodVertex_cycle_dvd hp_pos hpv ht
  obtain ⟨hk_eq, _⟩ := IsSimpleZeroCycle.unique_of_zeroReach ⟨r₁, hr₁⟩ hreach hcyc₁ hcyc
  subst hk_eq
  refine ⟨hdvd₁, ?_⟩
  rcases hreach with ⟨r, hr⟩
  obtain ⟨f, hf, hfacc⟩ := (hmem_iff (r * p)).2 (dvd_mul_left p r)
  have hrle : r ≤ r * p := Nat.le_mul_of_pos_right r hp_pos
  have hreach_uf : ZeroReach I.graph u f := by
    refine ⟨r * p - r, ?_⟩
    have hsum : r + (r * p - r) = r * p := by omega
    rw [← zeroPow_add_of_eq hr, hsum, hf]
  exact ⟨f, hcyc.toIsZeroCycle.mem_zeroCycleFinset_of_zeroReach hreach_uf, hfacc⟩

private lemma sourceLang_cycle_disjoint_accept_of_none {n : ℕ} {P : SourceSection3Params n}
    {Q : Type*} [DecidableEq Q] (I : Immersion P.sourceLang Q) (i : Fin n) {a : ℕ}
    {s t u : Q} {k : ℕ}
    (hs : zeroPow I.graph (I.sub i).init a = some s)
    (hnone : P.posPeriod i a = none)
    (ht : I.graph.step s true = some t)
    (hreach : ZeroReach I.graph t u) (hcyc : IsSimpleZeroCycle I.graph u k) :
    ∀ f ∈ zeroCycleFinset I.graph u k, f ∉ (I.sub i).accept := by
  intro f hf hfacc
  have hreach_uf : ZeroReach I.graph u f :=
    (hcyc.toIsZeroCycle.zeroReach_of_mem_zeroCycleFinset hf).1
  obtain ⟨d, hd⟩ := hreach.trans hreach_uf
  have hmem : List.replicate a false ++ true :: List.replicate d false ∈ (I.sub i).language := by
    refine ⟨f, ?_, hfacc⟩
    rw [TransitionGraph.evalFrom_append]
    have hs' : I.graph.evalFrom (I.sub i).init (List.replicate a false) = some s := hs
    rw [hs', Option.bind_some]
    simp only [TransitionGraph.evalFrom_cons, ht, Option.bind_some]
    exact hd
  rw [I.accepts i] at hmem
  rcases hmem with ⟨a', b, p', hp', -, heq⟩
  obtain ⟨rfl, -⟩ := replicate_false_cons_true_inj heq
  rw [hnone] at hp'
  cases hp'

private lemma sourceLang_exists_special {n : ℕ} {P : SourceSection3Params n} {Q : Type*} [Finite Q]
    (I : Immersion P.sourceLang Q) (i : Fin n) :
    ∃ r s c, zeroPow I.graph (I.sub i).init (r * P.m) = some s ∧ IsSimpleZeroCycle I.graph s c := by
  classical
  have hm_pos : 0 < P.m := by unfold SourceSection3Params.m; omega
  have hinf : ∀ t : ℕ, (zeroPow I.graph (I.sub i).init t).isSome := by
    intro t
    have hmem : List.replicate (t * P.m) false ++ [true] ∈ (I.sub i).language := by
      rw [I.accepts i]
      refine ⟨t * P.m, 0, P.p₁, ?_, dvd_zero _, rfl⟩
      rw [show t * P.m = t * P.m + 0 by omega, P.posPeriod_add_mul_m, P.posPeriod_zero]
    rcases hmem with ⟨q, hq, -⟩
    rw [TransitionGraph.evalFrom_append] at hq
    cases hz : I.graph.evalFrom (I.sub i).init (List.replicate (t * P.m) false) with
    | none => simp [hz] at hq
    | some u =>
      have hle : t ≤ t * P.m := Nat.le_mul_of_pos_right t hm_pos
      have hsplit : t + (t * P.m - t) = t * P.m := by omega
      have hzp : zeroPow I.graph (I.sub i).init (t + (t * P.m - t)) = some u := by
        simpa [zeroPow_eq_evalFrom, hsplit] using hz
      rw [zeroPow_add] at hzp
      cases h : zeroPow I.graph (I.sub i).init t with
      | none => simp [h] at hzp
      | some _ => rfl
  obtain ⟨r, u, c, hr, hcyc⟩ := exists_simpleZeroCycle_of_forall_zeroPow hinf
  have hle : r ≤ r * P.m := Nat.le_mul_of_pos_right r hm_pos
  have hsum : r + (r * P.m - r) = r * P.m := by omega
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (hinf (r * P.m))
  have hreach_us : ZeroReach I.graph u s := ⟨r * P.m - r, by rw [← zeroPow_add_of_eq hr, hsum, hs]⟩
  have hmem_s : s ∈ zeroCycleFinset I.graph u c :=
    hcyc.toIsZeroCycle.mem_zeroCycleFinset_of_zeroReach hreach_us
  exact ⟨r, s, c, hs, (hcyc.of_mem hmem_s).1⟩

private lemma sourceLang_m_dvd_cycle {n : ℕ} {P : SourceSection3Params n} {Q : Type*} [Fintype Q]
    (I : Immersion P.sourceLang Q)
    (hp1 : 0 < P.p₁) (hp2 : 0 < P.p₂) (hp3 : 0 < P.p₃)
    (h12 : Fintype.card Q < Nat.lcm P.p₁ P.p₂)
    (h13 : Fintype.card Q < Nat.lcm P.p₁ P.p₃)
    (h23 : Fintype.card Q < Nat.lcm P.p₂ P.p₃)
    (i : Fin n) {r c : ℕ} {s : Q}
    (hs : zeroPow I.graph (I.sub i).init (r * P.m) = some s)
    (hcyc : IsSimpleZeroCycle I.graph s c) :
    P.m ∣ c := by
  have hm_pos : 0 < P.m := by unfold SourceSection3Params.m; omega
  have hsp : ∀ d, zeroPow I.graph (I.sub i).init (r * P.m + d) = zeroPow I.graph s d :=
    fun d => zeroPow_add_of_eq hs d
  have hpv_of : ∀ (d : ℕ) (p : ℕ) (v : Q), zeroPow I.graph s d = some v →
      P.posPeriod i d = some p → IsPeriodVertex I.graph p v := by
    intro d p v hv hpd
    refine sourceLang_isPeriodVertex I i (a := r * P.m + d) ?_ ?_
    · rw [hsp d, hv]
    · rw [P.posPeriod_add_mul_m, hpd]
  have hmod0 : c % P.m = 0 := by
    by_contra hne
    set δ := c % P.m
    have hδ_pos : 0 < δ := Nat.pos_of_ne_zero hne
    have hδ_lt : δ < P.m := Nat.mod_lt c hm_pos
    have hdiv : c = (c / P.m) * P.m + δ := by
      rw [Nat.mul_comm]
      exact (Nat.div_add_mod c P.m).symm
    have hstep_δ : zeroPow I.graph (I.sub i).init ((r + c / P.m) * P.m + δ) = some s := by
      have h1 : (r + c / P.m) * P.m + δ = r * P.m + c := by
        rw [Nat.add_mul, Nat.add_assoc, ← hdiv]
      rw [h1, hsp c, hcyc.2.1]
    have hs_p1 : IsPeriodVertex I.graph P.p₁ s := hpv_of 0 P.p₁ s rfl (P.posPeriod_zero i)
    by_cases hδ1 : δ = 1
    · have hs_p2 : IsPeriodVertex I.graph P.p₂ s :=
        sourceLang_isPeriodVertex I i hstep_δ (by rw [P.posPeriod_add_mul_m, hδ1, P.posPeriod_one])
      exact isPeriodVertex_not_both hp1 hp2 h12 hs_p1 hs_p2
    · by_cases hodd : δ % 2 = 1
      · have hs_p3 : IsPeriodVertex I.graph P.p₃ s :=
          sourceLang_isPeriodVertex I i hstep_δ
            (by rw [P.posPeriod_add_mul_m, P.posPeriod_odd_ge_three i (by omega) hδ_lt hodd])
        exact isPeriodVertex_not_both hp1 hp3 h13 hs_p1 hs_p3
      · have hm_even : P.m % 2 = 0 := by unfold SourceSection3Params.m; rw [Nat.mul_assoc]; omega
        have hδ1_lt : δ + 1 < P.m := by omega
        have hδ1_odd : (δ + 1) % 2 = 1 := by omega
        obtain ⟨s1, hs1⟩ := Option.isSome_iff_exists.1 (hcyc.toIsZeroCycle.zeroPow_isSome 1)
        have hs1_p2 : IsPeriodVertex I.graph P.p₂ s1 := hpv_of 1 P.p₂ s1 hs1 (P.posPeriod_one i)
        have hs1_eq : zeroPow I.graph (I.sub i).init ((r + c / P.m) * P.m + (δ + 1)) = some s1 := by
          rw [← Nat.add_assoc, zeroPow_add_of_eq hstep_δ, hs1]
        have hs1_p3 : IsPeriodVertex I.graph P.p₃ s1 :=
          sourceLang_isPeriodVertex I i hs1_eq
            (by rw [P.posPeriod_add_mul_m, P.posPeriod_odd_ge_three i (by omega) hδ1_lt hδ1_odd])
        exact isPeriodVertex_not_both hp2 hp3 h23 hs1_p2 hs1_p3
  exact Nat.dvd_of_mod_eq_zero hmod0

private lemma sourceLang_special_blocks_disjoint {n : ℕ} {P : SourceSection3Params n} {Q : Type*}
    [Fintype Q] (I : Immersion P.sourceLang Q)
    (hp1 : 0 < P.p₁) (hp2 : 0 < P.p₂) (hp3 : 0 < P.p₃)
    (h12 : Fintype.card Q < Nat.lcm P.p₁ P.p₂)
    (h13 : Fintype.card Q < Nat.lcm P.p₁ P.p₃)
    (h23 : Fintype.card Q < Nat.lcm P.p₂ P.p₃)
    {i₁ i₂ : Fin n} {r₁ r₂ c₁ c₂ : ℕ} {s₁ s₂ : Q}
    (hs₁ : zeroPow I.graph (I.sub i₁).init (r₁ * P.m) = some s₁)
    (hs₂ : zeroPow I.graph (I.sub i₂).init (r₂ * P.m) = some s₂)
    (hc₁ : IsSimpleZeroCycle I.graph s₁ c₁) (hc₂ : IsSimpleZeroCycle I.graph s₂ c₂)
    {d₁ d₂ : ℕ} (hd₁ : d₁ < P.m) (hd₂ : d₂ < P.m)
    (heq : zeroPow I.graph s₁ d₁ = zeroPow I.graph s₂ d₂) :
    s₁ = s₂ ∧ d₁ = d₂ := by
  classical
  have hm_even : P.m % 2 = 0 := by unfold SourceSection3Params.m; rw [Nat.mul_assoc]; omega
  have hmc₁ : P.m ∣ c₁ := sourceLang_m_dvd_cycle I hp1 hp2 hp3 h12 h13 h23 i₁ hs₁ hc₁
  have hmc₂ : P.m ∣ c₂ := sourceLang_m_dvd_cycle I hp1 hp2 hp3 h12 h13 h23 i₂ hs₂ hc₂
  obtain ⟨v, hv₁⟩ := Option.isSome_iff_exists.1 (hc₁.toIsZeroCycle.zeroPow_isSome d₁)
  have hv₂ : zeroPow I.graph s₂ d₂ = some v := heq.symm.trans hv₁
  have hmem₁ : v ∈ zeroCycleFinset I.graph s₁ c₁ :=
    hc₁.toIsZeroCycle.mem_zeroCycleFinset_of_zeroReach ⟨d₁, hv₁⟩
  have hmem₂ : v ∈ zeroCycleFinset I.graph s₂ c₂ :=
    hc₂.toIsZeroCycle.mem_zeroCycleFinset_of_zeroReach ⟨d₂, hv₂⟩
  obtain ⟨hceq, _⟩ := hc₁.eq_of_inter hc₂ hmem₁ hmem₂
  subst hceq
  have hback : ∀ {a b : ℕ} {ia ib : Fin n} {ra rb : ℕ} {sa sb : Q},
      zeroPow I.graph (I.sub ia).init (ra * P.m) = some sa →
      zeroPow I.graph (I.sub ib).init (rb * P.m) = some sb →
      IsSimpleZeroCycle I.graph sa c₁ → IsSimpleZeroCycle I.graph sb c₁ →
      a < P.m → b < P.m → a ≤ b →
      zeroPow I.graph sa a = zeroPow I.graph sb b → a = b := by
    intro a b ia ib ra rb sa sb hsa hsb hca hcb ha hb hab hEq
    by_contra hne
    set δ := b - a
    have hδ_pos : 0 < δ := by omega
    have hδ_lt : δ < P.m := by omega
    have ha_le : a ≤ c₁ := le_trans (le_of_lt ha) (Nat.le_of_dvd hca.1 hmc₁)
    have hsb_δ : zeroPow I.graph sb δ = some sa := by
      have h1 : zeroPow I.graph sa (a + (c₁ - a)) = some sa := by
        rw [show a + (c₁ - a) = c₁ by omega, hca.2.1]
      rw [zeroPow_add, hEq, ← zeroPow_add] at h1
      have hsum : b + (c₁ - a) = 1 * c₁ + δ := by omega
      rw [hsum, hcb.toIsZeroCycle.zeroPow_add_mul δ 1] at h1
      exact h1
    have hsb_δ' : zeroPow I.graph (I.sub ib).init (rb * P.m + δ) = some sa := by
      rw [zeroPow_add_of_eq hsb, hsb_δ]
    have hsa_p1 : IsPeriodVertex I.graph P.p₁ sa :=
      sourceLang_isPeriodVertex I ia hsa
        (by rw [show ra * P.m = ra * P.m + 0 by omega, P.posPeriod_add_mul_m, P.posPeriod_zero])
    by_cases hδ1 : δ = 1
    · have hsa_p2 : IsPeriodVertex I.graph P.p₂ sa :=
        sourceLang_isPeriodVertex I ib hsb_δ' (by rw [P.posPeriod_add_mul_m, hδ1, P.posPeriod_one])
      exact isPeriodVertex_not_both hp1 hp2 h12 hsa_p1 hsa_p2
    · by_cases hodd : δ % 2 = 1
      · have hsa_p3 : IsPeriodVertex I.graph P.p₃ sa :=
          sourceLang_isPeriodVertex I ib hsb_δ'
            (by rw [P.posPeriod_add_mul_m, P.posPeriod_odd_ge_three ib (by omega) hδ_lt hodd])
        exact isPeriodVertex_not_both hp1 hp3 h13 hsa_p1 hsa_p3
      · have hδ1_lt : δ + 1 < P.m := by omega
        have hδ1_odd : (δ + 1) % 2 = 1 := by omega
        obtain ⟨u1, hu1⟩ := Option.isSome_iff_exists.1 (hca.toIsZeroCycle.zeroPow_isSome 1)
        have hu1_p2 : IsPeriodVertex I.graph P.p₂ u1 :=
          sourceLang_isPeriodVertex I ia (a := ra * P.m + 1)
            (by rw [zeroPow_add_of_eq hsa, hu1]) (by rw [P.posPeriod_add_mul_m, P.posPeriod_one])
        have hu1_p3 : IsPeriodVertex I.graph P.p₃ u1 :=
          sourceLang_isPeriodVertex I ib (a := rb * P.m + (δ + 1))
            (by rw [← Nat.add_assoc, zeroPow_add_of_eq hsb_δ', hu1])
            (by rw [P.posPeriod_add_mul_m, P.posPeriod_odd_ge_three ib (by omega) hδ1_lt hδ1_odd])
        exact isPeriodVertex_not_both hp2 hp3 h23 hu1_p2 hu1_p3
  have hd_eq : d₁ = d₂ := by
    rcases le_total d₁ d₂ with hle | hle
    · exact hback hs₁ hs₂ hc₁ hc₂ hd₁ hd₂ hle heq
    · exact (hback hs₂ hs₁ hc₂ hc₁ hd₂ hd₁ hle heq.symm).symm
  subst hd_eq
  refine ⟨?_, rfl⟩
  have hd1_le : d₁ ≤ c₁ := le_trans (le_of_lt hd₁) (Nat.le_of_dvd hc₁.1 hmc₁)
  have h1 : zeroPow I.graph s₁ (d₁ + (c₁ - d₁)) = some s₁ := by
    rw [show d₁ + (c₁ - d₁) = c₁ by omega, hc₁.2.1]
  have h2 : zeroPow I.graph s₂ (d₁ + (c₁ - d₁)) = some s₂ := by
    rw [show d₁ + (c₁ - d₁) = c₁ by omega, hc₂.2.1]
  rw [zeroPow_add, heq, ← zeroPow_add] at h1
  exact Option.some.inj (h1.symm.trans h2)

/-! ### Discrepancy 2: `lem:disjoint-cycles` item 2 fails when `E = ∅` (`main.tex:784-792`) -/

/-- Canonical pair bijection for `n = 2`: `(0, 1) ↦ 0`, `(1, 0) ↦ 1`. -/
@[expose]
public def pairEnc2 : { p : Fin 2 × Fin 2 // p.1 ≠ p.2 } ≃ Fin (2 * (2 - 1)) where
  toFun p := if p.val.1.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  invFun t := if t.val = 0 then ⟨(0, 1), by decide⟩ else ⟨(1, 0), by decide⟩
  left_inv p := by
    rcases p with ⟨⟨a, b⟩, hab⟩
    fin_cases a <;> fin_cases b <;> simp at hab ⊢
  right_inv t := by
    fin_cases t <;> rfl

/-- Edgeless 2-vertex instance with `m = 6`, `P = {17, 19, 23, 29, 31}`, `N = 137`. -/
@[expose]
public def edgelessParams2 : SourceSection3Params 2 where
  adj _ _ := false
  adj_symm _ _ := rfl
  adj_irrefl _ := rfl
  p₁ := 17
  p₂ := 19
  p₃ := 23
  q₁ := 29
  q₂ := 31
  pairEnc := pairEnc2

/-- Explicit immersion of size `94 = 6 + 17 + 19 + 23 + 29 < 137` for `edgelessParams2` (using
four counting cycles `{17, 19, 23, 29}` and no `q₂`-cycle). -/
public theorem edgeless2_exists_immersion_94 :
    Nonempty (Immersion edgelessParams2.sourceLang (Fin 94)) := by
  let periods : Fin 4 → ℕ := ![17, 19, 23, 29]
  have hper : ∀ t : Fin 4, 0 < periods t := by intro t; fin_cases t <;> decide
  let target : Fin 1 → Fin 6 → Option (Fin 4) := fun _ j =>
    if j.val = 0 then some 0
    else if j.val = 1 then some 1
    else if j.val = 3 ∨ j.val = 5 then some 2
    else some 3
  let G := dispatchCountingGraph (r := 1) (m := 6) (K := 4) (by omega) periods hper target
  have hI : Immersion edgelessParams2.sourceLang (DispatchCountingState 1 6 4 periods) := {
    graph := G
    sub := fun _ =>
      ⟨Sum.inl (0, ⟨0, by omega⟩),
       { q | ∃ t ∈ (Set.univ : Set (Fin 4)), q = Sum.inr ⟨t, ⟨0, hper t⟩⟩ }⟩
    accepts := fun i => by
      rw [dispatchCountingGraph_subDFA_language]
      ext w
      change (∃ a b t, target 0 ⟨a % 6, Nat.mod_lt a (by omega)⟩ = some t ∧ t ∈ Set.univ ∧
          periods t ∣ b ∧ w = List.replicate a false ++ true :: List.replicate b false) ↔
        ∃ a b p, edgelessParams2.posPeriod i a = some p ∧ p ∣ b ∧
          w = List.replicate a false ++ true :: List.replicate b false
      have hpos : ∀ a : ℕ, edgelessParams2.posPeriod i a =
          (target 0 ⟨a % 6, Nat.mod_lt a (by omega)⟩).map periods := by
        have hfin : ∀ j : Fin 6, edgelessParams2.posPeriod i j.val = (target 0 j).map periods := by
          intro j
          fin_cases i <;> fin_cases j <;> decide
        intro a
        rw [← edgelessParams2.posPeriod_mod i a]
        exact hfin ⟨a % 6, Nat.mod_lt a (by omega)⟩
      constructor
      · rintro ⟨a, b, t, htar, -, htb, rfl⟩
        exact ⟨a, b, periods t, by rw [hpos, htar]; rfl, htb, rfl⟩
      · rintro ⟨a, b, p, hp, hpb, rfl⟩
        rw [hpos] at hp
        cases htar : target 0 ⟨a % 6, Nat.mod_lt a (by omega)⟩ with
        | none => simp [htar] at hp
        | some t =>
          simp only [htar, Option.map_some, Option.some.injEq] at hp
          subst hp
          exact ⟨a, b, t, htar, trivial, hpb, rfl⟩
  }
  have hcard : Fintype.card (DispatchCountingState 1 6 4 periods) = 94 := by
    rw [card_dispatchCountingState]
    decide
  exact ⟨hI.reindex ((Fintype.equivFin _).trans (finCongr hcard))⟩

/-- **Disproof 2 (`main.tex:784-792`, Lemma `lem:disjoint-cycles` item 2)**: on the edgeless graph
`edgelessParams2` (`n = 2, E = ∅`, distinct primes `17, 19, 23, 29, 31 > 3n` not dividing `m = 6`),
a minimal immersion of size `≤ N = 137` exists, and EVERY minimal immersion has exact size `94` and
contains NO `q₂`-cycle (`q₂ = 31`). -/
public theorem literal_disjointCycles_no_q2_of_empty_edges :
    ([17, 19, 23, 29, 31] : List ℕ).Nodup ∧
    (∀ p ∈ ([17, 19, 23, 29, 31] : List ℕ), p.Prime ∧ 3 * 2 < p ∧ ¬ (p ∣ edgelessParams2.m)) ∧
    (∃ k ≤ edgelessParams2.N,
      ∃ I : Immersion edgelessParams2.sourceLang (Fin k),
        IsMinimalImmersion edgelessParams2.sourceLang I) ∧
    (∀ (k : ℕ) (I : Immersion edgelessParams2.sourceLang (Fin k)),
      IsMinimalImmersion edgelessParams2.sourceLang I →
        k = 94 ∧ ∀ s c, IsSimpleZeroCycle I.graph s c → ¬ (edgelessParams2.q₂ ∣ c)) := by
  have hprimes : ∀ p ∈ ([17, 19, 23, 29, 31] : List ℕ),
      p.Prime ∧ 3 * 2 < p ∧ ¬ (p ∣ edgelessParams2.m) := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by omega, by decide⟩
  obtain ⟨kmin, hkmin_le, Imin, hImin⟩ :=
    exists_minimal_immersion_of_exists ⟨94, le_rfl, edgeless2_exists_immersion_94⟩
  refine ⟨by decide, hprimes, ⟨kmin, le_trans hkmin_le (by decide), Imin, hImin⟩, ?_⟩
  intro k I hmin
  have hk94 : k ≤ 94 := by simpa using hmin 94 edgeless2_exists_immersion_94
  have h12 : Fintype.card (Fin k) < Nat.lcm 17 19 := by
    rw [Fintype.card_fin]; exact lt_of_le_of_lt hk94 (by decide)
  have h13 : Fintype.card (Fin k) < Nat.lcm 17 23 := by
    rw [Fintype.card_fin]; exact lt_of_le_of_lt hk94 (by decide)
  have h23 : Fintype.card (Fin k) < Nat.lcm 19 23 := by
    rw [Fintype.card_fin]; exact lt_of_le_of_lt hk94 (by decide)
  obtain ⟨r0, s0, c0, hs0, hcyc0⟩ := sourceLang_exists_special I 0
  have h6_dvd : 6 ∣ c0 :=
    sourceLang_m_dvd_cycle I (by decide) (by decide) (by decide) h12 h13 h23 0 hs0 hcyc0
  have hget_cyc : ∀ (d p : ℕ), edgelessParams2.posPeriod 0 d = some p → 0 < p →
      ∃ u c, IsSimpleZeroCycle I.graph u c ∧ p ∣ c := by
    intro d p hpd hp_pos
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hcyc0.toIsZeroCycle.zeroPow_isSome d)
    have hv' : zeroPow I.graph (I.sub 0).init (r0 * edgelessParams2.m + d) = some v := by
      rw [zeroPow_add_of_eq hs0, hv]
    have hpv : IsPeriodVertex I.graph p v :=
      sourceLang_isPeriodVertex I 0 hv' (by rw [edgelessParams2.posPeriod_add_mul_m, hpd])
    rcases hpv with ⟨t, F, ht, hlang⟩
    obtain ⟨_, u, c, _, hcyc, hdvd⟩ := rem_unary_general hp_pos hlang
    exact ⟨u, c, hcyc, hdvd⟩
  obtain ⟨u1, c1, hcyc1, h17⟩ := hget_cyc 0 17 (by decide) (by omega)
  obtain ⟨u2, c2, hcyc2, h19⟩ := hget_cyc 1 19 (by decide) (by omega)
  obtain ⟨u3, c3, hcyc3, h23'⟩ := hget_cyc 3 23 (by decide) (by omega)
  obtain ⟨u4, c4, hcyc4, h29⟩ := hget_cyc 2 29 (by decide) (by omega)
  have hdisj : ∀ {a b : ℕ} {sa sb : Fin k} {ca cb : ℕ},
      IsSimpleZeroCycle I.graph sa ca → IsSimpleZeroCycle I.graph sb cb →
      a ∣ ca → b ∣ cb → 94 < Nat.lcm a b →
      Disjoint (zeroCycleFinset I.graph sa ca) (zeroCycleFinset I.graph sb cb) := by
    intro a b sa sb ca cb hca hcb ha hb hlcm
    rw [Finset.disjoint_left]
    intro v hva hvb
    obtain ⟨rfl, _⟩ := hca.eq_of_inter hcb hva hvb
    have hd : Nat.lcm a b ∣ ca := Nat.lcm_dvd ha hb
    have hle1 : Nat.lcm a b ≤ ca := Nat.le_of_dvd hca.1 hd
    have hle2 : ca ≤ k := by simpa using hca.le_card
    omega
  let S0 := zeroCycleFinset I.graph s0 c0
  let S1 := zeroCycleFinset I.graph u1 c1
  let S2 := zeroCycleFinset I.graph u2 c2
  let S3 := zeroCycleFinset I.graph u3 c3
  let S4 := zeroCycleFinset I.graph u4 c4
  have hd01 : Disjoint S0 S1 := hdisj hcyc0 hcyc1 h6_dvd h17 (by decide)
  have hd02 : Disjoint S0 S2 := hdisj hcyc0 hcyc2 h6_dvd h19 (by decide)
  have hd03 : Disjoint S0 S3 := hdisj hcyc0 hcyc3 h6_dvd h23' (by decide)
  have hd04 : Disjoint S0 S4 := hdisj hcyc0 hcyc4 h6_dvd h29 (by decide)
  have hd12 : Disjoint S1 S2 := hdisj hcyc1 hcyc2 h17 h19 (by decide)
  have hd13 : Disjoint S1 S3 := hdisj hcyc1 hcyc3 h17 h23' (by decide)
  have hd14 : Disjoint S1 S4 := hdisj hcyc1 hcyc4 h17 h29 (by decide)
  have hd23 : Disjoint S2 S3 := hdisj hcyc2 hcyc3 h19 h23' (by decide)
  have hd24 : Disjoint S2 S4 := hdisj hcyc2 hcyc4 h19 h29 (by decide)
  have hd34 : Disjoint S3 S4 := hdisj hcyc3 hcyc4 h23' h29 (by decide)
  let U : Finset (Fin k) := S0 ∪ (S1 ∪ (S2 ∪ (S3 ∪ S4)))
  have hUcard : U.card = c0 + c1 + c2 + c3 + c4 := by
    have hd0 : Disjoint S0 (S1 ∪ (S2 ∪ (S3 ∪ S4))) := by simp [hd01, hd02, hd03, hd04]
    have hd1 : Disjoint S1 (S2 ∪ (S3 ∪ S4)) := by simp [hd12, hd13, hd14]
    have hd2 : Disjoint S2 (S3 ∪ S4) := by simp [hd23, hd24]
    rw [Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hd1,
      Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd34,
      hcyc0.card_zeroCycleFinset, hcyc1.card_zeroCycleFinset, hcyc2.card_zeroCycleFinset,
      hcyc3.card_zeroCycleFinset, hcyc4.card_zeroCycleFinset]
    omega
  have hc0_ge : 6 ≤ c0 := Nat.le_of_dvd hcyc0.1 h6_dvd
  have hc1_ge : 17 ≤ c1 := Nat.le_of_dvd hcyc1.1 h17
  have hc2_ge : 19 ≤ c2 := Nat.le_of_dvd hcyc2.1 h19
  have hc3_ge : 23 ≤ c3 := Nat.le_of_dvd hcyc3.1 h23'
  have hc4_ge : 29 ≤ c4 := Nat.le_of_dvd hcyc4.1 h29
  have hUle : U.card ≤ k := by simpa using Finset.card_le_univ U
  have hk_eq : k = 94 := by omega
  have hc0_eq : c0 = 6 := by omega
  have hc1_eq : c1 = 17 := by omega
  have hc2_eq : c2 = 19 := by omega
  have hc3_eq : c3 = 23 := by omega
  have hc4_eq : c4 = 29 := by omega
  refine ⟨hk_eq, ?_⟩
  intro s c hcyc h31
  have hUuniv : U = Finset.univ := Finset.eq_univ_of_card U (by simp; omega)
  have hs_mem : s ∈ U := by rw [hUuniv]; exact Finset.mem_univ s
  have hs_self : s ∈ zeroCycleFinset I.graph s c :=
    mem_zeroCycleFinset_iff.2 ⟨0, hcyc.1, rfl⟩
  simp only [U, Finset.mem_union] at hs_mem
  rcases hs_mem with h | h | h | h | h
  · obtain ⟨rfl, _⟩ := hcyc.eq_of_inter hcyc0 hs_self h
    rw [hc0_eq] at h31; exact absurd h31 (by decide)
  · obtain ⟨rfl, _⟩ := hcyc.eq_of_inter hcyc1 hs_self h
    rw [hc1_eq] at h31; exact absurd h31 (by decide)
  · obtain ⟨rfl, _⟩ := hcyc.eq_of_inter hcyc2 hs_self h
    rw [hc2_eq] at h31; exact absurd h31 (by decide)
  · obtain ⟨rfl, _⟩ := hcyc.eq_of_inter hcyc3 hs_self h
    rw [hc3_eq] at h31; exact absurd h31 (by decide)
  · obtain ⟨rfl, _⟩ := hcyc.eq_of_inter hcyc4 hs_self h
    rw [hc4_eq] at h31; exact absurd h31 (by decide)

/-! ### Discrepancy 3: Refutation of literal Lemma `lem:red` (`main.tex:538-575`, `816-819`) -/

/-- The 10-vertex 3-colorable counterexample graph `G₁₀ = (Fin 10, {{0, 1}})` with `m = 182`,
`P = {31, 37, 41, 43, 47}`, and `N = 745`, parameterized by ANY pair bijection `pairEnc`. -/
@[expose]
public def counterexampleParams10
    (pairEnc : { p : Fin 10 × Fin 10 // p.1 ≠ p.2 } ≃ Fin (10 * (10 - 1))) :
    SourceSection3Params 10 where
  adj u v :=
    (decide (u.val = 0) && decide (v.val = 1)) || (decide (u.val = 1) && decide (v.val = 0))
  adj_symm u v := by
    cases h0 : decide (u.val = 0) <;> cases h1 : decide (u.val = 1) <;>
    cases g0 : decide (v.val = 0) <;> cases g1 : decide (v.val = 1) <;> rfl
  adj_irrefl u := by
    by_cases h0 : u.val = 0
    · simp [h0]
    · by_cases h1 : u.val = 1
      · simp [h1]
      · simp [h0, h1]
  p₁ := 31
  p₂ := 37
  p₃ := 41
  q₁ := 43
  q₂ := 47
  pairEnc := pairEnc

/-- `counterexampleParams10 pairEnc` satisfies all standing hypotheses of Section 3
(`main.tex:504-517`): five distinct primes in `(3n, 5n]` not dividing `m = 182`, `6n² < N < 9n²`,
`E ≠ ∅`, and 3-colorability. -/
public theorem counterexampleParams10_standingHyps
    (pairEnc : { p : Fin 10 × Fin 10 // p.1 ≠ p.2 } ≃ Fin (10 * (10 - 1))) :
    (counterexampleParams10 pairEnc).StandingHyps 5 ∧
    (counterexampleParams10 pairEnc).IsThreeColorable ∧
    (∃ u v : Fin 10, (counterexampleParams10 pairEnc).adj u v = true) := by
  dsimp only [SourceSection3Params.StandingHyps, SourceSection3Params.N,
    SourceSection3Params.m, counterexampleParams10]
  refine ⟨⟨by decide, ?_, by decide, by decide⟩, ?_, ⟨0, 1, by decide⟩⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by omega, by omega, by decide⟩
  · refine ⟨fun u => if u.val = 0 then 0 else 1, ?_⟩
    intro u v huv
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at huv
    rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · simp [hu, hv]
    · simp [hu, hv]

/-- Counting lower bound for a fiber `A` of vertices sharing the special vertex `u₀` in an immersion
of `counterexampleParams10 pairEnc`: the `C(|A|, 2) + |A|` pair/singleton signatures force
pairwise disjoint `q₁`-cycles (`q₁ = 43`), all disjoint from `V₁`. -/
private lemma counterexample10_sigs_card_bound
    (pairEnc : { p : Fin 10 × Fin 10 // p.1 ≠ p.2 } ≃ Fin (10 * (10 - 1)))
    {k : ℕ} (I : Immersion (counterexampleParams10 pairEnc).sourceLang (Fin k))
    (r : Fin 10 → ℕ) (s : Fin 10 → Fin k) (c : Fin 10 → ℕ)
    (hs : ∀ i, zeroPow I.graph (I.sub i).init
      (r i * (counterexampleParams10 pairEnc).m) = some (s i))
    (hcyc : ∀ i, IsSimpleZeroCycle I.graph (s i) (c i))
    (V₁ : Finset (Fin k))
    (hdisj_V₁ : ∀ {u' : Fin k} {c' p : ℕ},
      IsSimpleZeroCycle I.graph u' c' → p ∣ c' →
      745 < Nat.lcm (counterexampleParams10 pairEnc).m p →
      Disjoint V₁ (zeroCycleFinset I.graph u' c'))
    (u₀ : Fin k) (A : Finset (Fin 10)) (hA_sub : ∀ i ∈ A, s i = u₀)
    (c_out : Fin 10) (hc_out : c_out ∉ A)
    (hA_indep : ∀ a ∈ A, ∀ b ∈ A, (counterexampleParams10 pairEnc).adj a b = false) :
    V₁.card + (A.card.choose 2 + A.card) * 43 ≤ k := by
  classical
  let P := counterexampleParams10 pairEnc
  have hq1_eq : P.q₁ = 43 := rfl
  have hm_eq : P.m = 182 := rfl
  have hq1_pos : 0 < P.q₁ := by omega
  have hlcm_mq1 : 745 < Nat.lcm P.m P.q₁ := by rw [hm_eq, hq1_eq]; decide
  let Sigs : Finset (Finset (Fin 10)) := A.powersetCard 2 ∪ A.image fun a => ({a} : Finset (Fin 10))
  have hSigs_card : Sigs.card = A.card.choose 2 + A.card := by
    have hdisj : Disjoint (A.powersetCard 2) (A.image fun a => ({a} : Finset (Fin 10))) := by
      rw [Finset.disjoint_left]
      intro T hT1 hT2
      rw [Finset.mem_powersetCard] at hT1
      rw [Finset.mem_image] at hT2
      rcases hT2 with ⟨a, -, rfl⟩
      simp at hT1
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_powersetCard,
      Finset.card_image_of_injective _ Finset.singleton_injective]
  have hcyc_of_sig : ∀ T ∈ Sigs, ∃ u_T c_T,
      IsSimpleZeroCycle I.graph u_T c_T ∧ P.q₁ ∣ c_T ∧
      (∀ i ∈ A, i ∈ T ↔ ∃ f ∈ zeroCycleFinset I.graph u_T c_T, f ∈ (I.sub i).accept) := by
    intro T hT
    simp only [Sigs, Finset.mem_union, Finset.mem_powersetCard, Finset.mem_image] at hT
    rcases hT with ⟨hTsub, hTcard⟩ | ⟨a, haA, rfl⟩
    · rw [Finset.card_eq_two] at hTcard
      rcases hTcard with ⟨a, b, hab, rfl⟩
      have haA : a ∈ A := hTsub (by simp)
      have hbA : b ∈ A := hTsub (by simp)
      have hsa : s a = u₀ := hA_sub a haA
      let pos := P.pairPos hab
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((hcyc a).toIsZeroCycle.zeroPow_isSome pos)
      have hvu : zeroPow I.graph u₀ pos = some v := hsa ▸ hv
      have hza : zeroPow I.graph (I.sub a).init (r a * P.m + pos) = some v := by
        rw [zeroPow_add_of_eq (hs a), hsa, hvu]
      have hp_a : P.posPeriod a (r a * P.m + pos) = some P.q₁ := by
        rw [P.posPeriod_add_mul_m, P.posPeriod_pairPos a hab]; simp
      have hpv_a : IsPeriodVertex I.graph P.q₁ v := sourceLang_isPeriodVertex I a hza hp_a
      rcases hpv_a with ⟨t, F, ht, hlang⟩
      obtain ⟨rt, u_T, c_T, hrt, hcyc_T, hq1_dvd⟩ := rem_unary_general hq1_pos hlang
      refine ⟨u_T, c_T, hcyc_T, hq1_dvd, ?_⟩
      intro i hiA
      have hsi : s i = u₀ := hA_sub i hiA
      have hzi : zeroPow I.graph (I.sub i).init (r i * P.m + pos) = some v := by
        rw [zeroPow_add_of_eq (hs i), hsi, hvu]
      by_cases hia : i = a
      · subst hia
        simp only [Finset.mem_insert, Finset.mem_singleton, true_or, true_iff]
        exact (sourceLang_cycle_accept_of_some I i hq1_pos hza hp_a ht ⟨rt, hrt⟩ hcyc_T).2
      · by_cases hib : i = b
        · subst hib
          simp only [Finset.mem_insert, Finset.mem_singleton, or_true, true_iff]
          have hp_b : P.posPeriod i (r i * P.m + pos) = some P.q₁ := by
            rw [P.posPeriod_add_mul_m, P.posPeriod_pairPos i hab]
            have hfalse : P.adj i a = false := hA_indep i hbA a haA
            simp [hfalse]
          exact (sourceLang_cycle_accept_of_some I i hq1_pos hzi hp_b ht ⟨rt, hrt⟩ hcyc_T).2
        · simp only [Finset.mem_insert, Finset.mem_singleton, hia, hib, or_self, false_iff,
            not_exists, not_and]
          have hp_none : P.posPeriod i (r i * P.m + pos) = none := by
            rw [P.posPeriod_add_mul_m, P.posPeriod_pairPos i hab]
            simp [Ne.symm hia, Ne.symm hib]
          exact sourceLang_cycle_disjoint_accept_of_none I i hzi hp_none ht ⟨rt, hrt⟩ hcyc_T
    · have hac : a ≠ c_out := fun h => hc_out (h ▸ haA)
      have hsa : s a = u₀ := hA_sub a haA
      let pos := P.pairPos hac
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((hcyc a).toIsZeroCycle.zeroPow_isSome pos)
      have hvu : zeroPow I.graph u₀ pos = some v := hsa ▸ hv
      have hza : zeroPow I.graph (I.sub a).init (r a * P.m + pos) = some v := by
        rw [zeroPow_add_of_eq (hs a), hsa, hvu]
      have hp_a : P.posPeriod a (r a * P.m + pos) = some P.q₁ := by
        rw [P.posPeriod_add_mul_m, P.posPeriod_pairPos a hac]; simp
      have hpv_a : IsPeriodVertex I.graph P.q₁ v := sourceLang_isPeriodVertex I a hza hp_a
      rcases hpv_a with ⟨t, F, ht, hlang⟩
      obtain ⟨rt, u_T, c_T, hrt, hcyc_T, hq1_dvd⟩ := rem_unary_general hq1_pos hlang
      refine ⟨u_T, c_T, hcyc_T, hq1_dvd, ?_⟩
      intro i hiA
      have hsi : s i = u₀ := hA_sub i hiA
      have hzi : zeroPow I.graph (I.sub i).init (r i * P.m + pos) = some v := by
        rw [zeroPow_add_of_eq (hs i), hsi, hvu]
      by_cases hia : i = a
      · subst hia
        simp only [Finset.mem_singleton, true_iff]
        exact (sourceLang_cycle_accept_of_some I i hq1_pos hza hp_a ht ⟨rt, hrt⟩ hcyc_T).2
      · have hic : i ≠ c_out := fun h => hc_out (h ▸ hiA)
        simp only [Finset.mem_singleton, hia, false_iff, not_exists, not_and]
        have hp_none : P.posPeriod i (r i * P.m + pos) = none := by
          rw [P.posPeriod_add_mul_m, P.posPeriod_pairPos i hac]
          simp [Ne.symm hia, Ne.symm hic]
        exact sourceLang_cycle_disjoint_accept_of_none I i hzi hp_none ht ⟨rt, hrt⟩ hcyc_T
  let cycSet : Finset (Fin 10) → Finset (Fin k) := fun T =>
    if hT : T ∈ Sigs then
      zeroCycleFinset I.graph (Classical.choose (hcyc_of_sig T hT))
        (Classical.choose (Classical.choose_spec (hcyc_of_sig T hT)))
    else ∅
  have hcycSet_card : ∀ T ∈ Sigs, 43 ≤ (cycSet T).card := by
    intro T hT
    simp only [cycSet, hT, ↓reduceDIte]
    have hsp := Classical.choose_spec (Classical.choose_spec (hcyc_of_sig T hT))
    rw [hsp.1.card_zeroCycleFinset]
    exact hq1_eq ▸ Nat.le_of_dvd hsp.1.1 hsp.2.1
  have hcycSet_disj_V₁ : ∀ T ∈ Sigs, Disjoint V₁ (cycSet T) := by
    intro T hT
    simp only [cycSet, hT, ↓reduceDIte]
    have hsp := Classical.choose_spec (Classical.choose_spec (hcyc_of_sig T hT))
    exact hdisj_V₁ hsp.1 hsp.2.1 hlcm_mq1
  have hcycSet_disj : Set.PairwiseDisjoint (Sigs : Set (Finset (Fin 10))) cycSet := by
    intro T₁ hT₁ T₂ hT₂ hne
    have hT₁' : T₁ ∈ Sigs := hT₁
    have hT₂' : T₂ ∈ Sigs := hT₂
    dsimp only [Function.onFun, cycSet]
    simp only [hT₁', hT₂', ↓reduceDIte]
    have hsp₁ := Classical.choose_spec (Classical.choose_spec (hcyc_of_sig T₁ hT₁'))
    have hsp₂ := Classical.choose_spec (Classical.choose_spec (hcyc_of_sig T₂ hT₂'))
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨_, hset_eq⟩ := hsp₁.1.eq_of_inter hsp₂.1 hv₁ hv₂
    apply hne
    ext i
    have hT₁sub : T₁ ⊆ A := by
      simp only [Sigs, Finset.mem_union, Finset.mem_powersetCard, Finset.mem_image] at hT₁'
      rcases hT₁' with ⟨hsub, -⟩ | ⟨a, ha, rfl⟩
      · exact hsub
      · exact Finset.singleton_subset_iff.2 ha
    have hT₂sub : T₂ ⊆ A := by
      simp only [Sigs, Finset.mem_union, Finset.mem_powersetCard, Finset.mem_image] at hT₂'
      rcases hT₂' with ⟨hsub, -⟩ | ⟨a, ha, rfl⟩
      · exact hsub
      · exact Finset.singleton_subset_iff.2 ha
    by_cases hiA : i ∈ A
    · rw [hsp₁.2.2 i hiA, hsp₂.2.2 i hiA, hset_eq]
    · exact ⟨fun h => (hiA (hT₁sub h)).elim, fun h => (hiA (hT₂sub h)).elim⟩
  let V₂_q1 : Finset (Fin k) := Sigs.biUnion cycSet
  have hV₂_card : (A.card.choose 2 + A.card) * 43 ≤ V₂_q1.card := by
    rw [← hSigs_card, Finset.card_biUnion hcycSet_disj]
    calc Sigs.card * 43 = ∑ _T ∈ Sigs, 43 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ T ∈ Sigs, (cycSet T).card := Finset.sum_le_sum hcycSet_card
  have hV₁_V₂_disj : Disjoint V₁ V₂_q1 := by
    rw [Finset.disjoint_biUnion_right]
    exact hcycSet_disj_V₁
  have htot : V₁.card + V₂_q1.card ≤ k := by
    rw [← Finset.card_union_of_disjoint hV₁_V₂_disj]
    simpa using Finset.card_le_univ (V₁ ∪ V₂_q1)
  omega

/-- Build the disjoint union `V₁` of the `m`-blocks of all distinct special vertices
`S_spec = Finset.univ.image s` for any `SourceSection3Params n` instance, together with its exact
cardinality `S_spec.card * P.m` and disjointness from any simple `0`-cycle of period `p` whose
`lcm P.m p` exceeds the state count. -/
private lemma sourceLang_exists_blocks {n : ℕ} {P : SourceSection3Params n} {Q : Type*}
    [Fintype Q] [DecidableEq Q] (I : Immersion P.sourceLang Q)
    (r : Fin n → ℕ) (s : Fin n → Q) (c : Fin n → ℕ)
    (hs : ∀ i, zeroPow I.graph (I.sub i).init (r i * P.m) = some (s i))
    (hcyc : ∀ i, IsSimpleZeroCycle I.graph (s i) (c i))
    (hmc : ∀ i, P.m ∣ c i)
    (hp1_pos : 0 < P.p₁) (hp2_pos : 0 < P.p₂) (hp3_pos : 0 < P.p₃)
    (h12 : Fintype.card Q < Nat.lcm P.p₁ P.p₂)
    (h13 : Fintype.card Q < Nat.lcm P.p₁ P.p₃)
    (h23 : Fintype.card Q < Nat.lcm P.p₂ P.p₃) :
    ∃ V₁ : Finset Q,
      V₁.card = (Finset.univ.image s).card * P.m ∧
      ∀ {u' : Q} {c' p : ℕ},
        IsSimpleZeroCycle I.graph u' c' → p ∣ c' →
        Fintype.card Q < Nat.lcm P.m p →
        Disjoint V₁ (zeroCycleFinset I.graph u' c') := by
  classical
  let blockOf : (i : Fin n) → Finset Q := fun i =>
    (Finset.range P.m).image fun d =>
      (zeroPow I.graph (s i) d).get ((hcyc i).toIsZeroCycle.zeroPow_isSome d)
  have hblock_card : ∀ i : Fin n, (blockOf i).card = P.m := by
    intro i
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range P.m
    · intro d₁ hd₁ d₂ hd₂ heq
      simp only [Finset.mem_coe, Finset.mem_range] at hd₁ hd₂
      dsimp only at heq
      have hzp : zeroPow I.graph (s i) d₁ = zeroPow I.graph (s i) d₂ := by
        have h1 := Option.some_get ((hcyc i).toIsZeroCycle.zeroPow_isSome d₁)
        have h2 := Option.some_get ((hcyc i).toIsZeroCycle.zeroPow_isSome d₂)
        rw [← h1, ← h2, heq]
      exact (sourceLang_special_blocks_disjoint I hp1_pos hp2_pos hp3_pos
        h12 h13 h23 (hs i) (hs i) (hcyc i) (hcyc i) hd₁ hd₂ hzp).2
  have hblock_disj : ∀ i j : Fin n, s i ≠ s j → Disjoint (blockOf i) (blockOf j) := by
    intro i j hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [blockOf, Finset.mem_image, Finset.mem_range] at hv₁ hv₂
    rcases hv₁ with ⟨d₁, hd₁, h1⟩
    rcases hv₂ with ⟨d₂, hd₂, h2⟩
    have hzp : zeroPow I.graph (s i) d₁ = zeroPow I.graph (s j) d₂ := by
      have g1 := Option.some_get ((hcyc i).toIsZeroCycle.zeroPow_isSome d₁)
      have g2 := Option.some_get ((hcyc j).toIsZeroCycle.zeroPow_isSome d₂)
      rw [← g1, ← g2, h1, h2]
    exact hne (sourceLang_special_blocks_disjoint I hp1_pos hp2_pos hp3_pos
      h12 h13 h23 (hs i) (hs j) (hcyc i) (hcyc j) hd₁ hd₂ hzp).1
  have hblock_sub : ∀ i : Fin n, blockOf i ⊆ zeroCycleFinset I.graph (s i) (c i) := by
    intro i v hv
    simp only [blockOf, Finset.mem_image, Finset.mem_range] at hv
    rcases hv with ⟨d, _, rfl⟩
    exact (hcyc i).toIsZeroCycle.mem_zeroCycleFinset_of_zeroReach
      ⟨d, (Option.some_get _).symm⟩
  let S_spec : Finset Q := Finset.univ.image s
  have hrep : ∀ u ∈ S_spec, ∃ i : Fin n, s i = u := by
    intro u hu; simpa [S_spec] using hu
  let blockU : Q → Finset Q := fun u =>
    if hu : u ∈ S_spec then blockOf (Classical.choose (hrep u hu)) else ∅
  have hblockU_eq : ∀ {u : Q} (hu : u ∈ S_spec) (i : Fin n), s i = u →
      blockU u = blockOf i := by
    intro u hu i hsi
    simp only [blockU, hu, ↓reduceDIte]
    have hj : s (Classical.choose (hrep u hu)) = u := Classical.choose_spec (hrep u hu)
    have hs_eq : s (Classical.choose (hrep u hu)) = s i := hj.trans hsi.symm
    ext v
    simp only [blockOf, Finset.mem_image, Finset.mem_range]
    constructor <;> rintro ⟨d, hd, rfl⟩ <;> refine ⟨d, hd, ?_⟩ <;>
      apply Option.some.inj <;> rw [Option.some_get, Option.some_get, hs_eq]
  refine ⟨S_spec.biUnion blockU, ?_, ?_⟩
  · rw [Finset.card_biUnion]
    · have hsum : ∀ u ∈ S_spec, (blockU u).card = P.m := by
        intro u hu
        obtain ⟨i, hi⟩ := hrep u hu
        rw [hblockU_eq hu i hi, hblock_card i]
      rw [Finset.sum_congr rfl hsum, Finset.sum_const, smul_eq_mul]
    · intro u₁ hu₁ u₂ hu₂ hne
      dsimp only [Function.onFun]
      obtain ⟨i₁, hi₁⟩ := hrep u₁ hu₁
      obtain ⟨i₂, hi₂⟩ := hrep u₂ hu₂
      rw [hblockU_eq hu₁ i₁ hi₁, hblockU_eq hu₂ i₂ hi₂]
      exact hblock_disj i₁ i₂ (by rw [hi₁, hi₂]; exact hne)
  · intro u' c' p hcyc' hp hlcm
    rw [Finset.disjoint_left]
    intro v hv₁ hv'
    simp only [Finset.mem_biUnion] at hv₁
    rcases hv₁ with ⟨u, hu, hvu⟩
    obtain ⟨i, hi⟩ := hrep u hu
    rw [hblockU_eq hu i hi] at hvu
    have hv_ci : v ∈ zeroCycleFinset I.graph (s i) (c i) := hblock_sub i hvu
    obtain ⟨hceq, _⟩ := (hcyc i).eq_of_inter hcyc' hv_ci hv'
    have hd : Nat.lcm P.m p ∣ c i := Nat.lcm_dvd (hmc i) (hceq ▸ hp)
    have hle1 : Nat.lcm P.m p ≤ c i := Nat.le_of_dvd (hcyc i).1 hd
    have hle2 : c i ≤ Fintype.card Q := (hcyc i).le_card
    omega

/-- **Disproof 3 (`main.tex:538-575`, `816-819`, literal Lemma `lem:red`)**: for ANY pair bijection
`pairEnc`, the literal Section 3 language family for `G₁₀ = (Fin 10, {{0, 1}})` (3-colorable)
admits NO immersion of size `≤ N = 745`, refuting the forward direction of literal Lemma `lem:red`
under all standing hypotheses. -/
public theorem literal_lem_red_counterexample
    (pairEnc : { p : Fin 10 × Fin 10 // p.1 ≠ p.2 } ≃ Fin (10 * (10 - 1)))
    {k : ℕ} (hk : k ≤ (counterexampleParams10 pairEnc).N) :
    IsEmpty (Immersion (counterexampleParams10 pairEnc).sourceLang (Fin k)) := by
  classical
  let P := counterexampleParams10 pairEnc
  have hp1_eq : P.p₁ = 31 := rfl
  have hp2_eq : P.p₂ = 37 := rfl
  have hp3_eq : P.p₃ = 41 := rfl
  have hq1_eq : P.q₁ = 43 := rfl
  have hq2_eq : P.q₂ = 47 := rfl
  have hN_eq : P.N = 745 := rfl
  have hm_eq : P.m = 182 := rfl
  have hp1_pos : 0 < P.p₁ := by omega
  have hp2_pos : 0 < P.p₂ := by omega
  have hp3_pos : 0 < P.p₃ := by omega
  have hq1_pos : 0 < P.q₁ := by omega
  have hq2_pos : 0 < P.q₂ := by omega
  have hk745 : k ≤ 745 := hN_eq ▸ hk
  refine ⟨fun I => ?_⟩
  have h12 : Fintype.card (Fin k) < Nat.lcm P.p₁ P.p₂ := by
    rw [Fintype.card_fin, hp1_eq, hp2_eq]
    exact lt_of_le_of_lt hk745 (by decide)
  have h13 : Fintype.card (Fin k) < Nat.lcm P.p₁ P.p₃ := by
    rw [Fintype.card_fin, hp1_eq, hp3_eq]
    exact lt_of_le_of_lt hk745 (by decide)
  have h23 : Fintype.card (Fin k) < Nat.lcm P.p₂ P.p₃ := by
    rw [Fintype.card_fin, hp2_eq, hp3_eq]
    exact lt_of_le_of_lt hk745 (by decide)
  have hq12 : Fintype.card (Fin k) < Nat.lcm P.q₁ P.q₂ := by
    rw [Fintype.card_fin, hq1_eq, hq2_eq]
    exact lt_of_le_of_lt hk745 (by decide)
  have hlcm_mp1 : 745 < Nat.lcm P.m P.p₁ := by rw [hm_eq, hp1_eq]; decide
  -- Pick a special vertex `s i` on a simple `0`-cycle of length `c i` for every `i : Fin 10`.
  have hspec : ∀ i : Fin 10, ∃ r s c,
      zeroPow I.graph (I.sub i).init (r * P.m) = some s ∧ IsSimpleZeroCycle I.graph s c :=
    fun i => sourceLang_exists_special I i
  choose r s c hs hcyc using hspec
  have hmc : ∀ i : Fin 10, P.m ∣ c i := fun i =>
    sourceLang_m_dvd_cycle I hp1_pos hp2_pos hp3_pos h12 h13 h23 i (hs i) (hcyc i)
  let S_spec : Finset (Fin k) := Finset.univ.image s
  obtain ⟨V₁, hV₁_card_raw, hdisj_V₁_raw⟩ :=
    sourceLang_exists_blocks I r s c hs hcyc hmc hp1_pos hp2_pos hp3_pos h12 h13 h23
  have hV₁_card : V₁.card = S_spec.card * P.m := hV₁_card_raw
  have hdisj_V₁ : ∀ {u' : Fin k} {c' p : ℕ},
      IsSimpleZeroCycle I.graph u' c' → p ∣ c' → 745 < Nat.lcm P.m p →
      Disjoint V₁ (zeroCycleFinset I.graph u' c') :=
    fun hcyc' hp hlcm =>
      hdisj_V₁_raw hcyc' hp (by rw [Fintype.card_fin]; exact lt_of_le_of_lt hk745 hlcm)
  -- Step 1: `S_spec.card ≤ 3` (else `V₁` plus a `p₁`-cycle exceeds `745`).
  have hS_le_three : S_spec.card ≤ 3 := by
    by_contra hgt
    have hge4 : 4 ≤ S_spec.card := by omega
    have hpv0 : IsPeriodVertex I.graph P.p₁ (s 0) :=
      sourceLang_isPeriodVertex I 0 (hs 0)
        (by rw [show r 0 * P.m = r 0 * P.m + 0 by omega, P.posPeriod_add_mul_m, P.posPeriod_zero])
    rcases hpv0 with ⟨t, F, ht, hlang⟩
    obtain ⟨_, u₁, c₁, _, hcyc₁, hp1_dvd⟩ := rem_unary_general hp1_pos hlang
    have hd := hdisj_V₁ hcyc₁ hp1_dvd hlcm_mp1
    have hcard_le : (V₁ ∪ zeroCycleFinset I.graph u₁ c₁).card ≤ k := by
      simpa using Finset.card_le_univ (V₁ ∪ zeroCycleFinset I.graph u₁ c₁)
    rw [Finset.card_union_of_disjoint hd, hV₁_card, hm_eq, hcyc₁.card_zeroCycleFinset] at hcard_le
    have hc1_ge : 31 ≤ c₁ := hp1_eq ▸ Nat.le_of_dvd hcyc₁.1 hp1_dvd
    omega
  -- Step 2: `s 0 ≠ s 1` (since `{0, 1} ∈ E`, vertex `⟨0, 1⟩` cannot be both `q₁`- and `q₂`-vertex).
  have hs0_ne_s1 : s 0 ≠ s 1 := by
    intro heq
    have h01 : (0 : Fin 10) ≠ 1 := by decide
    let pos := P.pairPos h01
    obtain ⟨v, hv0⟩ := Option.isSome_iff_exists.1 ((hcyc 0).toIsZeroCycle.zeroPow_isSome pos)
    have hv1 : zeroPow I.graph (s 1) pos = some v := heq ▸ hv0
    have hpv_q1 : IsPeriodVertex I.graph P.q₁ v := by
      refine sourceLang_isPeriodVertex I 0 (a := r 0 * P.m + pos)
        (by rw [zeroPow_add_of_eq (hs 0), hv0]) ?_
      rw [P.posPeriod_add_mul_m, P.posPeriod_pairPos 0 h01]
      simp
    have hpv_q2 : IsPeriodVertex I.graph P.q₂ v := by
      refine sourceLang_isPeriodVertex I 1 (a := r 1 * P.m + pos)
        (by rw [zeroPow_add_of_eq (hs 1), hv1]) ?_
      rw [P.posPeriod_add_mul_m, P.posPeriod_pairPos 1 h01]
      simp [P, counterexampleParams10]
    exact isPeriodVertex_not_both hq1_pos hq2_pos hq12 hpv_q1 hpv_q2
  have hS_ge_two : 2 ≤ S_spec.card := by
    have hsub : ({s 0, s 1} : Finset (Fin k)) ⊆ S_spec := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_image_of_mem s (Finset.mem_univ _)
    have hc2 : ({s 0, s 1} : Finset (Fin k)).card = 2 := Finset.card_pair hs0_ne_s1
    exact hc2 ▸ Finset.card_le_card hsub
  -- Step 3: Pigeonhole on the fibers `part u = { i : Fin 10 | s i = u }`.
  let part : Fin k → Finset (Fin 10) := fun u => Finset.univ.filter fun i => s i = u
  have hpart_lt10 : ∀ u ∈ S_spec, (part u).card < 10 := by
    intro u _
    have hnot : ¬ (0 ∈ part u ∧ 1 ∈ part u) := by
      rintro ⟨h0, h1⟩
      simp only [part, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
      exact hs0_ne_s1 (h0.trans h1.symm)
    by_contra hge
    have heq : part u = Finset.univ := Finset.eq_univ_of_card (part u) (by
      have := Finset.card_le_univ (part u); simp at this ⊢; omega)
    exact hnot ⟨by simp [heq], by simp [heq]⟩
  have hsum_parts : ∑ u ∈ S_spec, (part u).card = 10 := by
    have h := Finset.card_eq_sum_card_fiberwise (f := s) (s := (Finset.univ : Finset (Fin 10)))
      (t := S_spec) (fun i _ => Finset.mem_image_of_mem s (Finset.mem_univ i))
    simpa [part] using h.symm
  have hex_big : ∃ u₀ ∈ S_spec,
      (S_spec.card = 2 → 5 ≤ (part u₀).card) ∧ (S_spec.card = 3 → 4 ≤ (part u₀).card) := by
    by_contra hno
    push Not at hno
    have hlt_bound : ∀ u ∈ S_spec, (part u).card ≤ if S_spec.card = 2 then 4 else 3 := by
      intro u hu
      have h := hno u hu
      split_ifs with h2
      · by_contra hgt; have := h (fun _ => by omega); omega
      · by_contra hgt; have := h (fun h2' => (h2 h2').elim); omega
    have hsum_le := Finset.sum_le_sum hlt_bound
    rw [Finset.sum_const, smul_eq_mul, hsum_parts] at hsum_le
    split_ifs at hsum_le with h2 <;> omega
  obtain ⟨u₀, hu₀, hbig2, hbig3⟩ := hex_big
  let A : Finset (Fin 10) := part u₀
  have hA_lt10 : A.card < 10 := hpart_lt10 u₀ hu₀
  have hA_ne_univ : A ≠ Finset.univ := fun heq => by
    have := congrArg Finset.card heq; simp at this; omega
  obtain ⟨c_out, hc_out⟩ : ∃ c_out : Fin 10, c_out ∉ A := by
    by_contra hall
    push Not at hall
    exact hA_ne_univ (Finset.eq_univ_iff_forall.2 hall)
  -- No pair of vertices in `A` forms an edge of `G₁₀`.
  have hA_indep : ∀ a ∈ A, ∀ b ∈ A, P.adj a b = false := by
    intro a ha b hb
    simp only [A, part, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    by_contra hadj
    have htrue : P.adj a b = true := Bool.eq_true_of_not_eq_false hadj
    simp only [P, counterexampleParams10, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at htrue
    rcases htrue with ⟨ha0, hb1⟩ | ⟨ha1, hb0⟩
    · have ha' : a = 0 := Fin.ext ha0
      have hb' : b = 1 := Fin.ext hb1
      subst ha'; subst hb'
      exact hs0_ne_s1 (ha.trans hb.symm)
    · have ha' : a = 1 := Fin.ext ha1
      have hb' : b = 0 := Fin.ext hb0
      subst ha'; subst hb'
      exact hs0_ne_s1 (hb.trans ha.symm)
  have htot := counterexample10_sigs_card_bound pairEnc I r s c hs hcyc V₁ hdisj_V₁ u₀ A
    (fun i hi => (Finset.mem_filter.1 hi).2) c_out hc_out hA_indep
  rw [hV₁_card, hm_eq] at htot
  -- Arithmetic contradiction for `S_spec.card = 2` (`A.card ≥ 5`) and `= 3` (`A.card ≥ 4`).
  have hS_cases : S_spec.card = 2 ∨ S_spec.card = 3 := by omega
  rcases hS_cases with h2 | h3
  · have hA5 : 5 ≤ A.card := hbig2 h2
    have hch : 10 ≤ A.card.choose 2 := by
      calc 10 = Nat.choose 5 2 := by decide
        _ ≤ A.card.choose 2 := Nat.choose_le_choose 2 hA5
    omega
  · have hA4 : 4 ≤ A.card := hbig3 h3
    have hch : 6 ≤ A.card.choose 2 := by
      calc 6 = Nat.choose 4 2 := by decide
        _ ≤ A.card.choose 2 := Nat.choose_le_choose 2 hA4
    omega

/-! ### Standing-hypothesis non-vacuity witness (`G = K₃`, singleton color classes) -/

/-- Canonical pair bijection for `n = 3` (`6` ordered distinct pairs). -/
@[expose]
public def pairEnc3 : { p : Fin 3 × Fin 3 // p.1 ≠ p.2 } ≃ Fin (3 * (3 - 1)) where
  toFun p :=
    let a := p.val.1.val
    let b := p.val.2.val
    ⟨2 * a + (if b < a then b else b - 1), by
      have ha := p.val.1.isLt; have hb := p.val.2.isLt
      have hne : a ≠ b := fun h => p.property (Fin.ext h)
      split_ifs <;> omega⟩
  invFun t :=
    let a := t.val / 2
    let r := t.val % 2
    let b := if r < a then r else r + 1
    ⟨(⟨a, by omega⟩, ⟨b, by dsimp only [b]; split_ifs <;> omega⟩), by
      intro h
      have := congrArg Fin.val h
      dsimp only [b] at this
      split_ifs at this <;> omega⟩
  left_inv p := by
    rcases p with ⟨⟨a, b⟩, hab⟩
    fin_cases a <;> fin_cases b <;> simp at hab ⊢
  right_inv t := by
    fin_cases t <;> rfl

/-- Complete graph `K₃` instance (`n = 3, m = 14, P = {11, 13, 17, 19, 23}, N = 125`). -/
@[expose]
public def k3Params : SourceSection3Params 3 where
  adj u v := decide (u ≠ v)
  adj_symm u v := by by_cases h : u = v <;> simp [h, Ne.symm]
  adj_irrefl u := by simp
  p₁ := 11
  p₂ := 13
  p₃ := 17
  q₁ := 19
  q₂ := 23
  pairEnc := pairEnc3

/-- Non-vacuity witness for the literal Section 3 construction: on `G = K₃`, every 3-coloring has
singleton color classes, so `3` separate dispatch `14`-cycles plus `5` counting cycles yield a
genuine immersion of exact size `N = 125`. -/
public theorem k3_literal_immersion_witness :
    Nonempty (Immersion k3Params.sourceLang (Fin k3Params.N)) := by
  let periods : Fin 5 → ℕ := ![11, 13, 17, 19, 23]
  have hper : ∀ t : Fin 5, 0 < periods t := by intro t; fin_cases t <;> decide
  let periodIdx : ℕ → Option (Fin 5) := fun p =>
    if p = 11 then some 0 else if p = 13 then some 1 else if p = 17 then some 2
    else if p = 19 then some 3 else if p = 23 then some 4 else none
  let target : Fin 3 → Fin 14 → Option (Fin 5) := fun i j =>
    (k3Params.posPeriod i j.val).bind periodIdx
  let G := dispatchCountingGraph (r := 3) (m := 14) (K := 5) (by omega) periods hper target
  have hI : Immersion k3Params.sourceLang (DispatchCountingState 3 14 5 periods) := {
    graph := G
    sub := fun i =>
      ⟨Sum.inl (i, ⟨0, by omega⟩),
       { q | ∃ t ∈ (Set.univ : Set (Fin 5)), q = Sum.inr ⟨t, ⟨0, hper t⟩⟩ }⟩
    accepts := fun i => by
      rw [dispatchCountingGraph_subDFA_language]
      ext w
      change (∃ a b t, target i ⟨a % 14, Nat.mod_lt a (by omega)⟩ = some t ∧ t ∈ Set.univ ∧
          periods t ∣ b ∧ w = List.replicate a false ++ true :: List.replicate b false) ↔
        ∃ a b p, k3Params.posPeriod i a = some p ∧ p ∣ b ∧
          w = List.replicate a false ++ true :: List.replicate b false
      have hpos : ∀ a : ℕ, k3Params.posPeriod i a =
          (target i ⟨a % 14, Nat.mod_lt a (by omega)⟩).map periods := by
        have hfin : ∀ j : Fin 14, k3Params.posPeriod i j.val = (target i j).map periods := by
          intro j
          fin_cases i <;> fin_cases j <;> decide
        intro a
        rw [← k3Params.posPeriod_mod i a]
        exact hfin ⟨a % 14, Nat.mod_lt a (by omega)⟩
      constructor
      · rintro ⟨a, b, t, htar, -, htb, rfl⟩
        exact ⟨a, b, periods t, by rw [hpos, htar]; rfl, htb, rfl⟩
      · rintro ⟨a, b, p, hp, hpb, rfl⟩
        rw [hpos] at hp
        cases htar : target i ⟨a % 14, Nat.mod_lt a (by omega)⟩ with
        | none => simp [htar] at hp
        | some t =>
          simp only [htar, Option.map_some, Option.some.injEq] at hp
          subst hp
          exact ⟨a, b, t, htar, trivial, hpb, rfl⟩
  }
  have hcard : Fintype.card (DispatchCountingState 3 14 5 periods) = k3Params.N := by
    rw [card_dispatchCountingState]
    decide
  exact ⟨hI.reindex ((Fintype.equivFin _).trans (finCongr hcard))⟩

end Papers.arxiv_1907_09563
