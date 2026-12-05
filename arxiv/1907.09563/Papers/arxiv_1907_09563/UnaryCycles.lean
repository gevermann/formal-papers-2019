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
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_1907_09563.Immersion
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# Unary `0`-Paths, Simple `0`-Cycles, and Remark `rem:unary`

Formalizes the `0`-path and `0`-cycle notation of Section 3 of Gauwin–Muscholl–Raskin
(arXiv:1907.09563), Remark `rem:unary` (any DFA accepting `(0^p)*` contains a `0`-cycle of length
divisible by `p`), deterministic cycle uniqueness and disjointness, and the repaired `p`-vertex
separation lemma (`Nat.lcm p₁ p₂ > |Q|` prevents any vertex from being both a `p₁`-vertex and a
`p₂`-vertex).
-/

public section

namespace Papers.arxiv_1907_09563

/-! ### Unary `0`-walks and simple `0`-cycles over `Bool` (`false = 0`, `true = 1`) -/

/-- The unary periodic language `(0^p)*` over `Bool` (`false = 0`, `true = 1`). -/
@[expose]
public def zeroPeriodLang (p : ℕ) : Language Bool :=
  { w | ∃ k : ℕ, w = List.replicate (k * p) false }

/-- The language `1 (0^p)*` over `Bool`. -/
@[expose]
public def oneZeroPeriodLang (p : ℕ) : Language Bool :=
  { w | ∃ k : ℕ, w = true :: List.replicate (k * p) false }

/-- Evaluate `k` consecutive `0`-transitions (`false`) from state `q`. -/
@[expose]
public def zeroPow {Q : Type*} (A : TransitionGraph Bool Q) (q : Q) (k : ℕ) : Option Q :=
  A.evalFrom q (List.replicate k false)

public theorem zeroPow_eq_evalFrom {Q : Type*} (A : TransitionGraph Bool Q) (q : Q) (k : ℕ) :
    zeroPow A q k = A.evalFrom q (List.replicate k false) := rfl

public theorem zeroPow_zero {Q : Type*} (A : TransitionGraph Bool Q) (q : Q) :
    zeroPow A q 0 = some q := rfl

public theorem zeroPow_succ {Q : Type*} (A : TransitionGraph Bool Q) (q : Q) (k : ℕ) :
    zeroPow A q (k + 1) = (A.step q false).bind fun q' => zeroPow A q' k := by
  simp [zeroPow, List.replicate_succ, TransitionGraph.evalFrom_cons]

public theorem zeroPow_add {Q : Type*} (A : TransitionGraph Bool Q) (q : Q) (a b : ℕ) :
    zeroPow A q (a + b) = (zeroPow A q a).bind fun q' => zeroPow A q' b := by
  unfold zeroPow
  rw [List.replicate_add, TransitionGraph.evalFrom_append]

public theorem zeroPow_add_of_eq {Q : Type*} {A : TransitionGraph Bool Q} {q q' : Q} {a : ℕ}
    (h : zeroPow A q a = some q') (b : ℕ) :
    zeroPow A q (a + b) = zeroPow A q' b := by
  rw [zeroPow_add, h]
  rfl

/-- `r` is `0`-reachable from `q` (Section 3, p. 7). -/
@[expose]
public def ZeroReach {Q : Type*} (A : TransitionGraph Bool Q) (q r : Q) : Prop :=
  ∃ k : ℕ, zeroPow A q k = some r

public theorem ZeroReach.refl {Q : Type*} (A : TransitionGraph Bool Q) (q : Q) :
    ZeroReach A q q := ⟨0, rfl⟩

public theorem ZeroReach.trans {Q : Type*} {A : TransitionGraph Bool Q} {q r s : Q}
    (h₁ : ZeroReach A q r) (h₂ : ZeroReach A r s) : ZeroReach A q s := by
  rcases h₁ with ⟨a, ha⟩
  rcases h₂ with ⟨b, hb⟩
  exact ⟨a + b, by rw [zeroPow_add_of_eq ha, hb]⟩

/-- A `k`-cycle starting at `s` (`k > 0` and `s —0^k→ s`). -/
@[expose]
public def IsZeroCycle {Q : Type*} (A : TransitionGraph Bool Q) (s : Q) (k : ℕ) : Prop :=
  0 < k ∧ zeroPow A s k = some s

/-- A simple (minimal-period) `k`-cycle starting at `s`. -/
@[expose]
public def IsSimpleZeroCycle {Q : Type*} (A : TransitionGraph Bool Q) (s : Q) (k : ℕ) : Prop :=
  0 < k ∧ zeroPow A s k = some s ∧ ∀ j, 0 < j → j < k → zeroPow A s j ≠ some s

public theorem IsZeroCycle.zeroPow_mul {Q : Type*} {A : TransitionGraph Bool Q} {s : Q} {k : ℕ}
    (hc : IsZeroCycle A s k) (m : ℕ) :
    zeroPow A s (m * k) = some s := by
  induction m with
  | zero => simp [zeroPow_zero]
  | succ m ih =>
    rw [Nat.succ_mul, zeroPow_add_of_eq ih, hc.2]

public theorem IsZeroCycle.zeroPow_add_mul {Q : Type*} {A : TransitionGraph Bool Q} {s : Q}
    {k : ℕ} (hc : IsZeroCycle A s k) (a m : ℕ) :
    zeroPow A s (m * k + a) = zeroPow A s a := by
  rw [zeroPow_add_of_eq (hc.zeroPow_mul m)]

public theorem IsZeroCycle.zeroPow_mod {Q : Type*} {A : TransitionGraph Bool Q} {s : Q} {k : ℕ}
    (hc : IsZeroCycle A s k) (a : ℕ) :
    zeroPow A s a = zeroPow A s (a % k) := by
  have hdiv : a = (a / k) * k + a % k := by
    rw [Nat.mul_comm]
    exact (Nat.div_add_mod a k).symm
  conv_lhs => rw [hdiv]
  exact hc.zeroPow_add_mul (a % k) (a / k)

public theorem IsZeroCycle.zeroPow_isSome {Q : Type*} {A : TransitionGraph Bool Q} {s : Q} {k : ℕ}
    (hc : IsZeroCycle A s k) (a : ℕ) :
    (zeroPow A s a).isSome := by
  have h1 : zeroPow A s (a + (k - a % k)) = some s := by
    rw [zeroPow_add, hc.zeroPow_mod a, ← zeroPow_add]
    have hlt : a % k < k := Nat.mod_lt a hc.1
    have hsum : a % k + (k - a % k) = k := by omega
    rw [hsum, hc.2]
  rw [zeroPow_add] at h1
  cases h : zeroPow A s a with
  | none => simp [h] at h1
  | some _ => rfl

public theorem IsSimpleZeroCycle.toIsZeroCycle {Q : Type*} {A : TransitionGraph Bool Q} {s : Q}
    {k : ℕ} (hc : IsSimpleZeroCycle A s k) : IsZeroCycle A s k :=
  ⟨hc.1, hc.2.1⟩

public theorem IsSimpleZeroCycle.dvd_of_zeroPow_eq {Q : Type*} {A : TransitionGraph Bool Q}
    {s : Q} {k d : ℕ} (hc : IsSimpleZeroCycle A s k) (hd : zeroPow A s d = some s) :
    k ∣ d := by
  rw [hc.toIsZeroCycle.zeroPow_mod d] at hd
  have hmod : d % k = 0 := by
    by_contra hne
    exact hc.2.2 (d % k) (Nat.pos_of_ne_zero hne) (Nat.mod_lt d hc.1) hd
  exact Nat.dvd_of_mod_eq_zero hmod

public theorem IsSimpleZeroCycle.injOn_range {Q : Type*} {A : TransitionGraph Bool Q}
    {s : Q} {k : ℕ} (hc : IsSimpleZeroCycle A s k) {i j : ℕ}
    (hi : i < k) (hj : j < k) (heq : zeroPow A s i = zeroPow A s j) : i = j := by
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hi heq.symm (by omega)).symm
  rcases eq_or_lt_of_le hij with rfl | hlt
  · rfl
  · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (hc.toIsZeroCycle.zeroPow_isSome i)
    have hqj : zeroPow A s j = some q := heq.symm.trans hq
    have hstep : zeroPow A s (i + (k - j)) = some s := by
      rw [zeroPow_add_of_eq hq, ← zeroPow_add_of_eq hqj]
      have hsum : j + (k - j) = k := by omega
      rw [hsum, hc.2.1]
    have hdvd := hc.dvd_of_zeroPow_eq hstep
    have hpos : 0 < i + (k - j) := by omega
    have hle := Nat.le_of_dvd hpos hdvd
    omega

/-- The finite set of vertices lying on a `k`-cycle starting at `s`. -/
@[expose]
public def zeroCycleFinset {Q : Type*} [DecidableEq Q] (A : TransitionGraph Bool Q)
    (s : Q) (k : ℕ) : Finset Q :=
  ((List.range k).filterMap fun j => zeroPow A s j).toFinset

public theorem mem_zeroCycleFinset_iff {Q : Type*} [DecidableEq Q]
    {A : TransitionGraph Bool Q} {s v : Q} {k : ℕ} :
    v ∈ zeroCycleFinset A s k ↔ ∃ j < k, zeroPow A s j = some v := by
  simp [zeroCycleFinset]

public theorem IsZeroCycle.mem_zeroCycleFinset_of_zeroReach {Q : Type*} [DecidableEq Q]
    {A : TransitionGraph Bool Q} {s v : Q} {k : ℕ} (hc : IsZeroCycle A s k)
    (hreach : ZeroReach A s v) :
    v ∈ zeroCycleFinset A s k := by
  rcases hreach with ⟨a, ha⟩
  rw [mem_zeroCycleFinset_iff]
  exact ⟨a % k, Nat.mod_lt a hc.1, (hc.zeroPow_mod a).symm.trans ha⟩

public theorem IsZeroCycle.zeroReach_of_mem_zeroCycleFinset {Q : Type*} [DecidableEq Q]
    {A : TransitionGraph Bool Q} {s v : Q} {k : ℕ} (hc : IsZeroCycle A s k)
    (hv : v ∈ zeroCycleFinset A s k) :
    ZeroReach A s v ∧ ZeroReach A v s := by
  rw [mem_zeroCycleFinset_iff] at hv
  rcases hv with ⟨j, hj, hqj⟩
  refine ⟨⟨j, hqj⟩, ⟨k - j, ?_⟩⟩
  have hsum : j + (k - j) = k := by omega
  rw [← zeroPow_add_of_eq hqj, hsum, hc.2]

public theorem IsSimpleZeroCycle.card_zeroCycleFinset {Q : Type*} [DecidableEq Q]
    {A : TransitionGraph Bool Q} {s : Q} {k : ℕ} (hc : IsSimpleZeroCycle A s k) :
    (zeroCycleFinset A s k).card = k := by
  let f : Fin k → Q := fun j =>
    (zeroPow A s j.val).get (hc.toIsZeroCycle.zeroPow_isSome j.val)
  have hfinj : Function.Injective f := by
    intro i j hij
    have heq : zeroPow A s i.val = zeroPow A s j.val := by
      have hi := Option.some_get (hc.toIsZeroCycle.zeroPow_isSome i.val)
      have hj := Option.some_get (hc.toIsZeroCycle.zeroPow_isSome j.val)
      dsimp only [f] at hij
      rw [← hi, ← hj, hij]
    exact Fin.ext (hc.injOn_range i.isLt j.isLt heq)
  have himg : Finset.univ.image f = zeroCycleFinset A s k := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_zeroCycleFinset_iff]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j.val, j.isLt, (Option.some_get _).symm⟩
    · rintro ⟨j, hj, hqj⟩
      refine ⟨⟨j, hj⟩, ?_⟩
      dsimp only [f]
      have hg := Option.some_get (hc.toIsZeroCycle.zeroPow_isSome j)
      exact Option.some.inj (hg.trans hqj)
  have hcard_eq : (zeroCycleFinset A s k).card = (Finset.univ.image f).card :=
    congrArg Finset.card himg.symm
  rw [hcard_eq, Finset.card_image_of_injective _ hfinj, Finset.card_fin]

public theorem IsSimpleZeroCycle.le_card {Q : Type*} [Fintype Q]
    {A : TransitionGraph Bool Q} {s : Q} {k : ℕ} (hc : IsSimpleZeroCycle A s k) :
    k ≤ Fintype.card Q := by
  classical
  rw [← hc.card_zeroCycleFinset]
  exact Finset.card_le_univ _

public theorem IsSimpleZeroCycle.of_mem {Q : Type*} [DecidableEq Q]
    {A : TransitionGraph Bool Q} {s v : Q} {k : ℕ} (hc : IsSimpleZeroCycle A s k)
    (hv : v ∈ zeroCycleFinset A s k) :
    IsSimpleZeroCycle A v k ∧ zeroCycleFinset A v k = zeroCycleFinset A s k := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hc.toIsZeroCycle.zeroReach_of_mem_zeroCycleFinset hv
  have hvk : zeroPow A v k = some v := by
    have h1 : zeroPow A s (a + k) = some v := by
      rw [Nat.add_comm, ← Nat.one_mul k, hc.toIsZeroCycle.zeroPow_add_mul a 1, ha]
    rwa [zeroPow_add_of_eq ha] at h1
  have hmin : ∀ j, 0 < j → j < k → zeroPow A v j ≠ some v := by
    intro j hjpos hjlt hvj
    have h1 : zeroPow A s (a + j) = some v := by rw [zeroPow_add_of_eq ha, hvj]
    have h2 : zeroPow A s (a + j + b) = some s := by rw [zeroPow_add_of_eq h1, hb]
    have hab : zeroPow A s (a + b) = some s := by rw [zeroPow_add_of_eq ha, hb]
    have h3 : zeroPow A s (j + (a + b)) = some s := by
      have : j + (a + b) = a + j + b := by omega
      rwa [this]
    have hd1 := hc.dvd_of_zeroPow_eq hab
    have hd2 := hc.dvd_of_zeroPow_eq h3
    have hdj : k ∣ j := (Nat.dvd_add_iff_left hd1).2 hd2
    have := Nat.le_of_dvd hjpos hdj
    omega
  have hcv : IsSimpleZeroCycle A v k := ⟨hc.1, hvk, hmin⟩
  refine ⟨hcv, ?_⟩
  ext x
  constructor
  · intro hx
    have hrx := (hcv.toIsZeroCycle.zeroReach_of_mem_zeroCycleFinset hx).1
    exact hc.toIsZeroCycle.mem_zeroCycleFinset_of_zeroReach (ZeroReach.trans ⟨a, ha⟩ hrx)
  · intro hx
    have hrx := (hc.toIsZeroCycle.zeroReach_of_mem_zeroCycleFinset hx).1
    exact hcv.toIsZeroCycle.mem_zeroCycleFinset_of_zeroReach (ZeroReach.trans ⟨b, hb⟩ hrx)

/-- Two simple `0`-cycles that share a vertex have identical length and identical vertex sets. -/
public theorem IsSimpleZeroCycle.eq_of_inter {Q : Type*} [DecidableEq Q]
    {A : TransitionGraph Bool Q} {s₁ s₂ v : Q} {k₁ k₂ : ℕ}
    (h₁ : IsSimpleZeroCycle A s₁ k₁) (h₂ : IsSimpleZeroCycle A s₂ k₂)
    (hv₁ : v ∈ zeroCycleFinset A s₁ k₁) (hv₂ : v ∈ zeroCycleFinset A s₂ k₂) :
    k₁ = k₂ ∧ zeroCycleFinset A s₁ k₁ = zeroCycleFinset A s₂ k₂ := by
  obtain ⟨hv1, hset1⟩ := h₁.of_mem hv₁
  obtain ⟨hv2, hset2⟩ := h₂.of_mem hv₂
  have hd1 : k₁ ∣ k₂ := hv1.dvd_of_zeroPow_eq hv2.2.1
  have hd2 : k₂ ∣ k₁ := hv2.dvd_of_zeroPow_eq hv1.2.1
  have hk : k₁ = k₂ := Nat.dvd_antisymm hd1 hd2
  refine ⟨hk, ?_⟩
  rw [← hset1, ← hset2, hk]

/-- Any `0`-cycle contains a simple `0`-cycle dividing its length. -/
public theorem IsZeroCycle.exists_simple {Q : Type*} {A : TransitionGraph Bool Q} {s : Q} {k : ℕ}
    (hc : IsZeroCycle A s k) :
    ∃ k₀, k₀ ∣ k ∧ IsSimpleZeroCycle A s k₀ := by
  classical
  have hex : ∃ m, 0 < m ∧ zeroPow A s m = some s := ⟨k, hc.1, hc.2⟩
  let k₀ := Nat.find hex
  have hk₀ := Nat.find_spec hex
  have hsimple : IsSimpleZeroCycle A s k₀ :=
    ⟨hk₀.1, hk₀.2, fun j hjpos hjlt hj => Nat.find_min hex hjlt ⟨hjpos, hj⟩⟩
  exact ⟨k₀, hsimple.dvd_of_zeroPow_eq hc.2, hsimple⟩

/-- Every state with an infinite `0`-walk in a finite transition graph eventually enters a unique
simple `0`-cycle. -/
public theorem exists_simpleZeroCycle_of_forall_zeroPow {Q : Type*} [Finite Q]
    {A : TransitionGraph Bool Q} {t : Q} (hinf : ∀ n : ℕ, (zeroPow A t n).isSome) :
    ∃ r s k, zeroPow A t r = some s ∧ IsSimpleZeroCycle A s k := by
  have : Fintype Q := Fintype.ofFinite Q
  let f : Fin (Fintype.card Q + 1) → Q := fun i => (zeroPow A t i.val).get (hinf i.val)
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  wlog hij : i.val < j.val generalizing i j
  · exact this j i hne.symm heq.symm (by omega)
  have hi : zeroPow A t i.val = some (f i) := (Option.some_get (hinf i.val)).symm
  have hj : zeroPow A t j.val = some (f i) := by
    rw [heq]
    exact (Option.some_get (hinf j.val)).symm
  have hcyc : IsZeroCycle A (f i) (j.val - i.val) := by
    refine ⟨by omega, ?_⟩
    have hsum : i.val + (j.val - i.val) = j.val := by omega
    rw [← zeroPow_add_of_eq hi, hsum, hj]
  obtain ⟨k₀, -, hsimple⟩ := hcyc.exists_simple
  exact ⟨i.val, f i, k₀, hi, hsimple⟩

/-- Any two simple `0`-cycles reachable from the same state are identical. -/
public theorem IsSimpleZeroCycle.unique_of_zeroReach {Q : Type*} [DecidableEq Q]
    {A : TransitionGraph Bool Q} {t s₁ s₂ : Q} {k₁ k₂ : ℕ}
    (hr₁ : ZeroReach A t s₁) (hr₂ : ZeroReach A t s₂)
    (hc₁ : IsSimpleZeroCycle A s₁ k₁) (hc₂ : IsSimpleZeroCycle A s₂ k₂) :
    k₁ = k₂ ∧ zeroCycleFinset A s₁ k₁ = zeroCycleFinset A s₂ k₂ := by
  rcases hr₁ with ⟨a, ha⟩
  rcases hr₂ with ⟨b, hb⟩
  have aux : ∀ {s₁ s₂ : Q} {k₁ k₂ a b : ℕ},
      zeroPow A t a = some s₁ → zeroPow A t b = some s₂ →
      IsSimpleZeroCycle A s₁ k₁ → IsSimpleZeroCycle A s₂ k₂ → a ≤ b →
      k₁ = k₂ ∧ zeroCycleFinset A s₁ k₁ = zeroCycleFinset A s₂ k₂ := by
    intro s₁ s₂ k₁ k₂ a b ha hb hc₁ hc₂ hab
    have hreach : ZeroReach A s₁ s₂ := by
      refine ⟨b - a, ?_⟩
      have hsum : a + (b - a) = b := by omega
      rw [← zeroPow_add_of_eq ha, hsum, hb]
    have hmem₁ : s₂ ∈ zeroCycleFinset A s₁ k₁ :=
      hc₁.toIsZeroCycle.mem_zeroCycleFinset_of_zeroReach hreach
    have hmem₂ : s₂ ∈ zeroCycleFinset A s₂ k₂ :=
      mem_zeroCycleFinset_iff.2 ⟨0, hc₂.1, rfl⟩
    exact hc₁.eq_of_inter hc₂ hmem₁ hmem₂
  rcases le_total a b with hab | hba
  · exact aux ha hb hc₁ hc₂ hab
  · have h := aux hb ha hc₂ hc₁ hba
    exact ⟨h.1.symm, h.2.symm⟩

/-! ### Remark `rem:unary` (Section 3, p. 8) -/

/-- General form of Remark `rem:unary`: for every `p ≥ 1`, any sub-DFA of a finite deterministic
transition graph accepting `(0^p)*` reaches a simple `0`-cycle whose length is divisible by `p`. -/
public theorem rem_unary_general {Q : Type*} [Finite Q] {A : TransitionGraph Bool Q}
    {B : SubDFA A} {p : ℕ} (hp : 0 < p) (hlang : B.language = zeroPeriodLang p) :
    ∃ r s k, zeroPow A B.init r = some s ∧ IsSimpleZeroCycle A s k ∧ p ∣ k := by
  have hinf : ∀ n : ℕ, (zeroPow A B.init n).isSome := by
    intro n
    have hmem : List.replicate (n * p) false ∈ B.language := by
      rw [hlang]
      exact ⟨n, rfl⟩
    rcases hmem with ⟨q, hq, -⟩
    have hle : n ≤ n * p := Nat.le_mul_of_pos_right n hp
    have hsplit : n + (n * p - n) = n * p := by omega
    have hzp : zeroPow A B.init (n + (n * p - n)) = some q := by
      simpa [zeroPow, hsplit] using hq
    rw [zeroPow_add] at hzp
    cases h : zeroPow A B.init n with
    | none => simp [h] at hzp
    | some _ => rfl
  obtain ⟨r, s, k, hr, hsimple⟩ := exists_simpleZeroCycle_of_forall_zeroPow hinf
  refine ⟨r, s, k, hr, hsimple, ?_⟩
  have hmem1 : List.replicate (r * p) false ∈ B.language := by
    rw [hlang]
    exact ⟨r, rfl⟩
  rcases hmem1 with ⟨f, hf, hfacc⟩
  have hrle : r ≤ r * p := Nat.le_mul_of_pos_right r hp
  have hf' : zeroPow A B.init (r * p) = some f := hf
  have hsf : zeroPow A s (r * p - r) = some f := by
    have hsum : r + (r * p - r) = r * p := by omega
    rw [← zeroPow_add_of_eq hr, hsum, hf']
  have hmem2 : List.replicate (r * p + k) false ∈ B.language := by
    refine ⟨f, ?_, hfacc⟩
    change zeroPow A B.init (r * p + k) = some f
    have hsum : r * p + k = r + (k + (r * p - r)) := by omega
    rw [hsum, zeroPow_add_of_eq hr, ← Nat.one_mul k,
      hsimple.toIsZeroCycle.zeroPow_add_mul (r * p - r) 1, hsf]
  rw [hlang] at hmem2
  rcases hmem2 with ⟨m, hm⟩
  have hlen := congrArg List.length hm
  simp only [List.length_replicate] at hlen
  have hdvd1 : p ∣ r * p := dvd_mul_left p r
  have hdvd2 : p ∣ r * p + k := by
    rw [hlen]
    exact dvd_mul_left p m
  exact (Nat.dvd_add_right hdvd1).1 hdvd2

/-- **Remark `rem:unary`** (Gauwin–Muscholl–Raskin, Section 3, p. 8): any DFA accepting `(0^p)*`
for a prime `p > 1` contains a cycle of length divisible by `p`. -/
public theorem rem_unary {Q : Type*} [Finite Q] {A : TransitionGraph Bool Q}
    {B : SubDFA A} {p : ℕ} (hp : p.Prime) (hlang : B.language = zeroPeriodLang p) :
    ∃ s k, IsSimpleZeroCycle A s k ∧ p ∣ k := by
  obtain ⟨_, s, k, -, hsimple, hdvd⟩ := rem_unary_general hp.pos hlang
  exact ⟨s, k, hsimple, hdvd⟩

/-! ### Repaired `p`-vertex predicate and separation lemma -/

/-- Repaired `p`-vertex definition: `s` has a `1`-transition to a state `t` admitting a sub-DFA
of `A` accepting `(0^p)*` (equivalently, a sub-DFA from `s` whose language intersected with
`1 · Σ*` equals `1 (0^p)*`). -/
@[expose]
public def IsPeriodVertex {Q : Type*} (A : TransitionGraph Bool Q) (p : ℕ) (s : Q) : Prop :=
  ∃ t F, A.step s true = some t ∧ (SubDFA.mk t F : SubDFA A).language = zeroPeriodLang p

public theorem isPeriodVertex_cycle_dvd {Q : Type*} [Finite Q]
    {A : TransitionGraph Bool Q} {p : ℕ} (hp : 0 < p) {s t : Q}
    (hs : IsPeriodVertex A p s) (ht : A.step s true = some t) :
    ∃ r u k, zeroPow A t r = some u ∧ IsSimpleZeroCycle A u k ∧ p ∣ k := by
  rcases hs with ⟨t', F, ht', hlang⟩
  have : t' = t := Option.some.inj (ht'.symm.trans ht)
  subst this
  exact rem_unary_general hp hlang

/-- If `Nat.lcm p₁ p₂ > |Q|`, no vertex of `A` can be both a `p₁`-vertex and a `p₂`-vertex. -/
public theorem isPeriodVertex_not_both {Q : Type*} [Fintype Q]
    {A : TransitionGraph Bool Q} {p₁ p₂ : ℕ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hlcm : Fintype.card Q < Nat.lcm p₁ p₂) {s : Q}
    (h₁ : IsPeriodVertex A p₁ s) (h₂ : IsPeriodVertex A p₂ s) : False := by
  classical
  rcases h₁ with ⟨t₁, F₁, ht₁, hlang₁⟩
  rcases h₂ with ⟨t₂, F₂, ht₂, hlang₂⟩
  have ht : t₂ = t₁ := Option.some.inj (ht₂.symm.trans ht₁)
  subst ht
  obtain ⟨r₁, u₁, k₁, hr₁, hcyc₁, hd₁⟩ := rem_unary_general hp₁ hlang₁
  obtain ⟨r₂, u₂, k₂, hr₂, hcyc₂, hd₂⟩ := rem_unary_general hp₂ hlang₂
  obtain ⟨hk, -⟩ := IsSimpleZeroCycle.unique_of_zeroReach ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ hcyc₁ hcyc₂
  subst hk
  have hdvd : Nat.lcm p₁ p₂ ∣ k₁ := Nat.lcm_dvd hd₁ hd₂
  have hle : Nat.lcm p₁ p₂ ≤ k₁ := Nat.le_of_dvd hcyc₁.1 hdvd
  have hcard : k₁ ≤ Fintype.card Q := hcyc₁.le_card
  omega

/-! ### Reusable dispatch-and-counting transition graph construction -/

/-- State space of a disjoint union of `r` dispatch `m`-cycles and `K` counting cycles of lengths
`periods t` (`t : Fin K`). -/
public abbrev DispatchCountingState (r m K : ℕ) (periods : Fin K → ℕ) : Type :=
  (Fin r × Fin m) ⊕ Σ t : Fin K, Fin (periods t)

/-- Deterministic partial transition graph on `DispatchCountingState r m K periods`:
* `0`-transitions advance cyclically around each dispatch `m`-cycle and each counting
  `(periods t)`-cycle;
* `1`-transitions go from dispatch state `(c, pos)` to the entry state `(t, 0)` of the counting
  cycle `target c pos` (if `some t`), with no `1`-transitions out of counting states. -/
@[expose]
public def dispatchCountingGraph {r m K : ℕ} (hm : 0 < m) (periods : Fin K → ℕ)
    (hper : ∀ t, 0 < periods t) (target : Fin r → Fin m → Option (Fin K)) :
    TransitionGraph Bool (DispatchCountingState r m K periods) where
  step q b :=
    match q, b with
    | Sum.inl (c, j), false => some (Sum.inl (c, ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩))
    | Sum.inr ⟨t, j⟩, false => some (Sum.inr ⟨t, ⟨(j.val + 1) % periods t, Nat.mod_lt _ (hper t)⟩⟩)
    | Sum.inl (c, j), true => (target c j).map fun t => Sum.inr ⟨t, ⟨0, hper t⟩⟩
    | Sum.inr _, true => none

private lemma list_bool_split_first_true (w : List Bool) :
    (∀ x ∈ w, x = false) ∨ ∃ a v, w = List.replicate a false ++ true :: v := by
  induction w with
  | nil => exact Or.inl (by simp)
  | cons b rest ih =>
    cases b with
    | true => exact Or.inr ⟨0, rest, rfl⟩
    | false =>
      rcases ih with hall | ⟨a, v, rfl⟩
      · exact Or.inl (fun x hx => by
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · rfl
          · exact hall x hx)
      · exact Or.inr ⟨a + 1, v, by simp [List.replicate_succ]⟩

public theorem dispatchCountingGraph_step_false_inl {r m K : ℕ} (hm : 0 < m) (periods : Fin K → ℕ)
    (hper : ∀ t, 0 < periods t) (target : Fin r → Fin m → Option (Fin K))
    (c : Fin r) (j : Fin m) :
    (dispatchCountingGraph hm periods hper target).step (Sum.inl (c, j)) false =
      some (Sum.inl (c, ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩)) := rfl

public theorem dispatchCountingGraph_step_false_inr {r m K : ℕ} (hm : 0 < m) (periods : Fin K → ℕ)
    (hper : ∀ t, 0 < periods t) (target : Fin r → Fin m → Option (Fin K))
    (t : Fin K) (j : Fin (periods t)) :
    (dispatchCountingGraph hm periods hper target).step (Sum.inr ⟨t, j⟩) false =
      some (Sum.inr ⟨t, ⟨(j.val + 1) % periods t, Nat.mod_lt _ (hper t)⟩⟩) := rfl

public theorem dispatchCountingGraph_step_true_inl {r m K : ℕ} (hm : 0 < m) (periods : Fin K → ℕ)
    (hper : ∀ t, 0 < periods t) (target : Fin r → Fin m → Option (Fin K))
    (c : Fin r) (j : Fin m) :
    (dispatchCountingGraph hm periods hper target).step (Sum.inl (c, j)) true =
      (target c j).map fun t => Sum.inr ⟨t, ⟨0, hper t⟩⟩ := rfl

public theorem dispatchCountingGraph_step_true_inr {r m K : ℕ} (hm : 0 < m) (periods : Fin K → ℕ)
    (hper : ∀ t, 0 < periods t) (target : Fin r → Fin m → Option (Fin K))
    (t : Fin K) (j : Fin (periods t)) :
    (dispatchCountingGraph hm periods hper target).step (Sum.inr ⟨t, j⟩) true = none := rfl

public theorem dispatchCountingGraph_zeroPow_inl {r m K : ℕ} (hm : 0 < m) (periods : Fin K → ℕ)
    (hper : ∀ t, 0 < periods t) (target : Fin r → Fin m → Option (Fin K))
    (c : Fin r) (a : ℕ) :
    zeroPow (dispatchCountingGraph hm periods hper target) (Sum.inl (c, ⟨0, hm⟩)) a =
      some (Sum.inl (c, ⟨a % m, Nat.mod_lt _ hm⟩)) := by
  induction a with
  | zero => simp [zeroPow_zero]
  | succ a ih =>
    rw [zeroPow_add_of_eq ih]
    simp only [zeroPow, List.replicate_one, TransitionGraph.evalFrom_cons,
      TransitionGraph.evalFrom_nil, dispatchCountingGraph_step_false_inl,
      Option.bind_some, Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and]
    exact Fin.ext (by simp [Nat.add_mod])

public theorem dispatchCountingGraph_zeroPow_inr {r m K : ℕ} (hm : 0 < m) (periods : Fin K → ℕ)
    (hper : ∀ t, 0 < periods t) (target : Fin r → Fin m → Option (Fin K))
    (t : Fin K) (b : ℕ) :
    zeroPow (dispatchCountingGraph hm periods hper target) (Sum.inr ⟨t, ⟨0, hper t⟩⟩) b =
      some (Sum.inr ⟨t, ⟨b % periods t, Nat.mod_lt _ (hper t)⟩⟩) := by
  induction b with
  | zero => simp [zeroPow_zero]
  | succ b ih =>
    rw [zeroPow_add_of_eq ih]
    simp only [zeroPow, List.replicate_one, TransitionGraph.evalFrom_cons,
      TransitionGraph.evalFrom_nil, dispatchCountingGraph_step_false_inr,
      Option.bind_some, Option.some.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
    exact Fin.ext (by simp [Nat.add_mod])

/-- Exact language accepted by a sub-DFA of `dispatchCountingGraph` starting at dispatch cycle
`c`'s position `0` with accepting set `{ inr ⟨t, 0⟩ | t ∈ acceptSet }`. -/
public theorem dispatchCountingGraph_subDFA_language {r m K : ℕ} (hm : 0 < m)
    (periods : Fin K → ℕ) (hper : ∀ t, 0 < periods t) (target : Fin r → Fin m → Option (Fin K))
    (c : Fin r) (acceptSet : Set (Fin K)) :
    (SubDFA.mk (A := dispatchCountingGraph hm periods hper target)
      (Sum.inl (c, ⟨0, hm⟩))
      { q | ∃ t ∈ acceptSet, q = Sum.inr ⟨t, ⟨0, hper t⟩⟩ }).language =
    ({ w | ∃ a b t, target c ⟨a % m, Nat.mod_lt _ hm⟩ = some t ∧ t ∈ acceptSet ∧
        periods t ∣ b ∧ w = List.replicate a false ++ true :: List.replicate b false } :
      Language Bool) := by
  let G := dispatchCountingGraph hm periods hper target
  ext w
  change (∃ q, G.evalFrom (Sum.inl (c, ⟨0, hm⟩)) w = some q ∧
      ∃ t ∈ acceptSet, q = Sum.inr ⟨t, ⟨0, hper t⟩⟩) ↔
    ∃ a b t, target c ⟨a % m, Nat.mod_lt _ hm⟩ = some t ∧ t ∈ acceptSet ∧
      periods t ∣ b ∧ w = List.replicate a false ++ true :: List.replicate b false
  rcases list_bool_split_first_true w with hall | ⟨a, v, rfl⟩
  · have hw : w = List.replicate w.length false := List.eq_replicate_iff.2 ⟨rfl, hall⟩
    rw [hw]
    constructor
    · rintro ⟨q, hq, t, -, hqeq⟩
      have h1 : G.evalFrom (Sum.inl (c, ⟨0, hm⟩)) (List.replicate w.length false) =
          some (Sum.inl (c, ⟨w.length % m, Nat.mod_lt _ hm⟩)) :=
        dispatchCountingGraph_zeroPow_inl hm periods hper target c w.length
      have h2 := Option.some.inj (hq.symm.trans h1)
      rw [hqeq] at h2
      cases h2
    · rintro ⟨a, b, t, -, -, -, heq⟩
      have htrue : true ∈ List.replicate a false ++ true :: List.replicate b false := by simp
      rw [← heq] at htrue
      simp at htrue
  · have hstep1 : G.evalFrom (Sum.inl (c, ⟨0, hm⟩)) (List.replicate a false) =
        some (Sum.inl (c, ⟨a % m, Nat.mod_lt _ hm⟩)) :=
      dispatchCountingGraph_zeroPow_inl hm periods hper target c a
    have hst1 : G.step (Sum.inl (c, ⟨a % m, Nat.mod_lt _ hm⟩)) true =
        (target c ⟨a % m, Nat.mod_lt _ hm⟩).map fun t => Sum.inr ⟨t, ⟨0, hper t⟩⟩ := rfl
    rw [TransitionGraph.evalFrom_append, hstep1, Option.bind_some]
    simp only [TransitionGraph.evalFrom_cons, hst1]
    constructor
    · rintro ⟨q, hq, t', ht'acc, rfl⟩
      cases htar : target c ⟨a % m, Nat.mod_lt _ hm⟩ with
      | none => simp [htar] at hq
      | some t =>
        simp only [htar, Option.map_some, Option.bind_some] at hq
        rcases list_bool_split_first_true v with hv_all | ⟨b, v', rfl⟩
        · have hv : v = List.replicate v.length false := List.eq_replicate_iff.2 ⟨rfl, hv_all⟩
          rw [hv] at hq
          have h2 : G.evalFrom (Sum.inr ⟨t, ⟨0, hper t⟩⟩) (List.replicate v.length false) =
              some (Sum.inr ⟨t, ⟨v.length % periods t, Nat.mod_lt _ (hper t)⟩⟩) :=
            dispatchCountingGraph_zeroPow_inr hm periods hper target t v.length
          have h3 := Option.some.inj (hq.symm.trans h2)
          simp only [Sum.inr.injEq, Sigma.mk.inj_iff] at h3
          rcases h3 with ⟨hteq, hfin⟩
          subst hteq
          have hval : 0 = v.length % periods t' := by
            have := eq_of_heq hfin
            exact congrArg Fin.val this
          exact ⟨a, v.length, t', htar, ht'acc, Nat.dvd_of_mod_eq_zero hval.symm, by
            conv_lhs => rw [hv]⟩
        · rw [TransitionGraph.evalFrom_append] at hq
          have h2 : G.evalFrom (Sum.inr ⟨t, ⟨0, hper t⟩⟩) (List.replicate b false) =
              some (Sum.inr ⟨t, ⟨b % periods t, Nat.mod_lt _ (hper t)⟩⟩) :=
            dispatchCountingGraph_zeroPow_inr hm periods hper target t b
          rw [h2, Option.bind_some] at hq
          simp [TransitionGraph.evalFrom_cons, G, dispatchCountingGraph_step_true_inr] at hq
    · rintro ⟨a', b, t, htar, htacc, htb, heq⟩
      have haeq : a = a' ∧ v = List.replicate b false := by
        clear htar htacc htb hstep1 hst1
        induction a generalizing a' with
        | zero =>
          cases a' with
          | zero => simpa using heq
          | succ a' => simp [List.replicate_succ] at heq
        | succ a ih =>
          cases a' with
          | zero => simp [List.replicate_succ] at heq
          | succ a' =>
            simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at heq
            obtain ⟨h1, h2⟩ := ih a' heq
            exact ⟨congrArg Nat.succ h1, h2⟩
      rcases haeq with ⟨rfl, rfl⟩
      refine ⟨Sum.inr ⟨t, ⟨0, hper t⟩⟩, ?_, t, htacc, rfl⟩
      simp only [htar, Option.map_some, Option.bind_some]
      have h2 : G.evalFrom (Sum.inr ⟨t, ⟨0, hper t⟩⟩) (List.replicate b false) =
          some (Sum.inr ⟨t, ⟨b % periods t, Nat.mod_lt _ (hper t)⟩⟩) :=
        dispatchCountingGraph_zeroPow_inr hm periods hper target t b
      have hmod0 : b % periods t = 0 := Nat.mod_eq_zero_of_dvd htb
      simpa [hmod0] using h2

public theorem card_dispatchCountingState (r m K : ℕ) (periods : Fin K → ℕ) :
    Fintype.card (DispatchCountingState r m K periods) = r * m + ∑ t : Fin K, periods t := by
  simp [DispatchCountingState]

end Papers.arxiv_1907_09563
