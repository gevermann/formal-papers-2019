module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Watson, "A ZPP ${ }^{\text {NP
   }[1]}$ Lifting Theorem", lipics-stacs-2019-59, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2019.59. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2019_59.SimulationCore

/-!
# Alice Step Core Structures and Structural Invariants

This module packages the greedy peeling decomposition (`AliceCtx`) for an Alice-speaking node
`.alice s p₀ p₁` in the Lemma 10 simulation, together with the refinement subprotocol `pBar`,
transcript decoders `ρOf` and `potOf`, raw/truncated decision-tree branches, and proofs of the
structural invariants (`hRef`, `hPotNN`, `hLeaf`, `hCons`, `hRawLeaf`, `hDepth`, `hTruncEq`).
-/

namespace Papers.lipics_stacs_2019_59

open Cslib Cslib.Communication Cslib.Communication.Lifting Cslib.Probability Finset BigOperators

section Helpers

/-- Parse leading `false` bits until `true`, recovering the switch index and remaining path. -/
@[expose] public def parseSwitch : List Bool → Option (ℕ × List Bool)
  | [] => none
  | true :: rest => some (0, rest)
  | false :: rest => (parseSwitch rest).map fun p => (p.1 + 1, p.2)

public theorem parseSwitch_switchPrefix (j : ℕ) (rest : List Bool) :
    parseSwitch (switchPrefix j ++ rest) = some (j, rest) := by
  induction j with
  | zero => rfl
  | succ j' ih =>
    simp only [switchPrefix_eq, List.replicate_succ, List.cons_append, parseSwitch]
    simpa [switchPrefix_eq] using ih

/-- Reconstruct a partial assignment by applying a bit list along coordinate list `Ilist`. -/
@[expose] public def applyBits {n : ℕ} :
    List (Fin n) → List Bool → PartialAssignment n → PartialAssignment n
  | [], _, σ => σ
  | _, [], σ => σ
  | i :: rest, b :: bs, σ => applyBits rest bs (Function.update σ i (some b))

public theorem applyBits_map {n : ℕ} (Ilist : List (Fin n)) (hnd : Ilist.Nodup)
    (σ : PartialAssignment n) (z : Fin n → Bool) :
    applyBits Ilist (Ilist.map z) σ = assignUpdateList Ilist σ z := by
  induction Ilist generalizing σ with
  | nil => rfl
  | cons i rest ih =>
    simp [applyBits, assignUpdateList_cons, ih (List.nodup_cons.mp hnd).2]

/-- Reverse membership for `aliceSwitch`: a path with prefix `switchPrefix k` belongs to the
`k`-th branch. -/
public theorem protoLeafPaths_aliceSwitch_get_rev {X Y α : Type*} [DecidableEq X]
    (cs : List (Finset X × Protocol X Y α)) (fb : Protocol X Y α)
    {k : ℕ} (hk : k < cs.length) (rest : List Bool)
    (hms : switchPrefix k ++ rest ∈ protoLeafPaths (aliceSwitch cs fb)) :
    rest ∈ protoLeafPaths (cs[k]'hk).2 := by
  induction cs generalizing k with
  | nil => cases hk
  | cons hd tl ih =>
    cases k with
    | zero =>
      simp only [aliceSwitch_cons, protoLeafPaths_alice, switchPrefix_eq, List.replicate_zero,
        List.nil_append, List.singleton_append, mem_union, mem_image] at hms
      rcases hms with ⟨_, _, h⟩ | ⟨r, hr, h⟩
      · cases h
      · injection h with _ hr'; subst hr'; exact hr
    | succ k' =>
      simp only [aliceSwitch_cons, protoLeafPaths_alice, switchPrefix_eq, List.replicate_succ,
        List.cons_append, mem_union, mem_image] at hms
      rcases hms with ⟨r, hr, h⟩ | ⟨_, _, h⟩
      · injection h with _ hr'; subst hr'
        exact ih (Nat.lt_of_succ_lt_succ hk) hr
      · cases h

/-- Reverse membership for `bobQueryAssign`: stripping the query bits `I.map z` lands in the
continuation protocol for `assignUpdateList I ρ' z`. -/
public theorem protoLeafPaths_bobQueryAssign_rev {n m : ℕ} {α : Type*}
    (I : List (Fin n)) (a : Fin n → Fin m) (ρ' : PartialAssignment n)
    (cont : PartialAssignment n → Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) α)
    (z : Fin n → Bool) (r : List Bool)
    (hmb : I.map z ++ r ∈ protoLeafPaths (bobQueryAssign I a ρ' cont)) :
    r ∈ protoLeafPaths (cont (assignUpdateList I ρ' z)) := by
  induction I generalizing ρ' with
  | nil => simpa [bobQueryAssign_nil, bobQueryAssign_cons, assignUpdateList_nil,
    assignUpdateList_cons] using hmb
  | cons i tl ih =>
    simp only [bobQueryAssign_cons, protoLeafPaths_bob, List.map_cons, List.cons_append,
      mem_union, mem_image] at hmb ⊢
    cases hzi : z i with
    | false =>
      rw [hzi] at hmb
      simp only [assignUpdateList_cons, hzi]
      rcases hmb with ⟨u', hu', he⟩ | ⟨_, _, he⟩
      · injection he with _ he'; subst he'; exact ih _ hu'
      · cases he
    | true =>
      rw [hzi] at hmb
      simp only [assignUpdateList_cons, hzi]
      rcases hmb with ⟨_, _, he⟩ | ⟨u', hu', he⟩
      · cases he
      · injection he with _ he'; subst he'; exact ih _ hu'

end Helpers

/-- Bundled peeling data and recursive callbacks for an Alice-speaking node `.alice s p₀ p₁`. -/
public structure AliceCtx {n m : ℕ} {α : Type*}
    (hn : 1024 ≤ n) (hm : m = n ^ 30)
    (s : (Fin n → Fin m) → Bool)
    (p₀ p₁ : Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) α)
    (ρ : PartialAssignment n)
    (X : Finset (Fin n → Fin m)) (Y : Finset (Fin n → Fin m → Bool)) where
  hstruct : IsRhoStructured ρ X Y
  hYD : deficiency Y + 5 * ((Protocol.alice s p₀ p₁).depth : ℝ) * Real.logb 2 n +
    ((Protocol.alice s p₀ p₁).depth : ℝ) + (freePos ρ).card ≤ (n : ℝ) ^ (5 / 2 : ℝ)
  /-- Inductive simulation oracle for Alice's `0`-child protocol `p₀`. -/
  rec₀ : ∀ {σ : PartialAssignment n} {X' : Finset (Fin n → Fin m)}
    {Y' : Finset (Fin n → Fin m → Bool)},
    IsRhoStructured σ X' Y' →
    deficiency Y' + 5 * (p₀.depth : ℝ) * Real.logb 2 n + (p₀.depth : ℝ) +
      (freePos σ).card ≤ (n : ℝ) ^ (5 / 2 : ℝ) →
    SimData p₀ σ X' Y'
  /-- Inductive simulation oracle for Alice's `1`-child protocol `p₁`. -/
  rec₁ : ∀ {σ : PartialAssignment n} {X' : Finset (Fin n → Fin m)}
    {Y' : Finset (Fin n → Fin m → Bool)},
    IsRhoStructured σ X' Y' →
    deficiency Y' + 5 * (p₁.depth : ℝ) * Real.logb 2 n + (p₁.depth : ℝ) +
      (freePos σ).card ≤ (n : ℝ) ^ (5 / 2 : ℝ) →
    SimData p₁ σ X' Y'
  /-- Peeled dense pieces covering Alice's `0`-branch `X₀`. -/
  L₀ : List (PeelPiece n m)
  /-- Small uncovered remainder of Alice's `0`-branch `X₀`. -/
  Wrem₀ : Finset (Fin n → Fin m)
  hL₀sub : ∀ q ∈ L₀, q.P ⊆ X.filter fun x => s x = false
  hW₀sub : Wrem₀ ⊆ X.filter fun x => s x = false
  hDisj₀ : ∀ q ∈ L₀, Disjoint q.P Wrem₀
  hPW₀ : L₀.Pairwise fun q q' => Disjoint q.P q'.P
  hcov₀ : ∀ x ∈ X.filter (fun x => s x = false), x ∈ Wrem₀ ∨ ∃ q ∈ L₀, x ∈ q.P
  hprops₀ : ∀ q ∈ L₀, q.I ⊆ freePos ρ ∧ q.P.Nonempty ∧
    (∀ x ∈ q.P, ∀ i ∈ q.I, x i = q.α i) ∧
    IsDense ((m : ℝ) ^ (9 / 10 : ℝ)) (freePos ρ \ q.I) q.P ∧
    0 < q.wBefore ∧ q.wBefore ≤ (X.filter fun x => s x = false).card ∧
    (q.wBefore : ℝ) ≤ (q.P.card : ℝ) * ((m : ℝ) ^ (9 / 10 : ℝ)) ^ q.I.card
  hrem₀ : (Wrem₀.card : ℝ) ≤ (X.card : ℝ) / (2 * (n : ℝ) ^ 5)
  hsqrt₀ : (L₀.map fun q => (q.P.card : ℝ) / Real.sqrt (q.wBefore : ℝ)).sum ≤
    2 * Real.sqrt ((X.filter fun x => s x = false).card : ℝ)
  /-- Peeled dense pieces covering Alice's `1`-branch `X₁`. -/
  L₁ : List (PeelPiece n m)
  /-- Small uncovered remainder of Alice's `1`-branch `X₁`. -/
  Wrem₁ : Finset (Fin n → Fin m)
  hL₁sub : ∀ q ∈ L₁, q.P ⊆ X.filter fun x => s x = true
  hW₁sub : Wrem₁ ⊆ X.filter fun x => s x = true
  hDisj₁ : ∀ q ∈ L₁, Disjoint q.P Wrem₁
  hPW₁ : L₁.Pairwise fun q q' => Disjoint q.P q'.P
  hcov₁ : ∀ x ∈ X.filter (fun x => s x = true), x ∈ Wrem₁ ∨ ∃ q ∈ L₁, x ∈ q.P
  hprops₁ : ∀ q ∈ L₁, q.I ⊆ freePos ρ ∧ q.P.Nonempty ∧
    (∀ x ∈ q.P, ∀ i ∈ q.I, x i = q.α i) ∧
    IsDense ((m : ℝ) ^ (9 / 10 : ℝ)) (freePos ρ \ q.I) q.P ∧
    0 < q.wBefore ∧ q.wBefore ≤ (X.filter fun x => s x = true).card ∧
    (q.wBefore : ℝ) ≤ (q.P.card : ℝ) * ((m : ℝ) ^ (9 / 10 : ℝ)) ^ q.I.card
  hrem₁ : (Wrem₁.card : ℝ) ≤ (X.card : ℝ) / (2 * (n : ℝ) ^ 5)
  hsqrt₁ : (L₁.map fun q => (q.P.card : ℝ) / Real.sqrt (q.wBefore : ℝ)).sum ≤
    2 * Real.sqrt ((X.filter fun x => s x = true).card : ℝ)

/-- Construct `AliceCtx` by peeling `X₀` and `X₁` via `peelPieces`. -/
public noncomputable def mkAliceCtx {n m : ℕ} {α : Type*}
    (hn : 1024 ≤ n) (hm : m = n ^ 30)
    (s : (Fin n → Fin m) → Bool)
    (p₀ p₁ : Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) α)
    {ρ : PartialAssignment n} {X : Finset (Fin n → Fin m)} {Y : Finset (Fin n → Fin m → Bool)}
    (hstruct : IsRhoStructured ρ X Y)
    (hYD : deficiency Y + 5 * ((Protocol.alice s p₀ p₁).depth : ℝ) * Real.logb 2 n +
      ((Protocol.alice s p₀ p₁).depth : ℝ) + (freePos ρ).card ≤ (n : ℝ) ^ (5 / 2 : ℝ))
    (rec₀ : ∀ {σ : PartialAssignment n} {X' : Finset (Fin n → Fin m)}
      {Y' : Finset (Fin n → Fin m → Bool)},
      IsRhoStructured σ X' Y' →
      deficiency Y' + 5 * (p₀.depth : ℝ) * Real.logb 2 n + (p₀.depth : ℝ) +
        (freePos σ).card ≤ (n : ℝ) ^ (5 / 2 : ℝ) →
      SimData p₀ σ X' Y')
    (rec₁ : ∀ {σ : PartialAssignment n} {X' : Finset (Fin n → Fin m)}
      {Y' : Finset (Fin n → Fin m → Bool)},
      IsRhoStructured σ X' Y' →
      deficiency Y' + 5 * (p₁.depth : ℝ) * Real.logb 2 n + (p₁.depth : ℝ) +
        (freePos σ).card ≤ (n : ℝ) ^ (5 / 2 : ℝ) →
      SimData p₁ σ X' Y') :
    AliceCtx hn hm s p₀ p₁ ρ X Y := by
  have hm_pos : (0 : ℝ) < m := by rw [hm]; positivity
  have hτ : (0 : ℝ) < (m : ℝ) ^ (9 / 10 : ℝ) := Real.rpow_pos_of_pos hm_pos _
  have hthresh : (0 : ℝ) ≤ (X.card : ℝ) / (2 * (n : ℝ) ^ 5) := by positivity
  have hP₀ := peelPieces hτ hthresh (freePos ρ) (X.filter fun x => s x = false)
  have hP₁ := peelPieces hτ hthresh (freePos ρ) (X.filter fun x => s x = true)
  exact
    { hstruct := hstruct, hYD := hYD, rec₀ := rec₀, rec₁ := rec₁
      L₀ := hP₀.choose, Wrem₀ := hP₀.choose_spec.choose
      hL₀sub := hP₀.choose_spec.choose_spec.1
      hW₀sub := hP₀.choose_spec.choose_spec.2.1
      hDisj₀ := hP₀.choose_spec.choose_spec.2.2.1
      hPW₀ := hP₀.choose_spec.choose_spec.2.2.2.1
      hcov₀ := hP₀.choose_spec.choose_spec.2.2.2.2.1
      hprops₀ := hP₀.choose_spec.choose_spec.2.2.2.2.2.1
      hrem₀ := hP₀.choose_spec.choose_spec.2.2.2.2.2.2.1
      hsqrt₀ := hP₀.choose_spec.choose_spec.2.2.2.2.2.2.2
      L₁ := hP₁.choose, Wrem₁ := hP₁.choose_spec.choose
      hL₁sub := hP₁.choose_spec.choose_spec.1
      hW₁sub := hP₁.choose_spec.choose_spec.2.1
      hDisj₁ := hP₁.choose_spec.choose_spec.2.2.1
      hPW₁ := hP₁.choose_spec.choose_spec.2.2.2.1
      hcov₁ := hP₁.choose_spec.choose_spec.2.2.2.2.1
      hprops₁ := hP₁.choose_spec.choose_spec.2.2.2.2.2.1
      hrem₁ := hP₁.choose_spec.choose_spec.2.2.2.2.2.2.1
      hsqrt₁ := hP₁.choose_spec.choose_spec.2.2.2.2.2.2.2 }

namespace AliceCtx

variable {n m : ℕ} {α : Type*} {hn : 1024 ≤ n} {hm : m = n ^ 30}
variable {s : (Fin n → Fin m) → Bool}
variable {p₀ p₁ : Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) α}
variable {ρ : PartialAssignment n}
variable {X : Finset (Fin n → Fin m)} {Y : Finset (Fin n → Fin m → Bool)}

/-- Subset of Alice's inputs `X` sending `0` (`false`). -/
@[expose] public def X₀ (_d : AliceCtx hn hm s p₀ p₁ ρ X Y) : Finset (Fin n → Fin m) :=
  X.filter fun x => s x = false

/-- Subset of Alice's inputs `X` sending `1` (`true`). -/
@[expose] public def X₁ (_d : AliceCtx hn hm s p₀ p₁ ρ X Y) : Finset (Fin n → Fin m) :=
  X.filter fun x => s x = true

public theorem hXdisj (d : AliceCtx hn hm s p₀ p₁ ρ X Y) : Disjoint d.X₀ d.X₁ := by
  rw [disjoint_left]; intro x h1 h2
  have a1 := (mem_filter.mp h1).2; have a2 := (mem_filter.mp h2).2
  rw [a1] at a2; cases a2

public theorem hXunion (d : AliceCtx hn hm s p₀ p₁ ρ X Y) : d.X₀ ∪ d.X₁ = X := by
  ext x; simp only [X₀, X₁, mem_union, mem_filter]
  cases s x <;> simp

public theorem hXsplit (d : AliceCtx hn hm s p₀ p₁ ρ X Y) : d.X₀.card + d.X₁.card = X.card := by
  rw [← card_union_of_disjoint d.hXdisj, d.hXunion]

/-- Fiber of Bob's inputs `Y` consistent with partial assignment `σ` on a peeled piece `q`. -/
@[expose] public def Yfiber (_d : AliceCtx hn hm s p₀ p₁ ρ X Y)
    (q : PeelPiece n m) (σ : PartialAssignment n) : Finset (Fin n → Fin m → Bool) :=
  Y.filter fun y => ∀ i ∈ q.I, σ i = some (y i (q.α i))

public theorem hinv_piece (d : AliceCtx hn hm s p₀ p₁ ρ X Y)
    {pb : Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) α} (q : PeelPiece n m)
    (hsub : q.P ⊆ X) (hIF : q.I ⊆ freePos ρ) (hPne : q.P.Nonempty)
    (hfixed : ∀ x ∈ q.P, ∀ i ∈ q.I, x i = q.α i)
    (hdense : IsDense ((m : ℝ) ^ (9 / 10 : ℝ)) (freePos ρ \ q.I) q.P)
    (hdp : pb.depth + 1 ≤ (Protocol.alice s p₀ p₁).depth)
    (σ : PartialAssignment n) (hσ_agree : ∀ i ∉ q.I, σ i = ρ i)
    (hσ_some : ∀ i ∈ q.I, (σ i).isSome)
    (hgood : Y.card ≤ 2 * 2 ^ q.I.card * (d.Yfiber q σ).card) :
    IsRhoStructured σ q.P (d.Yfiber q σ) ∧
    deficiency (d.Yfiber q σ) + 5 * (pb.depth : ℝ) * Real.logb 2 n + (pb.depth : ℝ) +
      (freePos σ).card ≤ (n : ℝ) ^ (5 / 2 : ℝ) := by
  have hYne : (d.Yfiber q σ).Nonempty := by
    by_contra hempty
    have h0 : (d.Yfiber q σ).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hempty)
    rw [h0, mul_zero] at hgood
    have := d.hstruct.2.1.card_pos; omega
  have hfree_eq : freePos σ = freePos ρ \ q.I := by
    ext i; simp only [freePos_eq, mem_sdiff, mem_filter, mem_univ, true_and]
    by_cases hi : i ∈ q.I
    · simp [hi, Option.isSome_iff_ne_none.mp (hσ_some i hi)]
    · simp [hi, hσ_agree i hi]
  have hfix_eq : fixPos σ = fixPos ρ ∪ q.I := by
    ext i; simp only [fixPos_eq, mem_union, mem_filter, mem_univ, true_and]
    by_cases hi : i ∈ q.I
    · simp [hi, hσ_some i hi]
    · simp [hi, hσ_agree i hi]
  have hst : IsRhoStructured σ q.P (d.Yfiber q σ) := by
    refine ⟨hPne, hYne, ?_, ?_, ?_⟩
    · rw [hfree_eq]; exact hdense
    · intro x₁ hx₁ x₂ hx₂ i hi
      rw [hfix_eq] at hi
      rcases mem_union.mp hi with h1 | h2
      · exact d.hstruct.2.2.2.1 x₁ (hsub hx₁) x₂ (hsub hx₂) i h1
      · rw [hfixed x₁ hx₁ i h2, hfixed x₂ hx₂ i h2]
    · intro x hx y hy i bit hσi
      by_cases hi : i ∈ q.I
      · have hfy := (mem_filter.mp hy).2 i hi
        rw [hσi] at hfy
        injection hfy with hbit
        simpa [ind, hfixed x hx i hi] using hbit.symm
      · rw [hσ_agree i hi] at hσi
        exact d.hstruct.2.2.2.2 x (hsub hx) y (filter_subset _ _ hy) i bit hσi
  have hpow : (2 : ℝ) ^ ((q.I.card : ℝ) + 1) = (2 * 2 ^ q.I.card : ℕ) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_one]
    push_cast; ring
  have hdef : deficiency (d.Yfiber q σ) ≤ deficiency Y + (q.I.card : ℝ) + 1 := by
    have h := deficiency_filter_le d.hstruct.2.1 hYne (c := (q.I.card : ℝ) + 1)
      (by rw [hpow]; exact_mod_cast hgood)
    linarith
  have hfree_card : ((freePos σ).card : ℝ) + (q.I.card : ℝ) = ((freePos ρ).card : ℝ) := by
    rw [hfree_eq]; exact_mod_cast card_sdiff_add_card_eq_card hIF
  have hdpR : (pb.depth : ℝ) + 1 ≤ ((Protocol.alice s p₀ p₁).depth : ℝ) := by exact_mod_cast hdp
  have hlogn_nn : 0 ≤ Real.logb 2 n :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ n by omega))
  have hYD' := d.hYD
  exact ⟨hst, by nlinarith⟩

/-- Recursive simulation data for a `0`-branch peeled piece `q` and extension `σ`. -/
@[expose] public noncomputable def childOf₀ (d : AliceCtx hn hm s p₀ p₁ ρ X Y)
    (q : PeelPiece n m) (hq : q ∈ d.L₀) (σ : PartialAssignment n) :
    Option (SimData p₀ σ q.P (d.Yfiber q σ)) := by
  classical
  exact if h : (∀ i ∉ q.I, σ i = ρ i) ∧ (∀ i ∈ q.I, (σ i).isSome) ∧
      Y.card ≤ 2 * 2 ^ q.I.card * (d.Yfiber q σ).card then
    let pr := d.hprops₀ q hq
    have hi := d.hinv_piece (pb := p₀) q ((d.hL₀sub q hq).trans (filter_subset _ _))
      pr.1 pr.2.1 pr.2.2.1 pr.2.2.2.1 (by simp [Protocol.depth]) σ h.1 h.2.1 h.2.2
    some (d.rec₀ hi.1 hi.2)
  else none

/-- Recursive simulation data for a `1`-branch peeled piece `q` and extension `σ`. -/
@[expose] public noncomputable def childOf₁ (d : AliceCtx hn hm s p₀ p₁ ρ X Y)
    (q : PeelPiece n m) (hq : q ∈ d.L₁) (σ : PartialAssignment n) :
    Option (SimData p₁ σ q.P (d.Yfiber q σ)) := by
  classical
  exact if h : (∀ i ∉ q.I, σ i = ρ i) ∧ (∀ i ∈ q.I, (σ i).isSome) ∧
      Y.card ≤ 2 * 2 ^ q.I.card * (d.Yfiber q σ).card then
    let pr := d.hprops₁ q hq
    have hi := d.hinv_piece (pb := p₁) q ((d.hL₁sub q hq).trans (filter_subset _ _))
      pr.1 pr.2.1 pr.2.2.1 pr.2.2.2.1 (by simp [Protocol.depth]) σ h.1 h.2.1 h.2.2
    some (d.rec₁ hi.1 hi.2)
  else none

/-- Switch-case table of refined subprotocols for Alice's `0`-branch pieces. -/
@[expose] public noncomputable def cases₀ (d : AliceCtx hn hm s p₀ p₁ ρ X Y) :
    List (Finset (Fin n → Fin m) × Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) Unit) :=
  d.L₀.attach.map fun ⟨q, hq⟩ =>
    (q.P, bobQueryAssign q.I.toList q.α ρ fun σ =>
      match d.childOf₀ q hq σ with | some c => c.pBar | none => protoMapUnit p₀)

/-- Switch-case table of refined subprotocols for Alice's `1`-branch pieces. -/
@[expose] public noncomputable def cases₁ (d : AliceCtx hn hm s p₀ p₁ ρ X Y) :
    List (Finset (Fin n → Fin m) × Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) Unit) :=
  d.L₁.attach.map fun ⟨q, hq⟩ =>
    (q.P, bobQueryAssign q.I.toList q.α ρ fun σ =>
      match d.childOf₁ q hq σ with | some c => c.pBar | none => protoMapUnit p₁)

/-- Refined subprotocol on Alice's `0`-branch. -/
@[expose] public noncomputable def pBar₀ (d : AliceCtx hn hm s p₀ p₁ ρ X Y) :
    Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) Unit :=
  aliceSwitch d.cases₀ (protoMapUnit p₀)

/-- Refined subprotocol on Alice's `1`-branch. -/
@[expose] public noncomputable def pBar₁ (d : AliceCtx hn hm s p₀ p₁ ρ X Y) :
    Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) Unit :=
  aliceSwitch d.cases₁ (protoMapUnit p₁)

/-- Combined refined protocol at an Alice node. -/
@[expose] public noncomputable def pBar (d : AliceCtx hn hm s p₀ p₁ ρ X Y) :
    Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) Unit :=
  .alice s d.pBar₀ d.pBar₁

/-- Potential increment `log₂(|X| / wBefore)` associated with a peeled piece `q`. -/
@[expose] public noncomputable def ΔS (_d : AliceCtx hn hm s p₀ p₁ ρ X Y)
    (q : PeelPiece n m) : ℝ :=
  Real.logb 2 ((X.card : ℝ) / (q.wBefore : ℝ))

public theorem hΔS_nn (d : AliceCtx hn hm s p₀ p₁ ρ X Y)
    (q : PeelPiece n m) (hw : 0 < q.wBefore) (hle : q.wBefore ≤ X.card) :
    0 ≤ d.ΔS q := by
  dsimp only [ΔS]
  apply Real.logb_nonneg (by norm_num)
  rw [one_le_div (by exact_mod_cast hw)]; exact_mod_cast hle

/-- Total number of peeled pieces across Alice's `0`- and `1`-branches. -/
@[expose] public def N (d : AliceCtx hn hm s p₀ p₁ ρ X Y) : ℕ :=
  d.L₀.length + d.L₁.length

/-- Mixture weights over the `N` peeled pieces and the abort remainder. -/
@[expose] public noncomputable def w (d : AliceCtx hn hm s p₀ p₁ ρ X Y) :
    Fin (d.N + 1) → ℝ := fun idx =>
  if h0 : idx.1 < d.L₀.length then ((d.L₀[idx.1]'h0).P.card : ℝ) / (X.card : ℝ)
  else if h1 : idx.1 < d.N then
    ((d.L₁[idx.1 - d.L₀.length]'(by dsimp [N] at h1; omega)).P.card : ℝ) / (X.card : ℝ)
  else ((d.Wrem₀.card + d.Wrem₁.card : ℕ) : ℝ) / (X.card : ℝ)

public theorem hw (d : AliceCtx hn hm s p₀ p₁ ρ X Y) (idx : Fin (d.N + 1)) : 0 ≤ d.w idx := by
  dsimp only [w]; split_ifs <;> positivity

public theorem hwsum (d : AliceCtx hn hm s p₀ p₁ ρ X Y) :
    ∑ idx : Fin (d.N + 1), d.w idx = 1 := by
  have hXpos : (0 : ℝ) < X.card := by exact_mod_cast d.hstruct.1.card_pos
  have hsum₀ : (d.L₀.map fun q => q.P.card).sum + d.Wrem₀.card = d.X₀.card :=
    peelPieces_card_sum d.X₀ d.Wrem₀ d.L₀ d.hL₀sub d.hW₀sub d.hDisj₀ d.hPW₀ d.hcov₀
  have hsum₁ : (d.L₁.map fun q => q.P.card).sum + d.Wrem₁.card = d.X₁.card :=
    peelPieces_card_sum d.X₁ d.Wrem₁ d.L₁ d.hL₁sub d.hW₁sub d.hDisj₁ d.hPW₁ d.hcov₁
  have hXsp := d.hXsplit
  have hsplit_sum : ∑ idx : Fin (d.N + 1), d.w idx =
      (∑ j : Fin d.L₀.length, ((d.L₀[j.1]'j.2).P.card : ℝ) / (X.card : ℝ)) +
      (∑ j : Fin d.L₁.length, ((d.L₁[j.1]'j.2).P.card : ℝ) / (X.card : ℝ)) +
      ((d.Wrem₀.card + d.Wrem₁.card : ℕ) : ℝ) / (X.card : ℝ) := by
    rw [Fin.sum_univ_castSucc]
    have hlast : d.w (Fin.last d.N) =
        ((d.Wrem₀.card + d.Wrem₁.card : ℕ) : ℝ) / (X.card : ℝ) := by
      simp only [w, Fin.val_last, N, lt_self_iff_false, ↓reduceDIte]
      have : ¬ (d.L₀.length + d.L₁.length < d.L₀.length) := by omega
      simp [this]
    rw [hlast]; congr 1
    change ∑ i : Fin (d.L₀.length + d.L₁.length), d.w i.castSucc = _
    rw [Fin.sum_univ_add]
    congr 1
    · refine sum_congr rfl fun j _ => ?_
      simp [w, j.2]
    · refine sum_congr rfl fun j _ => ?_
      have h1 : ¬ (d.L₀.length + j.1 < d.L₀.length) := by omega
      have h2 : d.L₀.length + j.1 < d.N := by dsimp [N]; omega
      simp [w, h1, h2]
  rw [hsplit_sum, ← sum_div, ← sum_div, ← add_div, ← add_div]
  have hL₀sum : ∑ j : Fin d.L₀.length, ((d.L₀[j.1]'j.2).P.card : ℝ) =
      (((d.L₀.map fun q => q.P.card).sum : ℕ) : ℝ) := by
    rw [← Nat.cast_sum]; congr 1
    rw [← Fin.sum_univ_getElem (l := d.L₀.map fun q => q.P.card)]
    exact Fintype.sum_equiv (finCongr (List.length_map _).symm) _ _ fun j => by simp
  have hL₁sum : ∑ j : Fin d.L₁.length, ((d.L₁[j.1]'j.2).P.card : ℝ) =
      (((d.L₁.map fun q => q.P.card).sum : ℕ) : ℝ) := by
    rw [← Nat.cast_sum]; congr 1
    rw [← Fin.sum_univ_getElem (l := d.L₁.map fun q => q.P.card)]
    exact Fintype.sum_equiv (finCongr (List.length_map _).symm) _ _ fun j => by simp
  rw [hL₀sum, hL₁sum]
  have hnum : (((d.L₀.map fun q => q.P.card).sum : ℕ) : ℝ) +
      (((d.L₁.map fun q => q.P.card).sum : ℕ) : ℝ) +
      ((d.Wrem₀.card + d.Wrem₁.card : ℕ) : ℝ) = (X.card : ℝ) := by
    rw [← Nat.cast_add, ← Nat.cast_add]; congr 1; omega
  rw [hnum, div_self hXpos.ne']

/-- Transcript prefix encoding branch bit `b`, piece index `j`, and queried bits of `σ` on
`Ilist`. -/
@[expose] public def pathOf (b : Bool) (j : ℕ) (Ilist : List (Fin n))
    (σ : PartialAssignment n) : List Bool :=
  b :: (switchPrefix j ++ Ilist.map fun i => (σ i).getD false)

/-- Untruncated simulation branch tree indexed by peeled piece or abort remainder. -/
@[expose] public noncomputable def rawBranch (d : AliceCtx hn hm s p₀ p₁ ρ X Y) :
    Fin (d.N + 1) → RandDT n (Option (List Bool)) := fun idx =>
  if h0 : idx.1 < d.L₀.length then
    let q := d.L₀[idx.1]'h0
    let hq : q ∈ d.L₀ := List.getElem_mem h0
    randQueryAssign q.I.toList ρ fun σ =>
      match d.childOf₀ q hq σ with
      | some c => c.rawT.map (Option.map (pathOf false idx.1 q.I.toList σ ++ ·))
      | none => .leaf none
  else if h1 : idx.1 < d.N then
    let j := idx.1 - d.L₀.length
    have hj : j < d.L₁.length := by dsimp [N] at h1; omega
    let q := d.L₁[j]'hj
    let hq : q ∈ d.L₁ := List.getElem_mem hj
    randQueryAssign q.I.toList ρ fun σ =>
      match d.childOf₁ q hq σ with
      | some c => c.rawT.map (Option.map (pathOf true j q.I.toList σ ++ ·))
      | none => .leaf none
  else .leaf none

/-- Budget-truncated simulation branch tree indexed by potential budget `b` and piece index. -/
@[expose] public noncomputable def truncBranch (d : AliceCtx hn hm s p₀ p₁ ρ X Y) :
    ℝ → Fin (d.N + 1) → RandDT n (Option (List Bool)) := fun b idx => by
  classical
  exact if h0 : idx.1 < d.L₀.length then
    let q := d.L₀[idx.1]'h0
    let hq : q ∈ d.L₀ := List.getElem_mem h0
    if d.ΔS q ≤ b then
      randQueryAssign q.I.toList ρ fun σ =>
        match d.childOf₀ q hq σ with
        | some c =>
          (c.truncT (b - d.ΔS q)).map (Option.map (pathOf false idx.1 q.I.toList σ ++ ·))
        | none => .leaf none
    else .leaf none
  else if h1 : idx.1 < d.N then
    let j := idx.1 - d.L₀.length
    have hj : j < d.L₁.length := by dsimp [N] at h1; omega
    let q := d.L₁[j]'hj
    let hq : q ∈ d.L₁ := List.getElem_mem hj
    if d.ΔS q ≤ b then
      randQueryAssign q.I.toList ρ fun σ =>
        match d.childOf₁ q hq σ with
        | some c => (c.truncT (b - d.ΔS q)).map (Option.map (pathOf true j q.I.toList σ ++ ·))
        | none => .leaf none
    else .leaf none
  else .leaf none

/-- Partial assignment attached to transcripts of `d.pBar`. -/
@[expose] public noncomputable def ρOf (d : AliceCtx hn hm s p₀ p₁ ρ X Y) :
    List Bool → PartialAssignment n
  | false :: t1 =>
    match parseSwitch t1 with
    | some (j, t2) =>
      if hj : j < d.L₀.length then
        let q := d.L₀[j]'hj
        let σ := applyBits q.I.toList (t2.take q.I.toList.length) ρ
        match d.childOf₀ q (List.getElem_mem hj) σ with
        | some c => c.ρOf (t2.drop q.I.toList.length)
        | none => ρ
      else ρ
    | none => ρ
  | true :: t1 =>
    match parseSwitch t1 with
    | some (j, t2) =>
      if hj : j < d.L₁.length then
        let q := d.L₁[j]'hj
        let σ := applyBits q.I.toList (t2.take q.I.toList.length) ρ
        match d.childOf₁ q (List.getElem_mem hj) σ with
        | some c => c.ρOf (t2.drop q.I.toList.length)
        | none => ρ
      else ρ
    | none => ρ
  | [] => ρ

/-- Accumulated potential attached to transcripts of `d.pBar`. -/
@[expose] public noncomputable def potOf (d : AliceCtx hn hm s p₀ p₁ ρ X Y) :
    List Bool → ℝ
  | false :: t1 =>
    match parseSwitch t1 with
    | some (j, t2) =>
      if hj : j < d.L₀.length then
        let q := d.L₀[j]'hj
        let σ := applyBits q.I.toList (t2.take q.I.toList.length) ρ
        match d.childOf₀ q (List.getElem_mem hj) σ with
        | some c => d.ΔS q + c.potOf (t2.drop q.I.toList.length)
        | none => 0
      else 0
    | none => 0
  | true :: t1 =>
    match parseSwitch t1 with
    | some (j, t2) =>
      if hj : j < d.L₁.length then
        let q := d.L₁[j]'hj
        let σ := applyBits q.I.toList (t2.take q.I.toList.length) ρ
        match d.childOf₁ q (List.getElem_mem hj) σ with
        | some c => d.ΔS q + c.potOf (t2.drop q.I.toList.length)
        | none => 0
      else 0
    | none => 0
  | [] => 0

public theorem hpath_bits (q : PeelPiece n m) (ρ : PartialAssignment n) (z : Fin n → Bool) :
    q.I.toList.map (fun i => (assignUpdateList q.I.toList ρ z i).getD false) =
      q.I.toList.map z := by
  refine List.map_congr_left fun i hi => ?_
  rw [assignUpdateList_apply]; simp [hi]

public theorem hdecode₀ (d : AliceCtx hn hm s p₀ p₁ ρ X Y)
    (j : ℕ) (hj : j < d.L₀.length) (z : Fin n → Bool) (t' : List Bool)
    (c : SimData p₀ (assignUpdateList (d.L₀[j]'hj).I.toList ρ z) (d.L₀[j]'hj).P
      (d.Yfiber (d.L₀[j]'hj) (assignUpdateList (d.L₀[j]'hj).I.toList ρ z)))
    (hc : d.childOf₀ (d.L₀[j]'hj) (List.getElem_mem hj)
      (assignUpdateList (d.L₀[j]'hj).I.toList ρ z) = some c) :
    d.ρOf (pathOf false j (d.L₀[j]'hj).I.toList
        (assignUpdateList (d.L₀[j]'hj).I.toList ρ z) ++ t') = c.ρOf t' ∧
    d.potOf (pathOf false j (d.L₀[j]'hj).I.toList
        (assignUpdateList (d.L₀[j]'hj).I.toList ρ z) ++ t') =
      d.ΔS (d.L₀[j]'hj) + c.potOf t' := by
  have hnd := Finset.nodup_toList (d.L₀[j]'hj).I
  have hb := hpath_bits (d.L₀[j]'hj) ρ z
  have htake : ((d.L₀[j]'hj).I.toList.map z ++ t').take (d.L₀[j]'hj).I.toList.length =
      (d.L₀[j]'hj).I.toList.map z := by
    rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  have hdrop : ((d.L₀[j]'hj).I.toList.map z ++ t').drop (d.L₀[j]'hj).I.toList.length = t' := by
    rw [List.drop_append_of_le_length (by simp)]; simp
  simp only [pathOf, List.cons_append, List.append_assoc, ρOf, potOf, parseSwitch_switchPrefix,
    hj, ↓reduceDIte]
  rw [hb, htake, hdrop, applyBits_map (d.L₀[j]'hj).I.toList hnd ρ z, hc]
  exact ⟨rfl, rfl⟩

public theorem hdecode₁ (d : AliceCtx hn hm s p₀ p₁ ρ X Y)
    (j : ℕ) (hj : j < d.L₁.length) (z : Fin n → Bool) (t' : List Bool)
    (c : SimData p₁ (assignUpdateList (d.L₁[j]'hj).I.toList ρ z) (d.L₁[j]'hj).P
      (d.Yfiber (d.L₁[j]'hj) (assignUpdateList (d.L₁[j]'hj).I.toList ρ z)))
    (hc : d.childOf₁ (d.L₁[j]'hj) (List.getElem_mem hj)
      (assignUpdateList (d.L₁[j]'hj).I.toList ρ z) = some c) :
    d.ρOf (pathOf true j (d.L₁[j]'hj).I.toList
        (assignUpdateList (d.L₁[j]'hj).I.toList ρ z) ++ t') = c.ρOf t' ∧
    d.potOf (pathOf true j (d.L₁[j]'hj).I.toList
        (assignUpdateList (d.L₁[j]'hj).I.toList ρ z) ++ t') =
      d.ΔS (d.L₁[j]'hj) + c.potOf t' := by
  have hnd := Finset.nodup_toList (d.L₁[j]'hj).I
  have hb := hpath_bits (d.L₁[j]'hj) ρ z
  have htake : ((d.L₁[j]'hj).I.toList.map z ++ t').take (d.L₁[j]'hj).I.toList.length =
      (d.L₁[j]'hj).I.toList.map z := by
    rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  have hdrop : ((d.L₁[j]'hj).I.toList.map z ++ t').drop (d.L₁[j]'hj).I.toList.length = t' := by
    rw [List.drop_append_of_le_length (by simp)]; simp
  simp only [pathOf, List.cons_append, List.append_assoc, ρOf, potOf, parseSwitch_switchPrefix,
    hj, ↓reduceDIte]
  rw [hb, htake, hdrop, applyBits_map (d.L₁[j]'hj).I.toList hnd ρ z, hc]
  exact ⟨rfl, rfl⟩

public theorem hcases₀_sub (d : AliceCtx hn hm s p₀ p₁ ρ X Y) :
    ∀ c ∈ d.cases₀, c.1 ⊆ d.X₀ := by
  intro c hc; obtain ⟨⟨q, hq⟩, _, rfl⟩ := List.mem_map.mp hc; exact d.hL₀sub q hq

public theorem hcases₁_sub (d : AliceCtx hn hm s p₀ p₁ ρ X Y) :
    ∀ c ∈ d.cases₁, c.1 ⊆ d.X₁ := by
  intro c hc; obtain ⟨⟨q, hq⟩, _, rfl⟩ := List.mem_map.mp hc; exact d.hL₁sub q hq

public theorem hcases₀_PW (d : AliceCtx hn hm s p₀ p₁ ρ X Y) :
    d.cases₀.Pairwise fun a b => Disjoint a.1 b.1 := by
  have hPW := d.hPW₀
  rw [List.pairwise_iff_getElem] at hPW ⊢
  intro i j hi hj hij
  simp only [cases₀, List.length_map, List.length_attach] at hi hj
  simp only [cases₀, List.getElem_map, List.getElem_attach]
  exact hPW i j hi hj hij

public theorem hcases₁_PW (d : AliceCtx hn hm s p₀ p₁ ρ X Y) :
    d.cases₁.Pairwise fun a b => Disjoint a.1 b.1 := by
  have hPW := d.hPW₁
  rw [List.pairwise_iff_getElem] at hPW ⊢
  intro i j hi hj hij
  simp only [cases₁, List.length_map, List.length_attach] at hi hj
  simp only [cases₁, List.getElem_map, List.getElem_attach]
  exact hPW i j hi hj hij

public theorem hYfiber_eq (d : AliceCtx hn hm s p₀ p₁ ρ X Y)
    (q : PeelPiece n m) (z : Fin n → Bool) :
    d.Yfiber q (assignUpdateList q.I.toList ρ z) =
      Y.filter fun y => ∀ i ∈ q.I.toList, y i (q.α i) = z i := by
  ext y
  simp only [Yfiber, mem_filter, assignUpdateList_apply, Finset.mem_toList]
  constructor
  · rintro ⟨hy, h⟩; refine ⟨hy, fun i hi => ?_⟩
    have := h i hi; simp [hi] at this; exact this.symm
  · rintro ⟨hy, h⟩; refine ⟨hy, fun i hi => ?_⟩
    simp [hi, (h i hi).symm]

public theorem hRef (d : AliceCtx hn hm s p₀ p₁ ρ X Y) :
    IsRefinementOn X Y d.pBar (.alice s p₀ p₁) := by
  intro t ht
  simp only [pBar, protoLeafPaths_alice, mem_union, mem_image] at ht
  rcases ht with ⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩
  · have h0 : IsRefinementOn d.X₀ Y d.pBar₀ p₀ :=
      isRefinementOn_aliceSwitch d.cases₀ (protoMapUnit p₀) d.X₀ Y p₀ d.hcases₀_sub d.hcases₀_PW
        (fun c hc => by
          obtain ⟨⟨q, hq⟩, _, rfl⟩ := List.mem_map.mp hc
          refine isRefinementOn_bobQueryAssign q.I.toList (Finset.nodup_toList q.I) q.α ρ _
            q.P Y p₀ fun z => ?_
          rw [← d.hYfiber_eq q z]
          cases hch : d.childOf₀ q hq (assignUpdateList q.I.toList ρ z) with
          | none => exact isRefinementOn_mapUnit _ _ p₀
          | some cd => exact cd.hRef)
        (fun A' _ => isRefinementOn_mapUnit A' Y p₀)
    obtain ⟨t'', ht'', h1, h2⟩ := h0 t' ht'
    exact ⟨false :: t'', mem_union_left _ (mem_image.mpr ⟨t'', ht'', rfl⟩), h1, h2⟩
  · have h1r : IsRefinementOn d.X₁ Y d.pBar₁ p₁ :=
      isRefinementOn_aliceSwitch d.cases₁ (protoMapUnit p₁) d.X₁ Y p₁ d.hcases₁_sub d.hcases₁_PW
        (fun c hc => by
          obtain ⟨⟨q, hq⟩, _, rfl⟩ := List.mem_map.mp hc
          refine isRefinementOn_bobQueryAssign q.I.toList (Finset.nodup_toList q.I) q.α ρ _
            q.P Y p₁ fun z => ?_
          rw [← d.hYfiber_eq q z]
          cases hch : d.childOf₁ q hq (assignUpdateList q.I.toList ρ z) with
          | none => exact isRefinementOn_mapUnit _ _ p₁
          | some cd => exact cd.hRef)
        (fun A' _ => isRefinementOn_mapUnit A' Y p₁)
    obtain ⟨t'', ht'', h1, h2⟩ := h1r t' ht'
    exact ⟨true :: t'', mem_union_right _ (mem_image.mpr ⟨t'', ht'', rfl⟩), h1, h2⟩

public theorem hcases₀_get (d : AliceCtx hn hm s p₀ p₁ ρ X Y)
    (j : ℕ) (hj : j < d.L₀.length) :
    d.cases₀[j]'(by simpa [cases₀] using hj) =
      ((d.L₀[j]'hj).P, bobQueryAssign (d.L₀[j]'hj).I.toList (d.L₀[j]'hj).α ρ fun σ =>
        match d.childOf₀ (d.L₀[j]'hj) (List.getElem_mem hj) σ with
        | some c => c.pBar | none => protoMapUnit p₀) := by
  have hj' : j < d.L₀.attach.length := by simpa using hj
  have h1 : d.cases₀[j]'(by simpa [cases₀] using hj) = _ := List.getElem_map _
  rw [h1]
  have hx := List.getElem_attach hj'
  generalize d.L₀.attach[j]'hj' = x at hx ⊢
  subst hx
  refine Prod.ext rfl (congrArg (bobQueryAssign _ _ _) (funext fun σ => ?_))
  cases d.childOf₀ (d.L₀[j]'hj) (List.getElem_mem hj) σ <;> rfl

public theorem hcases₁_get (d : AliceCtx hn hm s p₀ p₁ ρ X Y)
    (j : ℕ) (hj : j < d.L₁.length) :
    d.cases₁[j]'(by simpa [cases₁] using hj) =
      ((d.L₁[j]'hj).P, bobQueryAssign (d.L₁[j]'hj).I.toList (d.L₁[j]'hj).α ρ fun σ =>
        match d.childOf₁ (d.L₁[j]'hj) (List.getElem_mem hj) σ with
        | some c => c.pBar | none => protoMapUnit p₁) := by
  have hj' : j < d.L₁.attach.length := by simpa using hj
  have h1 : d.cases₁[j]'(by simpa [cases₁] using hj) = _ := List.getElem_map _
  rw [h1]
  have hx := List.getElem_attach hj'
  generalize d.L₁.attach[j]'hj' = x at hx ⊢
  subst hx
  refine Prod.ext rfl (congrArg (bobQueryAssign _ _ _) (funext fun σ => ?_))
  cases d.childOf₁ (d.L₁[j]'hj) (List.getElem_mem hj) σ <;> rfl

public theorem hrect₀ (d : AliceCtx hn hm s p₀ p₁ ρ X Y)
    (j : ℕ) (hj : j < d.L₀.length) (z : Fin n → Bool) (t' : List Bool)
    (c : SimData p₀ (assignUpdateList (d.L₀[j]'hj).I.toList ρ z) (d.L₀[j]'hj).P
      (d.Yfiber (d.L₀[j]'hj) (assignUpdateList (d.L₀[j]'hj).I.toList ρ z)))
    (hc : d.childOf₀ (d.L₀[j]'hj) (List.getElem_mem hj)
      (assignUpdateList (d.L₀[j]'hj).I.toList ρ z) = some c) :
    protoRectAux d.pBar X Y (pathOf false j (d.L₀[j]'hj).I.toList
        (assignUpdateList (d.L₀[j]'hj).I.toList ρ z) ++ t') =
      protoRectAux c.pBar (d.L₀[j]'hj).P
        (d.Yfiber (d.L₀[j]'hj) (assignUpdateList (d.L₀[j]'hj).I.toList ρ z)) t' := by
  have hjc : j < d.cases₀.length := by simpa [cases₀] using hj
  have hb := hpath_bits (d.L₀[j]'hj) ρ z
  simp only [pathOf, List.cons_append, List.append_assoc, pBar, pBar₀, protoRectAux_alice_false]
  have hX0 : X.filter (fun x => s x = false) = d.X₀ := rfl
  rw [hX0, protoRectAux_aliceSwitch_get d.cases₀ _ d.X₀ Y d.hcases₀_sub d.hcases₀_PW hjc,
    d.hcases₀_get j hj, hb, protoRectAux_bobQueryAssign, ← d.hYfiber_eq (d.L₀[j]'hj) z, hc]

public theorem hrect₁ (d : AliceCtx hn hm s p₀ p₁ ρ X Y)
    (j : ℕ) (hj : j < d.L₁.length) (z : Fin n → Bool) (t' : List Bool)
    (c : SimData p₁ (assignUpdateList (d.L₁[j]'hj).I.toList ρ z) (d.L₁[j]'hj).P
      (d.Yfiber (d.L₁[j]'hj) (assignUpdateList (d.L₁[j]'hj).I.toList ρ z)))
    (hc : d.childOf₁ (d.L₁[j]'hj) (List.getElem_mem hj)
      (assignUpdateList (d.L₁[j]'hj).I.toList ρ z) = some c) :
    protoRectAux d.pBar X Y (pathOf true j (d.L₁[j]'hj).I.toList
        (assignUpdateList (d.L₁[j]'hj).I.toList ρ z) ++ t') =
      protoRectAux c.pBar (d.L₁[j]'hj).P
        (d.Yfiber (d.L₁[j]'hj) (assignUpdateList (d.L₁[j]'hj).I.toList ρ z)) t' := by
  have hjc : j < d.cases₁.length := by simpa [cases₁] using hj
  have hb := hpath_bits (d.L₁[j]'hj) ρ z
  simp only [pathOf, List.cons_append, List.append_assoc, pBar, pBar₁, protoRectAux_alice_true]
  have hX1 : X.filter (fun x => s x = true) = d.X₁ := rfl
  rw [hX1, protoRectAux_aliceSwitch_get d.cases₁ _ d.X₁ Y d.hcases₁_sub d.hcases₁_PW hjc,
    d.hcases₁_get j hj, hb, protoRectAux_bobQueryAssign, ← d.hYfiber_eq (d.L₁[j]'hj) z, hc]

public theorem hpath_mem₀ (d : AliceCtx hn hm s p₀ p₁ ρ X Y)
    (j : ℕ) (hj : j < d.L₀.length) (z : Fin n → Bool) (t' : List Bool)
    (c : SimData p₀ (assignUpdateList (d.L₀[j]'hj).I.toList ρ z) (d.L₀[j]'hj).P
      (d.Yfiber (d.L₀[j]'hj) (assignUpdateList (d.L₀[j]'hj).I.toList ρ z)))
    (hc : d.childOf₀ (d.L₀[j]'hj) (List.getElem_mem hj)
      (assignUpdateList (d.L₀[j]'hj).I.toList ρ z) = some c)
    (ht' : t' ∈ protoLeafPaths c.pBar) :
    pathOf false j (d.L₀[j]'hj).I.toList
      (assignUpdateList (d.L₀[j]'hj).I.toList ρ z) ++ t' ∈ protoLeafPaths d.pBar := by
  have hjc : j < d.cases₀.length := by simpa [cases₀] using hj
  have hb := hpath_bits (d.L₀[j]'hj) ρ z
  simp only [pathOf, List.cons_append, List.append_assoc, pBar, pBar₀, protoLeafPaths_alice]
  refine mem_union_left _ (mem_image.mpr ⟨_, ?_, rfl⟩)
  refine protoLeafPaths_aliceSwitch_get d.cases₀ _ hjc ?_
  rw [d.hcases₀_get j hj, hb]
  exact protoLeafPaths_bobQueryAssign_mem (d.L₀[j]'hj).I.toList (d.L₀[j]'hj).α ρ _ z
    (by simpa [hc] using ht')

public theorem hpath_mem₁ (d : AliceCtx hn hm s p₀ p₁ ρ X Y)
    (j : ℕ) (hj : j < d.L₁.length) (z : Fin n → Bool) (t' : List Bool)
    (c : SimData p₁ (assignUpdateList (d.L₁[j]'hj).I.toList ρ z) (d.L₁[j]'hj).P
      (d.Yfiber (d.L₁[j]'hj) (assignUpdateList (d.L₁[j]'hj).I.toList ρ z)))
    (hc : d.childOf₁ (d.L₁[j]'hj) (List.getElem_mem hj)
      (assignUpdateList (d.L₁[j]'hj).I.toList ρ z) = some c)
    (ht' : t' ∈ protoLeafPaths c.pBar) :
    pathOf true j (d.L₁[j]'hj).I.toList
      (assignUpdateList (d.L₁[j]'hj).I.toList ρ z) ++ t' ∈ protoLeafPaths d.pBar := by
  have hjc : j < d.cases₁.length := by simpa [cases₁] using hj
  have hb := hpath_bits (d.L₁[j]'hj) ρ z
  simp only [pathOf, List.cons_append, List.append_assoc, pBar, pBar₁, protoLeafPaths_alice]
  refine mem_union_right _ (mem_image.mpr ⟨_, ?_, rfl⟩)
  refine protoLeafPaths_aliceSwitch_get d.cases₁ _ hjc ?_
  rw [d.hcases₁_get j hj, hb]
  exact protoLeafPaths_bobQueryAssign_mem (d.L₁[j]'hj).I.toList (d.L₁[j]'hj).α ρ _ z
    (by simpa [hc] using ht')

public theorem hPotNN (d : AliceCtx hn hm s p₀ p₁ ρ X Y) (t : List Bool) : 0 ≤ d.potOf t := by
  cases t with
  | nil => exact le_rfl
  | cons bit t1 =>
    cases bit <;> dsimp only [potOf]
    · cases parseSwitch t1 with
      | none => exact le_rfl
      | some p =>
        by_cases hj : p.1 < d.L₀.length
        · simp only [hj, ↓reduceDIte]
          cases hc : d.childOf₀ (d.L₀[p.1]'hj) (List.getElem_mem hj) _ with
          | none => exact le_rfl
          | some c =>
            have pr := d.hprops₀ _ (List.getElem_mem hj)
            have h1 := d.hΔS_nn _ pr.2.2.2.2.1
              (pr.2.2.2.2.2.1.trans (card_le_card (filter_subset _ _)))
            linarith [c.hPotNN (p.2.drop (d.L₀[p.1]'hj).I.toList.length)]
        · simp [hj]
    · cases parseSwitch t1 with
      | none => exact le_rfl
      | some p =>
        by_cases hj : p.1 < d.L₁.length
        · simp only [hj, ↓reduceDIte]
          cases hc : d.childOf₁ (d.L₁[p.1]'hj) (List.getElem_mem hj) _ with
          | none => exact le_rfl
          | some c =>
            have pr := d.hprops₁ _ (List.getElem_mem hj)
            have h1 := d.hΔS_nn _ pr.2.2.2.2.1
              (pr.2.2.2.2.2.1.trans (card_le_card (filter_subset _ _)))
            linarith [c.hPotNN (p.2.drop (d.L₁[p.1]'hj).I.toList.length)]
        · simp [hj]

public theorem hLeaf (d : AliceCtx hn hm s p₀ p₁ ρ X Y)
    (b : ℝ) (t : List Bool) (_hb : 0 ≤ b)
    (hmem : randLeafMem (some t) (.branch d.w d.hw d.hwsum (d.truncBranch b))) :
    t ∈ protoLeafPaths d.pBar ∧
    IsRhoStructured (d.ρOf t) (protoRectAux d.pBar X Y t).1 (protoRectAux d.pBar X Y t).2 ∧
    deficiency (protoRectAux d.pBar X Y t).2 ≤ (n : ℝ) ^ (5 / 2 : ℝ) ∧
    projDeficiency (freePos (d.ρOf t)) (protoRectAux d.pBar X Y t).1 ≤
      projDeficiency (freePos ρ) X + d.potOf t ∧
    d.potOf t ≤ b := by
  classical
  obtain ⟨idx, hidx⟩ := hmem
  dsimp only [truncBranch] at hidx
  by_cases h0 : idx.1 < d.L₀.length
  · simp only [h0, ↓reduceDIte] at hidx
    set q := d.L₀[idx.1]'h0
    split_ifs at hidx with hΔ
    · obtain ⟨z, hz⟩ :=
        randLeafMem_randQueryAssign q.I.toList (Finset.nodup_toList q.I) ρ _ (some t) hidx
      set σ := assignUpdateList q.I.toList ρ z
      cases hc : d.childOf₀ q (List.getElem_mem h0) σ with
      | none => rw [hc] at hz; cases hz
      | some c =>
        rw [hc] at hz
        obtain ⟨o, ho, hoeq⟩ := (randLeafMem_map_iff _ _ _).mp hz
        cases o with
        | none => cases hoeq
        | some t' =>
          simp only [Option.map_some, Option.some.injEq] at hoeq; subst hoeq
          obtain ⟨hl1, hl2, hl3, hl4, hl5⟩ := c.hLeaf (b - d.ΔS q) t' (by linarith) ho
          obtain ⟨hρeq, hpoteq⟩ := d.hdecode₀ idx.1 h0 z t' c hc
          have hreq := d.hrect₀ idx.1 h0 z t' c hc
          have pr := d.hprops₀ q (List.getElem_mem h0)
          have hfree_eq : freePos σ = freePos ρ \ q.I := by
            rw [show σ = extendAssign ρ q.I z by
              simpa [Finset.toList_toFinset] using assignUpdateList_eq_extendAssign q.I.toList ρ z]
            exact freePos_extendAssign ρ q.I z
          have hstep := projDeficiency_peel_step hn hm pr.1 d.hstruct.1 pr.2.1
            pr.2.2.2.2.1 pr.2.2.2.2.2.2
          have hlogn_nn : 0 ≤ Real.logb 2 n :=
            Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ n by omega))
          refine ⟨d.hpath_mem₀ idx.1 h0 z t' c hc hl1, ?_, ?_, ?_, ?_⟩
          · rw [hρeq, hreq]; exact hl2
          · rw [hreq]; exact hl3
          · rw [hρeq, hreq, hpoteq]
            rw [hfree_eq] at hl4
            have : 0 ≤ 3 * (q.I.card : ℝ) * Real.logb 2 n := by positivity
            dsimp only [ΔS] at *; linarith
          · rw [hpoteq]; linarith
    · cases hidx
  · simp only [h0, ↓reduceDIte] at hidx
    by_cases h1 : idx.1 < d.N
    · simp only [h1, ↓reduceDIte] at hidx
      set j := idx.1 - d.L₀.length
      have hj : j < d.L₁.length := by dsimp [N] at h1; omega
      set q := d.L₁[j]'hj
      split_ifs at hidx with hΔ
      · obtain ⟨z, hz⟩ :=
          randLeafMem_randQueryAssign q.I.toList (Finset.nodup_toList q.I) ρ _ (some t) hidx
        set σ := assignUpdateList q.I.toList ρ z
        cases hc : d.childOf₁ q (List.getElem_mem hj) σ with
        | none => rw [hc] at hz; cases hz
        | some c =>
          rw [hc] at hz
          obtain ⟨o, ho, hoeq⟩ := (randLeafMem_map_iff _ _ _).mp hz
          cases o with
          | none => cases hoeq
          | some t' =>
            simp only [Option.map_some, Option.some.injEq] at hoeq; subst hoeq
            obtain ⟨hl1, hl2, hl3, hl4, hl5⟩ := c.hLeaf (b - d.ΔS q) t' (by linarith) ho
            obtain ⟨hρeq, hpoteq⟩ := d.hdecode₁ j hj z t' c hc
            have hreq := d.hrect₁ j hj z t' c hc
            have pr := d.hprops₁ q (List.getElem_mem hj)
            have hfree_eq : freePos σ = freePos ρ \ q.I := by
              rw [show σ = extendAssign ρ q.I z by
                simpa [Finset.toList_toFinset] using
                  assignUpdateList_eq_extendAssign q.I.toList ρ z]
              exact freePos_extendAssign ρ q.I z
            have hstep := projDeficiency_peel_step hn hm pr.1 d.hstruct.1 pr.2.1
              pr.2.2.2.2.1 pr.2.2.2.2.2.2
            have hlogn_nn : 0 ≤ Real.logb 2 n :=
              Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ n by omega))
            refine ⟨d.hpath_mem₁ j hj z t' c hc hl1, ?_, ?_, ?_, ?_⟩
            · rw [hρeq, hreq]; exact hl2
            · rw [hreq]; exact hl3
            · rw [hρeq, hreq, hpoteq]
              rw [hfree_eq] at hl4
              have : 0 ≤ 3 * (q.I.card : ℝ) * Real.logb 2 n := by positivity
              dsimp only [ΔS] at *; linarith
            · rw [hpoteq]; linarith
      · cases hidx
    · simp only [h1, ↓reduceDIte] at hidx; cases hidx

private theorem rawBranch_support (d : AliceCtx hn hm s p₀ p₁ ρ X Y)
    (z : Fin n → Bool) (hz : ConsistentWith z ρ) (t : List Bool)
    (ht : ((RandDT.branch d.w d.hw d.hwsum d.rawBranch).evalPMF z) (some t) ≠ 0) :
    (∃ (j : ℕ) (hj : j < d.L₀.length) (c : SimData p₀ (assignUpdateList (d.L₀[j]'hj).I.toList ρ z)
        (d.L₀[j]'hj).P (d.Yfiber (d.L₀[j]'hj) (assignUpdateList (d.L₀[j]'hj).I.toList ρ z)))
        (t' : List Bool),
      d.childOf₀ (d.L₀[j]'hj) (List.getElem_mem hj)
        (assignUpdateList (d.L₀[j]'hj).I.toList ρ z) = some c ∧
      t = pathOf false j (d.L₀[j]'hj).I.toList
        (assignUpdateList (d.L₀[j]'hj).I.toList ρ z) ++ t' ∧
      ConsistentWith z (assignUpdateList (d.L₀[j]'hj).I.toList ρ z) ∧
      c.rawT.evalPMF z (some t') ≠ 0) ∨
    (∃ (j : ℕ) (hj : j < d.L₁.length) (c : SimData p₁ (assignUpdateList (d.L₁[j]'hj).I.toList ρ z)
        (d.L₁[j]'hj).P (d.Yfiber (d.L₁[j]'hj) (assignUpdateList (d.L₁[j]'hj).I.toList ρ z)))
        (t' : List Bool),
      d.childOf₁ (d.L₁[j]'hj) (List.getElem_mem hj)
        (assignUpdateList (d.L₁[j]'hj).I.toList ρ z) = some c ∧
      t = pathOf true j (d.L₁[j]'hj).I.toList
        (assignUpdateList (d.L₁[j]'hj).I.toList ρ z) ++ t' ∧
      ConsistentWith z (assignUpdateList (d.L₁[j]'hj).I.toList ρ z) ∧
      c.rawT.evalPMF z (some t') ≠ 0) := by
  simp only [RandDT.evalPMF_branch, PMF.bind_apply, tsum_fintype] at ht
  have hex : ∃ idx : Fin (d.N + 1), (d.rawBranch idx).evalPMF z (some t) ≠ 0 := by
    by_contra hall; push Not at hall
    apply ht; exact sum_eq_zero fun idx _ => by simp [hall idx]
  obtain ⟨idx, hidx⟩ := hex
  dsimp only [rawBranch] at hidx
  by_cases h0 : idx.1 < d.L₀.length
  · left
    simp only [h0, ↓reduceDIte, randQueryAssign_evalPMF] at hidx
    set q := d.L₀[idx.1]'h0
    set σ := assignUpdateList q.I.toList ρ z
    cases hc : d.childOf₀ q (List.getElem_mem h0) σ with
    | none => rw [hc] at hidx; simp [RandDT.evalPMF_leaf] at hidx
    | some c =>
      rw [hc, RandDT.evalPMF_map, PMF.map_apply] at hidx
      have hex' : ∃ o, some t = Option.map (pathOf false idx.1 q.I.toList σ ++ ·) o ∧
          c.rawT.evalPMF z o ≠ 0 := by
        by_contra hall; push Not at hall
        apply hidx; refine tsum_eq_zero_iff.mpr fun o => ?_
        by_cases he : some t = Option.map (pathOf false idx.1 q.I.toList σ ++ ·) o
        · have h0' := hall o he; dsimp only [q] at he ⊢; simp [he, h0']
        · dsimp only [q] at he ⊢; simp [he]
      obtain ⟨o, hoeq, ho⟩ := hex'
      cases o with
      | none => cases hoeq
      | some t' =>
        simp only [Option.map_some, Option.some.injEq] at hoeq
        have hzσ : ConsistentWith z σ := by
          rw [show σ = extendAssign ρ q.I z by
            simpa [Finset.toList_toFinset] using assignUpdateList_eq_extendAssign q.I.toList ρ z]
          exact (consistentWith_extendAssign_iff ρ (d.hprops₀ q (List.getElem_mem h0)).1 z z).mpr
            ⟨hz, fun _ _ => rfl⟩
        exact ⟨idx.1, h0, c, t', hc, hoeq, hzσ, ho⟩
  · simp only [h0, ↓reduceDIte] at hidx
    by_cases h1 : idx.1 < d.N
    · right
      simp only [h1, ↓reduceDIte, randQueryAssign_evalPMF] at hidx
      set j := idx.1 - d.L₀.length
      have hj : j < d.L₁.length := by dsimp [N] at h1; omega
      set q := d.L₁[j]'hj
      set σ := assignUpdateList q.I.toList ρ z
      cases hc : d.childOf₁ q (List.getElem_mem hj) σ with
      | none => rw [hc] at hidx; simp [RandDT.evalPMF_leaf] at hidx
      | some c =>
        rw [hc, RandDT.evalPMF_map, PMF.map_apply] at hidx
        have hex' : ∃ o, some t = Option.map (pathOf true j q.I.toList σ ++ ·) o ∧
            c.rawT.evalPMF z o ≠ 0 := by
          by_contra hall; push Not at hall
          apply hidx; refine tsum_eq_zero_iff.mpr fun o => ?_
          by_cases he : some t = Option.map (pathOf true j q.I.toList σ ++ ·) o
          · have h0' := hall o he; dsimp only [q, j] at he ⊢; simp [he, h0']
          · dsimp only [q, j] at he ⊢; simp [he]
        obtain ⟨o, hoeq, ho⟩ := hex'
        cases o with
        | none => cases hoeq
        | some t' =>
          simp only [Option.map_some, Option.some.injEq] at hoeq
          have hzσ : ConsistentWith z σ := by
            rw [show σ = extendAssign ρ q.I z by
              simpa [Finset.toList_toFinset] using
                assignUpdateList_eq_extendAssign q.I.toList ρ z]
            exact (consistentWith_extendAssign_iff ρ
              (d.hprops₁ q (List.getElem_mem hj)).1 z z).mpr ⟨hz, fun _ _ => rfl⟩
          exact ⟨j, hj, c, t', hc, hoeq, hzσ, ho⟩
    · simp only [h1, ↓reduceDIte] at hidx; simp [RandDT.evalPMF_leaf] at hidx

public theorem hCons (d : AliceCtx hn hm s p₀ p₁ ρ X Y)
    (z : Fin n → Bool) (hz : ConsistentWith z ρ) (t : List Bool)
    (ht : ((RandDT.branch d.w d.hw d.hwsum d.rawBranch).evalPMF z) (some t) ≠ 0) :
    ConsistentWith z (d.ρOf t) := by
  rcases d.rawBranch_support z hz t ht with
    ⟨j, hj, c, t', hc, rfl, hzσ, ho⟩ | ⟨j, hj, c, t', hc, rfl, hzσ, ho⟩
  · rw [(d.hdecode₀ j hj z t' c hc).1]; exact c.hCons z hzσ t' ho
  · rw [(d.hdecode₁ j hj z t' c hc).1]; exact c.hCons z hzσ t' ho

public theorem hRawLeaf (d : AliceCtx hn hm s p₀ p₁ ρ X Y)
    (z : Fin n → Bool) (hz : ConsistentWith z ρ) (t : List Bool)
    (ht : ((RandDT.branch d.w d.hw d.hwsum d.rawBranch).evalPMF z) (some t) ≠ 0) :
    t ∈ protoLeafPaths d.pBar := by
  rcases d.rawBranch_support z hz t ht with
    ⟨j, hj, c, t', hc, rfl, hzσ, ho⟩ | ⟨j, hj, c, t', hc, rfl, hzσ, ho⟩
  · exact d.hpath_mem₀ j hj z t' c hc (c.hRawLeaf z hzσ t' ho)
  · exact d.hpath_mem₁ j hj z t' c hc (c.hRawLeaf z hzσ t' ho)

public theorem hDepth (d : AliceCtx hn hm s p₀ p₁ ρ X Y) (b : ℝ) (hb : 0 ≤ b) :
    ((RandDT.branch d.w d.hw d.hwsum (d.truncBranch b)).depth : ℝ) * (3 * Real.logb 2 n) ≤
      projDeficiency (freePos ρ) X + b := by
  classical
  have hm1 : 1 ≤ m := by rw [hm]; exact Nat.one_le_pow 30 n (by omega)
  have hlogn_pos : 0 < 3 * Real.logb 2 n := by
    have : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have := Real.logb_pos (by norm_num : (1 : ℝ) < 2) this
    linarith
  have hpd0 : 0 ≤ projDeficiency (freePos ρ) X :=
    projDeficiency_nonneg_of_fixed hm1 d.hstruct.1 d.hstruct.2.2.2.1
  simp only [RandDT.depth_branch]
  suffices hbranch : ∀ idx : Fin (d.N + 1),
      ((d.truncBranch b idx).depth : ℝ) * (3 * Real.logb 2 n) ≤
        projDeficiency (freePos ρ) X + b by
    have hne_u : (univ : Finset (Fin (d.N + 1))).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
    obtain ⟨idx₀, _, hmax⟩ := exists_mem_eq_sup univ hne_u fun idx => (d.truncBranch b idx).depth
    rw [hmax]; exact hbranch idx₀
  intro idx
  dsimp only [truncBranch]
  by_cases h0 : idx.1 < d.L₀.length
  · simp only [h0, ↓reduceDIte]
    set q := d.L₀[idx.1]'h0
    split_ifs with hΔ
    · have pr := d.hprops₀ q (List.getElem_mem h0)
      have hstep := projDeficiency_peel_step hn hm pr.1 d.hstruct.1 pr.2.1
        pr.2.2.2.2.1 pr.2.2.2.2.2.2
      have hpd_q : 0 ≤ projDeficiency (freePos ρ \ q.I) q.P := by
        let hσ0 := extendAssign ρ q.I (fun _ => false)
        have hfr : freePos hσ0 = freePos ρ \ q.I := freePos_extendAssign ρ q.I _
        rw [← hfr]
        apply projDeficiency_nonneg_of_fixed hm1 pr.2.1
        intro x₁ hx₁ x₂ hx₂ i hi
        rw [fixPos_extendAssign] at hi
        rcases mem_union.mp hi with h1 | h2
        · exact d.hstruct.2.2.2.1 x₁
            ((d.hL₀sub q (List.getElem_mem h0)).trans (filter_subset _ _) hx₁)
            x₂ ((d.hL₀sub q (List.getElem_mem h0)).trans (filter_subset _ _) hx₂) i h1
        · rw [pr.2.2.1 x₁ hx₁ i h2, pr.2.2.1 x₂ hx₂ i h2]
      let dChild :=
        ⌊(projDeficiency (freePos ρ \ q.I) q.P + (b - d.ΔS q)) / (3 * Real.logb 2 n)⌋₊
      let fChild : PartialAssignment n → RandDT n (Option (List Bool)) := fun σ =>
        match d.childOf₀ q (List.getElem_mem h0) σ with
        | some c => (c.truncT (b - d.ΔS q)).map (Option.map (pathOf false idx.1 q.I.toList σ ++ ·))
        | none => .leaf none
      have hcd : ∀ z : Fin n → Bool, (fChild (assignUpdateList q.I.toList ρ z)).depth ≤ dChild :=
        fun z => by
          dsimp only [fChild]
          cases hc : d.childOf₀ q (List.getElem_mem h0) (assignUpdateList q.I.toList ρ z) with
          | none => simp [RandDT.depth_leaf]
          | some c =>
            rw [RandDT.depth_map]
            have h1 := c.hDepth (b - d.ΔS q) (by linarith)
            have hfr : freePos (assignUpdateList q.I.toList ρ z) = freePos ρ \ q.I := by
              rw [assignUpdateList_eq_extendAssign, Finset.toList_toFinset, freePos_extendAssign]
            rw [hfr] at h1
            exact Nat.le_floor ((le_div_iff₀ hlogn_pos).mpr h1)
      have hqdep := randQueryAssign_depth q.I.toList (Finset.nodup_toList q.I) ρ fChild dChild hcd
      rw [Finset.length_toList] at hqdep
      have hqdepR : ((randQueryAssign q.I.toList ρ fChild).depth : ℝ) ≤
          (q.I.card : ℝ) + (dChild : ℝ) := by exact_mod_cast hqdep
      have hfl : (dChild : ℝ) * (3 * Real.logb 2 n) ≤
          projDeficiency (freePos ρ \ q.I) q.P + (b - d.ΔS q) := by
        have hnn : 0 ≤ (projDeficiency (freePos ρ \ q.I) q.P + (b - d.ΔS q)) /
            (3 * Real.logb 2 n) := div_nonneg (by dsimp only [q] at hΔ ⊢; linarith) hlogn_pos.le
        exact (le_div_iff₀ hlogn_pos).mp (Nat.floor_le hnn)
      calc ((randQueryAssign q.I.toList ρ fChild).depth : ℝ) * (3 * Real.logb 2 n)
          ≤ ((q.I.card : ℝ) + (dChild : ℝ)) * (3 * Real.logb 2 n) :=
            mul_le_mul_of_nonneg_right hqdepR hlogn_pos.le
        _ = 3 * (q.I.card : ℝ) * Real.logb 2 n + (dChild : ℝ) * (3 * Real.logb 2 n) := by ring
        _ ≤ 3 * (q.I.card : ℝ) * Real.logb 2 n +
              (projDeficiency (freePos ρ \ q.I) q.P + (b - d.ΔS q)) := by linarith
        _ ≤ projDeficiency (freePos ρ) X + b := by dsimp only [ΔS] at *; linarith
    · simp only [RandDT.depth_leaf, Nat.cast_zero, zero_mul]; linarith
  · simp only [h0, ↓reduceDIte]
    by_cases h1 : idx.1 < d.N
    · simp only [h1, ↓reduceDIte]
      set j := idx.1 - d.L₀.length
      have hj : j < d.L₁.length := by dsimp [N] at h1; omega
      set q := d.L₁[j]'hj
      split_ifs with hΔ
      · have pr := d.hprops₁ q (List.getElem_mem hj)
        have hstep := projDeficiency_peel_step hn hm pr.1 d.hstruct.1 pr.2.1
          pr.2.2.2.2.1 pr.2.2.2.2.2.2
        have hpd_q : 0 ≤ projDeficiency (freePos ρ \ q.I) q.P := by
          let hσ0 := extendAssign ρ q.I (fun _ => false)
          have hfr : freePos hσ0 = freePos ρ \ q.I := freePos_extendAssign ρ q.I _
          rw [← hfr]
          apply projDeficiency_nonneg_of_fixed hm1 pr.2.1
          intro x₁ hx₁ x₂ hx₂ i hi
          rw [fixPos_extendAssign] at hi
          rcases mem_union.mp hi with h1' | h2
          · exact d.hstruct.2.2.2.1 x₁
              ((d.hL₁sub q (List.getElem_mem hj)).trans (filter_subset _ _) hx₁)
              x₂ ((d.hL₁sub q (List.getElem_mem hj)).trans (filter_subset _ _) hx₂) i h1'
          · rw [pr.2.2.1 x₁ hx₁ i h2, pr.2.2.1 x₂ hx₂ i h2]
        let dChild :=
          ⌊(projDeficiency (freePos ρ \ q.I) q.P + (b - d.ΔS q)) / (3 * Real.logb 2 n)⌋₊
        let fChild : PartialAssignment n → RandDT n (Option (List Bool)) := fun σ =>
          match d.childOf₁ q (List.getElem_mem hj) σ with
          | some c => (c.truncT (b - d.ΔS q)).map (Option.map (pathOf true j q.I.toList σ ++ ·))
          | none => .leaf none
        have hcd : ∀ z : Fin n → Bool,
            (fChild (assignUpdateList q.I.toList ρ z)).depth ≤ dChild := fun z => by
          dsimp only [fChild]
          cases hc : d.childOf₁ q (List.getElem_mem hj) (assignUpdateList q.I.toList ρ z) with
          | none => simp [RandDT.depth_leaf]
          | some c =>
            rw [RandDT.depth_map]
            have h1' := c.hDepth (b - d.ΔS q) (by linarith)
            have hfr : freePos (assignUpdateList q.I.toList ρ z) = freePos ρ \ q.I := by
              rw [assignUpdateList_eq_extendAssign, Finset.toList_toFinset, freePos_extendAssign]
            rw [hfr] at h1'
            exact Nat.le_floor ((le_div_iff₀ hlogn_pos).mpr h1')
        have hqdep := randQueryAssign_depth q.I.toList (Finset.nodup_toList q.I) ρ fChild dChild hcd
        rw [Finset.length_toList] at hqdep
        have hqdepR : ((randQueryAssign q.I.toList ρ fChild).depth : ℝ) ≤
            (q.I.card : ℝ) + (dChild : ℝ) := by exact_mod_cast hqdep
        have hfl : (dChild : ℝ) * (3 * Real.logb 2 n) ≤
            projDeficiency (freePos ρ \ q.I) q.P + (b - d.ΔS q) := by
          have hnn : 0 ≤ (projDeficiency (freePos ρ \ q.I) q.P + (b - d.ΔS q)) /
              (3 * Real.logb 2 n) := div_nonneg (by dsimp only [q] at hΔ ⊢; linarith) hlogn_pos.le
          exact (le_div_iff₀ hlogn_pos).mp (Nat.floor_le hnn)
        calc ((randQueryAssign q.I.toList ρ fChild).depth : ℝ) * (3 * Real.logb 2 n)
            ≤ ((q.I.card : ℝ) + (dChild : ℝ)) * (3 * Real.logb 2 n) :=
              mul_le_mul_of_nonneg_right hqdepR hlogn_pos.le
          _ = 3 * (q.I.card : ℝ) * Real.logb 2 n + (dChild : ℝ) * (3 * Real.logb 2 n) := by ring
          _ ≤ 3 * (q.I.card : ℝ) * Real.logb 2 n +
                (projDeficiency (freePos ρ \ q.I) q.P + (b - d.ΔS q)) := by linarith
          _ ≤ projDeficiency (freePos ρ) X + b := by dsimp only [ΔS] at *; linarith
      · simp only [RandDT.depth_leaf, Nat.cast_zero, zero_mul]; linarith
    · simp only [h1, ↓reduceDIte, RandDT.depth_leaf, Nat.cast_zero, zero_mul]; linarith

public theorem hTruncEq (d : AliceCtx hn hm s p₀ p₁ ρ X Y)
    (z : Fin n → Bool) (hz : ConsistentWith z ρ) (b : ℝ) (_hb : 0 ≤ b) (t : List Bool) :
    ((RandDT.branch d.w d.hw d.hwsum (d.truncBranch b)).evalPMF z) (some t) =
      if d.potOf t ≤ b then
        ((RandDT.branch d.w d.hw d.hwsum d.rawBranch).evalPMF z) (some t)
      else 0 := by
  classical
  simp only [RandDT.evalPMF_branch, PMF.bind_apply, tsum_fintype]
  have hterm : ∀ idx : Fin (d.N + 1),
      (d.truncBranch b idx).evalPMF z (some t) =
        if d.potOf t ≤ b then (d.rawBranch idx).evalPMF z (some t) else 0 := by
    intro idx
    dsimp only [truncBranch, rawBranch]
    by_cases h0 : idx.1 < d.L₀.length
    · simp only [h0, ↓reduceDIte]
      set q := d.L₀[idx.1]'h0
      set σ := assignUpdateList q.I.toList ρ z
      split_ifs with hΔ hpot
      · simp only [randQueryAssign_evalPMF]
        cases hc : d.childOf₀ q (List.getElem_mem h0) σ with
        | none => simp [RandDT.evalPMF_leaf]
        | some c =>
          rw [RandDT.evalPMF_map, RandDT.evalPMF_map, PMF.map_apply, PMF.map_apply]
          refine tsum_congr fun o => ?_
          cases o with
          | none => simp
          | some t' =>
            by_cases he : t = pathOf false idx.1 q.I.toList σ ++ t'
            · subst he
              have hpot' := (d.hdecode₀ idx.1 h0 z t' c hc).2
              have hzσ : ConsistentWith z σ := by
                rw [show σ = extendAssign ρ q.I z by
                  simpa [Finset.toList_toFinset] using
                    assignUpdateList_eq_extendAssign q.I.toList ρ z]
                exact (consistentWith_extendAssign_iff ρ
                  (d.hprops₀ q (List.getElem_mem h0)).1 z z).mpr ⟨hz, fun _ _ => rfl⟩
              have hc_le : c.potOf t' ≤ b - d.ΔS q := by linarith
              have hteq := c.hTruncEq z hzσ (b - d.ΔS q) (by linarith) t'
              dsimp only [q, σ] at hteq hc_le ⊢
              simp [hteq, hc_le]
            · dsimp only [q, σ] at he ⊢
              simp [Option.map_some, he]
      · simp only [randQueryAssign_evalPMF]
        cases hc : d.childOf₀ q (List.getElem_mem h0) σ with
        | none => simp [RandDT.evalPMF_leaf]
        | some c =>
          rw [RandDT.evalPMF_map, PMF.map_apply]
          refine tsum_eq_zero_iff.mpr fun o => ?_
          cases o with
          | none => simp
          | some t' =>
            by_cases he : t = pathOf false idx.1 q.I.toList σ ++ t'
            · subst he
              have hpot' := (d.hdecode₀ idx.1 h0 z t' c hc).2
              have hzσ : ConsistentWith z σ := by
                rw [show σ = extendAssign ρ q.I z by
                  simpa [Finset.toList_toFinset] using
                    assignUpdateList_eq_extendAssign q.I.toList ρ z]
                exact (consistentWith_extendAssign_iff ρ
                  (d.hprops₀ q (List.getElem_mem h0)).1 z z).mpr ⟨hz, fun _ _ => rfl⟩
              have hc_gt : ¬ c.potOf t' ≤ b - d.ΔS q := by linarith
              have hteq := c.hTruncEq z hzσ (b - d.ΔS q) (by linarith) t'
              dsimp only [q, σ] at hteq hc_gt ⊢
              simp [hteq, hc_gt]
            · dsimp only [q, σ] at he ⊢
              simp [Option.map_some, he]
      · simp only [randQueryAssign_evalPMF]
        cases hc : d.childOf₀ q (List.getElem_mem h0) σ with
        | none => rfl
        | some c =>
          simp only [RandDT.evalPMF_leaf, PMF.pure_apply, reduceCtorEq, ↓reduceIte,
            RandDT.evalPMF_map, PMF.map_apply]
          symm; refine tsum_eq_zero_iff.mpr fun o => ?_
          cases o with
          | none => simp
          | some t' =>
            by_cases he : t = pathOf false idx.1 q.I.toList σ ++ t'
            · subst he
              have hpot' := (d.hdecode₀ idx.1 h0 z t' c hc).2
              have hnn := c.hPotNN t'
              linarith
            · dsimp only [q, σ] at he ⊢
              simp [Option.map_some, he]
      · simp [RandDT.evalPMF_leaf]
    · simp only [h0, ↓reduceDIte]
      by_cases h1 : idx.1 < d.N
      · simp only [h1, ↓reduceDIte]
        set j := idx.1 - d.L₀.length
        have hj : j < d.L₁.length := by dsimp [N] at h1; omega
        set q := d.L₁[j]'hj
        set σ := assignUpdateList q.I.toList ρ z
        split_ifs with hΔ hpot
        · simp only [randQueryAssign_evalPMF]
          cases hc : d.childOf₁ q (List.getElem_mem hj) σ with
          | none => simp [RandDT.evalPMF_leaf]
          | some c =>
            rw [RandDT.evalPMF_map, RandDT.evalPMF_map, PMF.map_apply, PMF.map_apply]
            refine tsum_congr fun o => ?_
            cases o with
            | none => simp
            | some t' =>
              by_cases he : t = pathOf true j q.I.toList σ ++ t'
              · subst he
                have hpot' := (d.hdecode₁ j hj z t' c hc).2
                have hzσ : ConsistentWith z σ := by
                  rw [show σ = extendAssign ρ q.I z by
                    simpa [Finset.toList_toFinset] using
                      assignUpdateList_eq_extendAssign q.I.toList ρ z]
                  exact (consistentWith_extendAssign_iff ρ
                    (d.hprops₁ q (List.getElem_mem hj)).1 z z).mpr ⟨hz, fun _ _ => rfl⟩
                have hc_le : c.potOf t' ≤ b - d.ΔS q := by linarith
                have hteq := c.hTruncEq z hzσ (b - d.ΔS q) (by linarith) t'
                dsimp only [q, σ, j] at hteq hc_le ⊢
                simp [hteq, hc_le]
              · dsimp only [q, σ, j] at he ⊢
                simp [Option.map_some, he]
        · simp only [randQueryAssign_evalPMF]
          cases hc : d.childOf₁ q (List.getElem_mem hj) σ with
          | none => simp [RandDT.evalPMF_leaf]
          | some c =>
            rw [RandDT.evalPMF_map, PMF.map_apply]
            refine tsum_eq_zero_iff.mpr fun o => ?_
            cases o with
            | none => simp
            | some t' =>
              by_cases he : t = pathOf true j q.I.toList σ ++ t'
              · subst he
                have hpot' := (d.hdecode₁ j hj z t' c hc).2
                have hzσ : ConsistentWith z σ := by
                  rw [show σ = extendAssign ρ q.I z by
                    simpa [Finset.toList_toFinset] using
                      assignUpdateList_eq_extendAssign q.I.toList ρ z]
                  exact (consistentWith_extendAssign_iff ρ
                    (d.hprops₁ q (List.getElem_mem hj)).1 z z).mpr ⟨hz, fun _ _ => rfl⟩
                have hc_gt : ¬ c.potOf t' ≤ b - d.ΔS q := by linarith
                have hteq := c.hTruncEq z hzσ (b - d.ΔS q) (by linarith) t'
                dsimp only [q, σ, j] at hteq hc_gt ⊢
                simp [hteq, hc_gt]
              · dsimp only [q, σ, j] at he ⊢
                simp [Option.map_some, he]
        · simp only [randQueryAssign_evalPMF]
          cases hc : d.childOf₁ q (List.getElem_mem hj) σ with
          | none => rfl
          | some c =>
            simp only [RandDT.evalPMF_leaf, PMF.pure_apply, reduceCtorEq, ↓reduceIte,
              RandDT.evalPMF_map, PMF.map_apply]
            symm; refine tsum_eq_zero_iff.mpr fun o => ?_
            cases o with
            | none => simp
            | some t' =>
              by_cases he : t = pathOf true j q.I.toList σ ++ t'
              · subst he
                have hpot' := (d.hdecode₁ j hj z t' c hc).2
                have hnn := c.hPotNN t'
                linarith
              · dsimp only [q, σ, j] at he ⊢
                simp [Option.map_some, he]
        · simp [RandDT.evalPMF_leaf]
      · simp only [h1, ↓reduceDIte, RandDT.evalPMF_leaf, PMF.pure_apply, reduceCtorEq, ↓reduceIte]
        split_ifs <;> rfl
  simp_rw [hterm]
  split_ifs <;> simp

/-! ### Semantic characterization lemmas -/

public theorem N_eq (d : AliceCtx hn hm s p₀ p₁ ρ X Y) :
    d.N = d.L₀.length + d.L₁.length := rfl

public theorem ΔS_eq (d : AliceCtx hn hm s p₀ p₁ ρ X Y) (q : PeelPiece n m) :
    d.ΔS q = Real.logb 2 ((X.card : ℝ) / (q.wBefore : ℝ)) := rfl

public theorem pBar_eq (d : AliceCtx hn hm s p₀ p₁ ρ X Y) :
    d.pBar = .alice s d.pBar₀ d.pBar₁ := rfl

public theorem pBar₀_eq (d : AliceCtx hn hm s p₀ p₁ ρ X Y) :
    d.pBar₀ = aliceSwitch d.cases₀ (protoMapUnit p₀) := rfl

public theorem pBar₁_eq (d : AliceCtx hn hm s p₀ p₁ ρ X Y) :
    d.pBar₁ = aliceSwitch d.cases₁ (protoMapUnit p₁) := rfl

public theorem cases₀_eq (d : AliceCtx hn hm s p₀ p₁ ρ X Y) :
    d.cases₀ = d.L₀.attach.map fun ⟨q, hq⟩ =>
      (q.P, bobQueryAssign q.I.toList q.α ρ fun σ =>
        match d.childOf₀ q hq σ with | some c => c.pBar | none => protoMapUnit p₀) := rfl

public theorem cases₁_eq (d : AliceCtx hn hm s p₀ p₁ ρ X Y) :
    d.cases₁ = d.L₁.attach.map fun ⟨q, hq⟩ =>
      (q.P, bobQueryAssign q.I.toList q.α ρ fun σ =>
        match d.childOf₁ q hq σ with | some c => c.pBar | none => protoMapUnit p₁) := rfl

public theorem pathOf_eq (b : Bool) (j : ℕ) (Ilist : List (Fin n)) (σ : PartialAssignment n) :
    pathOf b j Ilist σ = b :: (switchPrefix j ++ Ilist.map fun i => (σ i).getD false) := rfl

public theorem w_eq (d : AliceCtx hn hm s p₀ p₁ ρ X Y) (idx : Fin (d.N + 1)) :
    d.w idx =
      if h0 : idx.1 < d.L₀.length then ((d.L₀[idx.1]'h0).P.card : ℝ) / (X.card : ℝ)
      else if h1 : idx.1 < d.N then
        ((d.L₁[idx.1 - d.L₀.length]'(by dsimp [N] at h1; omega)).P.card : ℝ) / (X.card : ℝ)
      else ((d.Wrem₀.card + d.Wrem₁.card : ℕ) : ℝ) / (X.card : ℝ) := rfl

public theorem rawBranch_eq (d : AliceCtx hn hm s p₀ p₁ ρ X Y) (idx : Fin (d.N + 1)) :
    d.rawBranch idx =
      if h0 : idx.1 < d.L₀.length then
        let q := d.L₀[idx.1]'h0
        let hq : q ∈ d.L₀ := List.getElem_mem h0
        randQueryAssign q.I.toList ρ fun σ =>
          match d.childOf₀ q hq σ with
          | some c => c.rawT.map (Option.map (pathOf false idx.1 q.I.toList σ ++ ·))
          | none => .leaf none
      else if h1 : idx.1 < d.N then
        let j := idx.1 - d.L₀.length
        have hj : j < d.L₁.length := by dsimp [N] at h1; omega
        let q := d.L₁[j]'hj
        let hq : q ∈ d.L₁ := List.getElem_mem hj
        randQueryAssign q.I.toList ρ fun σ =>
          match d.childOf₁ q hq σ with
          | some c => c.rawT.map (Option.map (pathOf true j q.I.toList σ ++ ·))
          | none => .leaf none
      else .leaf none := rfl

public theorem childOf₀_isSome_of (d : AliceCtx hn hm s p₀ p₁ ρ X Y)
    {q : PeelPiece n m} (hq : q ∈ d.L₀) {σ : PartialAssignment n}
    (h1 : ∀ i ∉ q.I, σ i = ρ i) (h2 : ∀ i ∈ q.I, (σ i).isSome)
    (h3 : Y.card ≤ 2 * 2 ^ q.I.card * (d.Yfiber q σ).card) :
    ∃ c, d.childOf₀ q hq σ = some c := by
  dsimp only [childOf₀]
  rw [dite_eq_left ⟨h1, h2, h3⟩]
  exact ⟨_, rfl⟩

public theorem childOf₁_isSome_of (d : AliceCtx hn hm s p₀ p₁ ρ X Y)
    {q : PeelPiece n m} (hq : q ∈ d.L₁) {σ : PartialAssignment n}
    (h1 : ∀ i ∉ q.I, σ i = ρ i) (h2 : ∀ i ∈ q.I, (σ i).isSome)
    (h3 : Y.card ≤ 2 * 2 ^ q.I.card * (d.Yfiber q σ).card) :
    ∃ c, d.childOf₁ q hq σ = some c := by
  dsimp only [childOf₁]
  rw [dite_eq_left ⟨h1, h2, h3⟩]
  exact ⟨_, rfl⟩

end AliceCtx

end Papers.lipics_stacs_2019_59
