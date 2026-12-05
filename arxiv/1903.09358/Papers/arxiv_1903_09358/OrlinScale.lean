module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pankaj K. Agarwal, Hsien-Chih Chang, Allen
   Xiao, "Efficient Algorithms for Geometric Partial Matching", arXiv:1903.09358,
   https://arxiv.org/abs/1903.09358. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1903_09358.OrlinCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orlin Residual Path Pushing, Cut Bounds, and Edge Contraction (Section 4.1)

Formalizes single-augmentation and edge-contraction primitives for Orlin's excess-scaling algorithm
(`α = 3 / 4`) on the uncapacitated bipartite transportation network (`main.tex:1141-1178`).

## Main definitions

* `OrlinArc`, `pushArc`, `pushPath`: directed residual arcs and pushing `Δ` along a path.
* `IsContractedAugPath`: simple admissible active-excess-to-active-deficit path on `bipComps F_C`.
* `contractFlow`: zeroes an edge's uncontracted flow upon contraction into `F_C`.

## Main results

* `length_contractedAugPath_le`: any simple contracted augmenting path has length `≤ 2 * r`.
* `orlinPosExcess_pushPath_le`: each `Δ`-augmentation drops `orlinPosExcess` by at least `Δ / 2`.
* `orlinSetImb_pushPath_cut_bound`: any single-straddling cut changes by at most `3 * Δ` per
  augmentation.
* `pushPath_preserves_flow`: `pushPath` preserves nonnegativity, `Δ`-integrality, vanishing on
  `F_C`, and `0`-optimality.
* `orlinPosExcess_contract_le`: contracting an edge between distinct components never increases
  `orlinPosExcess`.
-/

namespace Papers.arxiv_1903_09358

public section

variable {r n : ℕ}

/-! ### Residual Arcs, Path Pushing, and Path Length `≤ 2 * r` -/

/-- A directed residual arc in the uncapacitated bipartite network. -/
inductive OrlinArc (r n : ℕ) : Type
  /-- Forward arc `a → b` increasing `f a b` by `+Δ`. -/
  | fwd (a : Fin r) (b : Fin n)
  /-- Backward arc `b → a` decreasing `f a b` by `-Δ`. -/
  | bwd (a : Fin r) (b : Fin n)
  deriving DecidableEq

/-- Underlying undirected bipartite pair `(a, b)` of an `OrlinArc`. -/
@[expose] def OrlinArc.edge : OrlinArc r n → Fin r × Fin n
  | .fwd a b => (a, b)
  | .bwd a b => (a, b)

@[simp] theorem OrlinArc.edge_fwd (a : Fin r) (b : Fin n) : (OrlinArc.fwd a b).edge = (a, b) := rfl
@[simp] theorem OrlinArc.edge_bwd (a : Fin r) (b : Fin n) : (OrlinArc.bwd a b).edge = (a, b) := rfl

/-- Tail vertex of an `OrlinArc` in `Fin r ⊕ Fin n`. -/
@[expose] def OrlinArc.tail : OrlinArc r n → Fin r ⊕ Fin n
  | .fwd a _ => .inl a
  | .bwd _ b => .inr b

@[simp] theorem OrlinArc.tail_fwd (a : Fin r) (b : Fin n) : (OrlinArc.fwd a b).tail = .inl a := rfl
@[simp] theorem OrlinArc.tail_bwd (a : Fin r) (b : Fin n) : (OrlinArc.bwd a b).tail = .inr b := rfl

/-- Head vertex of an `OrlinArc` in `Fin r ⊕ Fin n`. -/
@[expose] def OrlinArc.head : OrlinArc r n → Fin r ⊕ Fin n
  | .fwd _ b => .inr b
  | .bwd a _ => .inl a

@[simp] theorem OrlinArc.head_fwd (a : Fin r) (b : Fin n) : (OrlinArc.fwd a b).head = .inr b := rfl
@[simp] theorem OrlinArc.head_bwd (a : Fin r) (b : Fin n) : (OrlinArc.bwd a b).head = .inl a := rfl

/-- Push `Δ` units of flow along a single residual arc `e`. -/
def pushArc (Δ : ℝ) (f : Fin r → Fin n → ℝ) (e : OrlinArc r n) : Fin r → Fin n → ℝ :=
  match e with
  | .fwd a b => fun a' b' => if a' = a ∧ b' = b then f a' b' + Δ else f a' b'
  | .bwd a b => fun a' b' => if a' = a ∧ b' = b then f a' b' - Δ else f a' b'

theorem pushArc_of_ne (Δ : ℝ) (f : Fin r → Fin n → ℝ) (e : OrlinArc r n)
    (a' : Fin r) (b' : Fin n) (hne : (a', b') ≠ e.edge) :
    pushArc Δ f e a' b' = f a' b' := by
  unfold pushArc
  cases e with
  | fwd a b =>
    dsimp only
    split_ifs with h
    · exact absurd (Prod.ext h.1 h.2) hne
    · rfl
  | bwd a b =>
    dsimp only
    split_ifs with h
    · exact absurd (Prod.ext h.1 h.2) hne
    · rfl

/-- Push `Δ` units of flow along a list of residual arcs `P`. -/
def pushPath (Δ : ℝ) (f : Fin r → Fin n → ℝ) (P : List (OrlinArc r n)) : Fin r → Fin n → ℝ :=
  P.foldl (pushArc Δ) f

@[simp]
theorem pushPath_nil (Δ : ℝ) (f : Fin r → Fin n → ℝ) : pushPath Δ f [] = f := by
  unfold pushPath; rfl

@[simp]
theorem pushPath_cons (Δ : ℝ) (f : Fin r → Fin n → ℝ) (e : OrlinArc r n) (P : List (OrlinArc r n)) :
    pushPath Δ f (e :: P) = pushPath Δ (pushArc Δ f e) P := by
  unfold pushPath; rfl

theorem pushArc_vertImb (sd : SupplyDemand (Fin r) (Fin n)) (Δ : ℝ) (f : Fin r → Fin n → ℝ)
    (e : OrlinArc r n) (v : Fin r ⊕ Fin n) :
    orlinVertImb sd (pushArc Δ f e) v =
      orlinVertImb sd f v - (if v = e.tail then Δ else 0) + (if v = e.head then Δ else 0) := by
  cases e with
  | fwd a b =>
    cases v with
    | inl a' =>
      simp only [orlinVertImb_inl, pushArc, OrlinArc.tail, OrlinArc.head, Sum.inl.injEq,
        reduceCtorEq, ↓reduceIte, add_zero]
      by_cases ha : a' = a
      · subst ha
        simp only [true_and, ↓reduceIte]
        have hsum : ∑ x : Fin n, (if x = b then f a' x + Δ else f a' x) =
            (∑ x : Fin n, f a' x) + Δ := by
          rw [← Finset.add_sum_erase _ (fun x => if x = b then f a' x + Δ else f a' x)
            (Finset.mem_univ b),
            ← Finset.add_sum_erase _ (fun x => f a' x) (Finset.mem_univ b)]
          simp only [↓reduceIte]
          have hrest : ∑ x ∈ Finset.univ.erase b, (if x = b then f a' x + Δ else f a' x) =
              ∑ x ∈ Finset.univ.erase b, f a' x :=
            Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_erase.mp hx).1]
          rw [hrest]; ring
        rw [hsum]; ring
      · simp [ha]
    | inr b' =>
      simp only [orlinVertImb_inr, pushArc, OrlinArc.tail, OrlinArc.head, Sum.inr.injEq,
        reduceCtorEq, ↓reduceIte, sub_zero]
      by_cases hb : b' = b
      · subst hb
        simp only [and_true, ↓reduceIte]
        have hsum : ∑ x : Fin r, (if x = a then f x b' + Δ else f x b') =
            (∑ x : Fin r, f x b') + Δ := by
          rw [← Finset.add_sum_erase _ (fun x => if x = a then f x b' + Δ else f x b')
            (Finset.mem_univ a),
            ← Finset.add_sum_erase _ (fun x => f x b') (Finset.mem_univ a)]
          simp only [↓reduceIte]
          have hrest : ∑ x ∈ Finset.univ.erase a, (if x = a then f x b' + Δ else f x b') =
              ∑ x ∈ Finset.univ.erase a, f x b' :=
            Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_erase.mp hx).1]
          rw [hrest]; ring
        rw [hsum]; ring
      · simp [hb]
  | bwd a b =>
    cases v with
    | inl a' =>
      simp only [orlinVertImb_inl, pushArc, OrlinArc.tail, OrlinArc.head, Sum.inl.injEq,
        reduceCtorEq, ↓reduceIte, sub_zero]
      by_cases ha : a' = a
      · subst ha
        simp only [true_and, ↓reduceIte]
        have hsum : ∑ x : Fin n, (if x = b then f a' x - Δ else f a' x) =
            (∑ x : Fin n, f a' x) - Δ := by
          rw [← Finset.add_sum_erase _ (fun x => if x = b then f a' x - Δ else f a' x)
            (Finset.mem_univ b),
            ← Finset.add_sum_erase _ (fun x => f a' x) (Finset.mem_univ b)]
          simp only [↓reduceIte]
          have hrest : ∑ x ∈ Finset.univ.erase b, (if x = b then f a' x - Δ else f a' x) =
              ∑ x ∈ Finset.univ.erase b, f a' x :=
            Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_erase.mp hx).1]
          rw [hrest]; ring
        rw [hsum]; ring
      · simp [ha]
    | inr b' =>
      simp only [orlinVertImb_inr, pushArc, OrlinArc.tail, OrlinArc.head, Sum.inr.injEq,
        reduceCtorEq, ↓reduceIte, add_zero]
      by_cases hb : b' = b
      · subst hb
        simp only [and_true, ↓reduceIte]
        have hsum : ∑ x : Fin r, (if x = a then f x b' - Δ else f x b') =
            (∑ x : Fin r, f x b') - Δ := by
          rw [← Finset.add_sum_erase _ (fun x => if x = a then f x b' - Δ else f x b')
            (Finset.mem_univ a),
            ← Finset.add_sum_erase _ (fun x => f x b') (Finset.mem_univ a)]
          simp only [↓reduceIte]
          have hrest : ∑ x ∈ Finset.univ.erase a, (if x = a then f x b' - Δ else f x b') =
              ∑ x ∈ Finset.univ.erase a, f x b' :=
            Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_erase.mp hx).1]
          rw [hrest]; ring
        rw [hsum]; ring
      · simp [hb]

theorem pushArc_setImb (sd : SupplyDemand (Fin r) (Fin n)) (Δ : ℝ) (f : Fin r → Fin n → ℝ)
    (e : OrlinArc r n) (S : Finset (Fin r ⊕ Fin n)) :
    orlinSetImb sd (pushArc Δ f e) S =
      orlinSetImb sd f S - (if e.tail ∈ S then Δ else 0) + (if e.head ∈ S then Δ else 0) := by
  simp_rw [orlinSetImb_eq_sum, pushArc_vertImb]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ v ∈ S, (if v = e.tail then Δ else 0) = if e.tail ∈ S then Δ else 0 := by
    rw [Finset.sum_ite_eq']
  have h2 : ∑ v ∈ S, (if v = e.head then Δ else 0) = if e.head ∈ S then Δ else 0 := by
    rw [Finset.sum_ite_eq']
  rw [h1, h2]

theorem pushPath_setImb (sd : SupplyDemand (Fin r) (Fin n)) (Δ : ℝ) (f : Fin r → Fin n → ℝ)
    (P : List (OrlinArc r n)) (S : Finset (Fin r ⊕ Fin n)) :
    orlinSetImb sd (pushPath Δ f P) S =
      orlinSetImb sd f S +
        (P.map fun e => (if e.head ∈ S then Δ else 0) - (if e.tail ∈ S then Δ else 0)).sum := by
  induction P generalizing f with
  | nil => simp
  | cons e P ih =>
    simp only [pushPath_cons, List.map_cons, List.sum_cons]
    rw [ih, pushArc_setImb]
    ring

/-- Supernode sequence visited by `P` starting from `zS`. -/
noncomputable def superChain (F_C : Finset (Fin r × Fin n)) (zS : Finset (Fin r ⊕ Fin n))
    (P : List (OrlinArc r n)) : List (Finset (Fin r ⊕ Fin n)) :=
  zS :: P.map fun e => bipComp F_C e.head

theorem superChain_nil (F_C : Finset (Fin r × Fin n)) (zS : Finset (Fin r ⊕ Fin n)) :
    superChain F_C zS [] = [zS] := by
  unfold superChain; rfl

theorem superChain_cons (F_C : Finset (Fin r × Fin n)) (zS : Finset (Fin r ⊕ Fin n))
    (e : OrlinArc r n) (P : List (OrlinArc r n)) :
    superChain F_C zS (e :: P) = zS :: superChain F_C (bipComp F_C e.head) P := by
  unfold superChain; rfl

/-- Predicate that a list of supernodes follows consecutive arc tail/head components starting at
`zS` and ending at `zT`. -/
def IsSuperChain (F_C : Finset (Fin r × Fin n)) :
    Finset (Fin r ⊕ Fin n) → List (OrlinArc r n) → Finset (Fin r ⊕ Fin n) → Prop
  | z, [], zT => z = zT
  | z, e :: P, zT => bipComp F_C e.tail = z ∧ IsSuperChain F_C (bipComp F_C e.head) P zT

theorem isSuperChain_nil_iff (F_C : Finset (Fin r × Fin n)) (z zT : Finset (Fin r ⊕ Fin n)) :
    IsSuperChain F_C z [] zT ↔ z = zT := by
  unfold IsSuperChain; rfl

theorem isSuperChain_cons_iff (F_C : Finset (Fin r × Fin n)) (z zT : Finset (Fin r ⊕ Fin n))
    (e : OrlinArc r n) (P : List (OrlinArc r n)) :
    IsSuperChain F_C z (e :: P) zT ↔
      bipComp F_C e.tail = z ∧ IsSuperChain F_C (bipComp F_C e.head) P zT := by
  conv_lhs => unfold IsSuperChain

/-- A valid simple admissible augmenting path in the contracted graph `bipComps F_C` from an
active excess supernode `zS` to an active deficit supernode `zT`. -/
structure IsContractedAugPath (c : Fin r × Fin n → ℝ) (sd : SupplyDemand (Fin r) (Fin n))
    (F_C : Finset (Fin r × Fin n)) (f : Fin r → Fin n → ℝ)
    (πA : Fin r → ℝ) (πB : Fin n → ℝ) (Δ : ℝ)
    (P : List (OrlinArc r n)) (zS zT : Finset (Fin r ⊕ Fin n)) : Prop where
  zS_mem : zS ∈ bipComps F_C
  zT_mem : zT ∈ bipComps F_C
  zS_active : (3 / 4 : ℝ) * Δ ≤ orlinSetImb sd f zS
  zT_active : orlinSetImb sd f zT ≤ -(3 / 4 : ℝ) * Δ
  chain : IsSuperChain F_C zS P zT
  nodup_super : (superChain F_C zS P).Nodup
  nodup_edges : (P.map OrlinArc.edge).Nodup
  uncontracted : ∀ e ∈ P, e.edge ∉ F_C
  admissible : ∀ e ∈ P, c e.edge - πA e.edge.1 + πB e.edge.2 = 0
  bwd_cap : ∀ a b, .bwd a b ∈ P → Δ ≤ f a b

/-- Every arc in `P` connects an `A`-vertex to a `B`-vertex, so at least one endpoint supernode
contains a vertex of `Fin r`; hence any simple contracted path has length `≤ 2 * r`. -/
theorem length_contractedAugPath_le {F_C : Finset (Fin r × Fin n)}
    {zS zT : Finset (Fin r ⊕ Fin n)} {P : List (OrlinArc r n)}
    (hzS : zS ∈ bipComps F_C) (hchain : IsSuperChain F_C zS P zT)
    (hnodup : (superChain F_C zS P).Nodup) :
    P.length ≤ 2 * r := by
  classical
  let hasA (z : Finset (Fin r ⊕ Fin n)) : Prop := ∃ a : Fin r, (.inl a : Fin r ⊕ Fin n) ∈ z
  -- Step 1: In any chain, at least one of every adjacent pair of supernodes satisfies `hasA`.
  have hadj : ∀ (m : ℕ) (z : Finset (Fin r ⊕ Fin n)) (Q : List (OrlinArc r n))
      (z' : Finset (Fin r ⊕ Fin n)), Q.length ≤ m → IsSuperChain F_C z Q z' →
      Q.length ≤ 2 * (superChain F_C z Q).countP (fun s => decide (hasA s)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro z Q z' hlen hch
      cases Q with
      | nil => simp
      | cons e Q1 =>
        obtain ⟨htail, hrest⟩ := hch
        have hor : hasA z ∨ hasA (bipComp F_C e.head) := by
          cases e with
          | fwd a _ => exact Or.inl ⟨a, htail ▸ mem_bipComp_self F_C (.inl a)⟩
          | bwd a _ => exact Or.inr ⟨a, mem_bipComp_self F_C (.inl a)⟩
        cases Q1 with
        | nil =>
          simp only [List.length_cons, List.length_nil, superChain, List.map_cons, List.map_nil,
            List.countP_cons, List.countP_nil]
          rcases hor with h1 | h2
          · simp only [h1, decide_true, ↓reduceIte]; omega
          · simp only [h2, decide_true, ↓reduceIte]; omega
        | cons e₂ Q' =>
          obtain ⟨_, hrest2⟩ := hrest
          have hih := ih Q'.length (by simp at hlen; omega)
            (bipComp F_C e₂.head) Q' z' le_rfl hrest2
          simp only [superChain, List.map_cons, List.countP_cons, List.length_cons] at hih ⊢
          rcases hor with h1 | h2
          · simp only [h1, decide_true, ↓reduceIte]; omega
          · simp only [h2, decide_true, ↓reduceIte]; omega
  -- Step 2: Distinct supernodes in `bipComps F_C` satisfying `hasA` inject into `Fin r`.
  have hmem_comps : ∀ z ∈ superChain F_C zS P, z ∈ bipComps F_C := by
    intro z hz
    simp only [superChain, List.mem_cons, List.mem_map] at hz
    rcases hz with rfl | ⟨e, _, rfl⟩
    · exact hzS
    · exact bipComp_mem_bipComps F_C e.head
  let S : Finset (Finset (Fin r ⊕ Fin n)) :=
    (superChain F_C zS P).toFinset.filter fun z => hasA z
  have hcount_eq : (superChain F_C zS P).countP (fun z => decide (hasA z)) = S.card := by
    rw [List.countP_eq_length_filter]
    have hnd : ((superChain F_C zS P).filter fun z => decide (hasA z)).Nodup :=
      hnodup.filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext z; simp [S]
  have hS_le_r : S.card ≤ r := by
    have hinj : Function.Injective
        (fun z : {z // z ∈ S} => Classical.choose (Finset.mem_filter.mp z.2).2) := by
      intro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ hEq
      dsimp only at hEq
      apply Subtype.ext
      have ha₁ : (.inl (Classical.choose (Finset.mem_filter.mp hz₁).2) : Fin r ⊕ Fin n) ∈ z₁ :=
        Classical.choose_spec (Finset.mem_filter.mp hz₁).2
      have ha₂ : (.inl (Classical.choose (Finset.mem_filter.mp hz₂).2) : Fin r ⊕ Fin n) ∈ z₂ :=
        Classical.choose_spec (Finset.mem_filter.mp hz₂).2
      rw [← hEq] at ha₂
      have hc₁ := hmem_comps z₁ (List.mem_toFinset.mp (Finset.mem_filter.mp hz₁).1)
      have hc₂ := hmem_comps z₂ (List.mem_toFinset.mp (Finset.mem_filter.mp hz₂).1)
      by_contra hne
      exact Finset.disjoint_left.mp (bipComp_disjoint_of_ne hc₁ hc₂ hne) ha₁ ha₂
    have hcard : Fintype.card {z // z ∈ S} ≤ Fintype.card (Fin r) :=
      Fintype.card_le_of_injective _ hinj
    simpa [Fintype.card_coe, Fintype.card_fin] using hcard
  have hlen := hadj P.length zS P zT le_rfl hchain
  omega

/-- Supernode imbalance update under `pushPath Δ f P` along a simple supernode chain. -/
theorem orlinSetImb_pushPath_super {sd : SupplyDemand (Fin r) (Fin n)}
    {F_C : Finset (Fin r × Fin n)} {f : Fin r → Fin n → ℝ} {Δ : ℝ}
    {P : List (OrlinArc r n)} {zS zT : Finset (Fin r ⊕ Fin n)}
    (hzS : zS ∈ bipComps F_C) (hchain : IsSuperChain F_C zS P zT)
    (z : Finset (Fin r ⊕ Fin n)) (hz : z ∈ bipComps F_C) :
    orlinSetImb sd (pushPath Δ f P) z =
      orlinSetImb sd f z - (if z = zS then Δ else 0) + (if z = zT then Δ else 0) := by
  induction P generalizing zS f with
  | nil =>
    cases hchain
    simp
  | cons e P ih =>
    obtain ⟨htail, hrest⟩ := hchain
    simp only [pushPath_cons]
    have hmem_head : bipComp F_C e.head ∈ bipComps F_C := bipComp_mem_bipComps F_C e.head
    rw [ih hmem_head hrest, pushArc_setImb]
    have ht_iff : e.tail ∈ z ↔ z = zS := by
      rw [← htail]
      constructor
      · intro hm
        rcases mem_bipComps.mp hz with ⟨v, rfl⟩
        exact (bipComp_eq_of_mem hm).symm
      · rintro rfl; exact mem_bipComp_self F_C e.tail
    have hh_iff : e.head ∈ z ↔ z = bipComp F_C e.head := by
      constructor
      · intro hm
        rcases mem_bipComps.mp hz with ⟨v, rfl⟩
        exact (bipComp_eq_of_mem hm).symm
      · rintro rfl; exact mem_bipComp_self F_C e.head
    simp only [ht_iff, hh_iff]
    ring

/-- Each `Δ`-augmentation drops `orlinPosExcess` by at least `Δ / 2` (for `α = 3 / 4`). -/
theorem orlinPosExcess_pushPath_le {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    {F_C : Finset (Fin r × Fin n)} {f : Fin r → Fin n → ℝ}
    {πA : Fin r → ℝ} {πB : Fin n → ℝ} {Δ : ℝ}
    {P : List (OrlinArc r n)} {zS zT : Finset (Fin r ⊕ Fin n)}
    (hΔ : 0 < Δ) (hP : IsContractedAugPath c sd F_C f πA πB Δ P zS zT) :
    orlinPosExcess sd F_C (pushPath Δ f P) ≤ orlinPosExcess sd F_C f - (1 / 2 : ℝ) * Δ := by
  have hne : zS ≠ zT := by
    intro hEq
    have h1 := hP.zS_active
    have h2 := hP.zT_active
    rw [hEq] at h1
    linarith
  have hupd : ∀ z ∈ bipComps F_C,
      orlinSetImb sd (pushPath Δ f P) z =
        orlinSetImb sd f z - (if z = zS then Δ else 0) + (if z = zT then Δ else 0) :=
    fun z hz => orlinSetImb_pushPath_super hP.zS_mem hP.chain z hz
  have hS_drop : max 0 (orlinSetImb sd (pushPath Δ f P) zS) ≤
      max 0 (orlinSetImb sd f zS) - (3 / 4 : ℝ) * Δ := by
    rw [hupd zS hP.zS_mem]
    simp only [↓reduceIte, hne, add_zero]
    have h1 := hP.zS_active
    rw [max_eq_right (by linarith : (0 : ℝ) ≤ orlinSetImb sd f zS)]
    exact max_le (by linarith) (by linarith)
  have hT_inc : max 0 (orlinSetImb sd (pushPath Δ f P) zT) ≤
      max 0 (orlinSetImb sd f zT) + (1 / 4 : ℝ) * Δ := by
    rw [hupd zT hP.zT_mem]
    simp only [hne.symm, ↓reduceIte, sub_zero]
    have h2 := hP.zT_active
    rw [max_eq_left (by linarith : orlinSetImb sd f zT ≤ 0)]
    exact max_le (by linarith) (by linarith)
  have hrest : ∀ z ∈ (bipComps F_C).erase zS |>.erase zT,
      max 0 (orlinSetImb sd (pushPath Δ f P) z) = max 0 (orlinSetImb sd f z) := by
    intro z hz
    have hzT := (Finset.mem_erase.mp hz).1
    have hzS := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
    have hzM := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
    rw [hupd z hzM]
    simp only [hzS, hzT, ↓reduceIte, sub_zero, add_zero]
  simp_rw [orlinPosExcess_eq_sum]
  have hzT_in : zT ∈ (bipComps F_C).erase zS := Finset.mem_erase.mpr ⟨hne.symm, hP.zT_mem⟩
  rw [← Finset.add_sum_erase _ _ hP.zS_mem, ← Finset.add_sum_erase _ _ hzT_in]
  conv_rhs => rw [← Finset.add_sum_erase _ _ hP.zS_mem, ← Finset.add_sum_erase _ _ hzT_in]
  rw [Finset.sum_congr rfl hrest]
  linarith

/-- **Single-Straddling Cut Bound (`≤ 3 * Δ` per augmentation)**:
If `S ⊆ Fin r ⊕ Fin n` is straddled by at most one supernode `zStrad ∈ bipComps F_C` (every other
supernode is either contained in `S` or disjoint from `S`), then pushing `Δ` along any simple
contracted augmenting path `P` changes `orlinSetImb sd · S` by at most `3 * Δ`. -/
theorem orlinSetImb_pushPath_cut_bound {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    {F_C : Finset (Fin r × Fin n)} {f : Fin r → Fin n → ℝ}
    {πA : Fin r → ℝ} {πB : Fin n → ℝ} {Δ : ℝ}
    {P : List (OrlinArc r n)} {zS zT : Finset (Fin r ⊕ Fin n)}
    (hΔ : 0 < Δ) (hP : IsContractedAugPath c sd F_C f πA πB Δ P zS zT)
    (S : Finset (Fin r ⊕ Fin n)) (zStrad : Finset (Fin r ⊕ Fin n))
    (hstrad : ∀ z ∈ bipComps F_C, z ≠ zStrad → z ⊆ S ∨ Disjoint z S) :
    |orlinSetImb sd (pushPath Δ f P) S - orlinSetImb sd f S| ≤ 3 * Δ := by
  classical
  have hdecomp : ∀ g : Fin r → Fin n → ℝ,
      orlinSetImb sd g S = ∑ z ∈ bipComps F_C, orlinSetImb sd g (z ∩ S) := fun g => by
    simp_rw [orlinSetImb_eq_sum]
    have hdisj : Set.PairwiseDisjoint (bipComps F_C : Set (Finset (Fin r ⊕ Fin n)))
        (fun z => z ∩ S) := fun z₁ h₁ z₂ h₂ hne =>
      (bipComp_disjoint_of_ne h₁ h₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left
    have hbi : (bipComps F_C).biUnion (fun z => z ∩ S) = S := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      exact ⟨fun ⟨_, _, _, hvS⟩ => hvS,
        fun hvS => ⟨bipComp F_C v, bipComp_mem_bipComps F_C v, mem_bipComp_self F_C v, hvS⟩⟩
    rw [← Finset.sum_biUnion hdisj, hbi]
  rw [hdecomp (pushPath Δ f P), hdecomp f, ← Finset.sum_sub_distrib]
  have hnon_strad : ∀ z ∈ bipComps F_C, z ≠ zStrad →
      orlinSetImb sd (pushPath Δ f P) (z ∩ S) - orlinSetImb sd f (z ∩ S) =
        if z ⊆ S then -(if z = zS then Δ else 0) + (if z = zT then Δ else 0) else 0 := by
    intro z hz hne
    rcases hstrad z hz hne with hsub | hdisj
    · rw [Finset.inter_eq_left.mpr hsub, orlinSetImb_pushPath_super hP.zS_mem hP.chain z hz]
      simp only [hsub, ↓reduceIte]; ring
    · have hnot : ¬z ⊆ S := by
        intro hsub
        rcases mem_bipComps.mp hz with ⟨v, rfl⟩
        exact Finset.disjoint_left.mp hdisj (mem_bipComp_self F_C v) (hsub (mem_bipComp_self F_C v))
      rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj]
      simp [hnot]
  have hstrad_bound : ∀ z ∈ bipComps F_C,
      |orlinSetImb sd (pushPath Δ f P) (z ∩ S) - orlinSetImb sd f (z ∩ S)| ≤ 2 * Δ := by
    intro z hz
    rw [pushPath_setImb]
    have hsub_eq : orlinSetImb sd f (z ∩ S) +
        (P.map fun e => (if e.head ∈ z ∩ S then Δ else 0) -
          (if e.tail ∈ z ∩ S then Δ else 0)).sum - orlinSetImb sd f (z ∩ S) =
        (P.map fun e => (if e.head ∈ z ∩ S then Δ else 0) -
          (if e.tail ∈ z ∩ S then Δ else 0)).sum := by ring
    rw [hsub_eq]
    have hhead_le : (P.filter fun e => decide (e.head ∈ z)).length ≤ 1 := by
      have hnd : (P.map fun e => bipComp F_C e.head).Nodup :=
        (List.nodup_cons.mp hP.nodup_super).2
      have hsub : ∀ e ∈ P, e.head ∈ z → bipComp F_C e.head = z := fun e _ hm => by
        rcases mem_bipComps.mp hz with ⟨v, rfl⟩
        exact bipComp_eq_of_mem hm
      by_contra hgt
      have h2 : 2 ≤ (P.filter fun e => decide (e.head ∈ z)).length := by omega
      obtain ⟨e₁, e₂, rest, hEq⟩ : ∃ e₁ e₂ rest,
          (P.filter fun e => decide (e.head ∈ z)) = e₁ :: e₂ :: rest := by
        cases hf : P.filter (fun e => decide (e.head ∈ z)) with
        | nil => rw [hf] at h2; simp at h2
        | cons e₁ t₁ =>
          cases t₁ with
          | nil => rw [hf] at h2; simp at h2
          | cons e₂ rest => exact ⟨e₁, e₂, rest, rfl⟩
      have hsubl : (P.filter fun e => decide (e.head ∈ z)).Sublist P := List.filter_sublist
      have hmap_sub := hsubl.map (fun e => bipComp F_C e.head)
      have hnd_f :
          ((P.filter fun e => decide (e.head ∈ z)).map fun e => bipComp F_C e.head).Nodup :=
        hnd.sublist hmap_sub
      rw [hEq, List.map_cons, List.map_cons, List.nodup_cons] at hnd_f
      have hm1 : e₁ ∈ P.filter fun e => decide (e.head ∈ z) := by rw [hEq]; simp
      have hm2 : e₂ ∈ P.filter fun e => decide (e.head ∈ z) := by rw [hEq]; simp
      have he1 := List.mem_filter.mp hm1
      have he2 := List.mem_filter.mp hm2
      have h1 : bipComp F_C e₁.head = z := hsub e₁ he1.1 (of_decide_eq_true he1.2)
      have h2' : bipComp F_C e₂.head = z := hsub e₂ he2.1 (of_decide_eq_true he2.2)
      exact hnd_f.1 (by simp [h1, h2'])
    have htail_le : (P.filter fun e => decide (e.tail ∈ z)).length ≤ 1 := by
      have htail_map : ∀ (z₀ : Finset (Fin r ⊕ Fin n)) (Q : List (OrlinArc r n))
          (z' : Finset (Fin r ⊕ Fin n)),
          IsSuperChain F_C z₀ Q z' → (superChain F_C z₀ Q).Nodup →
          (Q.map fun e => bipComp F_C e.tail).Nodup := by
        intro z₀ Q
        induction Q generalizing z₀ with
        | nil => intro _ _ _; simp
        | cons e Q ih =>
          intro z' ⟨ht, hr⟩ hnd
          have hnd_rest : (superChain F_C (bipComp F_C e.head) Q).Nodup := by
            simpa [superChain] using (List.nodup_cons.mp hnd).2
          have hnd_top : z₀ ∉ superChain F_C (bipComp F_C e.head) Q := by
            simpa [superChain] using (List.nodup_cons.mp hnd).1
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih (bipComp F_C e.head) z' hr hnd_rest⟩
          rw [ht]
          intro hm
          rcases List.mem_map.mp hm with ⟨e', he', hEq⟩
          have hmem_sc : ∀ (w : Finset (Fin r ⊕ Fin n)) (R : List (OrlinArc r n))
              (w' : Finset (Fin r ⊕ Fin n)),
              IsSuperChain F_C w R w' → ∀ x ∈ R, bipComp F_C x.tail ∈ superChain F_C w R := by
            intro w R
            induction R generalizing w with
            | nil => intro _ _ _ hx; simp at hx
            | cons a R' ihR =>
              intro w' ⟨ha, hr'⟩ x hx
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hx'
              · rw [ha]; simp [superChain]
              · exact List.mem_cons_of_mem _ (ihR _ _ hr' x hx')
          have hm' := hmem_sc (bipComp F_C e.head) Q z' hr e' he'
          rw [hEq] at hm'
          exact hnd_top hm'
      have hnd_t := htail_map zS P zT hP.chain hP.nodup_super
      have hsub : ∀ e ∈ P, e.tail ∈ z → bipComp F_C e.tail = z := fun e _ hm => by
        rcases mem_bipComps.mp hz with ⟨v, rfl⟩
        exact bipComp_eq_of_mem hm
      by_contra hgt
      have h2 : 2 ≤ (P.filter fun e => decide (e.tail ∈ z)).length := by omega
      obtain ⟨e₁, e₂, rest, hEq⟩ : ∃ e₁ e₂ rest,
          (P.filter fun e => decide (e.tail ∈ z)) = e₁ :: e₂ :: rest := by
        cases hf : P.filter (fun e => decide (e.tail ∈ z)) with
        | nil => rw [hf] at h2; simp at h2
        | cons e₁ t₁ =>
          cases t₁ with
          | nil => rw [hf] at h2; simp at h2
          | cons e₂ rest => exact ⟨e₁, e₂, rest, rfl⟩
      have hnd_f :
          ((P.filter fun e => decide (e.tail ∈ z)).map fun e => bipComp F_C e.tail).Nodup :=
        hnd_t.sublist (List.filter_sublist.map _)
      rw [hEq, List.map_cons, List.map_cons, List.nodup_cons] at hnd_f
      have he1 := List.mem_filter.mp (show e₁ ∈ P.filter _ by rw [hEq]; simp)
      have he2 := List.mem_filter.mp (show e₂ ∈ P.filter _ by rw [hEq]; simp)
      have h1 : bipComp F_C e₁.tail = z := hsub e₁ he1.1 (of_decide_eq_true he1.2)
      have h2' : bipComp F_C e₂.tail = z := hsub e₂ he2.1 (of_decide_eq_true he2.2)
      exact hnd_f.1 (by simp [h1, h2'])
    have hsum_abs : ∀ L : List (OrlinArc r n),
        |(L.map fun e => (if e.head ∈ z ∩ S then Δ else 0) -
          (if e.tail ∈ z ∩ S then Δ else 0)).sum| ≤
        ((L.filter fun e => decide (e.head ∈ z)).length +
         (L.filter fun e => decide (e.tail ∈ z)).length : ℕ) * Δ := by
      intro L
      induction L with
      | nil => simp
      | cons e L ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        have hstep : |(if e.head ∈ z ∩ S then Δ else 0) - (if e.tail ∈ z ∩ S then Δ else 0)| ≤
            (if e.head ∈ z then Δ else 0) + (if e.tail ∈ z then Δ else 0) := by
          have ha : |(if e.head ∈ z ∩ S then Δ else 0)| ≤ if e.head ∈ z then Δ else 0 := by
            by_cases h1 : e.head ∈ z ∩ S
            · have hz1 : e.head ∈ z := (Finset.mem_inter.mp h1).1
              simp [h1, hz1, abs_of_pos hΔ]
            · by_cases hz1 : e.head ∈ z <;> simp [h1, hz1, le_of_lt hΔ]
          have hb : |(if e.tail ∈ z ∩ S then Δ else 0)| ≤ if e.tail ∈ z then Δ else 0 := by
            by_cases h1 : e.tail ∈ z ∩ S
            · have hz1 : e.tail ∈ z := (Finset.mem_inter.mp h1).1
              simp [h1, hz1, abs_of_pos hΔ]
            · by_cases hz1 : e.tail ∈ z <;> simp [h1, hz1, le_of_lt hΔ]
          calc |(if e.head ∈ z ∩ S then Δ else 0) - (if e.tail ∈ z ∩ S then Δ else 0)|
            _ ≤ |(if e.head ∈ z ∩ S then Δ else 0)| + |(if e.tail ∈ z ∩ S then Δ else 0)| :=
                abs_sub _ _
            _ ≤ (if e.head ∈ z then Δ else 0) + (if e.tail ∈ z then Δ else 0) := add_le_add ha hb
        calc |(if e.head ∈ z ∩ S then Δ else 0) - (if e.tail ∈ z ∩ S then Δ else 0) +
              (L.map fun e => (if e.head ∈ z ∩ S then Δ else 0) -
                (if e.tail ∈ z ∩ S then Δ else 0)).sum|
          _ ≤ |(if e.head ∈ z ∩ S then Δ else 0) - (if e.tail ∈ z ∩ S then Δ else 0)| +
              |(L.map fun e => (if e.head ∈ z ∩ S then Δ else 0) -
                (if e.tail ∈ z ∩ S then Δ else 0)).sum| := abs_add_le _ _
          _ ≤ ((if e.head ∈ z then Δ else 0) + (if e.tail ∈ z then Δ else 0)) +
              ((L.filter fun e => decide (e.head ∈ z)).length +
                (L.filter fun e => decide (e.tail ∈ z)).length : ℕ) * Δ := add_le_add hstep ih
          _ = (((if decide (e.head ∈ z) then e :: L.filter (fun e => decide (e.head ∈ z))
                  else L.filter (fun e => decide (e.head ∈ z))).length +
                (if decide (e.tail ∈ z) then e :: L.filter (fun e => decide (e.tail ∈ z))
                  else L.filter (fun e => decide (e.tail ∈ z))).length : ℕ) : ℝ) * Δ := by
              by_cases h1 : e.head ∈ z <;> by_cases h2 : e.tail ∈ z <;>
                simp [h1, h2] <;> ring
    have hcnt : ((P.filter fun e => decide (e.head ∈ z)).length +
        (P.filter fun e => decide (e.tail ∈ z)).length : ℝ) ≤ 2 := by
      exact_mod_cast (by omega :
        (P.filter fun e => decide (e.head ∈ z)).length +
        (P.filter fun e => decide (e.tail ∈ z)).length ≤ 2)
    calc |(P.map fun e => (if e.head ∈ z ∩ S then Δ else 0) -
            (if e.tail ∈ z ∩ S then Δ else 0)).sum|
      _ ≤ ((P.filter fun e => decide (e.head ∈ z)).length +
            (P.filter fun e => decide (e.tail ∈ z)).length : ℕ) * Δ := hsum_abs P
      _ ≤ 2 * Δ := by
          have : (((P.filter fun e => decide (e.head ∈ z)).length +
              (P.filter fun e => decide (e.tail ∈ z)).length : ℕ) : ℝ) ≤ 2 := by
            push_cast; exact hcnt
          exact mul_le_mul_of_nonneg_right this (le_of_lt hΔ)
  have hrest_bound : ∀ T : Finset (Finset (Fin r ⊕ Fin n)),
      T ⊆ (bipComps F_C).erase zStrad →
      |∑ z ∈ T, (orlinSetImb sd (pushPath Δ f P) (z ∩ S) - orlinSetImb sd f (z ∩ S))| ≤ Δ := by
    intro T hT
    have hterm : ∀ z ∈ T,
        orlinSetImb sd (pushPath Δ f P) (z ∩ S) - orlinSetImb sd f (z ∩ S) =
          (if z = zT ∧ z ⊆ S then Δ else 0) - (if z = zS ∧ z ⊆ S then Δ else 0) := fun z hz => by
      have hm := hT hz
      rw [hnon_strad z (Finset.mem_erase.mp hm).2 (Finset.mem_erase.mp hm).1]
      by_cases hsub : z ⊆ S
      · simp only [hsub, and_true, ↓reduceIte]
        by_cases hS : z = zS <;> by_cases hT : z = zT <;>
          simp only [hS, hT, ↓reduceIte] <;> ring
      · simp only [hsub, and_false, ↓reduceIte, sub_self]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    have hA : 0 ≤ ∑ z ∈ T, (if z = zT ∧ z ⊆ S then Δ else 0) ∧
        ∑ z ∈ T, (if z = zT ∧ z ⊆ S then Δ else 0) ≤ Δ := by
      have hle : ∑ z ∈ T, (if z = zT ∧ z ⊆ S then Δ else 0) ≤
          ∑ z ∈ T, (if z = zT then Δ else 0) :=
        Finset.sum_le_sum fun z _ => by
          by_cases hsub : z ⊆ S
          · simp only [hsub, and_true, le_refl]
          · simp only [hsub, and_false, ↓reduceIte]; split_ifs <;> linarith
      refine ⟨Finset.sum_nonneg fun z _ => by split_ifs <;> linarith,
        hle.trans (by rw [Finset.sum_ite_eq']; split_ifs <;> linarith)⟩
    have hB : 0 ≤ ∑ z ∈ T, (if z = zS ∧ z ⊆ S then Δ else 0) ∧
        ∑ z ∈ T, (if z = zS ∧ z ⊆ S then Δ else 0) ≤ Δ := by
      have hle : ∑ z ∈ T, (if z = zS ∧ z ⊆ S then Δ else 0) ≤
          ∑ z ∈ T, (if z = zS then Δ else 0) :=
        Finset.sum_le_sum fun z _ => by
          by_cases hsub : z ⊆ S
          · simp only [hsub, and_true, le_refl]
          · simp only [hsub, and_false, ↓reduceIte]; split_ifs <;> linarith
      refine ⟨Finset.sum_nonneg fun z _ => by split_ifs <;> linarith,
        hle.trans (by rw [Finset.sum_ite_eq']; split_ifs <;> linarith)⟩
    rw [abs_le]
    constructor <;> linarith
  by_cases hzs : zStrad ∈ bipComps F_C
  · rw [← Finset.add_sum_erase _ _ hzs]
    calc |orlinSetImb sd (pushPath Δ f P) (zStrad ∩ S) - orlinSetImb sd f (zStrad ∩ S) +
          ∑ z ∈ (bipComps F_C).erase zStrad,
            (orlinSetImb sd (pushPath Δ f P) (z ∩ S) - orlinSetImb sd f (z ∩ S))|
      _ ≤ |orlinSetImb sd (pushPath Δ f P) (zStrad ∩ S) - orlinSetImb sd f (zStrad ∩ S)| +
          |∑ z ∈ (bipComps F_C).erase zStrad,
            (orlinSetImb sd (pushPath Δ f P) (z ∩ S) - orlinSetImb sd f (z ∩ S))| := abs_add_le _ _
      _ ≤ 2 * Δ + Δ := add_le_add (hstrad_bound zStrad hzs) (hrest_bound _ Finset.Subset.rfl)
      _ = 3 * Δ := by ring
  · have hsub : bipComps F_C ⊆ (bipComps F_C).erase zStrad := fun z hz =>
      Finset.mem_erase.mpr ⟨fun hEq => hzs (hEq ▸ hz), hz⟩
    linarith [hrest_bound _ hsub]

/-- `pushPath` preserves nonnegativity, `Δ`-integrality, vanishing on `F_C`, and `0`-optimality. -/
theorem pushPath_preserves_flow {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    {F_C : Finset (Fin r × Fin n)} {f : Fin r → Fin n → ℝ}
    {πA : Fin r → ℝ} {πB : Fin n → ℝ} {Δ : ℝ}
    {P : List (OrlinArc r n)} {zS zT : Finset (Fin r ⊕ Fin n)}
    (hΔ : 0 < Δ)
    (hP : IsContractedAugPath c sd F_C f πA πB Δ P zS zT)
    (hzeroC : ∀ e ∈ F_C, f e.1 e.2 = 0)
    (hint : ∃ k : Fin r → Fin n → ℕ, ∀ a b, f a b = (k a b : ℝ) * Δ)
    (hopt : IsZeroOptimal c f F_C πA πB) :
    (∀ a b, 0 ≤ pushPath Δ f P a b) ∧
    (∀ e ∈ F_C, pushPath Δ f P e.1 e.2 = 0) ∧
    (∃ k' : Fin r → Fin n → ℕ, ∀ a b, pushPath Δ f P a b = (k' a b : ℝ) * Δ) ∧
    IsZeroOptimal c (pushPath Δ f P) F_C πA πB := by
  -- Prove a step-by-step lemma on any sublist with nodup edges.
  suffices hgen : ∀ (Q : List (OrlinArc r n)) (g : Fin r → Fin n → ℝ),
      (Q.map OrlinArc.edge).Nodup →
      (∀ e ∈ Q, e.edge ∉ F_C) →
      (∀ e ∈ Q, c e.edge - πA e.edge.1 + πB e.edge.2 = 0) →
      (∀ a b, .bwd a b ∈ Q → Δ ≤ g a b) →
      (∀ e ∈ F_C, g e.1 e.2 = 0) →
      (∃ k : Fin r → Fin n → ℕ, ∀ a b, g a b = (k a b : ℝ) * Δ) →
      IsZeroOptimal c g F_C πA πB →
      (∀ a b, 0 ≤ pushPath Δ g Q a b) ∧
      (∀ e ∈ F_C, pushPath Δ g Q e.1 e.2 = 0) ∧
      (∃ k' : Fin r → Fin n → ℕ, ∀ a b, pushPath Δ g Q a b = (k' a b : ℝ) * Δ) ∧
      IsZeroOptimal c (pushPath Δ g Q) F_C πA πB from
    hgen P f hP.nodup_edges hP.uncontracted hP.admissible hP.bwd_cap hzeroC hint hopt
  intro Q
  induction Q with
  | nil =>
    intro g _ _ _ _ hz ⟨k, hk⟩ ho
    refine ⟨fun a b => ?_, hz, ⟨k, hk⟩, ho⟩
    rw [pushPath_nil, hk]; positivity
  | cons e Q ih =>
    intro g hnd hunc hadm hbwd hz ⟨k, hk⟩ ho
    simp only [List.map_cons, List.nodup_cons] at hnd
    have he_unc : e.edge ∉ F_C := hunc e (by simp)
    have he_adm : c e.edge - πA e.edge.1 + πB e.edge.2 = 0 := hadm e (by simp)
    have hstep_eq : ∀ a' b', (a', b') ≠ e.edge → pushArc Δ g e a' b' = g a' b' := by
      intro a' b' hne
      cases e with
      | fwd a b =>
        simp only [pushArc]
        split_ifs with h
        · exact absurd (Prod.ext h.1 h.2) hne
        · rfl
      | bwd a b =>
        simp only [pushArc]
        split_ifs with h
        · exact absurd (Prod.ext h.1 h.2) hne
        · rfl
    have hbwd' : ∀ a b, .bwd a b ∈ Q → Δ ≤ pushArc Δ g e a b := by
      intro a b hm
      have hne : (a, b) ≠ e.edge := fun hEq =>
        hnd.1 (hEq ▸ List.mem_map.mpr ⟨.bwd a b, hm, rfl⟩)
      rw [hstep_eq a b hne]
      exact hbwd a b (List.mem_cons_of_mem _ hm)
    have hz' : ∀ e' ∈ F_C, pushArc Δ g e e'.1 e'.2 = 0 := by
      intro e' he'
      have hne : (e'.1, e'.2) ≠ e.edge := fun hEq => he_unc (hEq ▸ he')
      rw [hstep_eq e'.1 e'.2 hne]
      exact hz e' he'
    have hint' : ∃ k' : Fin r → Fin n → ℕ, ∀ a b, pushArc Δ g e a b = (k' a b : ℝ) * Δ := by
      cases e with
      | fwd a b =>
        refine ⟨fun a' b' => if a' = a ∧ b' = b then k a' b' + 1 else k a' b', fun a' b' => ?_⟩
        simp only [pushArc]
        split_ifs with h
        · rw [hk]; push_cast; ring
        · exact hk a' b'
      | bwd a b =>
        have hge : Δ ≤ g a b := hbwd a b (by simp)
        have hk_pos : 1 ≤ k a b := by
          rw [hk] at hge
          have h1 : (1 : ℝ) ≤ (k a b : ℝ) := by nlinarith
          exact_mod_cast h1
        refine ⟨fun a' b' => if a' = a ∧ b' = b then k a' b' - 1 else k a' b', fun a' b' => ?_⟩
        simp only [pushArc]
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩
          rw [hk, Nat.cast_sub hk_pos, Nat.cast_one]
          ring
        · exact hk a' b'
    have hopt' : IsZeroOptimal c (pushArc Δ g e) F_C πA πB := by
      refine ⟨ho.1, fun a' b' h => ?_⟩
      by_cases hEq : (a', b') = e.edge
      · have h1 : a' = e.edge.1 := congrArg Prod.fst hEq
        have h2 : b' = e.edge.2 := congrArg Prod.snd hEq
        rw [hEq, h1, h2]; exact he_adm
      · rcases h with hpos | hC
        · rw [hstep_eq a' b' hEq] at hpos
          exact ho.2 a' b' (Or.inl hpos)
        · exact ho.2 a' b' (Or.inr hC)
    exact ih (pushArc Δ g e) hnd.2
      (fun x hx => hunc x (List.mem_cons_of_mem _ hx))
      (fun x hx => hadm x (List.mem_cons_of_mem _ hx))
      hbwd' hz' hint' hopt'

/-! ### Edge Contraction Operation -/

/-- Contract edge `e = (a, b)` into `F_C` and zero its uncontracted flow. -/
def contractFlow (f : Fin r → Fin n → ℝ) (e : Fin r × Fin n) : Fin r → Fin n → ℝ :=
  fun a b => if a = e.1 ∧ b = e.2 then 0 else f a b

theorem contractFlow_apply (f : Fin r → Fin n → ℝ) (e : Fin r × Fin n) (a : Fin r) (b : Fin n) :
    contractFlow f e a b = if a = e.1 ∧ b = e.2 then 0 else f a b := by
  unfold contractFlow; rfl

theorem contractFlow_setImb (sd : SupplyDemand (Fin r) (Fin n)) (f : Fin r → Fin n → ℝ)
    (e : Fin r × Fin n) (S : Finset (Fin r ⊕ Fin n)) :
    orlinSetImb sd (contractFlow f e) S =
      orlinSetImb sd f S +
        (if (.inl e.1 : Fin r ⊕ Fin n) ∈ S then f e.1 e.2 else 0) -
        (if (.inr e.2 : Fin r ⊕ Fin n) ∈ S then f e.1 e.2 else 0) := by
  have heq : contractFlow f e = pushArc (f e.1 e.2) f (.bwd e.1 e.2) := by
    funext a b
    simp only [contractFlow, pushArc]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩; ring
    · rfl
  rw [heq, pushArc_setImb]
  simp only [OrlinArc.tail, OrlinArc.head]
  by_cases h1 : (.inl e.1 : Fin r ⊕ Fin n) ∈ S <;> by_cases h2 : (.inr e.2 : Fin r ⊕ Fin n) ∈ S <;>
    simp [h1, h2]

/-- Contracting an edge `(a, b)` between two distinct components of `F_C` never increases
`orlinPosExcess`. -/
theorem orlinPosExcess_contract_le {sd : SupplyDemand (Fin r) (Fin n)}
    {F_C : Finset (Fin r × Fin n)} {f : Fin r → Fin n → ℝ} {e : Fin r × Fin n}
    (hsep : ¬(bipGraph F_C).Reachable (.inl e.1) (.inr e.2)) :
    orlinPosExcess sd (insert e F_C) (contractFlow f e) ≤ orlinPosExcess sd F_C f := by
  classical
  rcases e with ⟨a, b⟩
  set zA := bipComp F_C (.inl a)
  set zB := bipComp F_C (.inr b)
  have hne : zA ≠ zB := fun h => hsep (bipComp_eq_iff.mp h)
  have hdisj : Disjoint zA zB :=
    bipComp_disjoint_of_ne (bipComp_mem_bipComps F_C _) (bipComp_mem_bipComps F_C _) hne
  have hA_in : (.inl a : Fin r ⊕ Fin n) ∈ zA := mem_bipComp_self F_C _
  have hB_in : (.inr b : Fin r ⊕ Fin n) ∈ zB := mem_bipComp_self F_C _
  have hmerge : orlinSetImb sd (contractFlow f (a, b)) (zA ∪ zB) =
      orlinSetImb sd f zA + orlinSetImb sd f zB := by
    rw [contractFlow_setImb]
    have h1 : (.inl a : Fin r ⊕ Fin n) ∈ zA ∪ zB := Finset.mem_union_left zB hA_in
    have h2 : (.inr b : Fin r ⊕ Fin n) ∈ zA ∪ zB := Finset.mem_union_right zA hB_in
    simp only [h1, h2, ↓reduceIte, add_sub_cancel_right]
    exact orlinSetImb_union sd f hdisj
  have hother : ∀ z ∈ ((bipComps F_C).erase zA).erase zB,
      orlinSetImb sd (contractFlow f (a, b)) z = orlinSetImb sd f z := by
    intro z hz
    have hneB := (Finset.mem_erase.mp hz).1
    have hneA := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
    have hzM := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
    have hna : (.inl a : Fin r ⊕ Fin n) ∉ z := fun hm =>
      Finset.disjoint_left.mp
        (bipComp_disjoint_of_ne hzM (bipComp_mem_bipComps F_C _) hneA) hm hA_in
    have hnb : (.inr b : Fin r ⊕ Fin n) ∉ z := fun hm =>
      Finset.disjoint_left.mp
        (bipComp_disjoint_of_ne hzM (bipComp_mem_bipComps F_C _) hneB) hm hB_in
    rw [contractFlow_setImb]
    simp only [hna, hnb, ↓reduceIte, add_zero, sub_zero]
  obtain ⟨hset, hnot⟩ := bipComps_insert_eq hsep
  have hB_mem : zB ∈ (bipComps F_C).erase zA :=
    Finset.mem_erase.mpr ⟨hne.symm, bipComp_mem_bipComps F_C _⟩
  have hA_mem : zA ∈ bipComps F_C := bipComp_mem_bipComps F_C _
  simp_rw [orlinPosExcess_eq_sum]
  rw [hset, Finset.sum_insert hnot, hmerge]
  rw [Finset.sum_congr rfl fun z hz => by rw [hother z hz]]
  conv_rhs => rw [← Finset.add_sum_erase _ _ hA_mem, ← Finset.add_sum_erase _ _ hB_mem]
  have htri : max 0 (orlinSetImb sd f zA + orlinSetImb sd f zB) ≤
      max 0 (orlinSetImb sd f zA) + max 0 (orlinSetImb sd f zB) :=
    max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
      (add_le_add (le_max_right _ _) (le_max_right _ _))
  linarith

end

end Papers.arxiv_1903_09358
