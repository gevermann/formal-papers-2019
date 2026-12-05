module

public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.Set.Finite.Basic

/-!
# Simple and Repeated Subtraction for Matchings

Formalization of Sections 2 and 3 (*Notation*, *Simple subtraction*, and *Repeated subtraction*) of
Peter G. Doyle, *"A category for bijective combinatorics"*, `arXiv:1907.09015v1` (manuscript dated
Version 16, 20 June 2019; CC0 1.0 public domain dedication), from `zzz.tex` (lines 168–316).
All declarations live in `namespace Papers.arxiv_1907_09015`.

Diagrammatic composition `(f.trans g) x = g (f x)` is Mathlib's `Equiv.trans_apply`, and disjoint
union of matchings `f + g : α ⊕ γ ≃ β ⊕ δ` is `Equiv.sumCongr`.

## Main declarations

- **Guarded escape iteration**:
  `EventuallyHits`, `eventuallyHits_def`, `eventuallyHits_iff`, `EventuallyHits.of_prop`,
  `EventuallyHits.of_step`, `EventuallyHits.step`, `eventuallyHits_iff_or`, `hittingTime`,
  `hittingTime_spec`, `not_prop_iterate_lt_hittingTime`, `hittingTime_eq_iff`,
  `hittingTime_of_pos`, `hittingTime_of_neg`, `nestUntil`, `nestUntil_def`, `prop_nestUntil`,
  `nestUntil_of_pos`, `nestUntil_of_neg`, `nestUntil_eq_dite`, `nestUntil_eq_iff`.
- **Escape and simple subtraction**:
  `stepSum`, `stepSum_inl`, `stepSum_inr`, `eventuallyHits_stepSum_of_injective`,
  `cancelOfEscape`, `inl_cancelOfEscape`, `cancelOfEscape_eq_iff`, `cancelOfEscape_of_inl`,
  `cancelOfEscape_of_inr`, `cancelOfInjective`, `cancelOfInjective_injective`,
  `cancelOfEscape_surjective`, `cancelOfInjective_leftInv`, `cancel`, `cancel_def`,
  `inl_cancel_apply`, `cancel_apply_eq_iff`, `cancel_apply_of_inl`, `cancel_apply_of_inr`,
  `cancel_symm`, `cancel_refl`, `cancel_of_isEmpty`, `cancel_sumCongr`, `cancel_conj_right`,
  `cancel_conj_left`.
- **Repeated subtraction**:
  `cancel_cancel`, `cancel_cancel_sumAssoc`, `cancel_cancel_sumAssoc_comm`, `cancel_sum_repeated`,
  `setDiffSumInterEquiv`, `cancelSet`, `cancelSet_def`, `cancelSet_symm`, `cancelSet_of_subset`,
  `cancelSet_cancelSet`, `cancelSet_union`, `cancel_cancelSet_union`.
- **Compiled-source discrepancy counterexamples**:
  `exists_equiv_not_sum_transposed`, `exists_surjective_not_eventuallyHits_stepSum`,
  `exists_map_union_escape_not_bijective`.

## Source correspondence

Anchored to `arXiv:1907.09015v1` (`zzz.tex`, lines 168–316):

- Section 2 (*Notation*, lines 168–230): diagrammatic composition `Equiv.trans_apply`, disjoint
  union of matchings `Equiv.sumCongr`, and counterexample `exists_equiv_not_sum_transposed`.
- Section 3 (Theorem 1, *Simple subtraction*, lines 232–286): `EventuallyHits`, `hittingTime`,
  `nestUntil`, `stepSum`, `eventuallyHits_stepSum_of_injective`, `cancelOfEscape`,
  `cancelOfInjective`, `cancel`, and `exists_surjective_not_eventuallyHits_stepSum`.
- Section 3 (Corollary 2, *Repeated subtraction*, lines 288–316): `cancel_cancel`,
  `cancel_sum_repeated`, `cancelSet`, `cancelSet_cancelSet`, `cancelSet_union`, and
  `exists_map_union_escape_not_bijective`.

## Formalization notes

In `arXiv:1907.09015v1` (`zzz.tex`), three statement discrepancies occur in Sections 2–3:

1. Line 228 (`f + g : A + B \eq C + D`): transposes the middle summands `B` and `C`; the intended
   disjoint union of `f : A \eq B` and `g : C \eq D` is `A + C \eq B + D` (`Equiv.sumCongr`),
   and `exists_equiv_not_sum_transposed` witnesses that `A + B \simeq C + D` can be empty.
2. Lines 273–276: states that the escape mechanism applies to any function `f : A + C \to B + C`;
   `exists_surjective_not_eventuallyHits_stepSum` exhibits a surjective map on
   `Fin 2 ⊕ Fin 1 → Fin 1 ⊕ Fin 1` for which an element of `Fin 2` remains trapped in `Fin 1`.
   The repaired statements guard `cancelOfEscape` and `cancelOfEscape_surjective` by explicit
   escape hypotheses, while `eventuallyHits_stepSum_of_injective` proves escape unconditionally
   when `f` is injective and `C` is finite.
3. Corollary 2 (lines 288–304): writes `f : A + (C \cup D) \to B + (C \cup D)` as a plain function
   while concluding `: A \eq B` (a matching); `exists_map_union_escape_not_bijective` exhibits an
   everywhere-escaping map on `Fin 2 ⊕ ↥({0} ∪ {0})` whose extracted map is not bijective. The
   repaired statements `cancel_cancel`, `cancel_sum_repeated`, and `cancelSet_union` assume an
   equivalence `f`.
-/

public section

namespace Papers.arxiv_1907_09015

/-- Predicate asserting that iterates of `f` starting from `x` eventually satisfy `p`. -/
def EventuallyHits {α : Type*} (p : α → Prop) (f : α → α) (x : α) : Prop :=
  ∃ n : ℕ, p (f^[n] x)

/-- Definitional unfolding of `EventuallyHits`. -/
theorem eventuallyHits_def {α : Type*} (p : α → Prop) (f : α → α) (x : α) :
    EventuallyHits p f x = ∃ n : ℕ, p (f^[n] x) :=
  by rfl

@[simp, grind =]
theorem eventuallyHits_iff {α : Type*} (p : α → Prop) (f : α → α) (x : α) :
    EventuallyHits p f x ↔ ∃ n : ℕ, p (f^[n] x) :=
  Iff.rfl

/-- If `x` already satisfies `p`, then `f` eventually hits `p` from `x` at step `0`. -/
theorem EventuallyHits.of_prop {α : Type*} {p : α → Prop} {f : α → α} {x : α} (hx : p x) :
    EventuallyHits p f x :=
  ⟨0, hx⟩

/-- If `f` eventually hits `p` from `f x`, then `f` eventually hits `p` from `x`. -/
theorem EventuallyHits.of_step {α : Type*} {p : α → Prop} {f : α → α} {x : α}
    (h : EventuallyHits p f (f x)) : EventuallyHits p f x :=
  let ⟨n, hn⟩ := h
  ⟨n + 1, hn⟩

/-- If `f` eventually hits `p` from `x` and `¬ p x`, then `f` eventually hits `p` from `f x`. -/
theorem EventuallyHits.step {α : Type*} {p : α → Prop} {f : α → α} {x : α}
    (h : EventuallyHits p f x) (hnp : ¬ p x) : EventuallyHits p f (f x) := by
  obtain ⟨_ | n, hn⟩ := h
  · exact absurd hn hnp
  · exact ⟨n, hn⟩

/-- One-step unfolding characterization of `EventuallyHits`. -/
theorem eventuallyHits_iff_or {α : Type*} (p : α → Prop) (f : α → α) (x : α) :
    EventuallyHits p f x ↔ p x ∨ EventuallyHits p f (f x) :=
  ⟨fun h ↦ by
    by_cases hx : p x
    · exact Or.inl hx
    · exact Or.inr (h.step hx),
    fun h ↦ h.elim EventuallyHits.of_prop EventuallyHits.of_step⟩

/-- Least number of iterates of `f` from `x` needed to satisfy `p`. -/
noncomputable def hittingTime {α : Type*} (p : α → Prop) (f : α → α) (x : α)
    (h : EventuallyHits p f x) : ℕ := by
  classical
  exact Nat.find h

/-- The iterate of `f` at `hittingTime` satisfies `p`. -/
theorem hittingTime_spec {α : Type*} (p : α → Prop) (f : α → α) (x : α)
    (h : EventuallyHits p f x) : p (f^[hittingTime p f x h] x) := by
  classical
  exact Nat.find_spec h

/-- Every iterate strictly before `hittingTime` fails to satisfy `p`. -/
theorem not_prop_iterate_lt_hittingTime {α : Type*} {p : α → Prop} {f : α → α} {x : α}
    {h : EventuallyHits p f x} {k : ℕ} (hk : k < hittingTime p f x h) : ¬ p (f^[k] x) := by
  classical
  exact Nat.find_min h hk

/-- Characterization of `hittingTime` as the least step satisfying `p`. -/
theorem hittingTime_eq_iff {α : Type*} {p : α → Prop} {f : α → α} {x : α}
    (h : EventuallyHits p f x) {n : ℕ} :
    hittingTime p f x h = n ↔ p (f^[n] x) ∧ ∀ k < n, ¬ p (f^[k] x) := by
  classical
  exact Nat.find_eq_iff h

/-- When `p x` holds, `hittingTime` equals `0`. -/
theorem hittingTime_of_pos {α : Type*} {p : α → Prop} {f : α → α} {x : α}
    (h : EventuallyHits p f x) (hx : p x) : hittingTime p f x h = 0 :=
  (hittingTime_eq_iff h).mpr ⟨hx, fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩

/-- When `¬ p x`, `hittingTime` shifts by `1` to `f x`. -/
theorem hittingTime_of_neg {α : Type*} {p : α → Prop} {f : α → α} {x : α}
    (h : EventuallyHits p f x) (hnp : ¬ p x) :
    hittingTime p f x h = hittingTime p f (f x) (h.step hnp) + 1 := by
  refine (hittingTime_eq_iff h).mpr ⟨hittingTime_spec p f (f x) (h.step hnp), fun k hk ↦ ?_⟩
  cases k with
  | zero => exact hnp
  | succ m => exact not_prop_iterate_lt_hittingTime (h := h.step hnp) (by omega)

/-- Repeatedly apply `f` to `x` until reaching an iterate satisfying `p`. -/
noncomputable def nestUntil {α : Type*} (p : α → Prop) (f : α → α) (x : α)
    (h : EventuallyHits p f x) : α :=
  f^[hittingTime p f x h] x

/-- Definitional unfolding of `nestUntil`. -/
theorem nestUntil_def {α : Type*} (p : α → Prop) (f : α → α) (x : α)
    (h : EventuallyHits p f x) : nestUntil p f x h = f^[hittingTime p f x h] x :=
  by rfl

/-- The output of `nestUntil` satisfies the target predicate `p`. -/
theorem prop_nestUntil {α : Type*} {p : α → Prop} {f : α → α} {x : α}
    (h : EventuallyHits p f x) : p (nestUntil p f x h) :=
  hittingTime_spec p f x h

/-- When `p x` holds, `nestUntil` returns `x` immediately. -/
theorem nestUntil_of_pos {α : Type*} {p : α → Prop} {f : α → α} {x : α}
    (h : EventuallyHits p f x) (hx : p x) : nestUntil p f x h = x := by
  rw [nestUntil_def, hittingTime_of_pos h hx, Function.iterate_zero_apply]

/-- When `¬ p x`, `nestUntil` advances one step to `f x`. -/
theorem nestUntil_of_neg {α : Type*} {p : α → Prop} {f : α → α} {x : α}
    (h : EventuallyHits p f x) (hnp : ¬ p x) :
    nestUntil p f x h = nestUntil p f (f x) (h.step hnp) := by
  rw [nestUntil_def, hittingTime_of_neg h hnp, Function.iterate_succ_apply, nestUntil_def]

/-- Recursive `if`-expression equation for `nestUntil`. -/
theorem nestUntil_eq_dite {α : Type*} {p : α → Prop} (f : α → α) (x : α)
    [Decidable (p x)] (h : EventuallyHits p f x) :
    nestUntil p f x h = if hp : p x then x else nestUntil p f (f x) (h.step hp) := by
  split_ifs with hp
  · exact nestUntil_of_pos h hp
  · exact nestUntil_of_neg h hp

/-- Characterization of `nestUntil` in terms of the minimal hitting iterate. -/
theorem nestUntil_eq_iff {α : Type*} {p : α → Prop} {f : α → α} {x y : α}
    (h : EventuallyHits p f x) :
    nestUntil p f x h = y ↔ ∃ n : ℕ, f^[n] x = y ∧ p y ∧ ∀ k < n, ¬ p (f^[k] x) := by
  constructor
  · rintro rfl
    exact ⟨hittingTime p f x h, rfl, prop_nestUntil h, fun _ hk ↦
      not_prop_iterate_lt_hittingTime hk⟩
  · rintro ⟨n, rfl, hy, hlt⟩
    rw [nestUntil_def, (hittingTime_eq_iff h).mpr ⟨hy, hlt⟩]

/-- Single-step self-map on `β ⊕ γ` induced by `f : α ⊕ γ → β ⊕ γ`, fixing `Sum.inl` and
stepping via `f` on `Sum.inr`. -/
@[expose] def stepSum {α β γ : Type*} (f : α ⊕ γ → β ⊕ γ) : β ⊕ γ → β ⊕ γ
  | Sum.inl b => Sum.inl b
  | Sum.inr c => f (Sum.inr c)

@[simp]
theorem stepSum_inl {α β γ : Type*} (f : α ⊕ γ → β ⊕ γ) (b : β) :
    stepSum f (Sum.inl b) = Sum.inl b :=
  rfl

@[simp]
theorem stepSum_inr {α β γ : Type*} (f : α ⊕ γ → β ⊕ γ) (c : γ) :
    stepSum f (Sum.inr c) = f (Sum.inr c) :=
  rfl

/-- Every injective map `f : α ⊕ γ → β ⊕ γ` with finite `γ` eventually escapes `γ` when
iterated from `f (Sum.inl a)`, with no finiteness assumption on `α` or `β`. -/
theorem eventuallyHits_stepSum_of_injective {α β γ : Type*} [Finite γ]
    {f : α ⊕ γ → β ⊕ γ} (hf : Function.Injective f) (a : α) :
    EventuallyHits (fun x : β ⊕ γ ↦ x.isLeft) (stepSum f) (f (Sum.inl a)) := by
  classical
  by_contra hnot
  have hright : ∀ n : ℕ, ((stepSum f)^[n] (f (Sum.inl a))).isRight := fun n ↦ by
    cases hval : (stepSum f)^[n] (f (Sum.inl a)) with
    | inl b => exact absurd ⟨n, by simp [hval]⟩ hnot
    | inr c => rfl
  let c : ℕ → γ := fun n ↦ Equiv.sumIsRight ⟨(stepSum f)^[n] (f (Sum.inl a)), hright n⟩
  have hcinr : ∀ n : ℕ, (stepSum f)^[n] (f (Sum.inl a)) = Sum.inr (c n) := fun n ↦
    (congrArg Subtype.val
      (Equiv.sumIsRight.symm_apply_apply ⟨(stepSum f)^[n] (f (Sum.inl a)), hright n⟩)).symm
  have hstep : ∀ n : ℕ, f (Sum.inr (c n)) = Sum.inr (c (n + 1)) := fun n ↦ by
    rw [← stepSum_inr f (c n), ← hcinr n, ← Function.iterate_succ_apply' (stepSum f) n]
    exact hcinr (n + 1)
  have hc0 : f (Sum.inl a) = Sum.inr (c 0) := hcinr 0
  have hinj : Function.Injective c := by
    intro i j hij
    induction i generalizing j with
    | zero =>
      cases j with
      | zero => rfl
      | succ k =>
        have hfalse : f (Sum.inl a) = f (Sum.inr (c k)) := by
          rw [hc0, hstep k, hij]
        exact absurd (hf hfalse) Sum.inl_ne_inr
    | succ m ih =>
      cases j with
      | zero =>
        have hfalse : f (Sum.inr (c m)) = f (Sum.inl a) := by
          rw [hstep m, hc0, hij]
        exact absurd (hf hfalse) Sum.inr_ne_inl
      | succ k =>
        have hmk : f (Sum.inr (c m)) = f (Sum.inr (c k)) := by
          rw [hstep m, hstep k, hij]
        have hcmk : c m = c k := Sum.inr.inj (hf hmk)
        exact congrArg Nat.succ (ih hcmk)
  exact _root_.not_injective_infinite_finite c hinj

/-- Extract the escaped element in `β` given a proof that iterating `stepSum f` from
`f (Sum.inl a)` eventually lands in the left summand. -/
noncomputable def cancelOfEscape {α β γ : Type*} (f : α ⊕ γ → β ⊕ γ) (a : α)
    (h : EventuallyHits (fun x : β ⊕ γ ↦ x.isLeft) (stepSum f) (f (Sum.inl a))) :
    β :=
  Equiv.sumIsLeft ⟨nestUntil (fun x : β ⊕ γ ↦ x.isLeft) (stepSum f) (f (Sum.inl a)) h,
    prop_nestUntil h⟩

/-- Embedding `cancelOfEscape f a h` into `β ⊕ γ` yields the terminal iterate
`nestUntil`. -/
theorem inl_cancelOfEscape {α β γ : Type*} (f : α ⊕ γ → β ⊕ γ) (a : α)
    (h : EventuallyHits (fun x : β ⊕ γ ↦ x.isLeft) (stepSum f) (f (Sum.inl a))) :
    Sum.inl (cancelOfEscape f a h) =
      nestUntil (fun x : β ⊕ γ ↦ x.isLeft) (stepSum f) (f (Sum.inl a)) h := by
  have hsymm := Equiv.sumIsLeft.symm_apply_apply
    ⟨nestUntil (fun x : β ⊕ γ ↦ x.isLeft) (stepSum f) (f (Sum.inl a)) h,
      prop_nestUntil h⟩
  exact congrArg Subtype.val hsymm

private lemma isRight_iff_not_isLeft {α β : Type*} (x : α ⊕ β) :
    x.isRight = true ↔ ¬ (x.isLeft = true) := by
  cases x <;> simp

/-- Characterization of `cancelOfEscape` via the minimal escape iterate. -/
theorem cancelOfEscape_eq_iff {α β γ : Type*} {f : α ⊕ γ → β ⊕ γ} {a : α}
    (h : EventuallyHits (fun x : β ⊕ γ ↦ x.isLeft) (stepSum f) (f (Sum.inl a)))
    {b : β} :
    cancelOfEscape f a h = b ↔
      ∃ n : ℕ, (stepSum f)^[n] (f (Sum.inl a)) = Sum.inl b ∧
        ∀ k < n, ((stepSum f)^[k] (f (Sum.inl a))).isRight := by
  rw [← Sum.inl.inj_iff (α := β) (β := γ), inl_cancelOfEscape, nestUntil_eq_iff]
  constructor
  · rintro ⟨n, hn, _, hlt⟩
    exact ⟨n, hn, fun k hk ↦ (isRight_iff_not_isLeft _).mpr (hlt k hk)⟩
  · rintro ⟨n, hn, hlt⟩
    exact ⟨n, hn, rfl, fun k hk ↦ (isRight_iff_not_isLeft _).mp (hlt k hk)⟩

/-- If `f (Sum.inl a) = Sum.inl b`, then `cancelOfEscape` returns `b`. -/
theorem cancelOfEscape_of_inl {α β γ : Type*} {f : α ⊕ γ → β ⊕ γ} {a : α} {b : β}
    (hb : f (Sum.inl a) = Sum.inl b)
    (h : EventuallyHits (fun x : β ⊕ γ ↦ x.isLeft) (stepSum f) (f (Sum.inl a))) :
    cancelOfEscape f a h = b := by
  apply Sum.inl.inj (β := γ)
  rw [inl_cancelOfEscape, nestUntil_of_pos h (by simp [hb]), hb]

/-- If `f (Sum.inl a) = Sum.inr c`, then `cancelOfEscape` steps into `f (Sum.inr c)`. -/
theorem cancelOfEscape_of_inr {α β γ : Type*} {f : α ⊕ γ → β ⊕ γ} {a : α} {c : γ}
    (hc : f (Sum.inl a) = Sum.inr c)
    (h : EventuallyHits (fun x : β ⊕ γ ↦ x.isLeft) (stepSum f) (f (Sum.inl a))) :
    Sum.inl (cancelOfEscape f a h) =
      nestUntil (fun x : β ⊕ γ ↦ x.isLeft) (stepSum f) (f (Sum.inr c))
        (by
          have hstep := h.step (by simp [hc])
          simpa [hc] using hstep) := by
  rw [inl_cancelOfEscape, nestUntil_of_neg h (by simp [hc])]
  simp only [hc, stepSum_inr]

/-- Map `α → β` extracted from an injective map `f : α ⊕ γ → β ⊕ γ` with finite `γ`. -/
noncomputable def cancelOfInjective {α β γ : Type*} [Finite γ] {f : α ⊕ γ → β ⊕ γ}
    (hf : Function.Injective f) (a : α) : β :=
  cancelOfEscape f a (eventuallyHits_stepSum_of_injective hf a)

private lemma stepSum_orbit_inj {α β γ : Type*} {f : α ⊕ γ → β ⊕ γ}
    (hf : Function.Injective f) {a₁ a₂ : α} {n₁ n₂ : ℕ}
    (heq : (stepSum f)^[n₁] (f (Sum.inl a₁)) = (stepSum f)^[n₂] (f (Sum.inl a₂)))
    (hr₁ : ∀ k < n₁, ((stepSum f)^[k] (f (Sum.inl a₁))).isRight)
    (hr₂ : ∀ k < n₂, ((stepSum f)^[k] (f (Sum.inl a₂))).isRight) :
    n₁ = n₂ ∧ a₁ = a₂ := by
  induction n₁ generalizing n₂ with
  | zero =>
    cases n₂ with
    | zero => exact ⟨rfl, Sum.inl.inj (hf heq)⟩
    | succ m =>
      obtain ⟨c, hc⟩ := Sum.isRight_iff.mp (hr₂ m (Nat.lt_succ_self m))
      have hcontra : f (Sum.inl a₁) = f (Sum.inr c) := by
        simpa [Function.iterate_succ_apply', hc] using heq
      exact absurd (hf hcontra) Sum.inl_ne_inr
  | succ k ih =>
    cases n₂ with
    | zero =>
      obtain ⟨c, hc⟩ := Sum.isRight_iff.mp (hr₁ k (Nat.lt_succ_self k))
      have hcontra : f (Sum.inr c) = f (Sum.inl a₂) := by
        simpa [Function.iterate_succ_apply', hc] using heq
      exact absurd (hf hcontra) Sum.inr_ne_inl
    | succ m =>
      obtain ⟨c₁, hc₁⟩ := Sum.isRight_iff.mp (hr₁ k (Nat.lt_succ_self k))
      obtain ⟨c₂, hc₂⟩ := Sum.isRight_iff.mp (hr₂ m (Nat.lt_succ_self m))
      have hstep : f (Sum.inr c₁) = f (Sum.inr c₂) := by
        simpa [Function.iterate_succ_apply', hc₁, hc₂] using heq
      have hceq : c₁ = c₂ := Sum.inr.inj (hf hstep)
      have heq' : (stepSum f)^[k] (f (Sum.inl a₁)) = (stepSum f)^[m] (f (Sum.inl a₂)) := by
        rw [hc₁, hc₂, hceq]
      have hkm := ih heq'
        (fun j hj ↦ hr₁ j (Nat.lt_succ_of_lt hj))
        (fun j hj ↦ hr₂ j (Nat.lt_succ_of_lt hj))
      exact ⟨congrArg Nat.succ hkm.1, hkm.2⟩

/-- Cancellation preserves injectivity: if `f : α ⊕ γ → β ⊕ γ` is injective with `γ` finite,
then `cancelOfInjective hf : α → β` is injective. -/
theorem cancelOfInjective_injective {α β γ : Type*} [Finite γ] {f : α ⊕ γ → β ⊕ γ}
    (hf : Function.Injective f) : Function.Injective (cancelOfInjective hf) := by
  intro a₁ a₂ ha
  have h1 := (cancelOfEscape_eq_iff (eventuallyHits_stepSum_of_injective hf a₁)).mp rfl
  have h2 := (cancelOfEscape_eq_iff (eventuallyHits_stepSum_of_injective hf a₂)).mp ha.symm
  obtain ⟨n₁, hn₁, hr₁⟩ := h1
  obtain ⟨n₂, hn₂, hr₂⟩ := h2
  exact (stepSum_orbit_inj hf (hn₁.trans hn₂.symm) hr₁ hr₂).2

/-- Cancellation preserves surjectivity: if `f : α ⊕ γ → β ⊕ γ` is surjective with `γ` finite
and escapes from every `Sum.inl a`, then `cancelOfEscape` yields a surjection `α → β`. -/
theorem cancelOfEscape_surjective {α β γ : Type*} [Finite γ] {f : α ⊕ γ → β ⊕ γ}
    (hf : Function.Surjective f)
    (hEsc : ∀ a : α, EventuallyHits (fun x : β ⊕ γ ↦ x.isLeft) (stepSum f)
      (f (Sum.inl a))) :
    Function.Surjective (fun a ↦ cancelOfEscape f a (hEsc a)) := by
  classical
  intro b
  let g : β ⊕ γ → α ⊕ γ := Function.surjInv hf
  have hfg : ∀ y : β ⊕ γ, f (g y) = y := Function.surjInv_eq hf
  let stepBack : α ⊕ γ → α ⊕ γ
    | Sum.inl a => Sum.inl a
    | Sum.inr c => g (Sum.inr c)
  have hhit : EventuallyHits (fun x : α ⊕ γ ↦ x.isLeft) stepBack (g (Sum.inl b)) := by
    by_contra hnot
    have hright : ∀ n : ℕ, (stepBack^[n] (g (Sum.inl b))).isRight := fun n ↦ by
      cases hval : stepBack^[n] (g (Sum.inl b)) with
      | inl a => exact absurd ⟨n, by simp [hval]⟩ hnot
      | inr c => rfl
    let c : ℕ → γ := fun n ↦ Equiv.sumIsRight ⟨stepBack^[n] (g (Sum.inl b)), hright n⟩
    have hcinr : ∀ n : ℕ, stepBack^[n] (g (Sum.inl b)) = Sum.inr (c n) := fun n ↦
      (congrArg Subtype.val
        (Equiv.sumIsRight.symm_apply_apply ⟨stepBack^[n] (g (Sum.inl b)), hright n⟩)).symm
    have hc0 : f (Sum.inr (c 0)) = Sum.inl b := by
      rw [← hcinr 0, Function.iterate_zero_apply, hfg]
    have hstep : ∀ n : ℕ, f (Sum.inr (c (n + 1))) = Sum.inr (c n) := fun n ↦ by
      have hsucc : Sum.inr (c (n + 1)) = g (Sum.inr (c n)) := by
        rw [← hcinr (n + 1), Function.iterate_succ_apply', hcinr n]
      rw [hsucc, hfg]
    have hinj : Function.Injective c := by
      intro i j hij
      induction i generalizing j with
      | zero =>
        cases j with
        | zero => rfl
        | succ k =>
          have hfalse : (Sum.inl b : β ⊕ γ) = Sum.inr (c k) := by
            rw [← hc0, hij, hstep k]
          exact absurd hfalse Sum.inl_ne_inr
      | succ m ih =>
        cases j with
        | zero =>
          have hfalse : (Sum.inr (c m) : β ⊕ γ) = Sum.inl b := by
            rw [← hstep m, hij, hc0]
          exact absurd hfalse Sum.inr_ne_inl
        | succ k =>
          have hcmk : (Sum.inr (c m) : β ⊕ γ) = Sum.inr (c k) := by
            rw [← hstep m, ← hstep k, hij]
          exact congrArg Nat.succ (ih (Sum.inr.inj hcmk))
    exact _root_.not_injective_infinite_finite c hinj
  let a := Equiv.sumIsLeft
    ⟨nestUntil (fun x : α ⊕ γ ↦ x.isLeft) stepBack (g (Sum.inl b)) hhit,
      prop_nestUntil hhit⟩
  have ha_eq : Sum.inl a =
      nestUntil (fun x : α ⊕ γ ↦ x.isLeft) stepBack (g (Sum.inl b)) hhit := by
    have hsymm := Equiv.sumIsLeft.symm_apply_apply
      ⟨nestUntil (fun x : α ⊕ γ ↦ x.isLeft) stepBack (g (Sum.inl b)) hhit,
        prop_nestUntil hhit⟩
    exact congrArg Subtype.val hsymm
  obtain ⟨n, hn, _, hlt⟩ := (nestUntil_eq_iff hhit).mp ha_eq.symm
  refine ⟨a, (cancelOfEscape_eq_iff (hEsc a)).mpr ?_⟩
  cases n with
  | zero =>
    refine ⟨0, ?_, fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
    rw [Function.iterate_zero_apply] at hn ⊢
    rw [← hn, hfg]
  | succ m =>
    have hright_lt : ∀ k ≤ m, (stepBack^[k] (g (Sum.inl b))).isRight := fun k hk ↦
      (isRight_iff_not_isLeft _).mpr (hlt k (Nat.lt_succ_of_le hk))
    let c : ∀ k ≤ m, γ := fun k hk ↦
      Equiv.sumIsRight ⟨stepBack^[k] (g (Sum.inl b)), hright_lt k hk⟩
    have hcinr : ∀ k (hk : k ≤ m), stepBack^[k] (g (Sum.inl b)) = Sum.inr (c k hk) :=
      fun k hk ↦
        (congrArg Subtype.val
          (Equiv.sumIsRight.symm_apply_apply ⟨stepBack^[k] (g (Sum.inl b)), hright_lt k hk⟩)).symm
    have hf_inl_a : f (Sum.inl a) = Sum.inr (c m le_rfl) := by
      have hm_step : Sum.inl a = g (Sum.inr (c m le_rfl)) := by
        rw [← hn, Function.iterate_succ_apply', hcinr m le_rfl]
      rw [hm_step, hfg]
    have hfwd : ∀ j (hj : j ≤ m),
        (stepSum f)^[j] (f (Sum.inl a)) = Sum.inr (c (m - j) (Nat.sub_le m j)) := by
      intro j hj
      induction j with
      | zero =>
        simpa [Nat.sub_zero] using hf_inl_a
      | succ j ih =>
        have hj' : j ≤ m := Nat.le_of_succ_le hj
        rw [Function.iterate_succ_apply', ih hj', stepSum_inr]
        have hstep_back : stepBack^[m - j] (g (Sum.inl b)) =
            g (Sum.inr (c (m - (j + 1)) (Nat.sub_le m (j + 1)))) := by
          have hsub : m - j = (m - (j + 1)) + 1 := by omega
          conv_lhs => rw [hsub, Function.iterate_succ_apply', hcinr _ (Nat.sub_le m (j + 1))]
        rw [← hcinr (m - j) (Nat.sub_le m j), hstep_back, hfg]
    refine ⟨m + 1, ?_, fun k hk ↦ ?_⟩
    · rw [Function.iterate_succ_apply', hfwd m le_rfl, stepSum_inr]
      have h0 : c (m - m) (Nat.sub_le m m) = c 0 (Nat.zero_le m) := by simp
      rw [h0, ← hcinr 0 (Nat.zero_le m), Function.iterate_zero_apply, hfg]
    · rw [hfwd k (Nat.lt_succ_iff.mp hk)]
      rfl

/-- Left-inverse property for `cancelOfInjective` applied to an equivalence. -/
theorem cancelOfInjective_leftInv {α β γ : Type*} [Finite γ]
    (f : α ⊕ γ ≃ β ⊕ γ) (a : α) :
    cancelOfInjective f.symm.injective (cancelOfInjective f.injective a) = a := by
  let b := cancelOfInjective f.injective a
  obtain ⟨n, hn, hlt⟩ :=
    (cancelOfEscape_eq_iff (eventuallyHits_stepSum_of_injective f.injective a)).mp
      (rfl : cancelOfInjective f.injective a = b)
  apply (cancelOfEscape_eq_iff (eventuallyHits_stepSum_of_injective f.symm.injective b)).mpr
  cases n with
  | zero =>
    refine ⟨0, ?_, fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
    rw [Function.iterate_zero_apply] at hn ⊢
    rw [← hn, f.symm_apply_apply]
  | succ m =>
    have hright : ∀ k ≤ m, ((stepSum f)^[k] (f (Sum.inl a))).isRight :=
      fun k hk ↦ hlt k (Nat.lt_succ_of_le hk)
    let c : ∀ k ≤ m, γ := fun k hk ↦
      Equiv.sumIsRight ⟨(stepSum f)^[k] (f (Sum.inl a)), hright k hk⟩
    have hcinr : ∀ k (hk : k ≤ m),
        (stepSum f)^[k] (f (Sum.inl a)) = Sum.inr (c k hk) :=
      fun k hk ↦
        (congrArg Subtype.val
          (Equiv.sumIsRight.symm_apply_apply
            ⟨(stepSum f)^[k] (f (Sum.inl a)), hright k hk⟩)).symm
    have hsymm0 : f.symm (Sum.inl b) = Sum.inr (c m le_rfl) := by
      have hm_step : f (Sum.inr (c m le_rfl)) = Sum.inl b := by
        rw [← stepSum_inr f, ← hcinr m le_rfl, ← Function.iterate_succ_apply' (stepSum f) m]
        exact hn
      rw [← hm_step, f.symm_apply_apply]
    have hrev : ∀ j (hj : j ≤ m),
        (stepSum f.symm)^[j] (f.symm (Sum.inl b)) = Sum.inr (c (m - j) (Nat.sub_le m j)) := by
      intro j hj
      induction j with
      | zero =>
        simpa [Nat.sub_zero] using hsymm0
      | succ j ih =>
        have hj' : j ≤ m := Nat.le_of_succ_le hj
        rw [Function.iterate_succ_apply', ih hj', stepSum_inr]
        have hstep : f (Sum.inr (c (m - (j + 1)) (Nat.sub_le m (j + 1)))) =
            Sum.inr (c (m - j) (Nat.sub_le m j)) := by
          have hsub : m - j = (m - (j + 1)) + 1 := by omega
          rw [← hcinr (m - j) (Nat.sub_le m j)]
          conv_rhs =>
            rw [hsub, Function.iterate_succ_apply', hcinr _ (Nat.sub_le m (j + 1))]
          rfl
        rw [← hstep, f.symm_apply_apply]
    refine ⟨m + 1, ?_, fun k hk ↦ ?_⟩
    · rw [Function.iterate_succ_apply', hrev m le_rfl, stepSum_inr]
      have h0 : c (m - m) (Nat.sub_le m m) = c 0 (Nat.zero_le m) := by simp
      rw [h0, ← hcinr 0 (Nat.zero_le m), Function.iterate_zero_apply, f.symm_apply_apply]
    · rw [hrev k (Nat.lt_succ_iff.mp hk)]
      rfl

/-- Simple subtraction: given a matching `f : α ⊕ γ ≃ β ⊕ γ` with `γ` finite (and arbitrary
`α, β`), extract a matching `cancel f : α ≃ β` by iterating `f` until leaving `γ`. -/
noncomputable def cancel {α β γ : Type*} [Finite γ] (f : α ⊕ γ ≃ β ⊕ γ) : α ≃ β where
  toFun := cancelOfInjective f.injective
  invFun := cancelOfInjective f.symm.injective
  left_inv a := cancelOfInjective_leftInv f a
  right_inv b := cancelOfInjective_leftInv f.symm b

/-- Definitional unfolding of `cancel`. -/
theorem cancel_def {α β γ : Type*} [Finite γ] (f : α ⊕ γ ≃ β ⊕ γ) (a : α) :
    cancel f a = cancelOfInjective f.injective a :=
  by rfl

/-- Embedding `cancel f a` into `β ⊕ γ` equals `nestUntil` along `stepSum f`. -/
theorem inl_cancel_apply {α β γ : Type*} [Finite γ] (f : α ⊕ γ ≃ β ⊕ γ) (a : α) :
    Sum.inl (cancel f a) =
      nestUntil (fun x : β ⊕ γ ↦ x.isLeft) (stepSum f) (f (Sum.inl a))
        (eventuallyHits_stepSum_of_injective f.injective a) :=
  inl_cancelOfEscape (f : α ⊕ γ → β ⊕ γ) a (eventuallyHits_stepSum_of_injective f.injective a)

/-- Characterization of `cancel f a = b` by the minimal escape iterate. -/
theorem cancel_apply_eq_iff {α β γ : Type*} [Finite γ] (f : α ⊕ γ ≃ β ⊕ γ) (a : α) {b : β} :
    cancel f a = b ↔
      ∃ n : ℕ, (stepSum f)^[n] (f (Sum.inl a)) = Sum.inl b ∧
        ∀ k < n, ((stepSum f)^[k] (f (Sum.inl a))).isRight :=
  cancelOfEscape_eq_iff (eventuallyHits_stepSum_of_injective f.injective a)

/-- If `f (Sum.inl a) = Sum.inl b`, then `cancel f a = b`. -/
theorem cancel_apply_of_inl {α β γ : Type*} [Finite γ] {f : α ⊕ γ ≃ β ⊕ γ}
    {a : α} {b : β} (hb : f (Sum.inl a) = Sum.inl b) :
    cancel f a = b :=
  cancelOfEscape_of_inl hb (eventuallyHits_stepSum_of_injective f.injective a)

/-- If `f (Sum.inl a) = Sum.inr c`, then `cancel f a` steps into `f (Sum.inr c)`. -/
theorem cancel_apply_of_inr {α β γ : Type*} [Finite γ] {f : α ⊕ γ ≃ β ⊕ γ}
    {a : α} {c : γ} (hc : f (Sum.inl a) = Sum.inr c) :
    Sum.inl (cancel f a) =
      nestUntil (fun x : β ⊕ γ ↦ x.isLeft) (stepSum f) (f (Sum.inr c))
        (by
          have hstep := (eventuallyHits_stepSum_of_injective f.injective a).step (by simp [hc])
          simpa [hc] using hstep) :=
  cancelOfEscape_of_inr hc (eventuallyHits_stepSum_of_injective f.injective a)

@[simp]
theorem cancel_symm {α β γ : Type*} [Finite γ] (f : α ⊕ γ ≃ β ⊕ γ) :
    (cancel f).symm = cancel f.symm :=
  Equiv.ext fun _ ↦ rfl

@[simp]
theorem cancel_refl (α γ : Type*) [Finite γ] :
    cancel (Equiv.refl (α ⊕ γ)) = Equiv.refl α :=
  Equiv.ext fun _ ↦ cancel_apply_of_inl rfl

/-- When the cancelled summand `γ` is empty, `cancel f` is direct transport along
`Equiv.sumEmpty`. -/
theorem cancel_of_isEmpty {α β γ : Type*} [IsEmpty γ] (f : α ⊕ γ ≃ β ⊕ γ) :
    cancel f = (Equiv.sumEmpty α γ).symm.trans (f.trans (Equiv.sumEmpty β γ)) := by
  ext a
  cases hfa : f (Sum.inl a) with
  | inl b => simp [cancel_apply_of_inl hfa, hfa]
  | inr c => exact isEmptyElim c

@[simp]
theorem cancel_sumCongr {α β γ : Type*} [Finite γ] (e₁ : α ≃ β) (e₂ : γ ≃ γ) :
    cancel (e₁.sumCongr e₂) = e₁ :=
  Equiv.ext fun _ ↦ cancel_apply_of_inl rfl

private lemma cancel_conj_gen {α α' β β' γ γ' : Type*} [Finite γ] [Finite γ']
    (e₁ : α' ≃ α) (f : α ⊕ γ ≃ β ⊕ γ) (e₂ : β ≃ β') (e₃ : γ ≃ γ') :
    cancel ((e₁.sumCongr e₃.symm).trans (f.trans (e₂.sumCongr e₃))) =
      e₁.trans ((cancel f).trans e₂) := by
  let g : α' ⊕ γ' ≃ β' ⊕ γ' := (e₁.sumCongr e₃.symm).trans (f.trans (e₂.sumCongr e₃))
  let φ : β ⊕ γ ≃ β' ⊕ γ' := e₂.sumCongr e₃
  have hsem : Function.Semiconj φ (stepSum f) (stepSum g) := by
    intro x
    cases x with
    | inl b => simp [φ]
    | inr c => simp [φ, g]
  ext a'
  have hiter : ∀ n : ℕ,
      (stepSum g)^[n] (g (Sum.inl a')) = φ ((stepSum f)^[n] (f (Sum.inl (e₁ a')))) :=
    fun n ↦ by
      have hg0 : g (Sum.inl a') = φ (f (Sum.inl (e₁ a'))) := by simp [g, φ]
      rw [hg0]
      exact ((hsem.iterate_right n).eq _).symm
  obtain ⟨n, hn, hr⟩ := (cancel_apply_eq_iff f (e₁ a')).mp rfl
  refine (cancel_apply_eq_iff g a').mpr ⟨n, ?_, fun k hk ↦ ?_⟩
  · rw [hiter n, hn]
    simp [φ]
  · rw [hiter k]
    cases hfk : (stepSum f)^[k] (f (Sum.inl (e₁ a'))) with
    | inl b =>
      have hrb := hr k hk
      simp [hfk] at hrb
    | inr c => simp [φ]

/-- Conjugating the cancelled summand `γ` by an equivalence `e : γ ≃ γ'` preserves
`cancel f`. -/
theorem cancel_conj_right {α β γ γ' : Type*} [Finite γ] [Finite γ']
    (f : α ⊕ γ ≃ β ⊕ γ) (e : γ ≃ γ') :
    cancel (((Equiv.refl α).sumCongr e.symm).trans (f.trans ((Equiv.refl β).sumCongr e))) =
      cancel f := by
  simpa using cancel_conj_gen (Equiv.refl α) f (Equiv.refl β) e

/-- Conjugating the outer summands `α` and `β` commutes with `cancel`. -/
theorem cancel_conj_left {α α' β β' γ : Type*} [Finite γ]
    (e₁ : α' ≃ α) (f : α ⊕ γ ≃ β ⊕ γ) (e₂ : β ≃ β') :
    cancel ((e₁.sumCongr (Equiv.refl γ)).trans (f.trans (e₂.sumCongr (Equiv.refl γ)))) =
      e₁.trans ((cancel f).trans e₂) := by
  simpa using cancel_conj_gen e₁ f e₂ (Equiv.refl γ)

/-! ### Repeated subtraction -/

private lemma stepSum_assoc_orbit {α β γ δ : Type*}
    (f : (α ⊕ γ) ⊕ δ ≃ (β ⊕ γ) ⊕ δ) (u : α ⊕ γ) {n : ℕ} {x : β ⊕ γ}
    (hn : (stepSum f)^[n] (f (Sum.inl u)) = Sum.inl x)
    (hr : ∀ k < n, ((stepSum f)^[k] (f (Sum.inl u))).isRight) :
    (stepSum ((Equiv.sumAssoc α γ δ).symm.trans (f.trans (Equiv.sumAssoc β γ δ))))^[n]
        (Equiv.sumAssoc β γ δ (f (Sum.inl u))) = Equiv.sumAssoc β γ δ (Sum.inl x) ∧
      ∀ k < n, ((stepSum ((Equiv.sumAssoc α γ δ).symm.trans
        (f.trans (Equiv.sumAssoc β γ δ))))^[k] (Equiv.sumAssoc β γ δ (f (Sum.inl u)))).isRight := by
  let F : α ⊕ (γ ⊕ δ) ≃ β ⊕ (γ ⊕ δ) :=
    (Equiv.sumAssoc α γ δ).symm.trans (f.trans (Equiv.sumAssoc β γ δ))
  let φ := Equiv.sumAssoc β γ δ
  have hiter : ∀ k ≤ n, (stepSum F)^[k] (φ (f (Sum.inl u))) =
      φ ((stepSum f)^[k] (f (Sum.inl u))) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      obtain ⟨d, hd⟩ := Sum.isRight_iff.mp (hr k (Nat.lt_of_succ_le hk))
      rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hk), hd,
        Equiv.sumAssoc_apply_inr, stepSum_inr, Function.iterate_succ_apply', hd, stepSum_inr]
      rfl
  refine ⟨by rw [hiter n le_rfl, hn], fun k hk ↦ ?_⟩
  obtain ⟨d, hd⟩ := Sum.isRight_iff.mp (hr k hk)
  rw [hiter k (Nat.le_of_lt hk), hd]
  rfl

/-- Repeated subtraction on disjoint sums: cancelling `δ` and then `γ` equals cancelling `γ ⊕ δ`.
-/
theorem cancel_cancel {α β γ δ : Type*} [Finite γ] [Finite δ]
    (f : (α ⊕ γ) ⊕ δ ≃ (β ⊕ γ) ⊕ δ) :
    cancel (cancel f) =
      cancel ((Equiv.sumAssoc α γ δ).symm.trans (f.trans (Equiv.sumAssoc β γ δ))) := by
  let g : α ⊕ γ ≃ β ⊕ γ := cancel f
  let F : α ⊕ (γ ⊕ δ) ≃ β ⊕ (γ ⊕ δ) :=
    (Equiv.sumAssoc α γ δ).symm.trans (f.trans (Equiv.sumAssoc β γ δ))
  have hsim : ∀ m : ℕ, ∀ (u : α ⊕ γ) (b : β),
      (stepSum g)^[m] (g u) = Sum.inl b →
      (∀ j < m, ((stepSum g)^[j] (g u)).isRight) →
      ∃ N : ℕ, (stepSum F)^[N] (Equiv.sumAssoc β γ δ (f (Sum.inl u))) = Sum.inl b ∧
        ∀ k < N, ((stepSum F)^[k] (Equiv.sumAssoc β γ δ (f (Sum.inl u)))).isRight := by
    intro m
    induction m with
    | zero =>
      intro u b hm _
      rw [Function.iterate_zero_apply] at hm
      obtain ⟨n, hn, hr⟩ := (cancel_apply_eq_iff f u).mp hm
      obtain ⟨hnF, hrF⟩ := stepSum_assoc_orbit f u hn hr
      rw [Equiv.sumAssoc_apply_inl_inl] at hnF
      exact ⟨n, hnF, hrF⟩
    | succ m ih =>
      intro u b hm hrm
      obtain ⟨c, hc⟩ := Sum.isRight_iff.mp (hrm 0 (Nat.zero_lt_succ m))
      rw [Function.iterate_zero_apply] at hc
      have hm' : (stepSum g)^[m] (g (Sum.inr c)) = Sum.inl b := by
        simpa [Function.iterate_succ_apply, hc, stepSum_inr] using hm
      have hrm' : ∀ j < m, ((stepSum g)^[j] (g (Sum.inr c))).isRight := fun j hj ↦ by
        have := hrm (j + 1) (Nat.succ_lt_succ hj)
        simpa [Function.iterate_succ_apply, hc, stepSum_inr] using this
      obtain ⟨N₂, hN₂, hrN₂⟩ := ih (Sum.inr c) b hm' hrm'
      obtain ⟨n₁, hn₁, hr₁⟩ := (cancel_apply_eq_iff f u).mp hc
      obtain ⟨hnF₁, hrF₁⟩ := stepSum_assoc_orbit f u hn₁ hr₁
      have hstep_n₁ : (stepSum F)^[n₁ + 1] (Equiv.sumAssoc β γ δ (f (Sum.inl u))) =
          Equiv.sumAssoc β γ δ (f (Sum.inl (Sum.inr c))) := by
        rw [Function.iterate_succ_apply', hnF₁, Equiv.sumAssoc_apply_inl_inr, stepSum_inr]
        rfl
      refine ⟨N₂ + (n₁ + 1), ?_, fun k hk ↦ ?_⟩
      · rw [Function.iterate_add_apply, hstep_n₁, hN₂]
      · rcases Nat.lt_trichotomy k n₁ with hlt | rfl | hgt
        · exact hrF₁ k hlt
        · rw [hnF₁]
          rfl
        · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt hgt
          have hk' : k = j + (n₁ + 1) := by omega
          have hjN₂ : j < N₂ := by omega
          rw [hk', Function.iterate_add_apply, hstep_n₁]
          exact hrN₂ j hjN₂
  ext a
  symm
  obtain ⟨m, hm, hrm⟩ := (cancel_apply_eq_iff g a).mp rfl
  obtain ⟨N, hN, hrN⟩ := hsim m (Sum.inl a) (cancel g a) hm hrm
  exact (cancel_apply_eq_iff F a).mpr ⟨N, hN, hrN⟩

/-- Cancelling `δ` then `γ` from `f : α ⊕ (γ ⊕ δ) ≃ β ⊕ (γ ⊕ δ)` equals `cancel f`. -/
theorem cancel_cancel_sumAssoc {α β γ δ : Type*} [Finite γ] [Finite δ]
    (f : α ⊕ (γ ⊕ δ) ≃ β ⊕ (γ ⊕ δ)) :
    cancel (cancel ((Equiv.sumAssoc α γ δ).trans
      (f.trans (Equiv.sumAssoc β γ δ).symm))) = cancel f := by
  rw [cancel_cancel]
  congr 1
  ext x
  rcases x with a | (c | d) <;> simp

/-- Cancelling `γ` then `δ` from `f : α ⊕ (γ ⊕ δ) ≃ β ⊕ (γ ⊕ δ)` equals `cancel f`. -/
theorem cancel_cancel_sumAssoc_comm {α β γ δ : Type*} [Finite γ] [Finite δ]
    (f : α ⊕ (γ ⊕ δ) ≃ β ⊕ (γ ⊕ δ)) :
    cancel (cancel (((Equiv.sumAssoc α δ γ).trans
        ((Equiv.refl α).sumCongr (Equiv.sumComm δ γ))).trans
      (f.trans ((Equiv.sumAssoc β δ γ).trans
        ((Equiv.refl β).sumCongr (Equiv.sumComm δ γ))).symm))) = cancel f := by
  rw [cancel_cancel]
  have heq :
      (Equiv.sumAssoc α δ γ).symm.trans
        ((((Equiv.sumAssoc α δ γ).trans ((Equiv.refl α).sumCongr (Equiv.sumComm δ γ))).trans
          (f.trans ((Equiv.sumAssoc β δ γ).trans
            ((Equiv.refl β).sumCongr (Equiv.sumComm δ γ))).symm)).trans
          (Equiv.sumAssoc β δ γ)) =
      ((Equiv.refl α).sumCongr (Equiv.sumComm γ δ).symm).trans
        (f.trans ((Equiv.refl β).sumCongr (Equiv.sumComm γ δ))) := by
    ext x
    rcases x with a | (d | c) <;> simp
  rw [heq, cancel_conj_right]

/-- Symmetric repeated subtraction on `α ⊕ (γ ⊕ δ) ≃ β ⊕ (γ ⊕ δ)`: cancelling `δ` then `γ`,
cancelling `γ ⊕ δ` directly, and cancelling `γ` then `δ` all agree. -/
theorem cancel_sum_repeated {α β γ δ : Type*} [Finite γ] [Finite δ]
    (f : α ⊕ (γ ⊕ δ) ≃ β ⊕ (γ ⊕ δ)) :
    cancel (cancel ((Equiv.sumAssoc α γ δ).trans
        (f.trans (Equiv.sumAssoc β γ δ).symm))) = cancel f ∧
      cancel f =
        cancel (cancel (((Equiv.sumAssoc α δ γ).trans
            ((Equiv.refl α).sumCongr (Equiv.sumComm δ γ))).trans
          (f.trans ((Equiv.sumAssoc β δ γ).trans
            ((Equiv.refl β).sumCongr (Equiv.sumComm δ γ))).symm))) :=
  ⟨cancel_cancel_sumAssoc f, (cancel_cancel_sumAssoc_comm f).symm⟩

/-- Canonical decomposition of a subset `↥T` into `↥(T \ S) ⊕ ↥(T ∩ S)`. -/
noncomputable def setDiffSumInterEquiv {γ : Type*} (T S : Set γ) :
    ↥T ≃ ↥(T \ S : Set γ) ⊕ ↥(T ∩ S : Set γ) where
  toFun x := by
    classical
    exact if hx : x.1 ∈ S then Sum.inr ⟨x.1, x.2, hx⟩ else Sum.inl ⟨x.1, x.2, hx⟩
  invFun
    | Sum.inl x => ⟨x.1, x.2.1⟩
    | Sum.inr x => ⟨x.1, x.2.1⟩
  left_inv x := by
    classical
    dsimp
    split_ifs <;> rfl
  right_inv x := by
    classical
    rcases x with ⟨x, hxT, hxS⟩ | ⟨x, hxT, hxS⟩ <;> simp [hxS]

@[simp]
theorem setDiffSumInterEquiv_symm_inl {γ : Type*} (T S : Set γ) (x : ↥(T \ S : Set γ)) :
    (setDiffSumInterEquiv T S).symm (Sum.inl x) = ⟨x.1, x.2.1⟩ :=
  by rfl

@[simp]
theorem setDiffSumInterEquiv_symm_inr {γ : Type*} (T S : Set γ) (x : ↥(T ∩ S : Set γ)) :
    (setDiffSumInterEquiv T S).symm (Sum.inr x) = ⟨x.1, x.2.1⟩ :=
  by rfl

@[simp]
theorem setDiffSumInterEquiv_apply_of_mem {γ : Type*} {T S : Set γ} (x : ↥T) (hx : x.1 ∈ S) :
    setDiffSumInterEquiv T S x = Sum.inr ⟨x.1, x.2, hx⟩ := by
  classical
  exact dite_eq_left hx

@[simp]
theorem setDiffSumInterEquiv_apply_of_notMem {γ : Type*} {T S : Set γ} (x : ↥T) (hx : x.1 ∉ S) :
    setDiffSumInterEquiv T S x = Sum.inl ⟨x.1, x.2, hx⟩ := by
  classical
  exact dite_eq_right hx

/-- Cancel a finite subset `S` out of a matching `f : α ⊕ ↥T ≃ β ⊕ ↥T`, leaving `↥(T \ S)`. -/
noncomputable def cancelSet {α β γ : Type*} {T : Set γ} (S : Set γ) [Finite S]
    (f : α ⊕ ↥T ≃ β ⊕ ↥T) : α ⊕ ↥(T \ S : Set γ) ≃ β ⊕ ↥(T \ S : Set γ) :=
  let eT := setDiffSumInterEquiv T S
  let f' : (α ⊕ ↥(T \ S : Set γ)) ⊕ ↥(T ∩ S : Set γ) ≃
      (β ⊕ ↥(T \ S : Set γ)) ⊕ ↥(T ∩ S : Set γ) :=
    ((Equiv.sumAssoc α _ _).trans ((Equiv.refl α).sumCongr eT.symm)).trans
      (f.trans (((Equiv.refl β).sumCongr eT).trans (Equiv.sumAssoc β _ _).symm))
  cancel f'

/-- Definitional unfolding of `cancelSet`. -/
theorem cancelSet_def {α β γ : Type*} {T : Set γ} (S : Set γ) [Finite S]
    (f : α ⊕ ↥T ≃ β ⊕ ↥T) :
    cancelSet S f =
      cancel
        (((Equiv.sumAssoc α _ _).trans
            ((Equiv.refl α).sumCongr (setDiffSumInterEquiv T S).symm)).trans
          (f.trans (((Equiv.refl β).sumCongr (setDiffSumInterEquiv T S)).trans
            (Equiv.sumAssoc β _ _).symm))) :=
  by rfl

@[simp]
theorem cancelSet_symm {α β γ : Type*} {T : Set γ} (S : Set γ) [Finite S]
    (f : α ⊕ ↥T ≃ β ⊕ ↥T) :
    (cancelSet S f).symm = cancelSet S f.symm := by
  rw [cancelSet_def, cancel_symm, cancelSet_def]
  congr 1

/-- Cancelling a finite superset `S ⊇ T` from `f : α ⊕ ↥T ≃ β ⊕ ↥T` and dropping the empty
remainder `T \ S` equals `cancel f`. -/
theorem cancelSet_of_subset {α β γ : Type*} {T S : Set γ} [Finite T] [Finite S]
    (hTS : T ⊆ S) (f : α ⊕ ↥T ≃ β ⊕ ↥T) :
    (@Equiv.sumEmpty α ↥(T \ S : Set γ) ⟨fun ⟨_, hxT, hxS⟩ ↦ hxS (hTS hxT)⟩).symm.trans
        ((cancelSet S f).trans
          (@Equiv.sumEmpty β ↥(T \ S : Set γ) ⟨fun ⟨_, hxT, hxS⟩ ↦ hxS (hTS hxT)⟩)) =
      cancel f := by
  let hEmpty : IsEmpty ↥(T \ S : Set γ) := ⟨fun ⟨_, hxT, hxS⟩ ↦ hxS (hTS hxT)⟩
  let eInter : ↥(T ∩ S : Set γ) ≃ ↥T :=
    { toFun := fun x ↦ ⟨x.1, x.2.1⟩
      invFun := fun x ↦ ⟨x.1, x.2, hTS x.2⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [cancelSet_def]
  change
    ((@Equiv.sumEmpty α ↥(T \ S : Set γ) hEmpty).symm.trans
      ((cancel _).trans (@Equiv.sumEmpty β ↥(T \ S : Set γ) hEmpty))) = _
  rw [← cancel_conj_gen (@Equiv.sumEmpty α ↥(T \ S : Set γ) hEmpty).symm _
    (@Equiv.sumEmpty β ↥(T \ S : Set γ) hEmpty) eInter]
  congr 1
  ext x
  rcases x with a | x
  · cases hfa : f (Sum.inl a) with
    | inl b => simp [hfa]
    | inr y => simp [hfa, hTS y.2, eInter]
  · cases hfx : f (Sum.inr x) with
    | inl b => simp [eInter, hfx]
    | inr y => simp [eInter, hfx, hTS y.2]

/-- Repeated subtraction on arbitrary subsets: cancelling `C` and then `D` from
`f : α ⊕ ↥T ≃ β ⊕ ↥T` equals cancelling `C ∪ D` directly (up to `(T \ C) \ D = T \ (C ∪ D)`). -/
theorem cancelSet_cancelSet {α β γ : Type*} {T : Set γ} (C D : Set γ) [Finite C] [Finite D]
    (f : α ⊕ ↥T ≃ β ⊕ ↥T) :
    ((Equiv.refl α).sumCongr
          (Set.equivOfEq (Set.sdiff_sdiff : (T \ C) \ D = T \ (C ∪ D)))).symm.trans
        ((cancelSet D (cancelSet C f)).trans
          ((Equiv.refl β).sumCongr
            (Set.equivOfEq (Set.sdiff_sdiff : (T \ C) \ D = T \ (C ∪ D))))) =
      cancelSet (C ∪ D) f := by
  let eDiff : ↥((T \ C) \ D : Set γ) ≃ ↥(T \ (C ∪ D) : Set γ) := Set.equivOfEq Set.sdiff_sdiff
  let eInter : ↥((T \ C) ∩ D : Set γ) ⊕ ↥(T ∩ C : Set γ) ≃ ↥(T ∩ (C ∪ D) : Set γ) :=
    { toFun := fun
        | Sum.inl x => ⟨x.1, x.2.1.1, Or.inr x.2.2⟩
        | Sum.inr x => ⟨x.1, x.2.1, Or.inl x.2.2⟩
      invFun := fun x ↦ by
        classical
        exact if hx : x.1 ∈ C then Sum.inr ⟨x.1, x.2.1, hx⟩
          else Sum.inl ⟨x.1, ⟨x.2.1, hx⟩, x.2.2.resolve_left hx⟩
      left_inv := fun x ↦ by
        classical
        rcases x with ⟨x, ⟨hxT, hxC⟩, hxD⟩ | ⟨x, hxT, hxC⟩ <;> simp [hxC]
      right_inv := fun x ↦ by
        classical
        dsimp
        split_ifs <;> rfl }
  have hL :
      ((Equiv.refl α).sumCongr eDiff).symm = (Equiv.refl α).sumCongr eDiff.symm :=
    rfl
  rw [cancelSet_def D (cancelSet C f), hL, ← cancel_conj_left, cancelSet_def C f]
  rw [Equiv.trans_assoc _ _ (((Equiv.refl β).sumCongr eDiff).sumCongr _)]
  rw [Equiv.trans_assoc (cancel _) _ _]
  rw [← Equiv.trans_assoc (((Equiv.refl α).sumCongr eDiff.symm).sumCongr _) _ _]
  rw [← cancel_conj_left, cancel_cancel, cancelSet_def (C ∪ D) f]
  rw [← cancel_conj_right _ eInter.symm]
  congr 1
  ext x
  classical
  rcases x with (a | x) | (y | z)
  · cases hfa : f (Sum.inl a) with
    | inl b => simp [hfa]
    | inr w =>
      by_cases hwC : w.1 ∈ C <;> by_cases hwD : w.1 ∈ D <;>
        simp [hfa, hwC, hwD, eInter, eDiff]
  · cases hfx : f (Sum.inr ⟨x.1, x.2.1⟩) with
    | inl b => simp [eDiff, hfx]
    | inr w =>
      by_cases hwC : w.1 ∈ C <;> by_cases hwD : w.1 ∈ D <;>
        simp [eDiff, hfx, hwC, hwD, eInter]
  · cases hfy : f (Sum.inr ⟨y.1, y.2.1.1⟩) with
    | inl b => simp [eInter, hfy]
    | inr w =>
      by_cases hwC : w.1 ∈ C <;> by_cases hwD : w.1 ∈ D <;>
        simp [eInter, hfy, hwC, hwD, eDiff]
  · cases hfz : f (Sum.inr ⟨z.1, z.2.1⟩) with
    | inl b => simp [eInter, hfz]
    | inr w =>
      by_cases hwC : w.1 ∈ C <;> by_cases hwD : w.1 ∈ D <;>
        simp [eInter, hfz, hwC, hwD, eDiff]

private lemma cancelSet_transport_union_comm {α β γ : Type*} (C D : Set γ) [Finite C] [Finite D]
    (f : α ⊕ ↥(C ∪ D : Set γ) ≃ β ⊕ ↥(C ∪ D : Set γ)) :
    let eComm : ↥(C ∪ D : Set γ) ≃ ↥(D ∪ C : Set γ) := Set.equivOfEq (Set.union_comm C D)
    let f' : α ⊕ ↥(D ∪ C : Set γ) ≃ β ⊕ ↥(D ∪ C : Set γ) :=
      ((Equiv.refl α).sumCongr eComm.symm).trans (f.trans ((Equiv.refl β).sumCongr eComm))
    (@Equiv.sumEmpty α ↥(((C ∪ D) \ D) \ C : Set γ)
          ⟨fun ⟨_, ⟨hCD, hD⟩, hC⟩ ↦ hCD.elim hC hD⟩).symm.trans
        ((cancelSet C (cancelSet D f)).trans
          (@Equiv.sumEmpty β ↥(((C ∪ D) \ D) \ C : Set γ)
            ⟨fun ⟨_, ⟨hCD, hD⟩, hC⟩ ↦ hCD.elim hC hD⟩)) =
      (@Equiv.sumEmpty α ↥(((D ∪ C) \ D) \ C : Set γ)
          ⟨fun ⟨_, ⟨hDC, hD⟩, hC⟩ ↦ hDC.elim hD hC⟩).symm.trans
        ((cancelSet C (cancelSet D f')).trans
          (@Equiv.sumEmpty β ↥(((D ∪ C) \ D) \ C : Set γ)
            ⟨fun ⟨_, ⟨hDC, hD⟩, hC⟩ ↦ hDC.elim hD hC⟩)) := by
  intro eComm f'
  let hDC₁ : IsEmpty ↥(((C ∪ D) \ D) \ C : Set γ) := ⟨fun ⟨_, ⟨hCD, hD⟩, hC⟩ ↦ hCD.elim hC hD⟩
  let hDC₂ : IsEmpty ↥(((D ∪ C) \ D) \ C : Set γ) := ⟨fun ⟨_, ⟨hDC, hD⟩, hC⟩ ↦ hDC.elim hD hC⟩
  let eSub : ↥((C ∪ D) \ D : Set γ) ≃ ↥((D ∪ C) \ D : Set γ) :=
    Set.equivOfEq (congrArg (· \ D) (Set.union_comm C D))
  have hD_conj :
      ((Equiv.refl α).sumCongr eSub).trans
          ((cancelSet D f').trans ((Equiv.refl β).sumCongr eSub.symm)) =
        cancelSet D f := by
    rw [cancelSet_def D f, cancelSet_def D f', ← cancel_conj_left]
    let eInter : ↥(((D ∪ C) ∩ D : Set γ)) ≃ ↥(((C ∪ D) ∩ D : Set γ)) :=
      Set.equivOfEq (congrArg (· ∩ D) (Set.union_comm D C))
    rw [← cancel_conj_right _ eInter]
    congr 1
    ext x
    classical
    rcases x with (a | x) | y
    · cases hfa : f (Sum.inl a) with
      | inl b => simp [f', hfa]
      | inr w =>
        by_cases hwD : w.1 ∈ D <;> simp [f', hfa, hwD, eComm, eSub, eInter]
    · cases hfx : f (Sum.inr ⟨x.1, x.2.1⟩) with
      | inl b => simp [f', hfx, eSub, eComm]
      | inr w =>
        by_cases hwD : w.1 ∈ D <;> simp [f', hfx, hwD, eComm, eSub, eInter]
    · cases hfy : f (Sum.inr ⟨y.1, y.2.1⟩) with
      | inl b => simp [f', hfy, eInter, eComm]
      | inr w =>
        by_cases hwD : w.1 ∈ D <;> simp [f', hfy, hwD, eComm, eSub, eInter]
  rw [← hD_conj]
  let eInterC : ↥(((C ∪ D) \ D) ∩ C : Set γ) ≃ ↥(((D ∪ C) \ D) ∩ C : Set γ) :=
    Set.equivOfEq (congrArg (fun s ↦ (s \ D) ∩ C) (Set.union_comm C D))
  rw [cancelSet_def C _, cancelSet_def C (cancelSet D f')]
  change
    ((@Equiv.sumEmpty α _ hDC₁).symm.trans ((cancel _).trans (@Equiv.sumEmpty β _ hDC₁))) =
      ((@Equiv.sumEmpty α _ hDC₂).symm.trans
        ((cancel _).trans (@Equiv.sumEmpty β _ hDC₂)))
  rw [← cancel_conj_gen (@Equiv.sumEmpty α _ hDC₁).symm _ (@Equiv.sumEmpty β _ hDC₁) eInterC]
  rw [← cancel_conj_gen (@Equiv.sumEmpty α _ hDC₂).symm _ (@Equiv.sumEmpty β _ hDC₂) (Equiv.refl _)]
  congr 1
  ext x
  classical
  rcases x with a | x
  · cases hfa : cancelSet D f' (Sum.inl a) with
    | inl b => simp [hfa, eSub]
    | inr w =>
      by_cases hwC : w.1 ∈ C
      · simp [hfa, hwC, eSub, eInterC]
      · exact False.elim (hDC₂.false ⟨w.1, w.2, hwC⟩)
  · cases hfx : cancelSet D f' (Sum.inr ⟨x.1, x.2.1⟩) with
    | inl b => simp [hfx, eInterC, eSub]
    | inr w =>
      by_cases hwC : w.1 ∈ C
      · simp [hfx, hwC, eSub, eInterC]
      · exact False.elim (hDC₂.false ⟨w.1, w.2, hwC⟩)

private lemma cancelSet_union_left {α β γ : Type*} (C D : Set γ) [Finite C] [Finite D]
    (f : α ⊕ ↥(C ∪ D : Set γ) ≃ β ⊕ ↥(C ∪ D : Set γ)) :
    (@Equiv.sumEmpty α ↥(((C ∪ D) \ C) \ D : Set γ)
        ⟨fun ⟨_, ⟨hU, h₁⟩, h₂⟩ ↦ hU.elim h₁ h₂⟩).symm.trans
      ((cancelSet D (cancelSet C f)).trans
        (@Equiv.sumEmpty β ↥(((C ∪ D) \ C) \ D : Set γ)
          ⟨fun ⟨_, ⟨hU, h₁⟩, h₂⟩ ↦ hU.elim h₁ h₂⟩)) = cancel f := by
  have hsub := cancelSet_of_subset (Set.Subset.refl (C ∪ D)) f
  have hcs := cancelSet_cancelSet C D f
  rw [← hsub]
  ext a
  simp only [Equiv.trans_apply, Equiv.sumEmpty_symm_apply]
  rcases hga : cancelSet D (cancelSet C f) (Sum.inl a) with b | x
  · have hcsa := Equiv.congr_fun hcs (Sum.inl a)
    simp only [Equiv.trans_apply, Equiv.sumCongr_apply] at hcsa
    change Equiv.sumCongr (Equiv.refl β) (Set.equivOfEq _)
        ((cancelSet D (cancelSet C f)) (Sum.inl a)) =
      cancelSet (C ∪ D) f (Sum.inl a) at hcsa
    rw [hga] at hcsa
    simp only [Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inl] at hcsa
    rw [← hcsa]
    rfl
  · exact False.elim (x.2.1.1.elim x.2.1.2 x.2.2)

/-- Repeated subtraction for finite, possibly non-disjoint sets `C, D`: cancelling `C` then `D`,
cancelling `C ∪ D` directly, and cancelling `D` then `C` all produce the same matching `α ≃ β`.
-/
theorem cancelSet_union {α β γ : Type*} (C D : Set γ) [Finite C] [Finite D]
    (f : α ⊕ ↥(C ∪ D : Set γ) ≃ β ⊕ ↥(C ∪ D : Set γ)) :
    ((@Equiv.sumEmpty α ↥(((C ∪ D) \ C) \ D : Set γ)
          ⟨fun ⟨_, ⟨hCD, hC⟩, hD⟩ ↦ hCD.elim hC hD⟩).symm.trans
        ((cancelSet D (cancelSet C f)).trans
          (@Equiv.sumEmpty β ↥(((C ∪ D) \ C) \ D : Set γ)
            ⟨fun ⟨_, ⟨hCD, hC⟩, hD⟩ ↦ hCD.elim hC hD⟩)) = cancel f) ∧
      (cancel f =
        (@Equiv.sumEmpty α ↥(((C ∪ D) \ D) \ C : Set γ)
            ⟨fun ⟨_, ⟨hCD, hD⟩, hC⟩ ↦ hCD.elim hC hD⟩).symm.trans
          ((cancelSet C (cancelSet D f)).trans
            (@Equiv.sumEmpty β ↥(((C ∪ D) \ D) \ C : Set γ)
              ⟨fun ⟨_, ⟨hCD, hD⟩, hC⟩ ↦ hCD.elim hC hD⟩))) := by
  refine ⟨cancelSet_union_left C D f, ?_⟩
  let eComm : ↥(C ∪ D : Set γ) ≃ ↥(D ∪ C : Set γ) := Set.equivOfEq (Set.union_comm C D)
  let f' : α ⊕ ↥(D ∪ C : Set γ) ≃ β ⊕ ↥(D ∪ C : Set γ) :=
    ((Equiv.refl α).sumCongr eComm.symm).trans (f.trans ((Equiv.refl β).sumCongr eComm))
  have h2 := cancelSet_union_left D C f'
  have hcancel_eq : cancel f' = cancel f := cancel_conj_right f eComm
  rw [cancelSet_transport_union_comm C D f, h2, hcancel_eq]

/-- Repeated subtraction via `cancel`: cancelling `C` then `D`, cancelling `C ∪ D` directly,
and cancelling `D` then `C` all yield equal matchings `α ≃ β`. -/
theorem cancel_cancelSet_union {α β γ : Type*} (C D : Set γ) [Finite C] [Finite D]
    (f : α ⊕ ↥(C ∪ D : Set γ) ≃ β ⊕ ↥(C ∪ D : Set γ)) :
    cancel (cancelSet D (cancelSet C f)) = cancel f ∧
      cancel f = cancel (cancelSet C (cancelSet D f)) := by
  let hCD : IsEmpty ↥(((C ∪ D) \ C) \ D : Set γ) := ⟨fun ⟨_, ⟨hCD, hC⟩, hD⟩ ↦ hCD.elim hC hD⟩
  let hDC : IsEmpty ↥(((C ∪ D) \ D) \ C : Set γ) := ⟨fun ⟨_, ⟨hCD, hD⟩, hC⟩ ↦ hCD.elim hC hD⟩
  obtain ⟨h1, h2⟩ := cancelSet_union C D f
  refine ⟨?_, ?_⟩
  · rw [@cancel_of_isEmpty α β _ hCD]
    exact h1
  · rw [@cancel_of_isEmpty α β _ hDC]
    exact h2

/-! ### Compiled-source discrepancy counterexamples -/

/-- Counterexample showing that `f : Fin 1 ≃ Fin 1` and `g : Fin 2 ≃ Fin 2` exist while
`Fin 1 ⊕ Fin 1 ≃ Fin 2 ⊕ Fin 2` is empty (contrast with the transposed disjoint union
`f + g : A + B ≃ C + D` in the source). -/
theorem exists_equiv_not_sum_transposed :
    Nonempty (Fin 1 ≃ Fin 1) ∧ Nonempty (Fin 2 ≃ Fin 2) ∧
      IsEmpty (Fin 1 ⊕ Fin 1 ≃ Fin 2 ⊕ Fin 2) := by
  refine ⟨⟨Equiv.refl _⟩, ⟨Equiv.refl _⟩, ⟨fun e ↦ ?_⟩⟩
  have h := Fintype.card_congr e
  simp at h

/-- Counterexample showing that a surjective map `Fin 2 ⊕ Fin 1 → Fin 1 ⊕ Fin 1` can trap an
element of `Fin 2` in `Fin 1` without ever hitting `Sum.inl`. -/
theorem exists_surjective_not_eventuallyHits_stepSum :
    ∃ f : Fin 2 ⊕ Fin 1 → Fin 1 ⊕ Fin 1, Function.Surjective f ∧
      ∃ a : Fin 2, ¬ EventuallyHits (fun x : Fin 1 ⊕ Fin 1 ↦ x.isLeft) (stepSum f)
        (f (Sum.inl a)) := by
  let f : Fin 2 ⊕ Fin 1 → Fin 1 ⊕ Fin 1
    | Sum.inl 0 => Sum.inl 0
    | Sum.inl _ => Sum.inr 0
    | Sum.inr _ => Sum.inr 0
  refine ⟨f, ?_, 1, ?_⟩
  · rintro (y | y)
    · rw [Fin.eq_zero y]
      exact ⟨Sum.inl 0, rfl⟩
    · rw [Fin.eq_zero y]
      exact ⟨Sum.inr 0, rfl⟩
  · rintro ⟨n, hn⟩
    have hfix : (stepSum f)^[n] (f (Sum.inl 1)) = Sum.inr 0 :=
      Function.iterate_fixed rfl n
    simp [hfix] at hn

/-- Counterexample showing that a plain everywhere-escaping function on `Fin 2 ⊕ ↥({0} ∪ {0})`
need not induce a bijection on `Fin 2`. -/
theorem exists_map_union_escape_not_bijective :
    ∃ f : Fin 2 ⊕ ↥(({0} : Set (Fin 1)) ∪ ({0} : Set (Fin 1))) →
        Fin 2 ⊕ ↥(({0} : Set (Fin 1)) ∪ ({0} : Set (Fin 1))),
      ∃ hEsc : ∀ a, EventuallyHits
          (fun x : Fin 2 ⊕ ↥(({0} : Set (Fin 1)) ∪ ({0} : Set (Fin 1))) ↦ x.isLeft)
          (stepSum f) (f (Sum.inl a)),
        ¬ Function.Bijective (fun a ↦ cancelOfEscape f a (hEsc a)) := by
  let S := ({0} : Set (Fin 1)) ∪ ({0} : Set (Fin 1))
  let f : Fin 2 ⊕ ↥S → Fin 2 ⊕ ↥S := fun _ ↦ Sum.inl 0
  let hEsc : ∀ a : Fin 2, EventuallyHits (fun x : Fin 2 ⊕ ↥S ↦ x.isLeft)
      (stepSum f) (f (Sum.inl a)) :=
    fun _ ↦ EventuallyHits.of_prop rfl
  refine ⟨f, hEsc, fun hbij ↦ ?_⟩
  have h01 : cancelOfEscape f 0 (hEsc 0) = cancelOfEscape f 1 (hEsc 1) := by
    rw [cancelOfEscape_of_inl (b := (0 : Fin 2)) rfl, cancelOfEscape_of_inl (b := (0 : Fin 2)) rfl]
  have hzero := hbij.1 h01
  simp at hzero

end Papers.arxiv_1907_09015
