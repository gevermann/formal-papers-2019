module

public import Mathlib.Data.Set.CoeSort
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Function.Iterate

/-!
# König's 1906 Proof of the Cantor–Schröder–Bernstein Theorem

Formalization of Jules König's 1906 proof (*Sur la théorie des ensembles*, *C. R. Acad. Sci.
Paris* 143 (1906), 110–112) of the Cantor–Schröder–Bernstein equivalence theorem, as reprinted in
Appendix B of Peter G. Doyle, *"A category for bijective combinatorics"*,
`arXiv:1907.09015v1` (CC0 1.0), `zzz.tex` (lines 882–1055). All declarations live in
`namespace Papers.arxiv_1907_09015`.

Given types $X, Y$, subsets $X_1 \subseteq X$ and $Y_1 \subseteq Y$, and equivalences
$f : X \simeq Y_1$ and $g : Y \simeq X_1$, König partitions the alternating chains in $X \sqcup Y$
by tracing backward along $f^{-1}$ and $g^{-1}$ until either reaching an element outside $X_1$ or
$Y_1$, or extending infinitely to the left:
1. chains starting at an element of $X \setminus X_1$ (`Koenig.StartsInX`),
2. chains starting at an element of $Y \setminus Y_1$ (`Koenig.StartsInY`),
3. chains extending infinitely to the left (`Koenig.ExtendsLeftForever`).

Every element falls into exactly one of these three classes, periodic forward orbits extend
infinitely to the left, and `koenigEquiv` pairs `x` with `f x` in cases (1) and (3) and with
`g⁻¹ x` in case (2).

## Main declarations

- **Forward and backward chain steps** (`Koenig`):
  `Koenig.forwardStepX`, `Koenig.nextStep`, `Koenig.prevStep`, `Koenig.backwardAt`.
- **Three ancestry classes and trichotomy** (`Koenig`):
  `Koenig.ChainStartsInX`, `Koenig.ChainStartsInY`, `Koenig.ChainExtendsLeftForever`,
  `Koenig.StartsInX`, `Koenig.StartsInY`, `Koenig.ExtendsLeftForever`,
  `Koenig.StartsInY.mem_left`, `Koenig.ExtendsLeftForever.mem_left`, `Koenig.trichotomy`,
  `Koenig.not_startsInX_and_startsInY`, `Koenig.not_startsInX_and_extendsLeftForever`,
  `Koenig.not_startsInY_and_extendsLeftForever`.
- **Chain invariance and periodic orbits** (`Koenig`):
  `Koenig.startsInX_g_f_iff`, `Koenig.startsInY_g_f_iff`, `Koenig.extendsLeftForever_g_f_iff`,
  `Koenig.chainStartsInX_iff_of_backwardAt`, `Koenig.chainStartsInY_iff_of_backwardAt`,
  `Koenig.chainExtendsLeftForever_iff_of_backwardAt`, `Koenig.extendsLeftForever_of_iterate_eq`.
- **König's explicit equivalence**:
  `koenigEquiv`, `koenigEquiv_def`, `koenigEquiv_apply_of_startsInX`,
  `koenigEquiv_apply_of_extendsLeftForever`, `koenigEquiv_apply_of_startsInY`,
  `g_koenigEquiv_apply_of_startsInY`, `koenigEquiv_symm_apply_of_chainStartsInY`,
  `koenigEquiv_symm_apply_of_chainStartsInX`,
  `koenigEquiv_symm_apply_of_chainExtendsLeftForever`.
- **Concrete infinite benchmark on `ℕ`** (`Koenig`):
  `Koenig.natComplOne`, `Koenig.natComplOneEquiv`, `Koenig.natBenchmark_extendsLeftForever_zero`,
  `Koenig.natBenchmark_startsInX_odd`, `Koenig.natBenchmark_startsInY_even_succ`,
  `Koenig.natBenchmark_all_three_cases`, `Koenig.koenigEquiv_natBenchmark_zero`,
  `Koenig.koenigEquiv_natBenchmark_odd`, `Koenig.koenigEquiv_natBenchmark_even_succ`.

## Source correspondence

Anchored to Appendix B of `arXiv:1907.09015v1` (`zzz.tex`, lines 882–1055):
- Laws (I) and (II) (`zzz.tex:950–970`): parameters `{X : Type u} {Y : Type v} {X₁ : Set X}
  {Y₁ : Set Y} (f : X ≃ ↥Y₁) (g : Y ≃ ↥X₁)`.
- Forward continuation (`zzz.tex:972–993`): `Koenig.forwardStepX`, `Koenig.nextStep`.
- Backward continuation (`zzz.tex:994–1002`): `Koenig.prevStep`, `Koenig.backwardAt`.
- Three ancestry cases and trichotomy (`zzz.tex:1003–1008`): `Koenig.StartsInX`,
  `Koenig.StartsInY`, `Koenig.ExtendsLeftForever`, `Koenig.trichotomy`, and
  pairwise mutual exclusivity.
- Common-element invariance and periodic orbits (`zzz.tex:1019–1030`):
  `Koenig.startsInX_g_f_iff`, `Koenig.startsInY_g_f_iff`, `Koenig.extendsLeftForever_g_f_iff`,
  `Koenig.chainStartsInX_iff_of_backwardAt`, `Koenig.chainStartsInY_iff_of_backwardAt`,
  `Koenig.chainExtendsLeftForever_iff_of_backwardAt`, `Koenig.extendsLeftForever_of_iterate_eq`.
- Explicit equivalence (`zzz.tex:1032–1050`): `koenigEquiv` and its evaluation lemmas.
-/

public section

universe u v

namespace Papers.arxiv_1907_09015

namespace Koenig

section Chains

variable {X : Type u} {Y : Type v} {X₁ : Set X} {Y₁ : Set Y}
variable (f : X ≃ ↥Y₁) (g : Y ≃ ↥X₁)

/-- One full forward step on `X` along König's alternating chain: `x ↦ (g (f x) : X)`. -/
def forwardStepX : X → X := fun x ↦ (g (f x) : X)

/-- Definitional expansion of `forwardStepX`. -/
theorem forwardStepX_def : forwardStepX f g = fun x ↦ (g (f x) : X) := by rfl

@[simp, grind =]
theorem forwardStepX_apply (x : X) : forwardStepX f g x = (g (f x) : X) := by rfl

/-- One alternating forward half-step in `X ⊕ Y`, mapping `Sum.inl x ↦ Sum.inr (f x)` and
`Sum.inr y ↦ Sum.inl (g y)`. -/
def nextStep : X ⊕ Y → X ⊕ Y
  | Sum.inl x => Sum.inr (f x : Y)
  | Sum.inr y => Sum.inl (g y : X)

/-- Definitional expansion of `nextStep`. -/
theorem nextStep_def (z : X ⊕ Y) :
    nextStep f g z = match z with
      | Sum.inl x => Sum.inr (f x : Y)
      | Sum.inr y => Sum.inl (g y : X) := by rfl

@[simp, grind =]
theorem nextStep_inl (x : X) : nextStep f g (Sum.inl x) = Sum.inr (f x : Y) := by rfl

@[simp, grind =]
theorem nextStep_inr (y : Y) : nextStep f g (Sum.inr y) = Sum.inl (g y : X) := by rfl

/-- Two alternating forward half-steps from `Sum.inl x` equal one `forwardStepX` step. -/
theorem nextStep_nextStep_inl (x : X) :
    nextStep f g (nextStep f g (Sum.inl x)) = Sum.inl (forwardStepX f g x) := by rfl

/-- Immediate backward predecessor in `X ⊕ Y` along laws (I) and (II), returning `none` when
the chain cannot be continued to the left (`x ∉ X₁` or `y ∉ Y₁`). -/
noncomputable def prevStep (z : X ⊕ Y) : Option (X ⊕ Y) := by
  classical
  exact match z with
    | Sum.inl x => if hx : x ∈ X₁ then some (Sum.inr (g.symm ⟨x, hx⟩)) else none
    | Sum.inr y => if hy : y ∈ Y₁ then some (Sum.inl (f.symm ⟨y, hy⟩)) else none

/-- Definitional expansion of `prevStep`. -/
theorem prevStep_def (z : X ⊕ Y) :
    prevStep f g z = by
      classical
      exact match z with
        | Sum.inl x => if hx : x ∈ X₁ then some (Sum.inr (g.symm ⟨x, hx⟩)) else none
        | Sum.inr y => if hy : y ∈ Y₁ then some (Sum.inl (f.symm ⟨y, hy⟩)) else none := by rfl

@[simp, grind =]
theorem prevStep_inl_of_mem {x : X} (hx : x ∈ X₁) :
    prevStep f g (Sum.inl x) = some (Sum.inr (g.symm ⟨x, hx⟩)) := by
  classical
  simp only [prevStep, hx, ↓reduceDIte]

@[simp, grind =]
theorem prevStep_inl_of_notMem {x : X} (hx : x ∉ X₁) :
    prevStep f g (Sum.inl x) = none := by
  classical
  simp only [prevStep, hx, ↓reduceDIte]

@[simp, grind =]
theorem prevStep_inr_of_mem {y : Y} (hy : y ∈ Y₁) :
    prevStep f g (Sum.inr y) = some (Sum.inl (f.symm ⟨y, hy⟩)) := by
  classical
  simp only [prevStep, hy, ↓reduceDIte]

@[simp, grind =]
theorem prevStep_inr_of_notMem {y : Y} (hy : y ∉ Y₁) :
    prevStep f g (Sum.inr y) = none := by
  classical
  simp only [prevStep, hy, ↓reduceDIte]

@[simp, grind =]
theorem prevStep_inl_eq_none_iff {x : X} :
    prevStep f g (Sum.inl x) = none ↔ x ∉ X₁ := by
  classical
  by_cases hx : x ∈ X₁
  · simp [hx]
  · simp [hx]

@[simp, grind =]
theorem prevStep_inr_eq_none_iff {y : Y} :
    prevStep f g (Sum.inr y) = none ↔ y ∉ Y₁ := by
  classical
  by_cases hy : y ∈ Y₁
  · simp [hy]
  · simp [hy]

@[simp, grind =]
theorem prevStep_inl_isSome_iff {x : X} :
    (prevStep f g (Sum.inl x)).isSome ↔ x ∈ X₁ := by
  classical
  by_cases hx : x ∈ X₁
  · simp [hx]
  · simp [hx]

@[simp, grind =]
theorem prevStep_inr_isSome_iff {y : Y} :
    (prevStep f g (Sum.inr y)).isSome ↔ y ∈ Y₁ := by
  classical
  by_cases hy : y ∈ Y₁
  · simp [hy]
  · simp [hy]

@[simp, grind =]
theorem prevStep_nextStep (z : X ⊕ Y) :
    prevStep f g (nextStep f g z) = some z := by
  cases z with
  | inl x => simp [(f x).prop]
  | inr y => simp [(g y).prop]

/-- Reversing `prevStep f g w = some z` recovers `w = nextStep f g z`. -/
theorem nextStep_of_prevStep_eq_some {w z : X ⊕ Y}
    (h : prevStep f g w = some z) : nextStep f g z = w := by
  classical
  cases w with
  | inl x =>
    by_cases hx : x ∈ X₁
    · simp only [prevStep_inl_of_mem f g hx, Option.some.injEq] at h
      subst h
      simp
    · simp [hx] at h
  | inr y =>
    by_cases hy : y ∈ Y₁
    · simp only [prevStep_inr_of_mem f g hy, Option.some.injEq] at h
      subst h
      simp
    · simp [hy] at h

/-- The state reached by taking `n` alternating backward steps from `z : X ⊕ Y`, or `none` if the
backward chain terminates before `n` steps. -/
noncomputable def backwardAt : ℕ → X ⊕ Y → Option (X ⊕ Y)
  | 0, z => some z
  | n + 1, z => (backwardAt n z).bind (prevStep f g)

@[simp, grind =]
theorem backwardAt_zero (z : X ⊕ Y) : backwardAt f g 0 z = some z := by rfl

@[simp, grind =]
theorem backwardAt_succ (n : ℕ) (z : X ⊕ Y) :
    backwardAt f g (n + 1) z = (backwardAt f g n z).bind (prevStep f g) := by rfl

/-- One backward step equals `prevStep`. -/
theorem backwardAt_one (z : X ⊕ Y) : backwardAt f g 1 z = prevStep f g z := by rfl

/-- Taking `m + n` backward steps equals taking `n` backward steps followed by `m` backward steps.
-/
theorem backwardAt_add (m n : ℕ) (z : X ⊕ Y) :
    backwardAt f g (m + n) z = (backwardAt f g n z).bind (backwardAt f g m) := by
  induction m with
  | zero =>
    rw [Nat.zero_add]
    cases backwardAt f g n z <;> rfl
  | succ m ih =>
    rw [Nat.succ_add, backwardAt_succ, ih, Option.bind_assoc]
    rfl

/-- Unfolding `backwardAt` at `n + 1` by peeling off one initial `prevStep`. -/
theorem backwardAt_succ' (n : ℕ) (z : X ⊕ Y) :
    backwardAt f g (n + 1) z = (prevStep f g z).bind (backwardAt f g n) :=
  backwardAt_add f g n 1 z

/-- Taking `n + 1` backward steps after one `nextStep` cancels to `n` backward steps. -/
@[grind =]
theorem backwardAt_succ_nextStep (n : ℕ) (z : X ⊕ Y) :
    backwardAt f g (n + 1) (nextStep f g z) = backwardAt f g n z := by
  rw [backwardAt_succ', prevStep_nextStep]
  rfl

/-- Taking `n + 2` backward steps after `forwardStepX` cancels to `n` backward steps. -/
theorem backwardAt_add_two_forwardStepX (n : ℕ) (x : X) :
    backwardAt f g (n + 2) (Sum.inl (forwardStepX f g x)) = backwardAt f g n (Sum.inl x) := by
  rw [← nextStep_nextStep_inl, backwardAt_succ_nextStep, backwardAt_succ_nextStep]

/-- Once the backward trace terminates at step `m`, it remains `none` for all `n ≥ m`. -/
theorem backwardAt_eq_none_of_le {m n : ℕ} (h : m ≤ n) {z : X ⊕ Y}
    (hm : backwardAt f g m z = none) : backwardAt f g n z = none := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [backwardAt_add, hm]
  rfl

/-- If the backward trace is defined at step `n`, it is defined at every earlier step `m ≤ n`. -/
theorem backwardAt_isSome_of_le {m n : ℕ} (h : m ≤ n) {z : X ⊕ Y}
    (hn : (backwardAt f g n z).isSome) : (backwardAt f g m z).isSome := by
  cases hm : backwardAt f g m z with
  | some _ => rfl
  | none =>
    have hnone := backwardAt_eq_none_of_le f g h hm
    simp [hnone] at hn

/-- Iterating `forwardStepX` `m` times reverses `2 * m` backward steps. -/
theorem backwardAt_two_mul_iterate_forwardStepX (m : ℕ) (x : X) :
    backwardAt f g (2 * m) (Sum.inl ((forwardStepX f g)^[m] x)) = some (Sum.inl x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ, Function.iterate_succ_apply', backwardAt_add_two_forwardStepX, ih]

end Chains

section Ancestry

variable {X : Type u} {Y : Type v} {X₁ : Set X} {Y₁ : Set Y}
variable (f : X ≃ ↥Y₁) (g : Y ≃ ↥X₁)

/-- A node `z : X ⊕ Y` belongs to a chain starting in `X` if its backward trace terminates at
some `Sum.inl x₀` with `x₀ ∉ X₁`. -/
def ChainStartsInX (z : X ⊕ Y) : Prop :=
  ∃ (n : ℕ) (x₀ : X), backwardAt f g n z = some (Sum.inl x₀) ∧ x₀ ∉ X₁

/-- Definitional expansion of `ChainStartsInX`. -/
theorem chainStartsInX_def (z : X ⊕ Y) :
    ChainStartsInX f g z =
      ∃ (n : ℕ) (x₀ : X), backwardAt f g n z = some (Sum.inl x₀) ∧ x₀ ∉ X₁ := by rfl

/-- A node `z : X ⊕ Y` belongs to a chain starting in `Y` if its backward trace terminates at
some `Sum.inr y₀` with `y₀ ∉ Y₁`. -/
def ChainStartsInY (z : X ⊕ Y) : Prop :=
  ∃ (n : ℕ) (y₀ : Y), backwardAt f g n z = some (Sum.inr y₀) ∧ y₀ ∉ Y₁

/-- Definitional expansion of `ChainStartsInY`. -/
theorem chainStartsInY_def (z : X ⊕ Y) :
    ChainStartsInY f g z =
      ∃ (n : ℕ) (y₀ : Y), backwardAt f g n z = some (Sum.inr y₀) ∧ y₀ ∉ Y₁ := by rfl

/-- A node `z : X ⊕ Y` belongs to a chain extending infinitely to the left if its backward trace
is defined for every `n : ℕ`. -/
def ChainExtendsLeftForever (z : X ⊕ Y) : Prop :=
  ∀ n : ℕ, (backwardAt f g n z).isSome

/-- Definitional expansion of `ChainExtendsLeftForever`. -/
theorem chainExtendsLeftForever_def (z : X ⊕ Y) :
    ChainExtendsLeftForever f g z = ∀ n : ℕ, (backwardAt f g n z).isSome := by rfl

/-- An element `x : X` belongs to a chain starting in `X` if the backward chain from `Sum.inl x`
terminates at some `Sum.inl x₀` with `x₀ ∉ X₁`. -/
def StartsInX (x : X) : Prop :=
  ChainStartsInX f g (Sum.inl x)

/-- Definitional expansion of `StartsInX`. -/
theorem startsInX_def (x : X) :
    StartsInX f g x = ChainStartsInX f g (Sum.inl x) := by rfl

theorem startsInX_iff (x : X) :
    StartsInX f g x ↔
      ∃ (n : ℕ) (x₀ : X), backwardAt f g n (Sum.inl x) = some (Sum.inl x₀) ∧ x₀ ∉ X₁ :=
  Iff.rfl

/-- An element `x : X` belongs to a chain starting in `Y` if the backward chain from `Sum.inl x`
terminates at some `Sum.inr y₀` with `y₀ ∉ Y₁`. -/
def StartsInY (x : X) : Prop :=
  ChainStartsInY f g (Sum.inl x)

/-- Definitional expansion of `StartsInY`. -/
theorem startsInY_def (x : X) :
    StartsInY f g x = ChainStartsInY f g (Sum.inl x) := by rfl

theorem startsInY_iff (x : X) :
    StartsInY f g x ↔
      ∃ (n : ℕ) (y₀ : Y), backwardAt f g n (Sum.inl x) = some (Sum.inr y₀) ∧ y₀ ∉ Y₁ :=
  Iff.rfl

/-- An element `x : X` belongs to a chain extending infinitely to the left if the backward chain
from `Sum.inl x` is defined for every `n : ℕ`. -/
def ExtendsLeftForever (x : X) : Prop :=
  ChainExtendsLeftForever f g (Sum.inl x)

/-- Definitional expansion of `ExtendsLeftForever`. -/
theorem extendsLeftForever_def (x : X) :
    ExtendsLeftForever f g x = ChainExtendsLeftForever f g (Sum.inl x) := by rfl

theorem extendsLeftForever_iff (x : X) :
    ExtendsLeftForever f g x ↔ ∀ n : ℕ, (backwardAt f g n (Sum.inl x)).isSome :=
  Iff.rfl

private lemma backwardAt_terminal_unique {z w₁ w₂ : X ⊕ Y} {m n : ℕ}
    (hm : backwardAt f g m z = some w₁) (hw₁ : prevStep f g w₁ = none)
    (hn : backwardAt f g n z = some w₂) (hw₂ : prevStep f g w₂ = none) :
    m = n ∧ w₁ = w₂ := by
  have hm1 : backwardAt f g (m + 1) z = none := by
    rw [backwardAt_succ, hm]
    exact hw₁
  have hn1 : backwardAt f g (n + 1) z = none := by
    rw [backwardAt_succ, hn]
    exact hw₂
  rcases Nat.lt_trichotomy m n with hlt | rfl | hgt
  · have hnone := backwardAt_eq_none_of_le f g hlt hm1
    simp [hnone] at hn
  · exact ⟨rfl, Option.some.inj (hm.symm.trans hn)⟩
  · have hnone := backwardAt_eq_none_of_le f g hgt hn1
    simp [hnone] at hm

private lemma exists_terminal_of_backwardAt_eq_none {z : X ⊕ Y} {n : ℕ}
    (h : backwardAt f g n z = none) :
    ∃ (m : ℕ) (w : X ⊕ Y), backwardAt f g m z = some w ∧ prevStep f g w = none := by
  induction n with
  | zero => simp at h
  | succ n ih =>
    cases hprev : backwardAt f g n z with
    | none => exact ih hprev
    | some w =>
      refine ⟨n, w, hprev, ?_⟩
      rw [backwardAt_succ, hprev] at h
      exact h

/-- Exhaustive trichotomy on `X ⊕ Y`: every node's backward chain either starts in `X`, starts in
`Y`, or extends infinitely to the left. -/
theorem chain_trichotomy (z : X ⊕ Y) :
    ChainStartsInX f g z ∨ ChainStartsInY f g z ∨ ChainExtendsLeftForever f g z := by
  classical
  by_cases hinf : ChainExtendsLeftForever f g z
  · exact Or.inr (Or.inr hinf)
  · simp only [ChainExtendsLeftForever, not_forall, Bool.not_eq_true,
      Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hinf
    obtain ⟨n, hn⟩ := hinf
    obtain ⟨m, w, hmw, hstop⟩ := exists_terminal_of_backwardAt_eq_none f g hn
    cases w with
    | inl x₀ =>
      exact Or.inl ⟨m, x₀, hmw, (prevStep_inl_eq_none_iff f g).mp hstop⟩
    | inr y₀ =>
      exact Or.inr (Or.inl ⟨m, y₀, hmw, (prevStep_inr_eq_none_iff f g).mp hstop⟩)

/-- A chain in `X ⊕ Y` cannot start in both `X` and `Y`. -/
theorem not_chainStartsInX_and_chainStartsInY (z : X ⊕ Y) :
    ¬ (ChainStartsInX f g z ∧ ChainStartsInY f g z) := by
  rintro ⟨⟨m, x₀, hm, hx₀⟩, ⟨n, y₀, hn, hy₀⟩⟩
  have hstop₁ : prevStep f g (Sum.inl x₀) = none := (prevStep_inl_eq_none_iff f g).mpr hx₀
  have hstop₂ : prevStep f g (Sum.inr y₀) = none := (prevStep_inr_eq_none_iff f g).mpr hy₀
  have heq := (backwardAt_terminal_unique f g hm hstop₁ hn hstop₂).2
  cases heq

/-- A chain in `X ⊕ Y` cannot both start in `X` and extend infinitely to the left. -/
theorem not_chainStartsInX_and_chainExtendsLeftForever (z : X ⊕ Y) :
    ¬ (ChainStartsInX f g z ∧ ChainExtendsLeftForever f g z) := by
  rintro ⟨⟨m, x₀, hm, hx₀⟩, hinf⟩
  have hnone : backwardAt f g (m + 1) z = none := by
    rw [backwardAt_succ, hm]
    exact (prevStep_inl_eq_none_iff f g).mpr hx₀
  have hsome := hinf (m + 1)
  rw [hnone] at hsome
  contradiction

/-- A chain in `X ⊕ Y` cannot both start in `Y` and extend infinitely to the left. -/
theorem not_chainStartsInY_and_chainExtendsLeftForever (z : X ⊕ Y) :
    ¬ (ChainStartsInY f g z ∧ ChainExtendsLeftForever f g z) := by
  rintro ⟨⟨n, y₀, hn, hy₀⟩, hinf⟩
  have hnone : backwardAt f g (n + 1) z = none := by
    rw [backwardAt_succ, hn]
    exact (prevStep_inr_eq_none_iff f g).mpr hy₀
  have hsome := hinf (n + 1)
  rw [hnone] at hsome
  contradiction

/-- Exhaustive trichotomy on `X`: every `x : X` belongs to a chain starting in `X`, starting in
`Y`, or extending infinitely to the left. -/
theorem trichotomy (x : X) :
    StartsInX f g x ∨ StartsInY f g x ∨ ExtendsLeftForever f g x :=
  chain_trichotomy f g (Sum.inl x)

/-- No `x : X` has a chain starting in both `X` and `Y`. -/
theorem not_startsInX_and_startsInY (x : X) :
    ¬ (StartsInX f g x ∧ StartsInY f g x) :=
  not_chainStartsInX_and_chainStartsInY f g (Sum.inl x)

/-- No `x : X` has a chain both starting in `X` and extending infinitely to the left. -/
theorem not_startsInX_and_extendsLeftForever (x : X) :
    ¬ (StartsInX f g x ∧ ExtendsLeftForever f g x) :=
  not_chainStartsInX_and_chainExtendsLeftForever f g (Sum.inl x)

/-- No `x : X` has a chain both starting in `Y` and extending infinitely to the left. -/
theorem not_startsInY_and_extendsLeftForever (x : X) :
    ¬ (StartsInY f g x ∧ ExtendsLeftForever f g x) :=
  not_chainStartsInY_and_chainExtendsLeftForever f g (Sum.inl x)

variable {f g}

/-- If the chain of `x : X` starts in `Y`, then `x` must take at least one backward step, so
`x ∈ X₁`. -/
theorem StartsInY.mem_left {x : X} (h : StartsInY f g x) : x ∈ X₁ := by
  obtain ⟨n, y₀, hn, _⟩ := h
  cases n with
  | zero => simp at hn
  | succ m =>
    have hpos : (backwardAt f g (m + 1) (Sum.inl x)).isSome := by rw [hn]; rfl
    have hstep : (prevStep f g (Sum.inl x)).isSome :=
      backwardAt_isSome_of_le f g (Nat.succ_le_succ (Nat.zero_le m)) hpos
    exact (prevStep_inl_isSome_iff f g).mp hstep

/-- If the chain of `x : X` extends infinitely to the left, then `x ∈ X₁`. -/
theorem ExtendsLeftForever.mem_left {x : X} (h : ExtendsLeftForever f g x) : x ∈ X₁ :=
  (prevStep_inl_isSome_iff f g).mp (h 1)

/-- Any element `x ∉ X₁` immediately starts a chain in `X` at step `0`. -/
theorem startsInX_of_notMem {x : X} (hx : x ∉ X₁) : StartsInX f g x :=
  ⟨0, x, rfl, hx⟩

/-- If the chain of `Sum.inr y` starts in `X`, then `y` must take at least one backward step, so
`y ∈ Y₁`. -/
theorem ChainStartsInX.mem_right {y : Y} (h : ChainStartsInX f g (Sum.inr y)) : y ∈ Y₁ := by
  obtain ⟨n, x₀, hn, _⟩ := h
  cases n with
  | zero => simp at hn
  | succ m =>
    have hpos : (backwardAt f g (m + 1) (Sum.inr y)).isSome := by rw [hn]; rfl
    have hstep : (prevStep f g (Sum.inr y)).isSome :=
      backwardAt_isSome_of_le f g (Nat.succ_le_succ (Nat.zero_le m)) hpos
    exact (prevStep_inr_isSome_iff f g).mp hstep

/-- If the chain of `Sum.inr y` extends infinitely to the left, then `y ∈ Y₁`. -/
theorem ChainExtendsLeftForever.mem_right {y : Y}
    (h : ChainExtendsLeftForever f g (Sum.inr y)) : y ∈ Y₁ :=
  (prevStep_inr_isSome_iff f g).mp (h 1)

/-- Any element `y ∉ Y₁` immediately starts a chain in `Y` at step `0`. -/
theorem chainStartsInY_inr_of_notMem {y : Y} (hy : y ∉ Y₁) : ChainStartsInY f g (Sum.inr y) :=
  ⟨0, y, rfl, hy⟩

/-- If the chain of `Sum.inr y` does not start in `Y`, then `y ∈ Y₁`. -/
theorem mem_right_of_not_chainStartsInY {y : Y}
    (hy : ¬ ChainStartsInY f g (Sum.inr y)) : y ∈ Y₁ := by
  rcases chain_trichotomy f g (Sum.inr y) with hx | hy' | hinf
  · exact hx.mem_right
  · exact absurd hy' hy
  · exact hinf.mem_right

variable (f g)

@[simp, grind =]
theorem chainStartsInX_nextStep_iff (z : X ⊕ Y) :
    ChainStartsInX f g (nextStep f g z) ↔ ChainStartsInX f g z := by
  constructor
  · rintro ⟨n, x₀, hn, hx₀⟩
    cases n with
    | zero =>
      simp only [backwardAt_zero, Option.some.injEq] at hn
      cases z with
      | inl x => simp at hn
      | inr y =>
        simp only [nextStep_inr, Sum.inl.injEq] at hn
        exact absurd (hn ▸ (g y).prop) hx₀
    | succ m =>
      rw [backwardAt_succ_nextStep] at hn
      exact ⟨m, x₀, hn, hx₀⟩
  · rintro ⟨m, x₀, hm, hx₀⟩
    exact ⟨m + 1, x₀, by rw [backwardAt_succ_nextStep]; exact hm, hx₀⟩

@[simp, grind =]
theorem chainStartsInY_nextStep_iff (z : X ⊕ Y) :
    ChainStartsInY f g (nextStep f g z) ↔ ChainStartsInY f g z := by
  constructor
  · rintro ⟨n, y₀, hn, hy₀⟩
    cases n with
    | zero =>
      simp only [backwardAt_zero, Option.some.injEq] at hn
      cases z with
      | inl x =>
        simp only [nextStep_inl, Sum.inr.injEq] at hn
        exact absurd (hn ▸ (f x).prop) hy₀
      | inr y => simp at hn
    | succ m =>
      rw [backwardAt_succ_nextStep] at hn
      exact ⟨m, y₀, hn, hy₀⟩
  · rintro ⟨m, y₀, hm, hy₀⟩
    exact ⟨m + 1, y₀, by rw [backwardAt_succ_nextStep]; exact hm, hy₀⟩

@[simp, grind =]
theorem chainExtendsLeftForever_nextStep_iff (z : X ⊕ Y) :
    ChainExtendsLeftForever f g (nextStep f g z) ↔ ChainExtendsLeftForever f g z := by
  constructor
  · intro h n
    simpa only [backwardAt_succ_nextStep] using h (n + 1)
  · intro h n
    cases n with
    | zero => rfl
    | succ m =>
      rw [backwardAt_succ_nextStep]
      exact h m

theorem chainStartsInX_inr_f_iff (x : X) :
    ChainStartsInX f g (Sum.inr (f x : Y)) ↔ StartsInX f g x :=
  chainStartsInX_nextStep_iff f g (Sum.inl x)

theorem chainStartsInY_inr_f_iff (x : X) :
    ChainStartsInY f g (Sum.inr (f x : Y)) ↔ StartsInY f g x :=
  chainStartsInY_nextStep_iff f g (Sum.inl x)

theorem chainExtendsLeftForever_inr_f_iff (x : X) :
    ChainExtendsLeftForever f g (Sum.inr (f x : Y)) ↔ ExtendsLeftForever f g x :=
  chainExtendsLeftForever_nextStep_iff f g (Sum.inl x)

theorem startsInX_coe_g_iff (y : Y) :
    StartsInX f g (g y) ↔ ChainStartsInX f g (Sum.inr y) :=
  chainStartsInX_nextStep_iff f g (Sum.inr y)

theorem startsInY_coe_g_iff (y : Y) :
    StartsInY f g (g y) ↔ ChainStartsInY f g (Sum.inr y) :=
  chainStartsInY_nextStep_iff f g (Sum.inr y)

theorem extendsLeftForever_coe_g_iff (y : Y) :
    ExtendsLeftForever f g (g y) ↔ ChainExtendsLeftForever f g (Sum.inr y) :=
  chainExtendsLeftForever_nextStep_iff f g (Sum.inr y)

/-- Chain invariance under one forward step `x ↦ (g (f x) : X)` for `StartsInX`. -/
@[simp, grind =]
theorem startsInX_g_f_iff (x : X) :
    StartsInX f g (g (f x)) ↔ StartsInX f g x :=
  (startsInX_coe_g_iff f g (f x : Y)).trans (chainStartsInX_inr_f_iff f g x)

/-- Chain invariance under one forward step `x ↦ (g (f x) : X)` for `StartsInY`. -/
@[simp, grind =]
theorem startsInY_g_f_iff (x : X) :
    StartsInY f g (g (f x)) ↔ StartsInY f g x :=
  (startsInY_coe_g_iff f g (f x : Y)).trans (chainStartsInY_inr_f_iff f g x)

/-- Chain invariance under one forward step `x ↦ (g (f x) : X)` for `ExtendsLeftForever`. -/
@[simp, grind =]
theorem extendsLeftForever_g_f_iff (x : X) :
    ExtendsLeftForever f g (g (f x)) ↔ ExtendsLeftForever f g x :=
  (extendsLeftForever_coe_g_iff f g (f x : Y)).trans
    (chainExtendsLeftForever_inr_f_iff f g x)

private lemma prop_iff_of_backwardAt_one {P : X ⊕ Y → Prop}
    (hstep : ∀ z, P (nextStep f g z) ↔ P z) {z w : X ⊕ Y} {m : ℕ}
    (hm : backwardAt f g m z = some w) : P z ↔ P w := by
  induction m generalizing z w with
  | zero =>
    simp only [backwardAt_zero, Option.some.injEq] at hm
    subst hm
    rfl
  | succ m ih =>
    cases hprev : backwardAt f g m z with
    | none => simp [hprev] at hm
    | some u =>
      rw [backwardAt_succ, hprev] at hm
      have hnext : nextStep f g w = u := nextStep_of_prevStep_eq_some f g hm
      rw [ih hprev, ← hnext, hstep]

/-- If two nodes reach a common node `w` along their backward chains, both start in `X` or
neither does. -/
theorem chainStartsInX_iff_of_backwardAt {z₁ z₂ w : X ⊕ Y} {m n : ℕ}
    (h₁ : backwardAt f g m z₁ = some w) (h₂ : backwardAt f g n z₂ = some w) :
    ChainStartsInX f g z₁ ↔ ChainStartsInX f g z₂ :=
  (prop_iff_of_backwardAt_one f g (chainStartsInX_nextStep_iff f g) h₁).trans
    (prop_iff_of_backwardAt_one f g (chainStartsInX_nextStep_iff f g) h₂).symm

/-- If two nodes reach a common node `w` along their backward chains, both start in `Y` or
neither does. -/
theorem chainStartsInY_iff_of_backwardAt {z₁ z₂ w : X ⊕ Y} {m n : ℕ}
    (h₁ : backwardAt f g m z₁ = some w) (h₂ : backwardAt f g n z₂ = some w) :
    ChainStartsInY f g z₁ ↔ ChainStartsInY f g z₂ :=
  (prop_iff_of_backwardAt_one f g (chainStartsInY_nextStep_iff f g) h₁).trans
    (prop_iff_of_backwardAt_one f g (chainStartsInY_nextStep_iff f g) h₂).symm

/-- If two nodes reach a common node `w` along their backward chains, both extend infinitely to the
left or neither does. -/
theorem chainExtendsLeftForever_iff_of_backwardAt {z₁ z₂ w : X ⊕ Y} {m n : ℕ}
    (h₁ : backwardAt f g m z₁ = some w) (h₂ : backwardAt f g n z₂ = some w) :
    ChainExtendsLeftForever f g z₁ ↔ ChainExtendsLeftForever f g z₂ :=
  (prop_iff_of_backwardAt_one f g (chainExtendsLeftForever_nextStep_iff f g) h₁).trans
    (prop_iff_of_backwardAt_one f g (chainExtendsLeftForever_nextStep_iff f g) h₂).symm

variable {f g}

/-- Any element `x : X` in a periodic forward orbit of period `k + 1` has a backward chain that
extends infinitely to the left. -/
theorem extendsLeftForever_of_iterate_eq {k : ℕ} {x : X}
    (h : (fun z : X ↦ (g (f z) : X))^[k + 1] x = x) :
    ExtendsLeftForever f g x := by
  intro n
  have hstep : (forwardStepX f g)^[k + 1] x = x := h
  have hfix : (forwardStepX f g)^[(k + 1) * n] x = x := by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed hstep n
  have hback : backwardAt f g (2 * ((k + 1) * n)) (Sum.inl x) = some (Sum.inl x) := by
    have htmp := backwardAt_two_mul_iterate_forwardStepX f g ((k + 1) * n) x
    rwa [hfix] at htmp
  have hle : n ≤ 2 * ((k + 1) * n) := by
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    have hkn : n ≤ (k + 1) * n := Nat.le_mul_of_pos_left n hk1
    omega
  exact backwardAt_isSome_of_le f g hle (by rw [hback]; rfl)

end Ancestry

end Koenig

section KoenigEquiv

variable {X : Type u} {Y : Type v} {X₁ : Set X} {Y₁ : Set Y}

/-- König's explicit equivalence `X ≃ Y` from `f : X ≃ ↥Y₁` and `g : Y ≃ ↥X₁`:
an element `x : X` maps to `f x` when its backward chain starts in `X` or extends infinitely to
the left, and to `g⁻¹ x` when its backward chain starts in `Y`. -/
noncomputable def koenigEquiv (f : X ≃ ↥Y₁) (g : Y ≃ ↥X₁) : X ≃ Y where
  toFun x := by
    classical
    exact if h : Koenig.StartsInY f g x then g.symm ⟨x, h.mem_left⟩ else (f x : Y)
  invFun y := by
    classical
    exact if hy : Koenig.ChainStartsInY f g (Sum.inr y) then (g y : X)
      else f.symm ⟨y, Koenig.mem_right_of_not_chainStartsInY hy⟩
  left_inv x := by
    classical
    dsimp only
    by_cases h : Koenig.StartsInY f g x
    · simp only [h, ↓reduceDIte]
      have hgy : (g (g.symm ⟨x, h.mem_left⟩) : X) = x := by simp
      have hchain : Koenig.ChainStartsInY f g (Sum.inr (g.symm ⟨x, h.mem_left⟩)) := by
        rw [← Koenig.startsInY_coe_g_iff, hgy]
        exact h
      simp only [hchain, ↓reduceDIte]
      exact hgy
    · simp only [h, ↓reduceDIte]
      have hnot : ¬ Koenig.ChainStartsInY f g (Sum.inr (f x : Y)) := by
        rw [Koenig.chainStartsInY_inr_f_iff]
        exact h
      simp only [hnot, ↓reduceDIte]
      exact f.symm_apply_apply x
  right_inv y := by
    classical
    dsimp only
    by_cases hy : Koenig.ChainStartsInY f g (Sum.inr y)
    · simp only [hy, ↓reduceDIte]
      have hx : Koenig.StartsInY f g (g y) := (Koenig.startsInY_coe_g_iff f g y).mpr hy
      simp only [hx, ↓reduceDIte]
      exact g.symm_apply_apply y
    · have hy₁ : y ∈ Y₁ := Koenig.mem_right_of_not_chainStartsInY hy
      simp only [hy, ↓reduceDIte]
      have hfy : (f (f.symm ⟨y, hy₁⟩) : Y) = y := by simp
      have hnot : ¬ Koenig.StartsInY f g (f.symm ⟨y, hy₁⟩) := by
        rw [← Koenig.chainStartsInY_inr_f_iff, hfy]
        exact hy
      simp only [hnot, ↓reduceDIte]
      exact hfy

/-- Explicit piecewise formula defining `koenigEquiv`. -/
theorem koenigEquiv_def (f : X ≃ ↥Y₁) (g : Y ≃ ↥X₁) (x : X) :
    koenigEquiv f g x =
      by classical exact
        if h : Koenig.StartsInY f g x then g.symm ⟨x, h.mem_left⟩ else (f x : Y) :=
  by rfl

@[simp, grind =]
theorem koenigEquiv_apply_of_startsInX {f : X ≃ ↥Y₁} {g : Y ≃ ↥X₁} {x : X}
    (h : Koenig.StartsInX f g x) :
    koenigEquiv f g x = f x := by
  classical
  have hnot : ¬ Koenig.StartsInY f g x :=
    fun hy ↦ Koenig.not_startsInX_and_startsInY f g x ⟨h, hy⟩
  simp only [koenigEquiv_def, hnot, ↓reduceDIte]

@[simp, grind =]
theorem koenigEquiv_apply_of_extendsLeftForever {f : X ≃ ↥Y₁} {g : Y ≃ ↥X₁} {x : X}
    (h : Koenig.ExtendsLeftForever f g x) :
    koenigEquiv f g x = f x := by
  classical
  have hnot : ¬ Koenig.StartsInY f g x :=
    fun hy ↦ Koenig.not_startsInY_and_extendsLeftForever f g x ⟨hy, h⟩
  simp only [koenigEquiv_def, hnot, ↓reduceDIte]

@[simp, grind =]
theorem koenigEquiv_apply_of_startsInY {f : X ≃ ↥Y₁} {g : Y ≃ ↥X₁} {x : X}
    (h : Koenig.StartsInY f g x) :
    koenigEquiv f g x = g.symm ⟨x, h.mem_left⟩ := by
  classical
  simp only [koenigEquiv_def, h, ↓reduceDIte]

/-- In the `StartsInY` branch, applying `g` recovers `x`. -/
theorem g_koenigEquiv_apply_of_startsInY {f : X ≃ ↥Y₁} {g : Y ≃ ↥X₁} {x : X}
    (h : Koenig.StartsInY f g x) :
    (g (koenigEquiv f g x) : X) = x := by
  rw [koenigEquiv_apply_of_startsInY h, Equiv.apply_symm_apply]

@[simp, grind =]
theorem koenigEquiv_symm_apply_of_chainStartsInY {f : X ≃ ↥Y₁} {g : Y ≃ ↥X₁} {y : Y}
    (h : Koenig.ChainStartsInY f g (Sum.inr y)) :
    (koenigEquiv f g).symm y = g y := by
  classical
  change (if hy : Koenig.ChainStartsInY f g (Sum.inr y) then (g y : X)
    else f.symm ⟨y, Koenig.mem_right_of_not_chainStartsInY hy⟩) = g y
  simp only [h, ↓reduceDIte]

@[simp, grind =]
theorem koenigEquiv_symm_apply_of_chainStartsInX {f : X ≃ ↥Y₁} {g : Y ≃ ↥X₁} {y : Y}
    (h : Koenig.ChainStartsInX f g (Sum.inr y)) :
    (koenigEquiv f g).symm y = f.symm ⟨y, h.mem_right⟩ := by
  classical
  have hnot : ¬ Koenig.ChainStartsInY f g (Sum.inr y) :=
    fun hy ↦ Koenig.not_chainStartsInX_and_chainStartsInY f g (Sum.inr y) ⟨h, hy⟩
  change (if hy : Koenig.ChainStartsInY f g (Sum.inr y) then (g y : X)
    else f.symm ⟨y, Koenig.mem_right_of_not_chainStartsInY hy⟩) = f.symm ⟨y, h.mem_right⟩
  simp only [hnot, ↓reduceDIte]

@[simp, grind =]
theorem koenigEquiv_symm_apply_of_chainExtendsLeftForever {f : X ≃ ↥Y₁} {g : Y ≃ ↥X₁} {y : Y}
    (h : Koenig.ChainExtendsLeftForever f g (Sum.inr y)) :
    (koenigEquiv f g).symm y = f.symm ⟨y, h.mem_right⟩ := by
  classical
  have hnot : ¬ Koenig.ChainStartsInY f g (Sum.inr y) :=
    fun hy ↦ Koenig.not_chainStartsInY_and_chainExtendsLeftForever f g (Sum.inr y) ⟨hy, h⟩
  change (if hy : Koenig.ChainStartsInY f g (Sum.inr y) then (g y : X)
    else f.symm ⟨y, Koenig.mem_right_of_not_chainStartsInY hy⟩) = f.symm ⟨y, h.mem_right⟩
  simp only [hnot, ↓reduceDIte]

end KoenigEquiv

namespace Koenig

section Benchmark

/-- The subset `{n : ℕ | n ≠ 1}` of `ℕ`, leaving `1` outside the image so König's chains
simultaneously exhibit chains starting in `X`, chains starting in `Y`, and periodic chains
extending infinitely to the left. -/
def natComplOne : Set ℕ := {n : ℕ | n ≠ 1}

/-- Explicit equivalence `ℕ ≃ ↥natComplOne` fixing `0` and shifting `n + 1 ↦ n + 2`. -/
def natComplOneEquiv : ℕ ≃ ↥natComplOne where
  toFun
    | 0 => ⟨0, show (0 : ℕ) ≠ 1 from by decide⟩
    | n + 1 => ⟨n + 2, show n + 2 ≠ 1 from by omega⟩
  invFun
    | ⟨0, _⟩ => 0
    | ⟨1, hx⟩ => False.elim (hx rfl)
    | ⟨n + 2, _⟩ => n + 1
  left_inv x := by
    cases x <;> rfl
  right_inv x := by
    rcases x with ⟨n, hn⟩
    rcases n with _ | _ | n
    · rfl
    · exact False.elim (hn rfl)
    · rfl

/-- In the `ℕ` benchmark `natComplOneEquiv`, `0` lies on a fixed point and extends infinitely to
the left. -/
theorem natBenchmark_extendsLeftForever_zero :
    ExtendsLeftForever natComplOneEquiv natComplOneEquiv 0 :=
  extendsLeftForever_of_iterate_eq (k := 0) (x := 0) rfl

private lemma natBenchmark_startsInX_one :
    StartsInX natComplOneEquiv natComplOneEquiv 1 :=
  startsInX_of_notMem (show ¬ ((1 : ℕ) ≠ 1) from fun h ↦ h rfl)

private lemma natBenchmark_startsInY_two :
    StartsInY natComplOneEquiv natComplOneEquiv 2 := by
  refine ⟨1, 1, ?_, show ¬ ((1 : ℕ) ≠ 1) from fun h ↦ h rfl⟩
  have h2 : (2 : ℕ) ∈ natComplOne := show (2 : ℕ) ≠ 1 from by decide
  rw [backwardAt_one, prevStep_inl_of_mem natComplOneEquiv natComplOneEquiv h2]
  rfl

/-- Every odd natural number `2 * k + 1` starts a chain in `X` under `natComplOneEquiv`. -/
theorem natBenchmark_startsInX_odd (k : ℕ) :
    StartsInX natComplOneEquiv natComplOneEquiv (2 * k + 1) := by
  induction k with
  | zero => exact natBenchmark_startsInX_one
  | succ k ih =>
    have hstep :
        (natComplOneEquiv (natComplOneEquiv (2 * k + 1)) : ℕ) = 2 * (k + 1) + 1 := by
      have hm : 2 * k + 1 = (2 * k) + 1 := rfl
      rw [hm]
      change 2 * k + 2 + 1 = 2 * (k + 1) + 1
      omega
    rw [← hstep, startsInX_g_f_iff]
    exact ih

/-- Every positive even natural number `2 * k + 2` starts a chain in `Y` under
`natComplOneEquiv`. -/
theorem natBenchmark_startsInY_even_succ (k : ℕ) :
    StartsInY natComplOneEquiv natComplOneEquiv (2 * k + 2) := by
  induction k with
  | zero => exact natBenchmark_startsInY_two
  | succ k ih =>
    have hstep :
        (natComplOneEquiv (natComplOneEquiv (2 * k + 2)) : ℕ) = 2 * (k + 1) + 2 := by
      have hm : 2 * k + 2 = (2 * k + 1) + 1 := rfl
      rw [hm]
      change 2 * k + 3 + 1 = 2 * (k + 1) + 2
      omega
    rw [← hstep, startsInY_g_f_iff]
    exact ih

/-- Simultaneous inhabitation of all three König ancestry classes on the infinite type `ℕ`. -/
theorem natBenchmark_all_three_cases :
    StartsInX natComplOneEquiv natComplOneEquiv 1 ∧
      StartsInY natComplOneEquiv natComplOneEquiv 2 ∧
      ExtendsLeftForever natComplOneEquiv natComplOneEquiv 0 :=
  ⟨natBenchmark_startsInX_one, natBenchmark_startsInY_two,
    natBenchmark_extendsLeftForever_zero⟩

/-- König's equivalence on `natComplOneEquiv` fixes `0`. -/
theorem koenigEquiv_natBenchmark_zero :
    koenigEquiv natComplOneEquiv natComplOneEquiv 0 = 0 := by
  rw [koenigEquiv_apply_of_extendsLeftForever natBenchmark_extendsLeftForever_zero]
  rfl

/-- König's equivalence on `natComplOneEquiv` maps `2 * k + 1` to `2 * k + 2`. -/
theorem koenigEquiv_natBenchmark_odd (k : ℕ) :
    koenigEquiv natComplOneEquiv natComplOneEquiv (2 * k + 1) = 2 * k + 2 := by
  rw [koenigEquiv_apply_of_startsInX (natBenchmark_startsInX_odd k)]
  rfl

/-- König's equivalence on `natComplOneEquiv` maps `2 * k + 2` to `2 * k + 1`. -/
theorem koenigEquiv_natBenchmark_even_succ (k : ℕ) :
    koenigEquiv natComplOneEquiv natComplOneEquiv (2 * k + 2) = 2 * k + 1 := by
  rw [koenigEquiv_apply_of_startsInY (natBenchmark_startsInY_even_succ k)]
  rfl

end Benchmark

end Koenig

end Papers.arxiv_1907_09015
