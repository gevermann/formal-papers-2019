module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Arrighi, Giuseppe Di Molfetta,
   Nathanaël Eon, "Non-Abelian Gauge-Invariant Cellular Automata", arXiv:1908.01229,
   https://arxiv.org/abs/1908.01229, DOI: https://doi.org/10.1007/978-3-030-34500-6_15. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Basic.FunLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.GroupTheory.GroupAction.Defs

import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Prod

/-!
# Core Definitions for Non-Abelian Gauge-Invariant Cellular Automata

This module formalizes the foundational objects of Pablo Arrighi, Giuseppe Di Molfetta, and
Nathanaël Eon, *"Non-Abelian Gauge-Invariant Cellular Automata"* (`arXiv:1908.01229`),
Section 2 (`main.tex:89-323`) and Section 4 (`main.tex:602-654`):

- **Theories (1D cellular automata)**: `CellularAutomaton S` models a translation-invariant
  global evolution map `(ℤ → S) → (ℤ → S)` determined by a finite neighborhood `N : Finset ℤ`
  and a local rule `(N → S) → S`, together with `IsReversible` (invertibility in the monoid
  of cellular automata).
- **External-field-dependent (inhomogeneous) theories**: `InhomogeneousTheory S SA` models a
  local evolution `T_A` depending on an external field `A : ℤ → SA`, together with the
  combinator `InhomogeneousTheory.combine` yielding a coupled `CellularAutomaton (S × SA)`.
- **Gauge transformations & gauge actions**: `GaugeAction Γ S` models an action of the global
  gauge group/monoid `ℤ → Γ` on configurations `ℤ → S`, subsuming both the canonical pointwise
  action (`GaugeAction.pointwise`, `main.tex:233-238`) and coupled/product actions
  (`GaugeAction.prod`, `main.tex:444-448`).
- **Gauge-invariance & inhomogeneous gauge-invariance**: `IsGaugeInvariantWith` /
  `IsGaugeInvariant` (`eq:gaugeinvariance`, `main.tex:246-252`) and
  `IsInhomogGaugeInvariantWith` / `IsInhomogGaugeInvariant` (`eq:inhomoggaugeinvariance`,
  `main.tex:305-310`), plus the general coupling theorem (`eq:proofofT`, `main.tex:438-449`).
- **Simulation, equivalence of theories, and invariant sets**: `Simulates`, `TheoryEquiv`
  (`main.tex:607-608`), `localInvariantSet`, and `invariantSet` (`main.tex:648-649`).
-/

public section

namespace Papers.arxiv_1908_01229

universe u v w

/-! ### Cellular Automata ("Theories") -/

/-- A one-dimensional cellular automaton ("theory" in `main.tex:92`) over internal state space
`S`: a global map `(ℤ → S) → (ℤ → S)` determined by a finite neighborhood `N : Finset ℤ` and
a translation-invariant local rule `(N → S) → S`. -/
structure CellularAutomaton (S : Type u) where
  /-- Global evolution map on configurations `ℤ → S`. -/
  toFun : (ℤ → S) → (ℤ → S)
  /-- Existence of a finite neighborhood and local rule realizing `toFun`. -/
  isLocal :
    ∃ (N : Finset ℤ) (rule : (N → S) → S),
      ∀ (c : ℤ → S) (x : ℤ), toFun c x = rule (fun d ↦ c (x + d.1))

instance {S : Type u} : FunLike (CellularAutomaton S) (ℤ → S) (ℤ → S) where
  coe := CellularAutomaton.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

namespace CellularAutomaton

variable {S : Type u}

/-- Extensionality for cellular automata via their global evolution maps. -/
@[ext]
theorem ext {T₁ T₂ : CellularAutomaton S} (h : ∀ c : ℤ → S, T₁ c = T₂ c) : T₁ = T₂ :=
  DFunLike.ext T₁ T₂ h

/-- Normalization from raw `toFun` to `FunLike` coercion. -/
@[simp]
theorem toFun_eq_coe (T : CellularAutomaton S) : T.toFun = T := by
  rfl

/-- Construct a cellular automaton from an explicit finite neighborhood `N` and local rule. -/
def ofLocalRule (N : Finset ℤ) (rule : (N → S) → S) : CellularAutomaton S where
  toFun c x := rule (fun d ↦ c (x + d.1))
  isLocal := ⟨N, rule, fun _ _ ↦ rfl⟩

/-- Evaluation of `ofLocalRule` at a configuration `c` and site `x`. -/
@[simp]
theorem ofLocalRule_apply (N : Finset ℤ) (rule : (N → S) → S) (c : ℤ → S) (x : ℤ) :
    ofLocalRule N rule c x = rule (fun d ↦ c (x + d.1)) := by
  rfl

/-- Every cellular automaton commutes with spatial shifts `SymbolicDynamics.FullShift.shift`. -/
theorem shift_comm (T : CellularAutomaton S) (k : ℤ) (c : ℤ → S) :
    T (SymbolicDynamics.FullShift.shift k c) = SymbolicDynamics.FullShift.shift k (T c) := by
  classical
  rcases T.isLocal with ⟨N, rule, hrule⟩
  funext x
  have h1 : T (SymbolicDynamics.FullShift.shift k c) x =
      rule (fun d ↦ SymbolicDynamics.FullShift.shift k c (x + d.1)) := hrule _ x
  have h2 : SymbolicDynamics.FullShift.shift k (T c) x =
      rule (fun d ↦ c (k + x + d.1)) := hrule c (k + x)
  rw [h1, h2]
  congr 1
  funext d
  simp only [SymbolicDynamics.FullShift.shift_apply, add_assoc]

/-- The identity cellular automaton (`I`). -/
def id (S : Type u) : CellularAutomaton S :=
  ofLocalRule {0} (fun f ↦ f ⟨0, Finset.mem_singleton_self 0⟩)

/-- The identity cellular automaton fixes every configuration. -/
@[simp]
theorem id_apply (c : ℤ → S) : id S c = c := by
  funext x
  simp [id]

/-- Spatial translation cellular automaton shifting indices by `k` (`(shift k c) x = c (x + k)`).
In particular, `shift (-1)` translates configurations one cell to the right (`c (x - 1)`). -/
def shift (S : Type u) (k : ℤ) : CellularAutomaton S :=
  ofLocalRule {k} (fun f ↦ f ⟨k, Finset.mem_singleton_self k⟩)

/-- Evaluation of the shift cellular automaton at `c` and `x`. -/
@[simp]
theorem shift_apply (k : ℤ) (c : ℤ → S) (x : ℤ) : shift S k c x = c (x + k) := by
  simp [shift]

/-- Radius-0 cellular automaton applying `f : S → S` independently at every site. -/
def map (f : S → S) : CellularAutomaton S :=
  ofLocalRule {0} (fun loc ↦ f (loc ⟨0, Finset.mem_singleton_self 0⟩))

/-- Evaluation of `map f` at `c` and `x`. -/
@[simp]
theorem map_apply (f : S → S) (c : ℤ → S) (x : ℤ) : map f c x = f (c x) := by
  simp [map]

/-- Constant cellular automaton sending every configuration to the uniform state `s`. -/
def const (s : S) : CellularAutomaton S :=
  map (fun _ ↦ s)

/-- Evaluation of `const s` at `c` and `x`. -/
@[simp]
theorem const_apply (s : S) (c : ℤ → S) (x : ℤ) : const s c x = s := by
  rfl

/-- Composition of two cellular automata `(T₁.comp T₂) c = T₁ (T₂ c)`. -/
def comp (T₁ T₂ : CellularAutomaton S) : CellularAutomaton S where
  toFun c := T₁ (T₂ c)
  isLocal := by
    classical
    rcases T₁.isLocal with ⟨N₁, rule₁, h₁⟩
    rcases T₂.isLocal with ⟨N₂, rule₂, h₂⟩
    refine ⟨(N₁ ×ˢ N₂).image (fun p ↦ p.1 + p.2),
      fun loc ↦ rule₁ (fun d₁ ↦ rule₂ (fun d₂ ↦
        loc ⟨d₁.1 + d₂.1, Finset.mem_image.mpr
          ⟨(d₁.1, d₂.1), Finset.mem_product.mpr ⟨d₁.2, d₂.2⟩, rfl⟩⟩)),
      fun c x ↦ ?_⟩
    rw [← toFun_eq_coe, h₁ (T₂ c) x]
    congr 1
    funext d₁
    rw [← toFun_eq_coe, h₂ c (x + d₁.1)]
    congr 1
    funext d₂
    simp only [add_assoc]

/-- Evaluation of composed cellular automata. -/
@[simp]
theorem comp_apply (T₁ T₂ : CellularAutomaton S) (c : ℤ → S) :
    (T₁.comp T₂) c = T₁ (T₂ c) := by
  rfl

/-- Associativity of cellular automaton composition. -/
theorem comp_assoc (T₁ T₂ T₃ : CellularAutomaton S) :
    (T₁.comp T₂).comp T₃ = T₁.comp (T₂.comp T₃) := by
  ext c x
  rfl

/-- Left identity for cellular automaton composition. -/
@[simp]
theorem id_comp (T : CellularAutomaton S) : (id S).comp T = T := by
  ext c x
  simp

/-- Right identity for cellular automaton composition. -/
@[simp]
theorem comp_id (T : CellularAutomaton S) : T.comp (id S) = T := by
  ext c x
  simp

instance : Monoid (CellularAutomaton S) where
  mul := comp
  one := id S
  mul_assoc := comp_assoc
  one_mul := id_comp
  mul_one := comp_id

/-- A cellular automaton `T` is reversible (an RCA) if it has a two-sided inverse that is itself
a cellular automaton. -/
def IsReversible (T : CellularAutomaton S) : Prop :=
  ∃ Tinv : CellularAutomaton S, Tinv.comp T = id S ∧ T.comp Tinv = id S

/-- Characterization of reversibility of a cellular automaton. -/
theorem isReversible_iff {T : CellularAutomaton S} :
    IsReversible T ↔ ∃ Tinv : CellularAutomaton S, Tinv.comp T = id S ∧ T.comp Tinv = id S := by
  rfl

/-- The identity cellular automaton is reversible. -/
theorem isReversible_id : IsReversible (id S) :=
  ⟨id S, id_comp _, id_comp _⟩

/-- Every spatial shift is reversible. -/
theorem isReversible_shift (k : ℤ) : IsReversible (shift S k) := by
  refine ⟨shift S (-k), ?_, ?_⟩ <;>
  · ext c x
    simp

/-- A radius-0 cellular automaton induced by an involution is reversible. -/
theorem isReversible_map_of_involutive {f : S → S} (hf : Function.Involutive f) :
    IsReversible (map f) := by
  refine ⟨map f, ?_, ?_⟩ <;>
  · ext c x
    simp [hf (c x)]

/-- Every reversible cellular automaton has a bijective global evolution map. -/
theorem IsReversible.bijective {T : CellularAutomaton S} (h : IsReversible T) :
    Function.Bijective T := by
  rcases h with ⟨Tinv, hL, hR⟩
  refine ⟨fun c₁ c₂ hEq ↦ ?_, fun c ↦ ⟨Tinv c, ?_⟩⟩
  · have h1 := congrArg (fun R ↦ R c₁) hL
    have h2 := congrArg (fun R ↦ R c₂) hL
    simp only [comp_apply, id_apply] at h1 h2
    rw [← h1, hEq, h2]
  · have h1 := congrArg (fun R ↦ R c) hR
    simpa only [comp_apply, id_apply] using h1

/-- Every reversible cellular automaton is surjective. -/
theorem IsReversible.surjective {T : CellularAutomaton S} (h : IsReversible T) :
    Function.Surjective T :=
  h.bijective.surjective

end CellularAutomaton

/-! ### External-Field-Dependent ("Inhomogeneous") Theories -/

/-- A cellular automaton `T_•` whose local evolution on `S`-configurations depends locally on an
external field `A : ℤ → SA` (`main.tex:304-310`). -/
@[ext]
structure InhomogeneousTheory (S : Type u) (SA : Type v) where
  /-- Evolution map `T_A : (ℤ → S) → (ℤ → S)` indexed by external field configuration `A`. -/
  toFun : (ℤ → SA) → (ℤ → S) → (ℤ → S)
  /-- Existence of finite neighborhoods and a joint local rule realizing `toFun`. -/
  isLocal :
    ∃ (N : Finset ℤ) (NA : Finset ℤ) (rule : (N → S) → (NA → SA) → S),
      ∀ (A : ℤ → SA) (c : ℤ → S) (x : ℤ),
        toFun A c x = rule (fun d ↦ c (x + d.1)) (fun d ↦ A (x + d.1))

namespace InhomogeneousTheory

variable {S : Type u} {SA : Type v}

/-- Construct an inhomogeneous theory from explicit neighborhoods `N`, `NA` and local rule. -/
def ofLocalRule (N NA : Finset ℤ) (rule : (N → S) → (NA → SA) → S) :
    InhomogeneousTheory S SA where
  toFun A c x := rule (fun d ↦ c (x + d.1)) (fun d ↦ A (x + d.1))
  isLocal := ⟨N, NA, rule, fun _ _ _ ↦ rfl⟩

/-- Evaluation of `InhomogeneousTheory.ofLocalRule`. -/
@[simp]
theorem ofLocalRule_apply (N NA : Finset ℤ) (rule : (N → S) → (NA → SA) → S)
    (A : ℤ → SA) (c : ℤ → S) (x : ℤ) :
    (ofLocalRule N NA rule).toFun A c x = rule (fun d ↦ c (x + d.1)) (fun d ↦ A (x + d.1)) := by
  rfl

/-- Combine an inhomogeneous theory `R` acting on `S` (depending on `SA`) and an inhomogeneous
theory `S_field` acting on `SA` (depending on `S`) into a single cellular automaton on `S × SA`
(`main.tex:437-449`, Step 4). -/
def combine (R : InhomogeneousTheory S SA) (S_field : InhomogeneousTheory SA S) :
    CellularAutomaton (S × SA) where
  toFun p x := (R.toFun (fun y ↦ (p y).2) (fun y ↦ (p y).1) x,
                S_field.toFun (fun y ↦ (p y).1) (fun y ↦ (p y).2) x)
  isLocal := by
    classical
    rcases R.isLocal with ⟨NR, NRA, ruleR, hR⟩
    rcases S_field.isLocal with ⟨NS, NSψ, ruleS, hS⟩
    let Ntot : Finset ℤ := (NR ∪ NRA) ∪ (NS ∪ NSψ)
    refine ⟨Ntot, fun loc ↦
      (ruleR
        (fun d ↦ (loc ⟨d.1, Finset.mem_union_left _ (Finset.mem_union_left _ d.2)⟩).1)
        (fun d ↦ (loc ⟨d.1, Finset.mem_union_left _ (Finset.mem_union_right _ d.2)⟩).2),
       ruleS
        (fun d ↦ (loc ⟨d.1, Finset.mem_union_right _ (Finset.mem_union_left _ d.2)⟩).2)
        (fun d ↦ (loc ⟨d.1, Finset.mem_union_right _ (Finset.mem_union_right _ d.2)⟩).1)),
      fun p x ↦ ?_⟩
    simp only [hR, hS]

/-- Evaluation of `combine R S_field` on a coupled configuration `p : ℤ → S × SA`. -/
@[simp]
theorem combine_apply (R : InhomogeneousTheory S SA) (S_field : InhomogeneousTheory SA S)
    (p : ℤ → S × SA) (x : ℤ) :
    (R.combine S_field) p x =
      (R.toFun (fun y ↦ (p y).2) (fun y ↦ (p y).1) x,
       S_field.toFun (fun y ↦ (p y).1) (fun y ↦ (p y).2) x) := by
  rfl

end InhomogeneousTheory

/-! ### Gauge Transformations and Gauge Actions -/

/-- An action of the global gauge monoid `Γ̄ = (ℤ → Γ)` on configurations `ℤ → S`.
Bundling the action avoids typeclass diamonds between the pointwise action on matter fields
(`main.tex:233-238`) and the nearest-neighbor conjugation action on gauge fields
(`eq:gaugetransfA`, `main.tex:427`). -/
@[ext]
structure GaugeAction (Γ : Type u) (S : Type v) [Monoid Γ] where
  /-- Application `ḡ(c)` of a global gauge transformation `g : ℤ → Γ` to `c : ℤ → S`. -/
  act : (ℤ → Γ) → (ℤ → S) → (ℤ → S)
  /-- The trivial global gauge transformation acts as the identity. -/
  one_act : ∀ c : ℤ → S, act 1 c = c
  /-- Compatibility with pointwise multiplication in `ℤ → Γ`. -/
  mul_act : ∀ (g₁ g₂ : ℤ → Γ) (c : ℤ → S), act (g₁ * g₂) c = act g₁ (act g₂ c)

namespace GaugeAction

/-- The canonical pointwise gauge action `ḡ(c)(x) = g(x) • c(x)` induced by a local monoid
action `[MulAction Γ S]` (`main.tex:233-238`). -/
def pointwise (Γ : Type u) (S : Type v) [Monoid Γ] [MulAction Γ S] : GaugeAction Γ S where
  act g c x := g x • c x
  one_act c := by
    funext x
    simp
  mul_act g₁ g₂ c := by
    funext x
    simp [mul_smul]

/-- Evaluation of the pointwise gauge action. -/
@[simp]
theorem pointwise_act {Γ : Type u} {S : Type v} [Monoid Γ] [MulAction Γ S]
    (g : ℤ → Γ) (c : ℤ → S) (x : ℤ) :
    (pointwise Γ S).act g c x = g x • c x := by
  rfl

/-- Synchronous product of two gauge actions on `S₁ × S₂` (`main.tex:444-448, 653`). -/
def prod {Γ : Type u} {S₁ : Type v} {S₂ : Type w} [Monoid Γ]
    (α : GaugeAction Γ S₁) (β : GaugeAction Γ S₂) : GaugeAction Γ (S₁ × S₂) where
  act g p x := (α.act g (fun y ↦ (p y).1) x, β.act g (fun y ↦ (p y).2) x)
  one_act p := by
    funext x
    simp [α.one_act, β.one_act]
  mul_act g₁ g₂ p := by
    funext x
    simp [α.mul_act, β.mul_act]

/-- Evaluation of the synchronous product gauge action. -/
@[simp]
theorem prod_act {Γ : Type u} {S₁ : Type v} {S₂ : Type w} [Monoid Γ]
    (α : GaugeAction Γ S₁) (β : GaugeAction Γ S₂) (g : ℤ → Γ) (p : ℤ → S₁ × S₂) (x : ℤ) :
    (α.prod β).act g p x = (α.act g (fun y ↦ (p y).1) x, β.act g (fun y ↦ (p y).2) x) := by
  rfl

section Group

variable {Γ : Type u} {S : Type v} [Group Γ] (α : GaugeAction Γ S)

/-- Left inverse cancellation for a group gauge action. -/
@[simp]
theorem inv_act_act (g : ℤ → Γ) (c : ℤ → S) : α.act g⁻¹ (α.act g c) = c := by
  rw [← α.mul_act, inv_mul_cancel, α.one_act]

/-- Right inverse cancellation for a group gauge action. -/
@[simp]
theorem act_inv_act (g : ℤ → Γ) (c : ℤ → S) : α.act g (α.act g⁻¹ c) = c := by
  rw [← α.mul_act, mul_inv_cancel, α.one_act]

/-- Moving a group gauge transformation across an equality. -/
theorem act_eq_iff_eq_inv_act (g : ℤ → Γ) (c₁ c₂ : ℤ → S) :
    α.act g c₁ = c₂ ↔ c₁ = α.act g⁻¹ c₂ := by
  constructor
  · intro h
    rw [← h, inv_act_act]
  · intro h
    rw [h, act_inv_act]

/-- Every element of a group gauge action acts bijectively on configurations. -/
theorem act_bijective (g : ℤ → Γ) : Function.Bijective (α.act g) :=
  ⟨fun c₁ c₂ h ↦ by simpa using congrArg (α.act g⁻¹) h,
   fun c ↦ ⟨α.act g⁻¹ c, act_inv_act α g c⟩⟩

end Group

end GaugeAction

/-! ### Gauge-Invariance and Inhomogeneous Gauge-Invariance -/

/-- **Definition (Gauge-invariance, fixed `Z`)** (`eq:gaugeinvariance`, `main.tex:246-252`):
a cellular automaton `T` is gauge-invariant with respect to `α` and `Z` iff
`Z(ḡ) ∘ T = T ∘ ḡ` for all `ḡ : ℤ → Γ`. -/
def IsGaugeInvariantWith {Γ : Type u} {S : Type v} [Monoid Γ]
    (α : GaugeAction Γ S) (T : CellularAutomaton S) (Z : CellularAutomaton Γ) : Prop :=
  ∀ (g : ℤ → Γ) (c : ℤ → S), α.act (Z g) (T c) = T (α.act g c)

/-- Characterization of gauge-invariance with respect to a fixed `Z`. -/
theorem isGaugeInvariantWith_iff {Γ : Type u} {S : Type v} [Monoid Γ]
    {α : GaugeAction Γ S} {T : CellularAutomaton S} {Z : CellularAutomaton Γ} :
    IsGaugeInvariantWith α T Z ↔
      ∀ (g : ℤ → Γ) (c : ℤ → S), α.act (Z g) (T c) = T (α.act g c) := by
  rfl

/-- **Definition (Gauge-invariance)** (`main.tex:246-252`): a cellular automaton `T` is
gauge-invariant iff there exists a cellular automaton `Z` on `Γ` such that `Z(ḡ) ∘ T = T ∘ ḡ`
for all `ḡ : ℤ → Γ`. -/
def IsGaugeInvariant {Γ : Type u} {S : Type v} [Monoid Γ]
    (α : GaugeAction Γ S) (T : CellularAutomaton S) : Prop :=
  ∃ Z : CellularAutomaton Γ, IsGaugeInvariantWith α T Z

/-- Characterization of existential gauge-invariance. -/
theorem isGaugeInvariant_iff {Γ : Type u} {S : Type v} [Monoid Γ]
    {α : GaugeAction Γ S} {T : CellularAutomaton S} :
    IsGaugeInvariant α T ↔ ∃ Z : CellularAutomaton Γ, IsGaugeInvariantWith α T Z := by
  rfl

/-- **Definition (Inhomogeneous gauge-invariance, fixed `Z`)** (`eq:inhomoggaugeinvariance`,
`main.tex:305-310`): an external-field-dependent theory `T_•` is inhomogeneous gauge-invariant
with respect to `(α, β)` and `Z` iff `Z(ḡ) ∘ T_A = T_{ḡ(A)} ∘ ḡ` for all `ḡ, A`. -/
def IsInhomogGaugeInvariantWith {Γ : Type u} {S : Type v} {SA : Type w} [Monoid Γ]
    (α : GaugeAction Γ S) (β : GaugeAction Γ SA)
    (T : InhomogeneousTheory S SA) (Z : CellularAutomaton Γ) : Prop :=
  ∀ (g : ℤ → Γ) (A : ℤ → SA) (c : ℤ → S),
    α.act (Z g) (T.toFun A c) = T.toFun (β.act g A) (α.act g c)

/-- Characterization of inhomogeneous gauge-invariance with respect to a fixed `Z`. -/
theorem isInhomogGaugeInvariantWith_iff {Γ : Type u} {S : Type v} {SA : Type w} [Monoid Γ]
    {α : GaugeAction Γ S} {β : GaugeAction Γ SA}
    {T : InhomogeneousTheory S SA} {Z : CellularAutomaton Γ} :
    IsInhomogGaugeInvariantWith α β T Z ↔
      ∀ (g : ℤ → Γ) (A : ℤ → SA) (c : ℤ → S),
        α.act (Z g) (T.toFun A c) = T.toFun (β.act g A) (α.act g c) := by
  rfl

/-- **Definition (Inhomogeneous gauge-invariance)** (`main.tex:305-310`): there exists a
cellular automaton `Z` on `Γ` witnessing inhomogeneous gauge-invariance of `T_•`. -/
def IsInhomogGaugeInvariant {Γ : Type u} {S : Type v} {SA : Type w} [Monoid Γ]
    (α : GaugeAction Γ S) (β : GaugeAction Γ SA) (T : InhomogeneousTheory S SA) : Prop :=
  ∃ Z : CellularAutomaton Γ, IsInhomogGaugeInvariantWith α β T Z

/-- Characterization of existential inhomogeneous gauge-invariance. -/
theorem isInhomogGaugeInvariant_iff {Γ : Type u} {S : Type v} {SA : Type w} [Monoid Γ]
    {α : GaugeAction Γ S} {β : GaugeAction Γ SA} {T : InhomogeneousTheory S SA} :
    IsInhomogGaugeInvariant α β T ↔
      ∃ Z : CellularAutomaton Γ, IsInhomogGaugeInvariantWith α β T Z := by
  rfl

/-- **Step 4 coupling theorem** (`eq:proofofT`, `main.tex:438-449`): combining an inhomogeneous
gauge-invariant matter theory `R_A` and an inhomogeneous gauge-invariant gauge-field theory
`S_ψ` with respect to the same `Z` yields a gauge-invariant cellular automaton `R.combine S_field`
with respect to `α.prod β` and `Z`. -/
theorem combine_isGaugeInvariantWith {Γ : Type u} {S : Type v} {SA : Type w} [Monoid Γ]
    {α : GaugeAction Γ S} {β : GaugeAction Γ SA}
    {R : InhomogeneousTheory S SA} {S_field : InhomogeneousTheory SA S}
    {Z : CellularAutomaton Γ}
    (hR : IsInhomogGaugeInvariantWith α β R Z)
    (hS : IsInhomogGaugeInvariantWith β α S_field Z) :
    IsGaugeInvariantWith (α.prod β) (R.combine S_field) Z := by
  intro g p
  funext x
  have hRx := congrFun (hR g (fun y ↦ (p y).2) (fun y ↦ (p y).1)) x
  have hSx := congrFun (hS g (fun y ↦ (p y).1) (fun y ↦ (p y).2)) x
  simp only [GaugeAction.prod_act, InhomogeneousTheory.combine_apply]
  exact Prod.ext hRx hSx

/-- Existential form of the Step 4 coupling theorem (`main.tex:438-449`). -/
theorem combine_isGaugeInvariant {Γ : Type u} {S : Type v} {SA : Type w} [Monoid Γ]
    {α : GaugeAction Γ S} {β : GaugeAction Γ SA}
    {R : InhomogeneousTheory S SA} {S_field : InhomogeneousTheory SA S}
    {Z : CellularAutomaton Γ}
    (hR : IsInhomogGaugeInvariantWith α β R Z)
    (hS : IsInhomogGaugeInvariantWith β α S_field Z) :
    IsGaugeInvariant (α.prod β) (R.combine S_field) :=
  ⟨Z, combine_isGaugeInvariantWith hR hS⟩

/-! ### Simulation, Equivalence of Theories, and Invariant Sets -/

/-- **Definition (Simulation of theories)** (`main.tex:607-608`): `T` is simulated by `T'`
with respect to `α` iff for every configuration `c` there exist `g, g' : ℤ → Γ` such that
`g'(T(c)) = T'(g(c))`. -/
def Simulates {Γ : Type u} {S : Type v} [Monoid Γ]
    (α : GaugeAction Γ S) (T T' : CellularAutomaton S) : Prop :=
  ∀ c : ℤ → S, ∃ g g' : ℤ → Γ, α.act g' (T c) = T' (α.act g c)

/-- Characterization of simulation of theories. -/
theorem simulates_iff {Γ : Type u} {S : Type v} [Monoid Γ]
    {α : GaugeAction Γ S} {T T' : CellularAutomaton S} :
    Simulates α T T' ↔ ∀ c : ℤ → S, ∃ g g' : ℤ → Γ, α.act g' (T c) = T' (α.act g c) := by
  rfl

/-- **Definition (Equivalence of two theories)** (`main.tex:607-608`): `T ≡ T'` iff `T` is
simulated by `T'` and `T'` is simulated by `T`. -/
def TheoryEquiv {Γ : Type u} {S : Type v} [Monoid Γ]
    (α : GaugeAction Γ S) (T T' : CellularAutomaton S) : Prop :=
  Simulates α T T' ∧ Simulates α T' T

/-- Characterization of equivalence of theories. -/
theorem theoryEquiv_iff {Γ : Type u} {S : Type v} [Monoid Γ]
    {α : GaugeAction Γ S} {T T' : CellularAutomaton S} :
    TheoryEquiv α T T' ↔ Simulates α T T' ∧ Simulates α T' T := by
  rfl

/-- Simulation is reflexive. -/
theorem Simulates.refl {Γ : Type u} {S : Type v} [Monoid Γ]
    (α : GaugeAction Γ S) (T : CellularAutomaton S) : Simulates α T T :=
  fun c ↦ ⟨1, 1, by simp [α.one_act]⟩

/-- Simulation is transitive for any monoid gauge action. -/
theorem Simulates.trans {Γ : Type u} {S : Type v} [Monoid Γ]
    {α : GaugeAction Γ S} {T₁ T₂ T₃ : CellularAutomaton S}
    (h₁₂ : Simulates α T₁ T₂) (h₂₃ : Simulates α T₂ T₃) : Simulates α T₁ T₃ := by
  intro c
  rcases h₁₂ c with ⟨g₁, g₁', h₁⟩
  rcases h₂₃ (α.act g₁ c) with ⟨g₂, g₂', h₂⟩
  refine ⟨g₂ * g₁, g₂' * g₁', ?_⟩
  rw [α.mul_act, h₁, h₂, α.mul_act]

/-- Equivalence of theories is reflexive. -/
theorem TheoryEquiv.refl {Γ : Type u} {S : Type v} [Monoid Γ]
    (α : GaugeAction Γ S) (T : CellularAutomaton S) : TheoryEquiv α T T :=
  ⟨Simulates.refl α T, Simulates.refl α T⟩

/-- Equivalence of theories is symmetric. -/
theorem TheoryEquiv.symm {Γ : Type u} {S : Type v} [Monoid Γ]
    {α : GaugeAction Γ S} {T T' : CellularAutomaton S}
    (h : TheoryEquiv α T T') : TheoryEquiv α T' T :=
  ⟨h.2, h.1⟩

/-- Equivalence of theories is transitive. -/
theorem TheoryEquiv.trans {Γ : Type u} {S : Type v} [Monoid Γ]
    {α : GaugeAction Γ S} {T₁ T₂ T₃ : CellularAutomaton S}
    (h₁₂ : TheoryEquiv α T₁ T₂) (h₂₃ : TheoryEquiv α T₂ T₃) : TheoryEquiv α T₁ T₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩

/-- The local invariant set (orbit) `I_ψ = { γ • ψ | γ ∈ Γ }` of an internal state `ψ ∈ S`
(`main.tex:648-649`), defined directly via Mathlib's `MulAction.orbit`. -/
abbrev localInvariantSet (Γ : Type u) {S : Type v} [Monoid Γ] [MulAction Γ S] (ψ : S) :
    Set S :=
  MulAction.orbit Γ ψ

/-- The global invariant set `I_c = { ḡ(c) | ḡ ∈ Γ̄ }` of a configuration `c : ℤ → S` under a
gauge action `α` (`main.tex:648-654`). -/
def invariantSet {Γ : Type u} {S : Type v} [Monoid Γ]
    (α : GaugeAction Γ S) (c : ℤ → S) : Set (ℤ → S) :=
  Set.range (fun g : ℤ → Γ ↦ α.act g c)

/-- Membership in the global invariant set `invariantSet α c`. -/
theorem mem_invariantSet_iff {Γ : Type u} {S : Type v} [Monoid Γ]
    {α : GaugeAction Γ S} {c c' : ℤ → S} :
    c' ∈ invariantSet α c ↔ ∃ g : ℤ → Γ, α.act g c = c' := by
  rfl

/-- Every configuration belongs to its own invariant set. -/
theorem self_mem_invariantSet {Γ : Type u} {S : Type v} [Monoid Γ]
    (α : GaugeAction Γ S) (c : ℤ → S) : c ∈ invariantSet α c :=
  ⟨1, α.one_act c⟩

end Papers.arxiv_1908_01229

end
