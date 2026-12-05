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

public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_1908_01229.Defs

import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Function.Iterate

/-!
# Running Example and Non-Abelian Gauging Procedure (Sections 2–3)

This module formalizes the running partitioned cellular automaton `R` and the four-step
non-abelian gauging procedure of Pablo Arrighi, Giuseppe Di Molfetta, and Nathanaël Eon,
*"Non-Abelian Gauge-Invariant Cellular Automata"* (`arXiv:1908.01229`), Section 2
(`main.tex:91-230`, `eq:localrule`, `fig:1example`) and Section 3 (`main.tex:324-598`,
`eq:localruleA`, `eq:gaugetransfA`, `eq:proofofT`, `fig:2full`, `fig:2fullexample`):

- **Step 1**: The reversible left/right-moving cellular automaton `runningR Q` on `Q × Q`
  (specialized to `Q = Fin 3` for `N = 2`, `Σ = {0, 1, 2}²`), the spacetime evolution of
  Figure 1 (`fig:1example`), non-abelianness of `Γ = Equiv.Perm (Fin 3)`, and the proof that
  `runningR Q` is not gauge-invariant under the diagonal gauge action `diagGaugeAction Q`
  whenever `Nontrivial Q`.
- **Step 2**: Introduction of the half-integer link gauge field `A : ℤ → Equiv.Perm Q`
  (indexing link `x + 1/2` by `x : ℤ`, so `A (x - 1)` stands for `A_{x - 1/2}`) and the
  inhomogeneous theory `runningRA Q` (`eq:localruleA`).
- **Step 3**: Exact local characterization (`runningRA_inhomog_iff`, `main.tex:402-421`),
  impossibility of a right-translation `Z` (`main.tex:423`, showing that for `S(3)` it forces
  `g` to be spatially constant), and derivation + uniqueness of the gauge-field transformation
  `gaugeFieldAction Q` (`eq:gaugetransfA`, `main.tex:426-428`) for `Z = id`.
- **Step 4**: Trivial gauge-field dynamics `gaugeIdentity Q` (`S_ψ = I`), the complete
  reversible non-abelian gauge-invariant theory `completeT Q` (`main.tex:457-462`), and the
  concrete Figure 5 (`fig:2fullexample`, `main.tex:509-597`) demonstration that `completeT`
  exhibits color-changing dynamics impossible in `runningR`.
-/

public section

namespace Papers.arxiv_1908_01229

universe u

/-! ### Step 1: The Running Example `R` and Diagonal Gauge Group -/

/-- The running partitioned cellular automaton `R` (`eq:localrule`, `main.tex:93-97`) over
state space `Q × Q`: the left component moves left (`ψ^l_{x,t+1} = ψ^l_{x+1,t}`) and the right
component moves right (`ψ^r_{x,t+1} = ψ^r_{x-1,t}`). -/
def runningR (Q : Type u) : CellularAutomaton (Q × Q) :=
  CellularAutomaton.ofLocalRule ({-1, 1} : Finset ℤ) fun loc ↦
    ((loc ⟨1, by simp⟩).1, (loc ⟨-1, by simp⟩).2)

/-- Explicit evolution rule for `runningR` (`eq:localrule`, `main.tex:94`). -/
@[simp]
theorem runningR_apply {Q : Type u} (ψ : ℤ → Q × Q) (x : ℤ) :
    runningR Q ψ x = ((ψ (x + 1)).1, (ψ (x - 1)).2) := by
  simp [runningR, sub_eq_add_neg]

/-- Inverse cellular automaton of `runningR`. -/
def runningRInv (Q : Type u) : CellularAutomaton (Q × Q) :=
  CellularAutomaton.ofLocalRule ({-1, 1} : Finset ℤ) fun loc ↦
    ((loc ⟨-1, by simp⟩).1, (loc ⟨1, by simp⟩).2)

/-- Explicit evolution rule for `runningRInv`. -/
@[simp]
theorem runningRInv_apply {Q : Type u} (ψ : ℤ → Q × Q) (x : ℤ) :
    runningRInv Q ψ x = ((ψ (x - 1)).1, (ψ (x + 1)).2) := by
  simp [runningRInv, sub_eq_add_neg]

/-- The running theory `R` is a reversible cellular automaton (`main.tex:92`). -/
theorem runningR_isReversible (Q : Type u) : (runningR Q).IsReversible := by
  rw [CellularAutomaton.isReversible_iff]
  refine ⟨runningRInv Q, ?_, ?_⟩ <;>
  · apply CellularAutomaton.ext
    intro ψ
    funext x
    simp

/-- `runningR` preserves the set of occurring left-moving colors (`main.tex:94, 593`). -/
theorem runningR_exists_left_iff {Q : Type u} (ψ : ℤ → Q × Q) (q : Q) :
    (∃ y : ℤ, (runningR Q ψ y).1 = q) ↔ (∃ y : ℤ, (ψ y).1 = q) := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y + 1, by simpa using hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨y - 1, by simpa using hy⟩

/-- Initial configuration for Figure 1 (`fig:1example`, `main.tex:101-185`) over `Fin 3`
(`0` = white, `1` = black, `2` = gray): a black right-mover at `x₀ - 1` and a gray left-mover
at `x₀ + 3`. -/
def fig1Init (x₀ : ℤ) : ℤ → Fin 3 × Fin 3 := fun y ↦
  if y = x₀ - 1 then (0, 1)
  else if y = x₀ + 3 then (2, 0)
  else (0, 0)

/-- Verification of the spacetime diagram in Figure 1 (`fig:1example`, `main.tex:134-180`) at
times `t + 1`, `t + 2`, and `t + 3`. -/
theorem fig1_spacetime (x₀ : ℤ) :
    runningR (Fin 3) (fig1Init x₀) x₀ = (0, 1) ∧
    runningR (Fin 3) (fig1Init x₀) (x₀ + 2) = (2, 0) ∧
    ((runningR (Fin 3))^[2] (fig1Init x₀) (x₀ + 1)) = (2, 1) ∧
    ((runningR (Fin 3))^[3] (fig1Init x₀) x₀) = (2, 0) ∧
    ((runningR (Fin 3))^[3] (fig1Init x₀) (x₀ + 2)) = (0, 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, runningR_apply, fig1Init]
    repeat (split_ifs <;> try omega)
    rfl

/-- The diagonal gauge action of `Γ = Equiv.Perm Q` on `Q × Q` (`main.tex:339-344`,
`γ = s ⊗ s` applying the same permutation `s` to both left and right subcells). -/
def diagGaugeAction (Q : Type u) : GaugeAction (Equiv.Perm Q) (Q × Q) where
  act g ψ x := (g x (ψ x).1, g x (ψ x).2)
  one_act ψ := by
    funext x
    simp
  mul_act g₁ g₂ ψ := by
    funext x
    simp [Equiv.Perm.mul_apply]

/-- Explicit formula for the diagonal gauge action on `Q × Q`. -/
@[simp]
theorem diagGaugeAction_act {Q : Type u} (g : ℤ → Equiv.Perm Q) (ψ : ℤ → Q × Q) (x : ℤ) :
    (diagGaugeAction Q).act g ψ x = (g x (ψ x).1, g x (ψ x).2) := by
  rfl

/-- The permutation group `S(3) = Equiv.Perm (Fin 3)` used in Section 3 (`main.tex:339-345`) is
non-abelian. -/
theorem perm_fin3_nonabelian : ∃ a b : Equiv.Perm (Fin 3), a * b ≠ b * a := by
  refine ⟨Equiv.swap 0 1, Equiv.swap 1 2, ?_⟩
  intro h
  have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) h
  revert h0
  decide

/-- The ungauged running theory `R` is not gauge-invariant under `diagGaugeAction Q` whenever
`Q` has at least two states (`main.tex:229`). -/
theorem runningR_not_isGaugeInvariant {Q : Type u} [Nontrivial Q] :
    ¬ IsGaugeInvariant (diagGaugeAction Q) (runningR Q) := by
  classical
  rw [isGaugeInvariant_iff]
  rintro ⟨Z, hZ⟩
  rw [isGaugeInvariantWith_iff] at hZ
  obtain ⟨q₀, q₁, hne⟩ := exists_pair_ne Q
  let s : Equiv.Perm Q := Equiv.swap q₀ q₁
  let g : ℤ → Equiv.Perm Q := fun y ↦ if y = 1 then s else 1
  let ψ : ℤ → Q × Q := fun _ ↦ (q₀, q₀)
  have hx := congrFun (hZ g ψ) 0
  have h1 : Z g 0 q₀ = q₁ := by
    have hfst := congrArg Prod.fst hx
    simpa [diagGaugeAction_act, g, ψ, s] using hfst
  have h2 : Z g 0 q₀ = q₀ := by
    have hsnd := congrArg Prod.snd hx
    simpa [diagGaugeAction_act, g, ψ] using hsnd
  exact hne (h2.symm.trans h1)

/-! ### Step 2: Introducing the External Gauge Field `A` (`R_A`) -/

/-- The `A`-dependent matter evolution `R_A` (`eq:localruleA`, `main.tex:345-358`).
Here `A x` represents the gauge field `A_{x + 1/2}` at half-integer position `x + 1/2`, so
`A (x - 1)` represents `A_{x - 1/2}`:
`ψ_{x, t+1} = (A_{x+1/2}^{-1}(ψ^l_{x+1, t}), A_{x-1/2}(ψ^r_{x-1, t}))`. -/
def runningRA (Q : Type u) : InhomogeneousTheory (Q × Q) (Equiv.Perm Q) :=
  InhomogeneousTheory.ofLocalRule ({-1, 1} : Finset ℤ) ({-1, 0} : Finset ℤ) fun locψ locA ↦
    ((locA ⟨0, by simp⟩)⁻¹ (locψ ⟨1, by simp⟩).1,
     (locA ⟨-1, by simp⟩) (locψ ⟨-1, by simp⟩).2)

/-- Explicit local evolution rule for `runningRA` (`eq:localruleA`, `main.tex:354`). -/
@[simp]
theorem runningRA_apply {Q : Type u} (A : ℤ → Equiv.Perm Q) (ψ : ℤ → Q × Q) (x : ℤ) :
    (runningRA Q).toFun A ψ x = ((A x)⁻¹ (ψ (x + 1)).1, A (x - 1) (ψ (x - 1)).2) := by
  simp [runningRA, sub_eq_add_neg]

/-- When the external gauge field is trivial (`A ≡ 1`), `R_A` reduces to `R`. -/
theorem runningRA_one_eq_runningR (Q : Type u) :
    (runningRA Q).toFun 1 = runningR Q := by
  funext ψ x
  simp

/-- For every external gauge-field configuration `A`, the evolution `R_A` is a bijection on
matter configurations. -/
theorem runningRA_bijective {Q : Type u} (A : ℤ → Equiv.Perm Q) :
    Function.Bijective ((runningRA Q).toFun A) := by
  refine ⟨fun ψ₁ ψ₂ h ↦ ?_, fun ψ ↦ ?_⟩
  · funext x
    have h1 := congrArg Prod.fst (congrFun h (x - 1))
    have h2 := congrArg Prod.snd (congrFun h (x + 1))
    simp only [runningRA_apply, sub_add_cancel, add_sub_cancel_right] at h1 h2
    exact Prod.ext ((A (x - 1))⁻¹.injective h1) ((A x).injective h2)
  · refine ⟨fun x ↦ (A (x - 1) (ψ (x - 1)).1, (A x)⁻¹ (ψ (x + 1)).2), ?_⟩
    funext x
    simp

/-! ### Step 3: Deriving the Gauge Transformation of `A` and Constraints on `Z` -/

/-- Local characterization of inhomogeneous gauge-invariance for `R_A` (`main.tex:402-421`):
`Z(ḡ) ∘ R_A = R_{gaugeA(ḡ, A)} ∘ ḡ` holds for all `ḡ, A, ψ` iff `gaugeA` satisfies the two
link equations at `x - 1/2` and `x + 1/2` for every `ḡ, A, x`. -/
theorem runningRA_inhomog_iff {Q : Type u}
    (Z : CellularAutomaton (Equiv.Perm Q))
    (gaugeA : (ℤ → Equiv.Perm Q) → (ℤ → Equiv.Perm Q) → (ℤ → Equiv.Perm Q)) :
    (∀ (g A : ℤ → Equiv.Perm Q) (ψ : ℤ → Q × Q),
      (diagGaugeAction Q).act (Z g) ((runningRA Q).toFun A ψ) =
        (runningRA Q).toFun (gaugeA g A) ((diagGaugeAction Q).act g ψ)) ↔
    (∀ (g A : ℤ → Equiv.Perm Q) (x : ℤ),
      gaugeA g A (x - 1) = Z g x * A (x - 1) * (g (x - 1))⁻¹ ∧
      gaugeA g A x = g (x + 1) * A x * (Z g x)⁻¹) := by
  constructor
  · intro h g A x
    constructor
    · ext q
      have hsnd := congrArg Prod.snd
        (congrFun (h g A (fun _ ↦ (q, (g (x - 1))⁻¹ q))) x)
      simpa [diagGaugeAction_act] using hsnd.symm
    · ext q
      have hfst := congrArg Prod.fst
        (congrFun (h g A (fun _ ↦ (A x ((Z g x)⁻¹ q), q))) x)
      simp only [diagGaugeAction_act, runningRA_apply, Equiv.Perm.inv_def] at hfst
      have h' := congrArg (gaugeA g A x) hfst
      simpa [Equiv.Perm.mul_apply, Equiv.Perm.inv_def] using h'
  · intro h g A ψ
    funext x
    rcases h g A x with ⟨hleft, hright⟩
    simp only [diagGaugeAction_act, runningRA_apply, hleft, hright]
    refine Prod.ext ?_ ?_
    · simp [mul_inv_rev, mul_assoc]
    · simp [mul_assoc]

/-- The permutation group `Equiv.Perm (Fin 3)` has trivial center. -/
private theorem perm_fin3_center_trivial (σ : Equiv.Perm (Fin 3))
    (h : ∀ τ : Equiv.Perm (Fin 3), σ * τ = τ * σ) : σ = 1 := by
  revert σ h
  decide

/-- Constraint on `Z` (`main.tex:423`): for `S(3)`, choosing `Z` to be the right shift
`(shift (-1) g) x = g (x - 1)` in the compatibility system (`main.tex:418-419`) forces any
admissible gauge transformation `g : ℤ → Equiv.Perm (Fin 3)` to be spatially constant. -/
theorem rightShift_constraint_forces_const_fin3 (g : ℤ → Equiv.Perm (Fin 3))
    (h : ∀ (A : ℤ → Equiv.Perm (Fin 3)) (x : ℤ),
      CellularAutomaton.shift (Equiv.Perm (Fin 3)) (-1) g (x + 1) * A x * (g x)⁻¹ =
      g (x + 1) * A x * (CellularAutomaton.shift (Equiv.Perm (Fin 3)) (-1) g x)⁻¹) :
    ∀ x y : ℤ, g x = g y := by
  have hstep : ∀ x : ℤ, g (x + 1) = g x := by
    intro x
    have h1 := h 1 x
    simp only [CellularAutomaton.shift_apply, add_neg_cancel_right, Pi.one_apply, mul_one,
      mul_inv_cancel] at h1
    have hperiod : g (x + (-1)) = g (x + 1) := by
      have := congrArg (· * g (x + (-1))) h1
      simpa [mul_assoc] using this
    have hcomm : ∀ a : Equiv.Perm (Fin 3), ((g x)⁻¹ * g (x + 1)) * a = a * ((g x)⁻¹ * g (x + 1)) :=
      fun a ↦ by
        have ha := h (fun _ ↦ a) x
        simp only [CellularAutomaton.shift_apply, add_neg_cancel_right, hperiod] at ha
        have h' := congrArg (fun τ ↦ (g x)⁻¹ * τ * g (x + 1)) ha
        simpa [mul_assoc] using h'.symm
    have htriv := perm_fin3_center_trivial ((g x)⁻¹ * g (x + 1)) hcomm
    have hmul := congrArg (g x * ·) htriv
    simpa [mul_assoc] using hmul
  have hzero : ∀ x : ℤ, g x = g 0 := by
    intro x
    refine Int.induction_on x rfl ?_ ?_
    · intro n ih
      rw [hstep n, ih]
    · intro n ih
      have hs := hstep (-(n : ℤ) - 1)
      have heq : -(n : ℤ) - 1 + 1 = -(n : ℤ) := by omega
      rw [heq] at hs
      rw [← hs, ih]
  intro x y
  rw [hzero x, hzero y]

/-- `R_A` cannot be made inhomogeneous gauge-invariant with `Z` equal to the right shift
`shift (-1)` whenever `Nontrivial Q` (`main.tex:423`). -/
theorem runningRA_not_inhomog_rightShift {Q : Type u} [Nontrivial Q]
    (gaugeA : (ℤ → Equiv.Perm Q) → (ℤ → Equiv.Perm Q) → (ℤ → Equiv.Perm Q)) :
    ¬ (∀ (g A : ℤ → Equiv.Perm Q) (ψ : ℤ → Q × Q),
      (diagGaugeAction Q).act (CellularAutomaton.shift (Equiv.Perm Q) (-1) g)
        ((runningRA Q).toFun A ψ) =
      (runningRA Q).toFun (gaugeA g A) ((diagGaugeAction Q).act g ψ)) := by
  classical
  intro h
  have hsys := (runningRA_inhomog_iff (CellularAutomaton.shift (Equiv.Perm Q) (-1)) gaugeA).mp h
  obtain ⟨q₀, q₁, hne⟩ := exists_pair_ne Q
  let s : Equiv.Perm Q := Equiv.swap q₀ q₁
  let g : ℤ → Equiv.Perm Q := fun y ↦ if y = 1 then s else 1
  have hL := (hsys g 1 1).1
  have hR := (hsys g 1 0).2
  simp only [sub_self, CellularAutomaton.shift_apply, Pi.one_apply, mul_one,
    zero_add] at hL hR
  have heq : g (1 + -1) * (g 0)⁻¹ = g 1 * (g (0 + -1))⁻¹ := hL.symm.trans hR
  have hs_eq_one : s = 1 := by
    simpa [g] using heq.symm
  have hq : s q₀ = q₀ := by rw [hs_eq_one]; rfl
  exact hne (by simpa [s] using hq.symm)

/-- The gauge-field transformation (`eq:gaugetransfA`, `main.tex:426-428`) for `Z = I`:
`ḡ(A)_{x+1/2} = g_{x+1} ∘ A_{x+1/2} ∘ g_x⁻¹`. -/
def gaugeFieldAction (Q : Type u) : GaugeAction (Equiv.Perm Q) (Equiv.Perm Q) where
  act g A x := g (x + 1) * A x * (g x)⁻¹
  one_act A := by
    funext x
    simp
  mul_act g₁ g₂ A := by
    funext x
    simp [mul_inv_rev, mul_assoc]

/-- Explicit evaluation of `gaugeFieldAction` (`eq:gaugetransfA`, `main.tex:427`). -/
@[simp]
theorem gaugeFieldAction_act {Q : Type u} (g A : ℤ → Equiv.Perm Q) (x : ℤ) :
    (gaugeFieldAction Q).act g A x = g (x + 1) * A x * (g x)⁻¹ := by
  rfl

/-- `R_A` is inhomogeneous gauge-invariant with respect to `diagGaugeAction Q`,
`gaugeFieldAction Q`, and `Z = id` (`main.tex:423-428`). -/
theorem runningRA_isInhomogGaugeInvariantWith_id (Q : Type u) :
    IsInhomogGaugeInvariantWith (diagGaugeAction Q) (gaugeFieldAction Q)
      (runningRA Q) (CellularAutomaton.id (Equiv.Perm Q)) := by
  rw [isInhomogGaugeInvariantWith_iff]
  refine (runningRA_inhomog_iff (CellularAutomaton.id (Equiv.Perm Q))
    (gaugeFieldAction Q).act).mpr ?_
  intro g A x
  constructor
  · simp [sub_add_cancel]
  · simp

/-- Existential inhomogeneous gauge-invariance of `R_A`. -/
theorem runningRA_isInhomogGaugeInvariant (Q : Type u) :
    IsInhomogGaugeInvariant (diagGaugeAction Q) (gaugeFieldAction Q) (runningRA Q) := by
  rw [isInhomogGaugeInvariant_iff]
  exact ⟨CellularAutomaton.id (Equiv.Perm Q), runningRA_isInhomogGaugeInvariantWith_id Q⟩

/-- Uniqueness of the gauge-field transformation for `Z = id`: any transformation `gaugeA`
making `R_A` inhomogeneous gauge-invariant with `Z = id` coincides with `gaugeFieldAction Q`. -/
theorem runningRA_gaugeA_unique_of_id {Q : Type u}
    (gaugeA : (ℤ → Equiv.Perm Q) → (ℤ → Equiv.Perm Q) → (ℤ → Equiv.Perm Q))
    (h : ∀ (g A : ℤ → Equiv.Perm Q) (ψ : ℤ → Q × Q),
      (diagGaugeAction Q).act (CellularAutomaton.id (Equiv.Perm Q) g)
        ((runningRA Q).toFun A ψ) =
      (runningRA Q).toFun (gaugeA g A) ((diagGaugeAction Q).act g ψ)) :
    gaugeA = (gaugeFieldAction Q).act := by
  have hsys := (runningRA_inhomog_iff (CellularAutomaton.id (Equiv.Perm Q)) gaugeA).mp h
  funext g A x
  simpa using (hsys g A x).2

/-! ### Step 4: Gauge-Field Dynamics `S_ψ = I` and Complete Theory `T` -/

/-- Minimal gauge-field dynamics `S_ψ = I` (`main.tex:452-456`): the gauge field remains
constant across time steps. -/
def gaugeIdentity (Q : Type u) : InhomogeneousTheory (Equiv.Perm Q) (Q × Q) :=
  InhomogeneousTheory.ofLocalRule ({0} : Finset ℤ) ∅ fun locA _ ↦ locA ⟨0, by simp⟩

/-- Explicit evaluation of `gaugeIdentity`. -/
@[simp]
theorem gaugeIdentity_apply {Q : Type u} (ψ : ℤ → Q × Q) (A : ℤ → Equiv.Perm Q) (x : ℤ) :
    (gaugeIdentity Q).toFun ψ A x = A x := by
  simp [gaugeIdentity]

/-- `S_ψ = I` is inhomogeneous gauge-invariant with respect to `Z = id` (`main.tex:453-456`). -/
theorem gaugeIdentity_isInhomogGaugeInvariantWith_id (Q : Type u) :
    IsInhomogGaugeInvariantWith (gaugeFieldAction Q) (diagGaugeAction Q)
      (gaugeIdentity Q) (CellularAutomaton.id (Equiv.Perm Q)) := by
  rw [isInhomogGaugeInvariantWith_iff]
  intro g ψ A
  funext x
  simp

/-- The synchronous coupled gauge action of `ℤ → Equiv.Perm Q` on `(Q × Q) × Equiv.Perm Q`. -/
abbrev coupledGaugeAction (Q : Type u) :
    GaugeAction (Equiv.Perm Q) ((Q × Q) × Equiv.Perm Q) :=
  (diagGaugeAction Q).prod (gaugeFieldAction Q)

/-- The complete non-abelian gauge-invariant cellular automaton `T` (`main.tex:457-462`,
`fig:2full`), obtained by combining `R_A` and `S_ψ = I`. -/
def completeT (Q : Type u) : CellularAutomaton ((Q × Q) × Equiv.Perm Q) :=
  (runningRA Q).combine (gaugeIdentity Q)

/-- Explicit evolution rule for `completeT` (`main.tex:459-460`). -/
@[simp]
theorem completeT_apply {Q : Type u} (p : ℤ → (Q × Q) × Equiv.Perm Q) (x : ℤ) :
    completeT Q p x =
      (((p x).2⁻¹ (p (x + 1)).1.1, (p (x - 1)).2 (p (x - 1)).1.2), (p x).2) := by
  simp [completeT]

/-- **Main result of Section 3 (`main.tex:437-462`)**: the complete theory `T` is
gauge-invariant with respect to the synchronous coupled action and `Z = id`. -/
theorem completeT_isGaugeInvariantWith_id (Q : Type u) :
    IsGaugeInvariantWith (coupledGaugeAction Q) (completeT Q)
      (CellularAutomaton.id (Equiv.Perm Q)) :=
  combine_isGaugeInvariantWith
    (runningRA_isInhomogGaugeInvariantWith_id Q)
    (gaugeIdentity_isInhomogGaugeInvariantWith_id Q)

/-- Existential gauge-invariance of the complete theory `T` (`main.tex:457`). -/
theorem completeT_isGaugeInvariant (Q : Type u) :
    IsGaugeInvariant (coupledGaugeAction Q) (completeT Q) := by
  rw [isGaugeInvariant_iff]
  exact ⟨CellularAutomaton.id (Equiv.Perm Q), completeT_isGaugeInvariantWith_id Q⟩

/-- Inverse cellular automaton of `completeT`. -/
def completeTInv (Q : Type u) : CellularAutomaton ((Q × Q) × Equiv.Perm Q) :=
  CellularAutomaton.ofLocalRule ({-1, 0, 1} : Finset ℤ) fun loc ↦
    (((loc ⟨-1, by simp⟩).2 (loc ⟨-1, by simp⟩).1.1,
      (loc ⟨0, by simp⟩).2⁻¹ (loc ⟨1, by simp⟩).1.2),
     (loc ⟨0, by simp⟩).2)

/-- Explicit evolution rule for `completeTInv`. -/
@[simp]
theorem completeTInv_apply {Q : Type u} (p : ℤ → (Q × Q) × Equiv.Perm Q) (x : ℤ) :
    completeTInv Q p x =
      (((p (x - 1)).2 (p (x - 1)).1.1, (p x).2⁻¹ (p (x + 1)).1.2), (p x).2) := by
  simp [completeTInv, sub_eq_add_neg]

/-- The complete gauge-invariant theory `completeT` is reversible. -/
theorem completeT_isReversible (Q : Type u) : (completeT Q).IsReversible := by
  rw [CellularAutomaton.isReversible_iff]
  refine ⟨completeTInv Q, ?_, ?_⟩ <;>
  · apply CellularAutomaton.ext
    intro p
    funext x
    simp

/-! ### Figure 5: Richer Phenomenology of `completeT` vs. `runningR` -/

/-- Initial coupled configuration for Figure 5 (`fig:2fullexample`, `main.tex:509-597`) over
`Fin 3` (`0` = white, `1` = black, `2` = gray): gray right-mover at `x₀ - 1`, black left-mover
at `x₀ + 1`, and gauge field `swap 0 1` at link `x₀ + 1/2` (index `x₀`), `1` elsewhere. -/
def fig5Init (x₀ : ℤ) : ℤ → (Fin 3 × Fin 3) × Equiv.Perm (Fin 3) := fun y ↦
  let ψ : Fin 3 × Fin 3 :=
    if y = x₀ - 1 then (0, 2)
    else if y = x₀ + 1 then (1, 0)
    else (0, 0)
  let A : Equiv.Perm (Fin 3) :=
    if y = x₀ then Equiv.swap 0 1 else 1
  (ψ, A)

/-- Verification of Figure 5 (`fig:2fullexample`, `main.tex:509-597`): at `t + 1` the black
left-mover crossing `x₀ + 1/2` is toggled to white (`0`) while the gray right-mover is
untouched, and at `t + 2` the gray right-mover passes through `x₀ + 1/2` unchanged; moreover,
no black left-mover remains anywhere at `t + 1` (contrasting with `runningR_exists_left_iff`). -/
theorem fig5_dynamics (x₀ : ℤ) :
    (completeT (Fin 3) (fig5Init x₀) x₀).1 = (0, 2) ∧
    (((completeT (Fin 3))^[2] (fig5Init x₀) (x₀ + 1)).1) = (0, 2) ∧
    (∃ y : ℤ, (fig5Init x₀ y).1.1 = 1) ∧
    (∀ y : ℤ, (completeT (Fin 3) (fig5Init x₀) y).1.1 ≠ 1) := by
  refine ⟨?_, ?_, ⟨x₀ + 1, ?_⟩, ?_⟩
  · simp only [completeT_apply, fig5Init, ↓reduceIte]
    split_ifs <;> try omega
    decide
  · simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, completeT_apply,
      fig5Init]
    split_ifs <;> try omega
    decide
  · simp only [fig5Init]
    split_ifs <;> try omega
    rfl
  · intro y
    simp only [completeT_apply, fig5Init]
    split_ifs <;> try omega
    all_goals decide

end Papers.arxiv_1908_01229

end
