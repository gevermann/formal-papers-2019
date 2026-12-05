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

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_1908_01229.RunningExample

import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.TFAE

/-!
# Equivalence of Theories, Counterexamples, and Invariant Sets (Section 4)

This module formalizes Section 4 of Pablo Arrighi, Giuseppe Di Molfetta, and Nathanaël Eon,
*"Non-Abelian Gauge-Invariant Cellular Automata"* (`arXiv:1908.01229`, `main.tex:602-740`):

- **Proposition (Characterization of equivalence of theories)** (`main.tex:615-633`):
  - **Counterexample to the literal statement** (`proposition_literal_counterexample`):
    the literal statement in `main.tex:615-623` assumes gauge-invariance and reversibility of
    `Z` only for `T` (omitting gauge-invariance of `T'`, although the proof at `main.tex:629,
    631` uses `Z(ḡ) ∘ T' = T' ∘ ḡ`). We construct a reversible counterexample directly on the
    paper's own state space `Fin 3 × Fin 3` and non-abelian gauge group `Equiv.Perm (Fin 3)`
    where `T` is reversible and gauge-invariant with reversible `Z = id`, `T'` is reversible,
    `Simulates α T T'` holds, and **both** items (1) and (2) fail.
  - **Sharpness of reversibility/surjectivity of `Z'`**
    (`proposition_reversibility_counterexample`): even when `TheoryEquiv α T T'` holds and both
    `T` (with reversible `Z = id`) and `T'` (with non-surjective `Z' = const 1`) are
    gauge-invariant, item (1) still fails.
  - **Repaired characterization** (`simulates_tfae_of_gaugeInvariant`,
    `simulates_tfae_of_isReversible`, `theoryEquiv_iff_of_gaugeInvariant`): when `Γ` is a group
    and `T'` is gauge-invariant with respect to `α` and a surjective (in particular, reversible)
    `Z'`, simulation is equivalent to both items (1) and (2); when both `T` and `T'` are
    gauge-invariant with reversible `Z, Z'`, full equivalence `T ≡ T'` is characterized
    symmetrically.
  - **Non-degenerate joint-hypothesis witness** (`simulates_tfae_nonvacuous_witness`):
    instantiates the repaired characterization on the non-abelian theory `completeT (Fin 3)`
    paired with a distinct gauge-equivalent reversible theory `completeTTwisted` whose
    gauge-evolution automaton `Z'` is a non-identity reversible conjugation CA.
- **Invariant sets and quotient / canonical-representative theories** (`main.tex:648-654`):
  preservation of invariant sets under gauge-invariant theories, group-orbit characterization
  (`∃ γ, ψ' = γ • ψ ↔ I_ψ = I_{ψ'}` locally and globally), construction of the quotient
  cellular automaton `quotientCA` on `MulAction.orbitRel.Quotient Γ S`, and equivalence
  `TheoryEquiv` between `T` and its canonical-representative theory `repCA T rep`.
- **Non-factorizability of joint invariant sets (Figure 6)** (`fig:invariants`,
  `main.tex:651-740`): exact verification on `Q = Fin 2` that two initial coupled states
  sharing both their `ψ`-invariant sets and their `A`-invariant sets evolve after one step of
  `completeT (Fin 2)` to states with distinct `ψ`-invariant sets, showing that the joint
  invariant set `I_{(ψ, A)}` is strictly contained in `I_ψ × I_A`, whereas synchronous gauge
  transformation preserves the joint invariant set.
-/

public section

namespace Papers.arxiv_1908_01229

universe u v

/-! ### Repaired Proposition: Characterization of Equivalence of Theories -/

/-- **Repaired Proposition (Characterization of simulation / equivalence)** (`main.tex:615-633`):
when `Γ` is a group and `T'` is gauge-invariant with respect to `α` and a surjective cellular
automaton `Z'` (in particular, any reversible `Z'`), the three simulation formulations are
equivalent:
0. `Simulates α T T'`: `∀ c, ∃ g g', α.act g' (T c) = T' (α.act g c)`;
1. `∀ c, ∃ g, T c = T' (α.act g c)`;
2. `∀ c g, ∃ g', α.act g' (T c) = T' (α.act g c)`.

Note: the compiled proof at `main.tex:629, 631` uses gauge-invariance of `T'` with respect to a
reversible `Z'`; see `proposition_literal_counterexample` for why gauge-invariance of `T` alone
does not suffice. -/
theorem simulates_tfae_of_gaugeInvariant {Γ : Type u} {S : Type v} [Group Γ]
    {α : GaugeAction Γ S} {T T' : CellularAutomaton S} {Z' : CellularAutomaton Γ}
    (hT' : IsGaugeInvariantWith α T' Z') (hZ' : Function.Surjective Z') :
    List.TFAE
      [ Simulates α T T',
        ∀ c : ℤ → S, ∃ g : ℤ → Γ, T c = T' (α.act g c),
        ∀ (c : ℤ → S) (g : ℤ → Γ), ∃ g' : ℤ → Γ, α.act g' (T c) = T' (α.act g c) ] := by
  rw [isGaugeInvariantWith_iff] at hT'
  tfae_have 3 → 1 := by
    intro h3
    rw [simulates_iff]
    intro c
    rcases h3 c 1 with ⟨g', hg'⟩
    exact ⟨1, g', hg'⟩
  tfae_have 1 → 2 := by
    intro h1 c
    rw [simulates_iff] at h1
    rcases h1 c with ⟨g, g', h⟩
    rcases hZ' g'⁻¹ with ⟨hinv, hhinv⟩
    refine ⟨hinv * g, ?_⟩
    have hstep : T c = α.act g'⁻¹ (T' (α.act g c)) := by
      rw [← h, GaugeAction.inv_act_act]
    rw [hstep, ← hhinv, hT' hinv (α.act g c), ← α.mul_act]
  tfae_have 2 → 3 := by
    intro h2 c g₁
    rcases h2 c with ⟨g, hg⟩
    let g₃ : ℤ → Γ := g * g₁⁻¹
    have hdecomp : g = g₃ * g₁ := by
      simp [g₃, mul_assoc]
    have hstep : T c = α.act (Z' g₃) (T' (α.act g₁ c)) := by
      rw [hg, hdecomp, α.mul_act, ← hT' g₃ (α.act g₁ c)]
    refine ⟨(Z' g₃)⁻¹, ?_⟩
    rw [hstep, GaugeAction.inv_act_act]
  tfae_finish

/-- Specialization of `simulates_tfae_of_gaugeInvariant` to reversible `Z'`
(`main.tex:616`). -/
theorem simulates_tfae_of_isReversible {Γ : Type u} {S : Type v} [Group Γ]
    {α : GaugeAction Γ S} {T T' : CellularAutomaton S} {Z' : CellularAutomaton Γ}
    (hT' : IsGaugeInvariantWith α T' Z') (hZ' : Z'.IsReversible) :
    List.TFAE
      [ Simulates α T T',
        ∀ c : ℤ → S, ∃ g : ℤ → Γ, T c = T' (α.act g c),
        ∀ (c : ℤ → S) (g : ℤ → Γ), ∃ g' : ℤ → Γ, α.act g' (T c) = T' (α.act g c) ] :=
  simulates_tfae_of_gaugeInvariant hT' hZ'.surjective

/-- Equivalence between `Simulates α T T'` and item (1) of the Proposition (`main.tex:620`)
under gauge-invariance of `T'` with reversible `Z'`. -/
theorem simulates_iff_exists_right {Γ : Type u} {S : Type v} [Group Γ]
    {α : GaugeAction Γ S} {T T' : CellularAutomaton S} {Z' : CellularAutomaton Γ}
    (hT' : IsGaugeInvariantWith α T' Z') (hZ' : Z'.IsReversible) :
    Simulates α T T' ↔ ∀ c : ℤ → S, ∃ g : ℤ → Γ, T c = T' (α.act g c) :=
  (simulates_tfae_of_isReversible hT' hZ').out 1 2

/-- Equivalence between `Simulates α T T'` and item (2) of the Proposition (`main.tex:621`)
under gauge-invariance of `T'` with reversible `Z'`. -/
theorem simulates_iff_forall_exists {Γ : Type u} {S : Type v} [Group Γ]
    {α : GaugeAction Γ S} {T T' : CellularAutomaton S} {Z' : CellularAutomaton Γ}
    (hT' : IsGaugeInvariantWith α T' Z') (hZ' : Z'.IsReversible) :
    Simulates α T T' ↔
      ∀ (c : ℤ → S) (g : ℤ → Γ), ∃ g' : ℤ → Γ, α.act g' (T c) = T' (α.act g c) :=
  (simulates_tfae_of_isReversible hT' hZ').out 1 3

/-- Symmetric two-sided characterization of `TheoryEquiv α T T'` (`T ≡ T'`) when both `T` and
`T'` are gauge-invariant with respect to reversible `Z` and `Z'`. -/
theorem theoryEquiv_iff_of_gaugeInvariant {Γ : Type u} {S : Type v} [Group Γ]
    {α : GaugeAction Γ S} {T T' : CellularAutomaton S} {Z Z' : CellularAutomaton Γ}
    (hT : IsGaugeInvariantWith α T Z) (hZ : Z.IsReversible)
    (hT' : IsGaugeInvariantWith α T' Z') (hZ' : Z'.IsReversible) :
    TheoryEquiv α T T' ↔
      (∀ c : ℤ → S, ∃ g : ℤ → Γ, T c = T' (α.act g c)) ∧
      (∀ c : ℤ → S, ∃ g : ℤ → Γ, T' c = T (α.act g c)) := by
  rw [theoryEquiv_iff, simulates_iff_exists_right hT' hZ', simulates_iff_exists_right hT hZ]

/-! ### Counterexamples to the Literal Statement of the Proposition (`main.tex:615-623`) -/

/-- Local involution swapping `(1, 1)` and `(1, 2)` in `Fin 3 × Fin 3` while fixing all other
seven pairs. -/
private def swapPair : Equiv.Perm (Fin 3 × Fin 3) :=
  Equiv.swap ((1 : Fin 3), (1 : Fin 3)) ((1 : Fin 3), (2 : Fin 3))

private theorem exists_perm_fix_swapPair (p : Fin 3 × Fin 3) :
    ∃ σ : Equiv.Perm (Fin 3), swapPair (σ p.1, σ p.2) = (σ p.1, σ p.2) := by
  revert p
  decide

private theorem swapPair_diag_ne (a : Fin 3) : swapPair (a, a) ≠ ((1 : Fin 3), (1 : Fin 3)) := by
  revert a
  decide

/-- **Counterexample to the literal Proposition (`main.tex:615-623`)**:
directly on the paper's state space `Σ = Fin 3 × Fin 3` and non-abelian gauge group
`Γ = Equiv.Perm (Fin 3)` acting via `diagGaugeAction (Fin 3)`, there exist reversible cellular
automata `T` and `T'` and a reversible `Z` such that:
- `T` is gauge-invariant with respect to `Z`,
- `Simulates (diagGaugeAction (Fin 3)) T T'` holds,
- yet **both** item (1) (`∀ c, ∃ g, T c = T' (ḡ(c))`) and item (2)
  (`∀ c g, ∃ g', ḡ'(T(c)) = T'(ḡ(c))`) are **false**. -/
theorem proposition_literal_counterexample :
    ∃ (T T' : CellularAutomaton (Fin 3 × Fin 3)) (Z : CellularAutomaton (Equiv.Perm (Fin 3))),
      T.IsReversible ∧
      T'.IsReversible ∧
      Z.IsReversible ∧
      IsGaugeInvariantWith (diagGaugeAction (Fin 3)) T Z ∧
      Simulates (diagGaugeAction (Fin 3)) T T' ∧
      ¬ (∀ c : ℤ → Fin 3 × Fin 3, ∃ g : ℤ → Equiv.Perm (Fin 3),
          T c = T' ((diagGaugeAction (Fin 3)).act g c)) ∧
      ¬ (∀ (c : ℤ → Fin 3 × Fin 3) (g : ℤ → Equiv.Perm (Fin 3)),
          ∃ g' : ℤ → Equiv.Perm (Fin 3),
            (diagGaugeAction (Fin 3)).act g' (T c) =
              T' ((diagGaugeAction (Fin 3)).act g c)) := by
  classical
  let T : CellularAutomaton (Fin 3 × Fin 3) := CellularAutomaton.id _
  let T' : CellularAutomaton (Fin 3 × Fin 3) := CellularAutomaton.map swapPair
  let Z : CellularAutomaton (Equiv.Perm (Fin 3)) := CellularAutomaton.id _
  refine ⟨T, T', Z, CellularAutomaton.isReversible_id,
    CellularAutomaton.isReversible_map_of_involutive (fun p ↦ Equiv.swap_apply_self _ _ p),
    CellularAutomaton.isReversible_id, ?_, ?_, ?_, ?_⟩
  · rw [isGaugeInvariantWith_iff]
    intro g c
    simp [T, Z]
  · rw [simulates_iff]
    intro c
    let g : ℤ → Equiv.Perm (Fin 3) := fun x ↦ (exists_perm_fix_swapPair (c x)).choose
    refine ⟨g, g, ?_⟩
    funext x
    have hfix := (exists_perm_fix_swapPair (c x)).choose_spec
    simpa [T, T', diagGaugeAction_act, g] using hfix.symm
  · intro h1
    rcases h1 (fun _ ↦ ((1 : Fin 3), (1 : Fin 3))) with ⟨g, hg⟩
    have hx := congrFun hg 0
    simp only [T, T', CellularAutomaton.id_apply, CellularAutomaton.map_apply,
      diagGaugeAction_act] at hx
    exact swapPair_diag_ne (g 0 1) hx.symm
  · intro h2
    rcases h2 (fun _ ↦ ((1 : Fin 3), (1 : Fin 3))) 1 with ⟨g', hg'⟩
    have hx := congrFun hg' 0
    simp only [T, T', CellularAutomaton.id_apply, CellularAutomaton.map_apply,
      diagGaugeAction_act, Pi.one_apply, Equiv.Perm.coe_one, id_eq] at hx
    have hswap : swapPair ((1 : Fin 3), (1 : Fin 3)) = ((1 : Fin 3), (2 : Fin 3)) := by decide
    rw [hswap] at hx
    have h1 : g' 0 1 = 1 := congrArg Prod.fst hx
    have h2' : g' 0 1 = 2 := congrArg Prod.snd hx
    have h12 : (1 : Fin 3) = (2 : Fin 3) := h1.symm.trans h2'
    revert h12
    decide

/-- Canonical orbit-representative projection on `Fin 3 × Fin 3` under `diagGaugeAction (Fin 3)`. -/
private def orbitProj : Fin 3 × Fin 3 → Fin 3 × Fin 3 :=
  fun p ↦ if p.1 = p.2 then (0, 0) else (0, 1)

private theorem exists_perm_to_orbitProj (p : Fin 3 × Fin 3) :
    ∃ σ : Equiv.Perm (Fin 3), (σ p.1, σ p.2) = orbitProj p := by
  revert p
  decide

/-- **Sharpness counterexample for reversibility of `Z'`**: even when `T ≡ T'` and *both* `T`
(with reversible `Z = id`) and `T'` (with non-surjective `Z' = const 1`) are gauge-invariant
under the non-abelian action `diagGaugeAction (Fin 3)`, item (1) of the Proposition fails. -/
theorem proposition_reversibility_counterexample :
    ∃ (T T' : CellularAutomaton (Fin 3 × Fin 3))
      (Z Z' : CellularAutomaton (Equiv.Perm (Fin 3))),
      Z.IsReversible ∧
      ¬ Function.Surjective Z' ∧
      IsGaugeInvariantWith (diagGaugeAction (Fin 3)) T Z ∧
      IsGaugeInvariantWith (diagGaugeAction (Fin 3)) T' Z' ∧
      TheoryEquiv (diagGaugeAction (Fin 3)) T T' ∧
      ¬ (∀ c : ℤ → Fin 3 × Fin 3, ∃ g : ℤ → Equiv.Perm (Fin 3),
          T c = T' ((diagGaugeAction (Fin 3)).act g c)) := by
  classical
  let T : CellularAutomaton (Fin 3 × Fin 3) := CellularAutomaton.id _
  let T' : CellularAutomaton (Fin 3 × Fin 3) := CellularAutomaton.map orbitProj
  let Z : CellularAutomaton (Equiv.Perm (Fin 3)) := CellularAutomaton.id _
  let Z' : CellularAutomaton (Equiv.Perm (Fin 3)) := CellularAutomaton.const 1
  refine ⟨T, T', Z, Z', CellularAutomaton.isReversible_id, ?_, ?_, ?_, ?_, ?_⟩
  · intro hsurj
    rcases hsurj (fun _ ↦ Equiv.swap 0 1) with ⟨g, hg⟩
    have h0 := congrFun hg 0
    simp only [Z', CellularAutomaton.const_apply] at h0
    have hval := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) h0
    revert hval
    decide
  · rw [isGaugeInvariantWith_iff]
    intro g c
    simp [T, Z]
  · rw [isGaugeInvariantWith_iff]
    intro g c
    funext x
    simp only [T', Z', diagGaugeAction_act, CellularAutomaton.const_apply,
      CellularAutomaton.map_apply, Equiv.Perm.coe_one, id_eq, orbitProj]
    by_cases h : (c x).1 = (c x).2
    · simp [h]
    · have hne : g x (c x).1 ≠ g x (c x).2 := fun heq ↦ h ((g x).injective heq)
      simp [h, hne]
  · rw [theoryEquiv_iff]
    constructor
    · rw [simulates_iff]
      intro c
      let g' : ℤ → Equiv.Perm (Fin 3) := fun x ↦ (exists_perm_to_orbitProj (c x)).choose
      refine ⟨1, g', ?_⟩
      funext x
      have hspec := (exists_perm_to_orbitProj (c x)).choose_spec
      simpa [T, T', diagGaugeAction_act, g'] using hspec
    · rw [simulates_iff]
      intro c
      let g : ℤ → Equiv.Perm (Fin 3) := fun x ↦ (exists_perm_to_orbitProj (c x)).choose
      refine ⟨g, 1, ?_⟩
      funext x
      have hspec := (exists_perm_to_orbitProj (c x)).choose_spec
      simpa [T, T', diagGaugeAction_act, g] using hspec.symm
  · intro h1
    rcases h1 (fun _ ↦ ((1 : Fin 3), (1 : Fin 3))) with ⟨g, hg⟩
    have h0 := congrFun hg 0
    simp only [T, T', CellularAutomaton.id_apply, CellularAutomaton.map_apply,
      diagGaugeAction_act, orbitProj, ↓reduceIte] at h0
    have hfst := congrArg Prod.fst h0
    revert hfst
    decide

/-! ### Non-Degenerate Joint-Hypothesis Witness on the Non-Abelian Running Example -/

/-- A distinct gauge-equivalent variant of `completeT (Fin 3)` obtained by post-composing with
the uniform gauge transformation `σ₀ = Equiv.swap 0 1`. -/
def completeTTwisted : CellularAutomaton ((Fin 3 × Fin 3) × Equiv.Perm (Fin 3)) :=
  let σ₀ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  (CellularAutomaton.map fun p ↦ ((σ₀ p.1.1, σ₀ p.1.2), σ₀ * p.2 * σ₀⁻¹)).comp
    (completeT (Fin 3))

/-- Pointwise conjugation by `Equiv.swap 0 1` on `Equiv.Perm (Fin 3)` (a non-identity reversible
gauge-evolution cellular automaton `Z'`). -/
def conjSwap01CA : CellularAutomaton (Equiv.Perm (Fin 3)) :=
  let σ₀ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  CellularAutomaton.map fun τ ↦ σ₀ * τ * σ₀⁻¹

/-- **Non-degenerate intended-domain witness** for `simulates_tfae_of_isReversible` and
`theoryEquiv_iff_of_gaugeInvariant`: `completeT (Fin 3)` and `completeTTwisted` are distinct
reversible non-abelian gauge-invariant theories with reversible gauge-evolution automata
`Z = id` and `Z' = conjSwap01CA ≠ id` satisfying `TheoryEquiv` and all three TFAE conditions. -/
theorem simulates_tfae_nonvacuous_witness :
    completeT (Fin 3) ≠ completeTTwisted ∧
    conjSwap01CA ≠ CellularAutomaton.id (Equiv.Perm (Fin 3)) ∧
    conjSwap01CA.IsReversible ∧
    IsGaugeInvariantWith (coupledGaugeAction (Fin 3)) (completeT (Fin 3))
      (CellularAutomaton.id (Equiv.Perm (Fin 3))) ∧
    IsGaugeInvariantWith (coupledGaugeAction (Fin 3)) completeTTwisted conjSwap01CA ∧
    TheoryEquiv (coupledGaugeAction (Fin 3)) (completeT (Fin 3)) completeTTwisted := by
  have hsq : (Equiv.swap (0 : Fin 3) 1) * (Equiv.swap 0 1) = 1 := by decide
  have hinv : (Equiv.swap (0 : Fin 3) 1)⁻¹ = Equiv.swap 0 1 := by decide
  have hZ'_rev : conjSwap01CA.IsReversible := by
    refine CellularAutomaton.isReversible_map_of_involutive fun τ ↦ ?_
    simp [hinv, ← mul_assoc, hsq]
  have hT'_inv : IsGaugeInvariantWith (coupledGaugeAction (Fin 3))
      completeTTwisted conjSwap01CA := by
    rw [isGaugeInvariantWith_iff]
    intro g p
    have hcomp := (isGaugeInvariantWith_iff.mp (completeT_isGaugeInvariantWith_id (Fin 3))) g p
    funext x
    have hx := congrFun hcomp x
    simp only [completeTTwisted, conjSwap01CA, CellularAutomaton.comp_apply,
      CellularAutomaton.map_apply, GaugeAction.prod_act, diagGaugeAction_act,
      gaugeFieldAction_act, CellularAutomaton.id_apply] at hx ⊢
    have h1 := congrArg (fun q ↦ q.1.1) hx
    have h2 := congrArg (fun q ↦ q.1.2) hx
    have h3 := congrArg Prod.snd hx
    simp only [← h1, ← h2, ← h3, Equiv.Perm.mul_apply, mul_inv_rev]
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp
    · simp
    · simp [mul_assoc]
  refine ⟨?_, ?_, hZ'_rev, completeT_isGaugeInvariantWith_id (Fin 3), hT'_inv, ?_⟩
  · intro heq
    have h0 := congrFun (congrArg (fun S ↦ S (fun _ ↦ ((0, 0), 1))) heq) 0
    simp only [completeT_apply, completeTTwisted, CellularAutomaton.comp_apply,
      CellularAutomaton.map_apply, Equiv.Perm.coe_one, id_eq, inv_one] at h0
    have hfst := congrArg (fun q ↦ q.1.1) h0
    revert hfst
    decide
  · intro heq
    have h0 := congrFun (congrArg (fun S ↦ S (fun _ ↦ Equiv.swap 1 2)) heq) 0
    simp only [conjSwap01CA, CellularAutomaton.map_apply, CellularAutomaton.id_apply] at h0
    have hv := congrArg (fun τ : Equiv.Perm (Fin 3) ↦ τ 0) h0
    revert hv
    decide
  · rw [theoryEquiv_iff_of_gaugeInvariant
      (completeT_isGaugeInvariantWith_id (Fin 3)) CellularAutomaton.isReversible_id
      hT'_inv hZ'_rev]
    constructor
    · intro c
      refine ⟨fun _ ↦ Equiv.swap 0 1, ?_⟩
      have hcomp := (isGaugeInvariantWith_iff.mp (completeT_isGaugeInvariantWith_id (Fin 3)))
        (fun _ ↦ Equiv.swap 0 1) c
      funext x
      have hx := congrFun hcomp x
      simp only [completeTTwisted, CellularAutomaton.comp_apply, CellularAutomaton.map_apply,
        GaugeAction.prod_act, diagGaugeAction_act, gaugeFieldAction_act,
        CellularAutomaton.id_apply] at hx ⊢
      rw [← hx]
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · simp
      · simp
      · simp [hinv, ← mul_assoc, hsq]
    · intro c
      refine ⟨fun _ ↦ Equiv.swap 0 1, ?_⟩
      have hcomp := (isGaugeInvariantWith_iff.mp (completeT_isGaugeInvariantWith_id (Fin 3)))
        (fun _ ↦ Equiv.swap 0 1) c
      funext x
      have hx := congrFun hcomp x
      simp only [completeTTwisted, CellularAutomaton.comp_apply, CellularAutomaton.map_apply,
        GaugeAction.prod_act, diagGaugeAction_act, gaugeFieldAction_act,
        CellularAutomaton.id_apply] at hx ⊢
      exact hx

/-! ### Invariant Sets, Quotient Cellular Automaton, and Representative Theories -/

/-- A gauge-invariant theory maps gauge-equivalent configurations to gauge-equivalent
configurations (`main.tex:648`). -/
theorem isGaugeInvariant_maps_invariantSet {Γ : Type u} {S : Type v} [Monoid Γ]
    {α : GaugeAction Γ S} {T : CellularAutomaton S} (hT : IsGaugeInvariant α T)
    {c c' : ℤ → S} (hc : c' ∈ invariantSet α c) :
    T c' ∈ invariantSet α (T c) := by
  rw [isGaugeInvariant_iff] at hT
  rcases hT with ⟨Z, hZ⟩
  rw [isGaugeInvariantWith_iff] at hZ
  rw [mem_invariantSet_iff] at hc ⊢
  rcases hc with ⟨g, rfl⟩
  exact ⟨Z g, hZ g c⟩

/-- Local orbit characterization (`main.tex:649`): when `Γ` is a group, two internal states
`ψ, ψ' ∈ S` are related by `γ ∈ Γ` iff their local invariant sets coincide. -/
theorem exists_smul_eq_iff_localInvariantSet_eq {Γ : Type u} {S : Type v}
    [Group Γ] [MulAction Γ S] (ψ ψ' : S) :
    (∃ γ : Γ, ψ' = γ • ψ) ↔ localInvariantSet Γ ψ = localInvariantSet Γ ψ' := by
  constructor
  · rintro ⟨γ, rfl⟩
    exact (MulAction.orbit_smul γ ψ).symm
  · intro h
    have hmem : ψ' ∈ MulAction.orbit Γ ψ := by
      change ψ' ∈ localInvariantSet Γ ψ
      rw [h]
      exact MulAction.mem_orbit_self ψ'
    rcases MulAction.mem_orbit_iff.mp hmem with ⟨γ, hγ⟩
    exact ⟨γ, hγ.symm⟩

/-- Global orbit characterization (`main.tex:649`): when `Γ` is a group, two configurations
`c, c' : ℤ → S` are related by `ḡ ∈ Γ̄` iff their global invariant sets coincide. -/
theorem exists_act_eq_iff_invariantSet_eq {Γ : Type u} {S : Type v} [Group Γ]
    (α : GaugeAction Γ S) (c c' : ℤ → S) :
    (∃ g : ℤ → Γ, c' = α.act g c) ↔ invariantSet α c = invariantSet α c' := by
  constructor
  · rintro ⟨g, rfl⟩
    ext d
    simp only [mem_invariantSet_iff]
    constructor
    · rintro ⟨h, rfl⟩
      refine ⟨h * g⁻¹, ?_⟩
      rw [α.mul_act, GaugeAction.inv_act_act]
    · rintro ⟨h, rfl⟩
      exact ⟨h * g, α.mul_act h g c⟩
  · intro h
    have hmem : c' ∈ invariantSet α c := by
      rw [h]
      exact self_mem_invariantSet α c'
    rcases (mem_invariantSet_iff.mp hmem) with ⟨g, hg⟩
    exact ⟨g, hg.symm⟩

/-- For a group gauge action, a gauge-invariant theory preserves equality of global invariant
sets (`main.tex:648`). -/
theorem isGaugeInvariant_invariantSet_eq {Γ : Type u} {S : Type v} [Group Γ]
    {α : GaugeAction Γ S} {T : CellularAutomaton S} (hT : IsGaugeInvariant α T)
    {c c' : ℤ → S} (hc : invariantSet α c = invariantSet α c') :
    invariantSet α (T c) = invariantSet α (T c') := by
  have hmem : c' ∈ invariantSet α c := by
    rw [hc]
    exact self_mem_invariantSet α c'
  have hTmem : T c' ∈ invariantSet α (T c) := isGaugeInvariant_maps_invariantSet hT hmem
  rcases mem_invariantSet_iff.mp hTmem with ⟨g, hg⟩
  exact (exists_act_eq_iff_invariantSet_eq α (T c) (T c')).mp ⟨g, hg.symm⟩

/-- The quotient cellular automaton induced by `T` on the space of local invariant sets
`MulAction.orbitRel.Quotient Γ S` (`main.tex:650`). -/
noncomputable def quotientCA {Γ : Type u} {S : Type v} [Group Γ] [MulAction Γ S]
    (T : CellularAutomaton S) :
    CellularAutomaton (MulAction.orbitRel.Quotient Γ S) where
  toFun q x := Quotient.mk (MulAction.orbitRel Γ S) (T (fun y ↦ Quotient.out (q y)) x)
  isLocal := by
    classical
    rcases T.isLocal with ⟨N, rule, hrule⟩
    refine ⟨N, fun loc ↦ Quotient.mk (MulAction.orbitRel Γ S)
      (rule (fun d ↦ Quotient.out (loc d))), fun q x ↦ ?_⟩
    rw [← CellularAutomaton.toFun_eq_coe, hrule]

/-- When `T` is gauge-invariant for the pointwise action `GaugeAction.pointwise Γ S`, the
quotient cellular automaton `quotientCA T` commutes with the canonical projection
`Quotient.mk (MulAction.orbitRel Γ S)` (`main.tex:650`). -/
theorem quotientCA_mk {Γ : Type u} {S : Type v} [Group Γ] [MulAction Γ S]
    {T : CellularAutomaton S} (hT : IsGaugeInvariant (GaugeAction.pointwise Γ S) T)
    (c : ℤ → S) (x : ℤ) :
    quotientCA (Γ := Γ) T (fun y ↦ Quotient.mk (MulAction.orbitRel Γ S) (c y)) x =
      Quotient.mk (MulAction.orbitRel Γ S) (T c x) := by
  classical
  rw [isGaugeInvariant_iff] at hT
  rcases hT with ⟨Z, hZ⟩
  rw [isGaugeInvariantWith_iff] at hZ
  have hex : ∀ y : ℤ,
      ∃ γ : Γ, γ • c y = Quotient.out (Quotient.mk (MulAction.orbitRel Γ S) (c y)) :=
    fun y ↦ by
      have hrel : (MulAction.orbitRel Γ S).r
          (Quotient.out (Quotient.mk (MulAction.orbitRel Γ S) (c y))) (c y) :=
        Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel Γ S) (c y)))
      exact MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hrel)
  let g : ℤ → Γ := fun y ↦ (hex y).choose
  have hlift : (fun y ↦ Quotient.out (Quotient.mk (MulAction.orbitRel Γ S) (c y))) =
      (GaugeAction.pointwise Γ S).act g c := by
    funext y
    simpa [GaugeAction.pointwise_act, g] using (hex y).choose_spec.symm
  change Quotient.mk (MulAction.orbitRel Γ S)
      (T (fun y ↦ Quotient.out (Quotient.mk (MulAction.orbitRel Γ S) (c y))) x) =
    Quotient.mk (MulAction.orbitRel Γ S) (T c x)
  rw [hlift, ← hZ g c, GaugeAction.pointwise_act]
  exact MulAction.orbitRel.Quotient.quotient_smul_eq

/-- Canonical representative cellular automaton `T'` on `S` induced by a representative selector
`rep : S → S` (`main.tex:650`, "the canonical representant elements of these"). -/
def repCA {S : Type v} (T : CellularAutomaton S) (rep : S → S) : CellularAutomaton S :=
  (CellularAutomaton.map rep).comp (T.comp (CellularAutomaton.map rep))

/-- Existence of a canonical orbit-representative selector `rep : S → S` for any group action. -/
theorem exists_canonicalRep (Γ : Type u) (S : Type v) [Group Γ] [MulAction Γ S] :
    ∃ rep : S → S,
      (∀ s : S, ∃ γ : Γ, rep s = γ • s) ∧ (∀ (γ : Γ) (s : S), rep (γ • s) = rep s) := by
  let rep : S → S := fun s ↦ Quotient.out (Quotient.mk (MulAction.orbitRel Γ S) s)
  refine ⟨rep, fun s ↦ ?_, fun γ s ↦ ?_⟩
  · have hrel : (MulAction.orbitRel Γ S).r (rep s) s :=
      Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel Γ S) s))
    rcases MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hrel) with ⟨γ, hγ⟩
    exact ⟨γ, hγ.symm⟩
  · have hq : (Quotient.mk (MulAction.orbitRel Γ S) (γ • s)) =
        Quotient.mk (MulAction.orbitRel Γ S) s :=
      MulAction.orbitRel.Quotient.quotient_smul_eq
    simp only [rep, hq]

/-- **Equivalence with the canonical-representative theory** (`main.tex:650`): if `T` is
gauge-invariant for the pointwise group action `GaugeAction.pointwise Γ S` and `rep : S → S`
selects one canonical representative per `Γ`-orbit, then `T ≡ repCA T rep`. -/
theorem theoryEquiv_repCA {Γ : Type u} {S : Type v} [Group Γ] [MulAction Γ S]
    {T : CellularAutomaton S} (hT : IsGaugeInvariant (GaugeAction.pointwise Γ S) T)
    {rep : S → S} (hrep_mem : ∀ s : S, ∃ γ : Γ, rep s = γ • s) :
    TheoryEquiv (GaugeAction.pointwise Γ S) T (repCA T rep) := by
  classical
  rw [isGaugeInvariant_iff] at hT
  rcases hT with ⟨Z, hZ⟩
  rw [isGaugeInvariantWith_iff] at hZ
  have hact : ∀ c : ℤ → S, ∃ g' : ℤ → Γ,
      (GaugeAction.pointwise Γ S).act g' (T c) = repCA T rep c := by
    intro c
    let g₁ : ℤ → Γ := fun x ↦ (hrep_mem (c x)).choose
    have hg₁ : CellularAutomaton.map rep c = (GaugeAction.pointwise Γ S).act g₁ c := by
      funext x
      simpa [GaugeAction.pointwise_act, g₁] using (hrep_mem (c x)).choose_spec
    let d : ℤ → S := T (CellularAutomaton.map rep c)
    let g₂ : ℤ → Γ := fun x ↦ (hrep_mem (d x)).choose
    have hg₂ : repCA T rep c = (GaugeAction.pointwise Γ S).act g₂ d := by
      funext x
      simpa [repCA, d, GaugeAction.pointwise_act, g₂] using (hrep_mem (d x)).choose_spec
    have hd : d = (GaugeAction.pointwise Γ S).act (Z g₁) (T c) := by
      dsimp only [d]
      rw [hg₁, hZ g₁ c]
    refine ⟨g₂ * Z g₁, ?_⟩
    rw [hg₂, hd, ← (GaugeAction.pointwise Γ S).mul_act]
  rw [theoryEquiv_iff]
  constructor
  · rw [simulates_iff]
    intro c
    rcases hact c with ⟨g', hg'⟩
    exact ⟨1, g', by simpa [(GaugeAction.pointwise Γ S).one_act] using hg'⟩
  · rw [simulates_iff]
    intro c
    rcases hact c with ⟨g', hg'⟩
    refine ⟨1, g'⁻¹, ?_⟩
    rw [← hg', GaugeAction.inv_act_act, (GaugeAction.pointwise Γ S).one_act]

/-! ### Figure 6: Non-Factorizability of Joint Invariant Sets (`fig:invariants`) -/

/-- Initial matter configuration in Figure 6 (`fig:invariants`, `main.tex:651-740`) over
`Q = Fin 2` (`0` = white, `1` = black): uniform white `(0, 0)` everywhere. -/
def fig6Psi : ℤ → Fin 2 × Fin 2 := fun _ ↦ (0, 0)

/-- Trivial gauge field `A^{(1)} ≡ 1` in the left subfigure of Figure 6 (`main.tex:715-726`). -/
def fig6A1 : ℤ → Equiv.Perm (Fin 2) := 1

/-- Local gauge transformation in Figure 6 (`main.tex:653`): identity everywhere except at `x₀`,
where `γ_{x₀} = swap 0 1`. -/
def fig6Gauge (x₀ : ℤ) : ℤ → Equiv.Perm (Fin 2) := fun y ↦
  if y = x₀ then Equiv.swap 0 1 else 1

/-- Gauge-transformed field `A^{(2)} = ḡ(A^{(1)})` in the right subfigure of Figure 6
(`main.tex:678-689`), having `swap 0 1` at `x₀ - 1/2` (index `x₀ - 1`) and `x₀ + 1/2`
(index `x₀`) and `1` elsewhere. -/
def fig6A2 (x₀ : ℤ) : ℤ → Equiv.Perm (Fin 2) :=
  (gaugeFieldAction (Fin 2)).act (fig6Gauge x₀) fig6A1

/-- Left subfigure initial state `(ψ, A^{(1)})` of Figure 6. -/
def fig6Init1 : ℤ → (Fin 2 × Fin 2) × Equiv.Perm (Fin 2) := fun y ↦ (fig6Psi y, fig6A1 y)

/-- Right subfigure initial state `(ψ, A^{(2)})` of Figure 6 (same `ψ`, gauge-transformed `A`). -/
def fig6Init2 (x₀ : ℤ) : ℤ → (Fin 2 × Fin 2) × Equiv.Perm (Fin 2) :=
  fun y ↦ (fig6Psi y, fig6A2 x₀ y)

/-- **Figure 6 (`fig:invariants`, `main.tex:651-740`)**:
1. Initially, `fig6Init1` and `fig6Init2 x₀` share both their `ψ`-invariant set and their
   `A`-invariant set.
2. After one time step of `completeT (Fin 2)`, cell `x₀ + 1` is `(0, 0)` on the left and
   `(0, 1)` on the right, so their post-step `ψ`-invariant sets are **distinct**.
3. Consequently, the joint invariant set `I_{(ψ, A^{(1)})}` is a **strict subset** of the
   Cartesian product of the separate invariant sets `I_ψ` and `I_{A^{(1)}}`.
4. By contrast, applying `fig6Gauge x₀` synchronously to `(ψ, A^{(1)})` preserves both the
   joint invariant set and the post-step `ψ`-invariant set. -/
theorem fig6_separate_vs_joint_invariants (x₀ : ℤ) :
    invariantSet (gaugeFieldAction (Fin 2)) fig6A1 =
      invariantSet (gaugeFieldAction (Fin 2)) (fig6A2 x₀) ∧
    (completeT (Fin 2) fig6Init1 (x₀ + 1)).1 = (0, 0) ∧
    (completeT (Fin 2) (fig6Init2 x₀) (x₀ + 1)).1 = (0, 1) ∧
    invariantSet (diagGaugeAction (Fin 2)) (fun y ↦ (completeT (Fin 2) fig6Init1 y).1) ≠
      invariantSet (diagGaugeAction (Fin 2)) (fun y ↦ (completeT (Fin 2) (fig6Init2 x₀) y).1) ∧
    invariantSet (coupledGaugeAction (Fin 2)) fig6Init1 ⊂
      { p : ℤ → (Fin 2 × Fin 2) × Equiv.Perm (Fin 2) |
        (fun y ↦ (p y).1) ∈ invariantSet (diagGaugeAction (Fin 2)) fig6Psi ∧
        (fun y ↦ (p y).2) ∈ invariantSet (gaugeFieldAction (Fin 2)) fig6A1 } ∧
    invariantSet (coupledGaugeAction (Fin 2))
        (completeT (Fin 2) ((coupledGaugeAction (Fin 2)).act (fig6Gauge x₀) fig6Init1)) =
      invariantSet (coupledGaugeAction (Fin 2)) (completeT (Fin 2) fig6Init1) := by
  have hAeq : invariantSet (gaugeFieldAction (Fin 2)) fig6A1 =
      invariantSet (gaugeFieldAction (Fin 2)) (fig6A2 x₀) :=
    (exists_act_eq_iff_invariantSet_eq (gaugeFieldAction (Fin 2)) fig6A1 (fig6A2 x₀)).mp
      ⟨fig6Gauge x₀, rfl⟩
  have hstep1 : (completeT (Fin 2) fig6Init1 (x₀ + 1)).1 = (0, 0) := by
    simp [fig6Init1, fig6Psi, fig6A1]
  have hstep2 : (completeT (Fin 2) (fig6Init2 x₀) (x₀ + 1)).1 = (0, 1) := by
    simp only [completeT_apply, fig6Init2, fig6Psi, fig6A2, fig6A1, gaugeFieldAction_act,
      fig6Gauge, Pi.one_apply, mul_one, add_sub_cancel_right]
    split_ifs <;> try omega
    decide
  have hne : invariantSet (diagGaugeAction (Fin 2)) (fun y ↦ (completeT (Fin 2) fig6Init1 y).1) ≠
      invariantSet (diagGaugeAction (Fin 2)) (fun y ↦ (completeT (Fin 2) (fig6Init2 x₀) y).1) := by
    intro heq
    rcases (exists_act_eq_iff_invariantSet_eq (diagGaugeAction (Fin 2)) _ _).mpr heq with ⟨g, hg⟩
    have hx := congrFun hg (x₀ + 1)
    simp only [diagGaugeAction_act, hstep1, hstep2] at hx
    have h1 : g (x₀ + 1) 0 = 0 := (congrArg Prod.fst hx).symm
    have h2 : g (x₀ + 1) 0 = 1 := (congrArg Prod.snd hx).symm
    have h01 : (0 : Fin 2) = (1 : Fin 2) := h1.symm.trans h2
    revert h01
    decide
  have hsub : invariantSet (coupledGaugeAction (Fin 2)) fig6Init1 ⊆
      { p : ℤ → (Fin 2 × Fin 2) × Equiv.Perm (Fin 2) |
        (fun y ↦ (p y).1) ∈ invariantSet (diagGaugeAction (Fin 2)) fig6Psi ∧
        (fun y ↦ (p y).2) ∈ invariantSet (gaugeFieldAction (Fin 2)) fig6A1 } := by
    intro p hp
    rcases mem_invariantSet_iff.mp hp with ⟨g, rfl⟩
    refine ⟨mem_invariantSet_iff.mpr ⟨g, ?_⟩, mem_invariantSet_iff.mpr ⟨g, ?_⟩⟩
    · funext y
      simp [GaugeAction.prod_act, fig6Init1]
    · funext y
      simp [GaugeAction.prod_act, fig6Init1]
  have hnotmem : fig6Init2 x₀ ∉ invariantSet (coupledGaugeAction (Fin 2)) fig6Init1 := by
    intro hmem
    have hTmem := isGaugeInvariant_maps_invariantSet (completeT_isGaugeInvariant (Fin 2)) hmem
    rcases mem_invariantSet_iff.mp hTmem with ⟨g, hg⟩
    have hpsi : (fun y ↦ (completeT (Fin 2) (fig6Init2 x₀) y).1) =
        (diagGaugeAction (Fin 2)).act g (fun y ↦ (completeT (Fin 2) fig6Init1 y).1) := by
      funext y
      have hy := congrArg Prod.fst (congrFun hg y)
      simpa [GaugeAction.prod_act] using hy.symm
    exact hne ((exists_act_eq_iff_invariantSet_eq (diagGaugeAction (Fin 2)) _ _).mp ⟨g, hpsi⟩)
  have hmemprod : fig6Init2 x₀ ∈
      { p : ℤ → (Fin 2 × Fin 2) × Equiv.Perm (Fin 2) |
        (fun y ↦ (p y).1) ∈ invariantSet (diagGaugeAction (Fin 2)) fig6Psi ∧
        (fun y ↦ (p y).2) ∈ invariantSet (gaugeFieldAction (Fin 2)) fig6A1 } :=
    ⟨self_mem_invariantSet (diagGaugeAction (Fin 2)) fig6Psi,
     mem_invariantSet_iff.mpr ⟨fig6Gauge x₀, rfl⟩⟩
  have hssub : invariantSet (coupledGaugeAction (Fin 2)) fig6Init1 ⊂
      { p : ℤ → (Fin 2 × Fin 2) × Equiv.Perm (Fin 2) |
        (fun y ↦ (p y).1) ∈ invariantSet (diagGaugeAction (Fin 2)) fig6Psi ∧
        (fun y ↦ (p y).2) ∈ invariantSet (gaugeFieldAction (Fin 2)) fig6A1 } :=
    ⟨hsub, fun hrev ↦ hnotmem (hrev hmemprod)⟩
  have hsync : invariantSet (coupledGaugeAction (Fin 2))
      (completeT (Fin 2) ((coupledGaugeAction (Fin 2)).act (fig6Gauge x₀) fig6Init1)) =
      invariantSet (coupledGaugeAction (Fin 2)) (completeT (Fin 2) fig6Init1) :=
    (isGaugeInvariant_invariantSet_eq (completeT_isGaugeInvariant (Fin 2))
      ((exists_act_eq_iff_invariantSet_eq (coupledGaugeAction (Fin 2)) _ _).mp
        ⟨fig6Gauge x₀, rfl⟩)).symm
  exact ⟨hAeq, hstep1, hstep2, hne, hssub, hsync⟩

end Papers.arxiv_1908_01229

end
