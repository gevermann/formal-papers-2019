module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan V. Latkin, "The complexity of the
   first-order theory of pure equality", arXiv:1907.04521, https://arxiv.org/abs/1907.04521,
   DOI: https://doi.org/10.32523/2077-9879-2022-13-1-44-68. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1907_04521.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Irreducible Clones, Monoclonality, and LUBP Growth (`arXiv:1907.04521`, Section 2.1)

This module formalizes Subsection 2.1 of `arXiv:1907.04521` (*"Auxiliary notions"*,
`main.tex:267-331`):

* `unguarded_prune_diverges`: sharpness witness showing that omitting the initial-state guard
  `b ≠ q₀` in Definition 1 (`IsInaccessibleStateUnguarded`) deletes transitions out of `q₀` and
  violates Lemma 1(iii).
* **Lemma 1 (, `main.tex:305-315`)**: `lemma_1_i` (polynomial-time computation of the
  irreducible clone `r(P)`), `lemma_1_ii` (polynomial-time decidability of `AreMonoclonal`), and
  `lemma_1_iii` (exact step-by-step configuration, output, and acceptance identity of monoclonal
  machines on all inputs).
* **Limit upper bounds for all polynomials (, `main.tex:317-331`)**:
  `iteratedExp_isLUBP` and `isLUBP_frequently_gt_mul_add_poly`.
-/

public section

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped Turing.MultiTapeTM.Universal

namespace Papers.arxiv_1907_04521

/-! ## Section 2.1: Definition 1 sharpness and Lemma 1 (, `main.tex:270-315`) -/

/-- Unguarded one-step pruning omitting `b ≠ d.q₀` from Definition 1 (`main.tex:270-276`). -/
@[expose]
def pruneUnguardedStep (d : Universal.Desc) : Universal.Desc :=
  let keep (e : Universal.Key × Universal.Act) : Bool :=
    d.table.any fun e' ↦ decide (e'.2.state = some e.1.state)
  { d with table := d.table.filter keep }

/-- **Sharpness of `b ≠ q₀` in Definition 1 (`main.tex:270-276, 312-313`)**: without the initial
state guard `b ≠ d.q₀`, a machine whose initial state `q₀ = 0` has no incoming transition loses its
initial transition under `pruneUnguardedStep` and no longer accepts the same inputs. -/
theorem unguarded_prune_diverges :
    ∃ d : Universal.Desc,
      descAcceptsWithin d [] 2 ∧ ¬descAcceptsWithin (pruneUnguardedStep d) [] 2 := by
  refine ⟨⟨0, 0, [(⟨0, none, []⟩, ⟨0, [], some (Universal.eBit true), none⟩)]⟩,
    by decide, by decide⟩

private theorem filter_eq_self_of_length_eq {α : Type*} {l : List α} {p : α → Bool}
    (h : (l.filter p).length = l.length) : l.filter p = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases hp : p a
    · rw [List.filter_cons_of_neg (by simp [hp]), List.length_cons] at h
      have hle := List.length_filter_le p l
      omega
    · rw [List.filter_cons_of_pos hp] at h ⊢
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      rw [ih h]

theorem pruneNonExecutableStep_eq_self_of_not_lt {d : Universal.Desc}
    (h : ¬(pruneNonExecutableStep d).table.length < d.table.length) :
    pruneNonExecutableStep d = d := by
  have hle : (pruneNonExecutableStep d).table.length ≤ d.table.length :=
    List.length_filter_le _ d.table
  have heq : (pruneNonExecutableStep d).table.length = d.table.length := by omega
  cases d with
  | mk tapes q₀ table =>
    rw [pruneNonExecutableStep_table] at heq
    rw [pruneNonExecutableStep_mk]
    simp only [Universal.Desc.mk.injEq, true_and]
    exact filter_eq_self_of_length_eq heq

theorem iterate_eq_self_of_fixed {α : Type*} {f : α → α} {x : α} (hx : f x = x) :
    ∀ k : ℕ, f^[k] x = x
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply, hx, iterate_eq_self_of_fixed hx k]

private theorem irreducibleCloneAux_eq_iterate :
    ∀ (fuel : ℕ) (d : Universal.Desc), d.table.length ≤ fuel →
      irreducibleCloneAux fuel d = pruneNonExecutableStep^[fuel] d
  | 0, d, hlen => by
    have hnil : d.table = [] := List.eq_nil_of_length_eq_zero (by omega)
    rfl
  | fuel + 1, d, hlen => by
    rw [irreducibleCloneAux_succ]
    split_ifs with hlt
    · rw [Function.iterate_succ_apply, irreducibleCloneAux_eq_iterate fuel _ (by omega)]
    · have hfix := pruneNonExecutableStep_eq_self_of_not_lt hlt
      rw [iterate_eq_self_of_fixed hfix (fuel + 1)]

/-- `irreducibleClone d` equals `d.table.length` iterations of `pruneNonExecutableStep`. -/
theorem irreducibleClone_eq_iterate (d : Universal.Desc) :
    irreducibleClone d = pruneNonExecutableStep^[d.table.length] d := by
  exact irreducibleCloneAux_eq_iterate d.table.length d le_rfl

private theorem length_encList_filter_le {α : Type*} (enc : α ↪ List Bool) (p : α → Bool)
    (l : List α) : (encList enc (l.filter p)).length ≤ (encList enc l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons]
    split_ifs <;> simp only [encList_cons, List.length_append, length_frame] <;> omega

/-- One pass of `pruneNonExecutableStep` never increases the encoded program length `|eDesc d|`. -/
theorem length_eDesc_pruneNonExecutableStep_le (d : Universal.Desc) :
    (Universal.eDesc (pruneNonExecutableStep d)).length ≤ (Universal.eDesc d).length := by
  have htbl := length_encList_filter_le (encPair Universal.eKey Universal.eAct)
    (fun e ↦ !decide (IsExplicitlyNonExecutable d e)) d.table
  simp only [Universal.eDesc_apply, Universal.eDescFields, length_encPair,
    pruneNonExecutableStep_tapes, pruneNonExecutableStep_q₀, pruneNonExecutableStep_table]
  omega

/-- The irreducible clone `r(P)` has encoded length at most `|eDesc P|` (`main.tex:408`). -/
theorem length_eDesc_irreducibleClone_le (d : Universal.Desc) :
    (Universal.eDesc (irreducibleClone d)).length ≤ (Universal.eDesc d).length := by
  rw [irreducibleClone_eq_iterate]
  have hiter : ∀ (k : ℕ) (x : Universal.Desc),
      (Universal.eDesc (pruneNonExecutableStep^[k] x)).length ≤ (Universal.eDesc x).length := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply]
      exact (ih _).trans (length_eDesc_pruneNonExecutableStep_le x)
  exact hiter d.table.length d

private theorem not_decide_isExplicitlyNonExecutable_eq (d : Universal.Desc)
    (e : Universal.Key × Universal.Act) :
    (!decide (IsExplicitlyNonExecutable d e)) =
      (decide (e.1.state = d.q₀) ||
        !(d.table.filter fun e' ↦ decide (e'.2.state = some e.1.state)).isEmpty) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', Bool.or_eq_true, Bool.eq_false_iff, ne_eq, decide_eq_true_eq,
    List.isEmpty_iff, List.filter_eq_nil_iff]
  rw [isExplicitlyNonExecutable_iff, isInaccessibleState_iff, not_and_or]
  push Not
  rfl

private theorem computableInPolyTime_pruneNonExecutableStep :
    ComputableInPolyTime pruneNonExecutableStep Universal.eDesc Universal.eDesc := by
  let eEntry := encPair Universal.eKey Universal.eAct
  have htapes : ComputableInPolyTime Universal.Desc.tapes Universal.eDesc encUnary := by fun_prop
  have hq0 : ComputableInPolyTime Universal.Desc.q₀ Universal.eDesc encUnary := by fun_prop
  have htable : ComputableInPolyTime Universal.Desc.table Universal.eDesc (encList eEntry) := by
    fun_prop
  have hkeep : ComputableInPolyTime
      (fun p : Universal.Desc × (Universal.Key × Universal.Act) ↦
        decide (p.2.1.state = p.1.q₀) ||
          !(p.1.table.filter fun e' ↦ decide (e'.2.state = some p.2.1.state)).isEmpty)
      (encPair Universal.eDesc eEntry) encBool := by
    let eOuter := encPair Universal.eDesc eEntry
    have hd : ComputableInPolyTime Prod.fst eOuter Universal.eDesc := fst _ _
    have he : ComputableInPolyTime Prod.snd eOuter eEntry := snd _ _
    have heState : ComputableInPolyTime
        (fun p : Universal.Desc × (Universal.Key × Universal.Act) ↦ p.2.1.state)
        eOuter encUnary := by
      have hk := he.fst'
      fun_prop
    have hdq0 : ComputableInPolyTime
        (fun p : Universal.Desc × (Universal.Key × Universal.Act) ↦ p.1.q₀)
        eOuter encUnary := hq0.comp hd
    have hcond1 : ComputableInPolyTime
        (fun p : Universal.Desc × (Universal.Key × Universal.Act) ↦ decide (p.2.1.state = p.1.q₀))
        eOuter encBool := heState.decide_eq' hdq0
    have hsomeState : ComputableInPolyTime
        (fun p : Universal.Desc × (Universal.Key × Universal.Act) ↦ some p.2.1.state)
        eOuter Universal.eSym := by
      have := heState
      fun_prop
    have hinnerFilt : ComputableInPolyTime
        (fun p : Universal.Desc × (Universal.Key × Universal.Act) ↦
          p.1.table.filter fun e' ↦ decide (e'.2.state = some p.2.1.state))
        eOuter (encList eEntry) := by
      apply filterWithInput (htable.comp hd)
      let eInner := encPair eOuter eEntry
      have hpOut : ComputableInPolyTime Prod.fst eInner eOuter := fst _ _
      have he' : ComputableInPolyTime Prod.snd eInner eEntry := snd _ _
      have he'St : ComputableInPolyTime
          (fun q : (Universal.Desc × (Universal.Key × Universal.Act)) ×
              (Universal.Key × Universal.Act) ↦ q.2.2.state)
          eInner Universal.eSym := by
        have ha := he'.snd'
        fun_prop
      exact he'St.decide_eq' (hsomeState.comp hpOut)
    fun_prop
  have hfiltTable : ComputableInPolyTime
      (fun d : Universal.Desc ↦
        d.table.filter fun e ↦
          decide (e.1.state = d.q₀) ||
            !(d.table.filter fun e' ↦ decide (e'.2.state = some e.1.state)).isEmpty)
      Universal.eDesc (encList eEntry) :=
    filterWithInput htable hkeep
  have hfull : ComputableInPolyTime
      (fun d : Universal.Desc ↦
        Universal.Desc.mk d.tapes d.q₀
          (d.table.filter fun e ↦
            decide (e.1.state = d.q₀) ||
              !(d.table.filter fun e' ↦ decide (e'.2.state = some e.1.state)).isEmpty))
      Universal.eDesc Universal.eDesc := by
    fun_prop
  refine hfull.of_enc_eq fun d ↦ ?_
  congr 1
  cases d with
  | mk tapes q₀ table =>
    rw [pruneNonExecutableStep_mk]
    simp only [Universal.Desc.mk.injEq, true_and]
    exact List.filter_congr fun e _ ↦ not_decide_isExplicitlyNonExecutable_eq ⟨tapes, q₀, table⟩ e

/-- **Lemma 1(i) (, `main.tex:305-307`)**: computing the code of the irreducible clone
`r(P)` (`irreducibleClone`) is computable in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem lemma_1_i : ComputableInPolyTime irreducibleClone Universal.eDesc Universal.eDesc := by
  have htable : ComputableInPolyTime Universal.Desc.table Universal.eDesc
      (encList (encPair Universal.eKey Universal.eAct)) := by fun_prop
  have hcount : ComputableInPolyTime (fun d : Universal.Desc ↦ d.table.length)
      Universal.eDesc encUnary :=
    (length (enc := encPair Universal.eKey Universal.eAct)).comp htable
  have hiter : ComputableInPolyTime
      (fun d : Universal.Desc ↦ pruneNonExecutableStep^[d.table.length] d)
      Universal.eDesc Universal.eDesc :=
    iterateWith_of_bounded_growth (par := fun _ : Universal.Desc ↦ false)
      (step := fun _ ↦ pruneNonExecutableStep) (const false) hcount id'
      (computableInPolyTime_pruneNonExecutableStep.comp (snd encBool Universal.eDesc))
      (growth := fun _ ↦ 0) (.const 0)
      (fun _ state ↦ by simpa using length_eDesc_pruneNonExecutableStep_le state)
  exact hiter.of_enc_eq fun d ↦ by rw [irreducibleClone_eq_iterate]

instance instDecidableAreMonoclonal (d₁ d₂ : Universal.Desc) :
    Decidable (AreMonoclonal d₁ d₂) :=
  decidable_of_iff (Universal.eDesc (irreducibleClone d₁) = Universal.eDesc (irreducibleClone d₂))
    (Universal.eDesc.injective.eq_iff.trans areMonoclonal_iff.symm)

/-- **Lemma 1(ii) (, `main.tex:309-310`)**: monoclonality (`AreMonoclonal`) of two
programs `P` and `T` is decidable in polynomial time from their codes. -/
@[fun_prop]
theorem lemma_1_ii :
    ComputableInPolyTime (fun p : Universal.Desc × Universal.Desc ↦ decide (AreMonoclonal p.1 p.2))
      (encPair Universal.eDesc Universal.eDesc) encBool := by
  let eIn := encPair Universal.eDesc Universal.eDesc
  have htoBits : ComputableInPolyTime Universal.eDesc Universal.eDesc encBits :=
    of_eq fun _ ↦ rfl
  have hr1 : ComputableInPolyTime
      (fun p : Universal.Desc × Universal.Desc ↦ Universal.eDesc (irreducibleClone p.1))
      eIn encBits := htoBits.comp (lemma_1_i.comp (fst _ _))
  have hr2 : ComputableInPolyTime
      (fun p : Universal.Desc × Universal.Desc ↦ Universal.eDesc (irreducibleClone p.2))
      eIn encBits := htoBits.comp (lemma_1_i.comp (snd _ _))
  refine (beq hr1 hr2).of_enc_eq fun p ↦ congrArg encBool (Bool.eq_iff_iff.mpr ?_)
  rw [decide_eq_true_eq, beq_iff_eq, Universal.eDesc.injective.eq_iff, areMonoclonal_iff]

private theorem find_filter_eq_of_imp {α : Type*} (l : List α) (p q : α → Bool)
    (h : ∀ e ∈ l, q e = true → p e = true) : (l.filter p).find? q = l.find? q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih fun e he ↦ h e (List.mem_cons_of_mem a he)
    by_cases hqa : q a = true
    · have hpa := h a (List.mem_cons_self ..) hqa
      rw [List.filter_cons_of_pos hpa, List.find?_cons_of_pos hqa, List.find?_cons_of_pos hqa]
    · cases hpa : p a
      · rw [List.filter_cons_of_neg (by simp [hpa]), List.find?_cons_of_neg hqa, ih']
      · rw [List.filter_cons_of_pos hpa, List.find?_cons_of_neg hqa,
          List.find?_cons_of_neg hqa, ih']

private theorem reachable_state_not_inaccessible (d : Universal.Desc) (x : List ℕ) :
    ∀ (t : ℕ) {q : ℕ},
      ((Universal.stepOut d x)^[t] (Universal.init d, [])).1.state = some q →
        ¬IsInaccessibleState d q
  | 0, q, hq => by
    dsimp only [Function.iterate_zero_apply, Universal.init] at hq
    rw [Option.some.injEq] at hq
    intro ⟨hne, _⟩
    exact hne hq.symm
  | t + 1, q, hq => by
    rw [Function.iterate_succ_apply'] at hq
    dsimp only [Universal.stepOut, Universal.step] at hq
    generalize ((Universal.stepOut d x)^[t] (Universal.init d, [])).1 = c at hq
    cases hst : c.state with
    | none => simp [hst] at hq
    | some q_prev =>
      rw [hst] at hq
      dsimp only at hq
      cases hfind : d.table.find? (·.1 = c.key x q_prev) with
      | none => simp [hfind] at hq
      | some e =>
        rw [hfind] at hq
        dsimp only [Universal.Act.apply] at hq
        have hmem : e ∈ d.table := List.mem_of_find?_eq_some hfind
        intro ⟨_, hall⟩
        exact hall e hmem hq

private theorem stepOut_iterate_pruneNonExecutableStep (d : Universal.Desc) (x : List ℕ) (t : ℕ) :
    (Universal.stepOut (pruneNonExecutableStep d) x)^[t]
        (Universal.init (pruneNonExecutableStep d), []) =
      (Universal.stepOut d x)^[t] (Universal.init d, []) := by
  have hinit : Universal.init (pruneNonExecutableStep d) = Universal.init d := rfl
  rw [hinit]
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    set pair := (Universal.stepOut d x)^[t] (Universal.init d, [])
    suffices hstep : Universal.step (pruneNonExecutableStep d) x pair.1 =
        Universal.step d x pair.1 by
      simp [Universal.stepOut, hstep]
    unfold Universal.step
    cases hst : pair.1.state with
    | none => rfl
    | some q =>
      have hacc : ¬IsInaccessibleState d q := reachable_state_not_inaccessible d x t hst
      have hfind :
          (pruneNonExecutableStep d).table.find? (·.1 = pair.1.key x q) =
            d.table.find? (·.1 = pair.1.key x q) := by
        apply find_filter_eq_of_imp
        intro e _ heq
        simp only [decide_eq_true_eq] at heq
        have hstEq : e.1.state = q := by
          have := congrArg Universal.Key.state heq
          simpa [Universal.SCfg.key] using this
        simp [isExplicitlyNonExecutable_iff, hstEq, hacc]
      simp only [hfind]

private theorem stepOut_iterate_irreducibleClone (d : Universal.Desc) (x : List ℕ) (t : ℕ) :
    (Universal.stepOut (irreducibleClone d) x)^[t]
        (Universal.init (irreducibleClone d), []) =
      (Universal.stepOut d x)^[t] (Universal.init d, []) := by
  rw [irreducibleClone_eq_iterate]
  have hiter : ∀ (k : ℕ) (d₀ : Universal.Desc),
      (Universal.stepOut (pruneNonExecutableStep^[k] d₀) x)^[t]
          (Universal.init (pruneNonExecutableStep^[k] d₀), []) =
        (Universal.stepOut d₀ x)^[t] (Universal.init d₀, []) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro d₀
      rw [Function.iterate_succ_apply, ih, stepOut_iterate_pruneNonExecutableStep]
  exact hiter d.table.length d

/-- **Lemma 1(iii) (, `main.tex:312-313`)**: monoclonal machine descriptions have
identical step-by-step tape configurations and outputs on every input `x` and step `t`, and accept
the exact same bit-strings within `t` steps. -/
theorem lemma_1_iii {d₁ d₂ : Universal.Desc} (hmono : AreMonoclonal d₁ d₂) :
    (∀ (x : List ℕ) (t : ℕ),
      (Universal.stepOut d₁ x)^[t] (Universal.init d₁, []) =
        (Universal.stepOut d₂ x)^[t] (Universal.init d₂, [])) ∧
    (∀ (x : List ℕ) (t : ℕ), Universal.universal (d₁, x, t) = Universal.universal (d₂, x, t)) ∧
    ∀ (X : List Bool) (t : ℕ), descAcceptsWithin d₁ X t ↔ descAcceptsWithin d₂ X t := by
  have hstep (x : List ℕ) (t : ℕ) :
      (Universal.stepOut d₁ x)^[t] (Universal.init d₁, []) =
        (Universal.stepOut d₂ x)^[t] (Universal.init d₂, []) := by
    rw [← stepOut_iterate_irreducibleClone d₁ x t, ← stepOut_iterate_irreducibleClone d₂ x t,
      hmono]
  have huniv (x : List ℕ) (t : ℕ) :
      Universal.universal (d₁, x, t) = Universal.universal (d₂, x, t) := by
    simp only [Universal.universal, Universal.simulate, hstep x t]
  exact ⟨hstep, huniv, fun X t ↦ by rw [descAcceptsWithin_iff, descAcceptsWithin_iff, huniv]⟩

/-! ## Section 2.1: LUBP examples and growth properties (`main.tex:317-331`) -/

private theorem two_pow_le_iteratedExp (s m : ℕ) : 2 ^ m ≤ iteratedExp s m := by
  induction s with
  | zero => exact le_rfl
  | succ s ih =>
    rw [iteratedExp_succ]
    have hm : m ≤ iteratedExp s m := m.lt_two_pow_self.le.trans ih
    exact Nat.pow_le_pow_right (by decide) hm

private theorem iteratedExp_mono (s : ℕ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    iteratedExp s m₁ ≤ iteratedExp s m₂ := by
  induction s with
  | zero => exact Nat.pow_le_pow_right (by decide) h
  | succ s ih => exact Nat.pow_le_pow_right (by decide) ih

theorem pow_add_one_le_mul_two_pow (d : ℕ) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ m : ℕ, (m + 1) ^ d ≤ A * 2 ^ m := by
  cases d with
  | zero => exact ⟨1, le_rfl, fun m ↦ by simp [Nat.one_le_two_pow]⟩
  | succ d =>
    let D := d + 1
    refine ⟨D ^ D, Nat.one_le_pow D D (Nat.succ_pos d), fun m ↦ ?_⟩
    let k := m / D
    have hdk : k * D ≤ m := by rw [Nat.mul_comm]; exact Nat.mul_div_le m D
    have hmle : m + 1 ≤ D * (k + 1) := by
      have hdiv := Nat.div_add_mod m D
      have hmod := Nat.mod_lt m (show 0 < D by dsimp only [D]; omega)
      dsimp only [D, k] at hdiv hmod ⊢
      nlinarith
    have hkpow : k + 1 ≤ 2 ^ k := Nat.succ_le_of_lt k.lt_two_pow_self
    calc
      (m + 1) ^ D ≤ (D * (k + 1)) ^ D := Nat.pow_le_pow_left hmle D
      _ = D ^ D * (k + 1) ^ D := Nat.mul_pow D (k + 1) D
      _ ≤ D ^ D * (2 ^ k) ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hkpow D)
      _ = D ^ D * 2 ^ (k * D) := by rw [← Nat.pow_mul]
      _ ≤ D ^ D * 2 ^ m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hdk)

private theorem poly_eval_le_sum_mul_pow (p : Polynomial ℕ) (m : ℕ) :
    p.eval m ≤
      (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i) * (m + 1) ^ p.natDegree := by
  rw [p.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hiLe : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : m ^ i ≤ (m + 1) ^ p.natDegree :=
    (Nat.pow_le_pow_left (Nat.le_succ m) i).trans
      (Nat.pow_le_pow_right (Nat.succ_pos m) hiLe)
  exact Nat.mul_le_mul_left (p.coeff i) hpow

/-- Every `s`-iterated exponential `iteratedExp s` is a limit upper bound for all polynomials
(`main.tex:324-325`). -/
theorem iteratedExp_isLUBP (s : ℕ) : IsLUBP (iteratedExp s) := by
  refine ⟨⟨0, fun m₁ m₂ _ h ↦ iteratedExp_mono s h⟩, fun p ↦ ?_⟩
  let d := p.natDegree
  let C_p := ∑ i ∈ Finset.range (d + 1), p.coeff i
  obtain ⟨A, hA1, hA⟩ := pow_add_one_le_mul_two_pow d
  let L := (C_p + 1) * 2 ^ d * A
  refine ⟨2 * L + 2, fun m hm ↦ ?_⟩
  let m' := m - L
  have hLm : L + m' = m := Nat.add_sub_of_le (by omega)
  have hm1 : m + 1 ≤ 2 * (m' + 1) := by omega
  have hpeval : p.eval m + 1 ≤ (C_p + 1) * (m + 1) ^ d := by
    have hp := poly_eval_le_sum_mul_pow p m
    have hd1 : 1 ≤ (m + 1) ^ d := Nat.one_le_pow d (m + 1) (Nat.succ_pos m)
    dsimp only [C_p, d] at hp ⊢
    nlinarith
  have hchain : p.eval m + 1 ≤ 2 ^ m := calc
    p.eval m + 1 ≤ (C_p + 1) * (m + 1) ^ d := hpeval
    _ ≤ (C_p + 1) * (2 * (m' + 1)) ^ d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm1 d)
    _ = (C_p + 1) * 2 ^ d * (m' + 1) ^ d := by rw [Nat.mul_pow, Nat.mul_assoc]
    _ ≤ (C_p + 1) * 2 ^ d * (A * 2 ^ m') := Nat.mul_le_mul_left _ (hA m')
    _ = L * 2 ^ m' := by dsimp only [L]; ring
    _ ≤ 2 ^ L * 2 ^ m' := Nat.mul_le_mul_right _ L.lt_two_pow_self.le
    _ = 2 ^ m := by rw [← Nat.pow_add, hLm]
  exact lt_of_lt_of_le hchain (two_pow_le_iteratedExp s m)

private theorem poly_eval_mono (p : Polynomial ℕ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    p.eval m₁ ≤ p.eval m₂ := by
  rw [p.eval_eq_sum_range, p.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ ↦
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

theorem isLUBP_affine_comp {F : ℕ → ℕ} (hF : IsLUBP F) (L₀ K : ℕ) (hK : 1 ≤ K) :
    IsLUBP (fun p ↦ F (L₀ + p * K)) := by
  obtain ⟨⟨n₀, hmono⟩, hpoly⟩ := hF
  refine ⟨⟨n₀, fun p₁ p₂ hp₁ hp₁₂ ↦ hmono _ _ ?_ ?_⟩, fun q ↦ ?_⟩
  · have : p₁ * 1 ≤ p₁ * K := Nat.mul_le_mul_left p₁ hK
    omega
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right K hp₁₂) L₀
  · obtain ⟨n₁, hn₁⟩ := hpoly q
    refine ⟨max 1 n₁, fun p hp ↦ ?_⟩
    have hp1 : 1 ≤ p := (le_max_left 1 n₁).trans hp
    have hpn₁ : n₁ ≤ p := (le_max_right 1 n₁).trans hp
    have hpLe : p ≤ L₀ + p * K := by
      have : p * 1 ≤ p * K := Nat.mul_le_mul_left p hK
      omega
    exact (poly_eval_mono q hpLe).trans_lt (hn₁ _ (hpn₁.trans hpLe))

private theorem exists_pow_le_half {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    ∃ R : ℕ, 1 ≤ R ∧ d ^ R ≤ 1 / 2 := by
  let δ := 1 - d
  have hδ : 0 < δ := sub_pos.mpr hd1
  let R := Nat.ceil (d / δ) + 1
  refine ⟨R, by dsimp only [R]; omega, ?_⟩
  have hber : ∀ n : ℕ, 1 + (n : ℝ) * (δ / d) ≤ (1 + δ / d) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      have h0 : 0 ≤ (n : ℝ) * (δ / d) ^ 2 := by positivity
      have hpos : 0 ≤ 1 + δ / d := by positivity
      calc
        1 + ((n : ℝ) + 1) * (δ / d)
            ≤ 1 + ((n : ℝ) + 1) * (δ / d) + (n : ℝ) * (δ / d) ^ 2 := by linarith
        _ = (1 + (n : ℝ) * (δ / d)) * (1 + δ / d) := by ring
        _ ≤ (1 + δ / d) ^ n * (1 + δ / d) := mul_le_mul_of_nonneg_right ih hpos
  have hRge : d / δ ≤ (R : ℝ) :=
    (Nat.le_ceil _).trans (by dsimp only [R]; push_cast; linarith)
  have hmul : 1 ≤ (R : ℝ) * (δ / d) := by
    have h1 : d ≤ (R : ℝ) * δ := (div_le_iff₀ hδ).mp hRge
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hd0).mpr (by linarith)
  have h2le : (2 : ℝ) ≤ (1 + δ / d) ^ R := by linarith [hber R]
  have hprod : d * (1 + δ / d) = 1 := by
    dsimp only [δ]
    field_simp
    ring
  have hpowProd : d ^ R * (1 + δ / d) ^ R = 1 := by
    rw [← mul_pow, hprod, one_pow]
  have hdR0 : 0 ≤ d ^ R := by positivity
  nlinarith

private theorem exists_two_pow_bracket (m : ℕ) :
    ∃ q : ℕ, m ≤ 2 ^ q - 1 ∧ 2 ^ q ≤ 2 * (m + 1) := by
  induction m with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ m ih =>
    obtain ⟨q, hm1, hm2⟩ := ih
    have hq1 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
    by_cases hlt : m + 1 ≤ 2 ^ q - 1
    · exact ⟨q, hlt, by omega⟩
    · refine ⟨q + 1, ?_, ?_⟩
      · rw [Nat.pow_succ]; omega
      · rw [Nat.pow_succ]; omega

/-- **Key diagonal growth property of LUBPs (`main.tex:327-331, 412-414`)**: if `F` is a LUBP and
`0 < d < 1`, then for all constants `C_sim, C_poly, k : ℕ`, there exist arbitrarily large `m` with
`C_sim · F ⌊d · m⌋₊ + C_poly · (m + 1)^k < F m`. -/
theorem isLUBP_frequently_gt_mul_add_poly {F : ℕ → ℕ} (hF : IsLUBP F) {d : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1) (C_sim C_poly k : ℕ) :
    ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ C_sim * F ⌊d * (m : ℝ)⌋₊ + C_poly * (m + 1) ^ k < F m := by
  by_contra hcontra
  push Not at hcontra
  obtain ⟨M₀, hBound⟩ := hcontra
  let G (n : ℕ) : ℕ := ((Finset.range (n + 1)).image F).max' (by simp)
  have hFleG (n : ℕ) : F n ≤ G n :=
    Finset.le_max' _ _ (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), rfl⟩)
  have hGmono {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) : G n₁ ≤ G n₂ :=
    Finset.max'_subset (by simp)
      (Finset.image_subset_image (Finset.range_mono (Nat.succ_le_succ h)))
  let g (n : ℕ) : ℕ := ⌊d * (n : ℝ)⌋₊
  have hgMono {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) : g n₁ ≤ g n₂ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left (by exact_mod_cast h) hd0.le)
  have hgCast (n : ℕ) : (g n : ℝ) ≤ d * (n : ℝ) :=
    Nat.floor_le (by positivity)
  have hgLeSelf (n : ℕ) : g n ≤ n := by
    have : (g n : ℝ) ≤ (n : ℝ) := (hgCast n).trans (by nlinarith)
    exact_mod_cast this
  have hgIterLeSelf : ∀ (r n : ℕ), g^[r] n ≤ n := by
    intro r
    induction r with
    | zero => intro _; exact le_rfl
    | succ r ih => intro n; exact (ih (g n)).trans (hgLeSelf n)
  have hgIterCast : ∀ (r n : ℕ), ((g^[r] n : ℕ) : ℝ) ≤ d ^ r * (n : ℝ) := by
    intro r
    induction r with
    | zero => intro n; simp
    | succ r ih =>
      intro n
      rw [Function.iterate_succ_apply']
      calc
        ((g (g^[r] n) : ℕ) : ℝ) ≤ d * ((g^[r] n : ℕ) : ℝ) := hgCast _
        _ ≤ d * (d ^ r * (n : ℝ)) := mul_le_mul_of_nonneg_left (ih n) hd0.le
        _ = d ^ (r + 1) * (n : ℝ) := by rw [pow_succ]; ring
  obtain ⟨R, _, hdR⟩ := exists_pow_le_half hd0 hd1
  have hgR_le_half (n : ℕ) : g^[R] n ≤ n / 2 := by
    have hRcast : ((g^[R] n : ℕ) : ℝ) ≤ (1 / 2) * (n : ℝ) :=
      (hgIterCast R n).trans (mul_le_mul_of_nonneg_right hdR (by positivity))
    have h2 : (2 * g^[R] n : ℝ) ≤ (n : ℝ) := by linarith
    have h2nat : 2 * g^[R] n ≤ n := by exact_mod_cast h2
    omega
  let A := max 2 C_sim
  let B := G M₀ + C_poly
  have hGstep (n : ℕ) : G n ≤ A * G (g n) + B * (n + 1) ^ k := by
    refine Finset.max'_le _ _ _ fun y hy ↦ ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hjM : j < M₀
    · have hFj : F j ≤ G M₀ := (hFleG j).trans (hGmono hjM.le)
      have h1 : 1 ≤ (n + 1) ^ k := Nat.one_le_pow k (n + 1) (Nat.succ_pos n)
      have hBM : G M₀ ≤ B * (n + 1) ^ k := by dsimp only [B]; nlinarith
      omega
    · have hMle : M₀ ≤ j := by omega
      have hbd := hBound j hMle
      have hFgj : F (g j) ≤ G (g n) := (hFleG (g j)).trans (hGmono (hgMono hjle))
      have hC_le : C_sim ≤ A := le_max_right 2 C_sim
      have hB_le : C_poly ≤ B := Nat.le_add_left C_poly (G M₀)
      have hpow : (j + 1) ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (Nat.succ_le_succ hjle) k
      calc
        F j ≤ C_sim * F (g j) + C_poly * (j + 1) ^ k := hbd
        _ ≤ A * G (g n) + B * (n + 1) ^ k :=
          Nat.add_le_add (Nat.mul_le_mul hC_le hFgj) (Nat.mul_le_mul hB_le hpow)
  have hGiter : ∀ (r n : ℕ),
      G n ≤ A ^ r * G (g^[r] n) + B * (∑ i ∈ Finset.range r, A ^ i) * (n + 1) ^ k := by
    intro r
    induction r with
    | zero => intro n; simp
    | succ r ih =>
      intro n
      have ihn := ih n
      have hst := hGstep (g^[r] n)
      have hpow : (g^[r] n + 1) ^ k ≤ (n + 1) ^ k :=
        Nat.pow_le_pow_left (Nat.succ_le_succ (hgIterLeSelf r n)) k
      rw [Function.iterate_succ_apply', Finset.sum_range_succ, pow_succ]
      calc
        G n ≤ A ^ r * G (g^[r] n) + B * (∑ i ∈ Finset.range r, A ^ i) * (n + 1) ^ k := ihn
        _ ≤ A ^ r * (A * G (g (g^[r] n)) + B * (g^[r] n + 1) ^ k) +
              B * (∑ i ∈ Finset.range r, A ^ i) * (n + 1) ^ k :=
          Nat.add_le_add_right (Nat.mul_le_mul_left (A ^ r) hst) _
        _ ≤ A ^ r * (A * G (g (g^[r] n)) + B * (n + 1) ^ k) +
              B * (∑ i ∈ Finset.range r, A ^ i) * (n + 1) ^ k :=
          Nat.add_le_add_right
            (Nat.mul_le_mul_left (A ^ r) (Nat.add_le_add_left (Nat.mul_le_mul_left B hpow) _)) _
        _ = (A ^ r * A) * G (g (g^[r] n)) +
              B * ((∑ i ∈ Finset.range r, A ^ i) + A ^ r) * (n + 1) ^ k := by ring
  let E := A ^ R
  let K₁ := B * (∑ i ∈ Finset.range R, A ^ i)
  have hGhalf (n : ℕ) : G n ≤ 2 ^ E * G (n / 2) + K₁ * (n + 1) ^ k := by
    have hR := hGiter R n
    have hAE : A ^ R ≤ 2 ^ E := E.lt_two_pow_self.le
    have hGgn : G (g^[R] n) ≤ G (n / 2) := hGmono (hgR_le_half n)
    calc
      G n ≤ A ^ R * G (g^[R] n) + K₁ * (n + 1) ^ k := hR
      _ ≤ 2 ^ E * G (n / 2) + K₁ * (n + 1) ^ k :=
        Nat.add_le_add_right (Nat.mul_le_mul hAE hGgn) _
  let D_deg := E + k + 1
  let K₂ := G 0 + K₁ * 2 ^ k + 1
  have hGpow2 : ∀ q : ℕ, G (2 ^ q - 1) ≤ K₂ * (2 ^ q) ^ D_deg := by
    intro q
    induction q with
    | zero =>
      simp only [pow_zero, Nat.sub_self, one_pow, mul_one]
      dsimp only [K₂]
      omega
    | succ q ih =>
      have hdiv : (2 ^ (q + 1) - 1) / 2 = 2 ^ q - 1 := by
        have hpos : 1 ≤ 2 ^ q := Nat.one_le_two_pow
        rw [Nat.pow_succ]
        omega
      have hadd1 : (2 ^ (q + 1) - 1) + 1 = 2 ^ (q + 1) := by
        have hpos : 1 ≤ 2 ^ (q + 1) := Nat.one_le_two_pow
        omega
      have hstepQ := hGhalf (2 ^ (q + 1) - 1)
      rw [hdiv, hadd1] at hstepQ
      have hq1 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
      have hqk_le : (2 ^ q) ^ k ≤ (2 ^ q) ^ D_deg :=
        Nat.pow_le_pow_right hq1 (by dsimp only [D_deg]; omega)
      have h2k_pow : (2 ^ (q + 1)) ^ k = 2 ^ k * (2 ^ q) ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm, Nat.mul_pow]
      have hK1_le : K₁ * 2 ^ k ≤ K₂ := by dsimp only [K₂]; omega
      have hE1_le : 2 ^ E + 1 ≤ 2 ^ D_deg := by
        have h1 : 2 ^ E + 1 ≤ 2 ^ (E + 1) := by
          have : 1 ≤ 2 ^ E := Nat.one_le_two_pow
          rw [Nat.pow_succ]
          omega
        exact h1.trans (Nat.pow_le_pow_right (by decide) (by dsimp only [D_deg]; omega))
      calc
        G (2 ^ (q + 1) - 1)
            ≤ 2 ^ E * (K₂ * (2 ^ q) ^ D_deg) + K₁ * (2 ^ k * (2 ^ q) ^ k) := by
              rw [h2k_pow] at hstepQ
              exact hstepQ.trans (Nat.add_le_add_right (Nat.mul_le_mul_left (2 ^ E) ih) _)
        _ ≤ 2 ^ E * K₂ * (2 ^ q) ^ D_deg + K₂ * (2 ^ q) ^ D_deg := by
              have hterm : K₁ * (2 ^ k * (2 ^ q) ^ k) ≤ K₂ * (2 ^ q) ^ D_deg := by
                calc
                  K₁ * (2 ^ k * (2 ^ q) ^ k) = (K₁ * 2 ^ k) * (2 ^ q) ^ k := by ring
                  _ ≤ K₂ * (2 ^ q) ^ D_deg := Nat.mul_le_mul hK1_le hqk_le
              exact Nat.add_le_add (by rw [Nat.mul_assoc]) hterm
        _ = K₂ * (2 ^ E + 1) * (2 ^ q) ^ D_deg := by ring
        _ ≤ K₂ * 2 ^ D_deg * (2 ^ q) ^ D_deg :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left K₂ hE1_le)
        _ = K₂ * (2 ^ (q + 1)) ^ D_deg := by
              rw [Nat.pow_succ 2 q, Nat.mul_comm (2 ^ q) 2, Nat.mul_pow, Nat.mul_assoc]
  -- Contradict `IsLUBP.2` using the polynomial `C * (X + 1) ^ D_deg`
  let C_top := K₂ * 2 ^ D_deg
  let p_top : Polynomial ℕ := Polynomial.C C_top * (Polynomial.X + 1) ^ D_deg
  obtain ⟨n₁, hn₁⟩ := hF.2 p_top
  obtain ⟨q, hq1, hq2⟩ := exists_two_pow_bracket n₁
  have hFn₁ : F n₁ ≤ C_top * (n₁ + 1) ^ D_deg := calc
    F n₁ ≤ G n₁ := hFleG n₁
    _ ≤ G (2 ^ q - 1) := hGmono hq1
    _ ≤ K₂ * (2 ^ q) ^ D_deg := hGpow2 q
    _ ≤ K₂ * (2 * (n₁ + 1)) ^ D_deg :=
      Nat.mul_le_mul_left K₂ (Nat.pow_le_pow_left hq2 D_deg)
    _ = C_top * (n₁ + 1) ^ D_deg := by dsimp only [C_top]; rw [Nat.mul_pow]; ring
  have hpEval : p_top.eval n₁ = C_top * (n₁ + 1) ^ D_deg := by
    simp [p_top]
  have hlt := hn₁ n₁ le_rfl
  omega

end Papers.arxiv_1907_04521
