module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Garlík, "Resolution Lower Bounds for
   Refutation Statements", lipics-mfcs-2019-37, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2019.37. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.Resolution.Proof
import CslibFrontier.Logics.Propositional.Resolution.Restrict
import Mathlib.Tactic.Linarith

/-!
# Preliminaries: Resolution with Weakening, Height, and Substitutions

Formalizes the Section 2 Resolution preliminaries of Michal Garlík, *Resolution Lower Bounds for
Refutation Statements* (LIPIcs MFCS 2019, `doi:10.4230/LIPIcs.MFCS.2019.37`) on top of the
canonical `Cslib.Logic.PL` CNF and Resolution carriers from `CslibFrontier`.

## Main definitions

* `Clause.IsNonTaut`, `Clause.IsWeakening`, `Clause.IsResWeakOf`: non-tautological clauses,
  weakening, and resolution-with-weakening steps.
* `ResWeakStep`, `ResWeakProof`, `ResWeakProof.height`, `ResWeakProof.IsRefutation`: resolution
  derivations with weakening and their height (Section 2).
* `LitSubst`, `Literal.subst`, `Clause.subst`, `CNF.substNonTaut`: partial constant-or-literal
  substitutions on CNFs.

## Main results

* `exists_resWeakRefutation_length_le_iff_refutableInSize`: resolution with weakening has the same
  minimum refutation length as `Cslib.Logic.PL.CNF.RefutableInSize`.
* `refutableInSize_append_disjoint`: a resolution refutation of a conjunction of two CNFs on
  disjoint variable sets refutes one of the two conjuncts in no more lines.
* `refutableInSize_substNonTaut`: literal-or-constant substitutions preserve resolution refutation
  length (dropping satisfied and tautological clauses).
* `refutableInSize_of_forall_weakening`: monotonicity under clause weakening.
-/

public section

namespace Papers.lipics_mfcs_2019_37

open Cslib.Logic.PL

variable {V W : Type*}

/-! ### Non-tautological clauses and weakening -/

/-- A clause is non-tautological if it does not contain both polarities of the same variable. -/
@[expose] def Clause.IsNonTaut (c : Clause V) : Prop :=
  ∀ v : V, ¬ ((v, true) ∈ c ∧ (v, false) ∈ c)

/-- Characterization of `Clause.IsNonTaut`. -/
theorem Clause.isNonTaut_iff {c : Clause V} :
    Clause.IsNonTaut c ↔ ∀ v : V, ¬ ((v, true) ∈ c ∧ (v, false) ∈ c) :=
  Iff.rfl

/-- A clause `c` is a weakening of a clause `d` if every literal of `d` appears in `c`. -/
@[expose] def Clause.IsWeakening (c d : Clause V) : Prop :=
  ∀ l ∈ d, l ∈ c

/-- Every clause is a weakening of the empty clause. -/
@[simp] theorem Clause.isWeakening_nil (c : Clause V) : Clause.IsWeakening c [] :=
  fun _ h => nomatch h

/-- A clause `e` is obtained by the resolution-with-weakening rule from `c₁` and `c₂` on `v`. -/
@[expose] def Clause.IsResWeakOf [DecidableEq V] (e c₁ c₂ : Clause V) (v : V) : Prop :=
  (v, true) ∈ c₁ ∧ (v, false) ∈ c₂ ∧ Clause.IsWeakening e (c₁.resolvent c₂ v)

/-- The empty clause is non-tautological. -/
@[simp] theorem Clause.isNonTaut_nil : Clause.IsNonTaut ([] : Clause V) := by
  intro v h
  simp at h

/-- A subclause of a non-tautological clause is non-tautological. -/
theorem Clause.IsNonTaut.of_weakening {c d : Clause V} (hc : Clause.IsNonTaut c)
    (h : Clause.IsWeakening c d) : Clause.IsNonTaut d :=
  fun v ⟨ht, hf⟩ => hc v ⟨h _ ht, h _ hf⟩

/-- A tautological clause evaluates to `true` under every truth assignment. -/
theorem Clause.eval_eq_true_of_not_isNonTaut {c : Clause V} (h : ¬ Clause.IsNonTaut c)
    (σ : V → Bool) : c.eval σ = true := by
  unfold Clause.IsNonTaut at h
  push Not at h
  obtain ⟨v, ht, hf⟩ := h
  rw [Clause.eval_eq_true_iff]
  cases hv : σ v
  · exact ⟨(v, false), hf, hv⟩
  · exact ⟨(v, true), ht, hv⟩

/-- Removing tautological clauses from a CNF preserves satisfiability. -/
theorem CNF.satisfiable_filter_isNonTaut [DecidableEq V] (φ : CNF V) :
    CNF.Satisfiable (φ.filter fun c => decide (∀ l ∈ c, l.negate ∉ c)) ↔ φ.Satisfiable := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, (CNF.eval_eq_true_iff σ φ).2 fun c hc => ?_⟩
    by_cases hnt : Clause.IsNonTaut c
    · have hdec : ∀ l ∈ c, l.negate ∉ c := by
        rintro ⟨v, b⟩ hlb hneg
        cases b
        · exact hnt v ⟨hneg, hlb⟩
        · exact hnt v ⟨hlb, hneg⟩
      exact (CNF.eval_eq_true_iff σ _).1 hσ c (List.mem_filter.2 ⟨hc, decide_eq_true hdec⟩)
    · exact Clause.eval_eq_true_of_not_isNonTaut hnt σ
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, (CNF.eval_eq_true_iff σ _).2 fun c hc => ?_⟩
    exact (CNF.eval_eq_true_iff σ φ).1 hσ c (List.mem_filter.1 hc).1

/-! ### Resolution derivations with weakening and height -/

/-- A single justification step in a forward-indexed resolution-with-weakening derivation. -/
inductive ResWeakStep (V : Type*)
  /-- Line `u` is a weakening of an axiom clause `d` of the formula. -/
  | ax (d : Clause V)
  /-- Line `u` is a weakening of the resolvent of earlier lines `v` and `w` on variable `x`. -/
  | res (v w : ℕ) (x : V)

/-- A forward-indexed resolution derivation with weakening from `φ`, recording explicit
justifications so that line heights are uniquely determined. -/
structure ResWeakProof [DecidableEq V] (φ : CNF V) where
  /-- The sequence of derived clauses. -/
  clauses : List (Clause V)
  /-- Justification for each line index. -/
  steps : Fin clauses.length → ResWeakStep V
  /-- Every line is validly justified by its step. -/
  valid : ∀ u : Fin clauses.length,
    match steps u with
    | .ax d => d ∈ φ ∧ Clause.IsWeakening clauses[u] d
    | .res v w x =>
        ∃ (hv : v < u.val) (hw : w < u.val),
          Clause.IsResWeakOf clauses[u]
            (clauses[v]'(hv.trans u.isLt)) (clauses[w]'(hw.trans u.isLt)) x

/-- The height of line `u` in a resolution-with-weakening proof: `1` for axiom weakenings and
`1 + max (height v) (height w)` for resolution steps. -/
def ResWeakProof.heightAt [DecidableEq V] {φ : CNF V} (π : ResWeakProof φ) :
    Fin π.clauses.length → ℕ :=
  fun u => go u.val u.isLt
where
  go : ∀ (i : ℕ), i < π.clauses.length → ℕ := fun i hi =>
    match π.steps ⟨i, hi⟩ with
    | .ax _ => 1
    | .res v w _ =>
      if hv : v < i then
        if hw : w < i then
          1 + max (go v (hv.trans hi)) (go w (hw.trans hi))
        else 1
      else 1

/-- The height of a resolution-with-weakening proof is the maximum height of its lines. -/
def ResWeakProof.height [DecidableEq V] {φ : CNF V} (π : ResWeakProof φ) : ℕ :=
  (List.finRange π.clauses.length).foldl (fun acc u => max acc (π.heightAt u)) 0

/-- Height at an axiom line is `1`. -/
theorem ResWeakProof.heightAt_ax [DecidableEq V] {φ : CNF V} (π : ResWeakProof φ)
    {u : Fin π.clauses.length} {d : Clause V} (h : π.steps u = .ax d) :
    π.heightAt u = 1 := by
  unfold ResWeakProof.heightAt ResWeakProof.heightAt.go
  simp [h]

/-- Height at a resolution line is `1 + max` of the heights of its two premises. -/
theorem ResWeakProof.heightAt_res [DecidableEq V] {φ : CNF V} (π : ResWeakProof φ)
    {u : Fin π.clauses.length} {v w : ℕ} {x : V} (h : π.steps u = .res v w x) :
    ∃ (hv : v < u.val) (hw : w < u.val),
      π.heightAt u =
        1 + max (π.heightAt ⟨v, hv.trans u.isLt⟩) (π.heightAt ⟨w, hw.trans u.isLt⟩) := by
  have hval := π.valid u
  rw [h] at hval
  obtain ⟨hv, hw, _⟩ := hval
  refine ⟨hv, hw, ?_⟩
  unfold ResWeakProof.heightAt
  conv_lhs => unfold ResWeakProof.heightAt.go
  simp [h, hv, hw]

/-- Every line has height at least `1`. -/
theorem ResWeakProof.one_le_heightAt [DecidableEq V] {φ : CNF V} (π : ResWeakProof φ)
    (u : Fin π.clauses.length) : 1 ≤ π.heightAt u := by
  cases h : π.steps u with
  | ax d => rw [π.heightAt_ax h]
  | res v w x =>
    obtain ⟨hv, hw, heq⟩ := π.heightAt_res h
    omega

/-- Every line has height at most the proof height. -/
theorem ResWeakProof.heightAt_le_height [DecidableEq V] {φ : CNF V} (π : ResWeakProof φ)
    (u : Fin π.clauses.length) : π.heightAt u ≤ π.height := by
  unfold ResWeakProof.height
  have hfold : ∀ (l : List (Fin π.clauses.length)) (init : ℕ),
      init ≤ l.foldl (fun acc x => max acc (π.heightAt x)) init ∧
      ∀ x ∈ l, π.heightAt x ≤ l.foldl (fun acc y => max acc (π.heightAt y)) init := by
    intro l
    induction l with
    | nil => intro init; exact ⟨le_rfl, by simp⟩
    | cons a l ih =>
      intro init
      obtain ⟨h1, h2⟩ := ih (max init (π.heightAt a))
      refine ⟨(le_max_left _ _).trans h1, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact (le_max_right _ _).trans h1
      · exact h2 x hx
  exact (hfold _ 0).2 u (List.mem_finRange u)

/-- If every line has height at most `b`, then the proof has height at most `b`. -/
theorem ResWeakProof.height_le_of_forall [DecidableEq V] {φ : CNF V} (π : ResWeakProof φ)
    {b : ℕ} (hb : ∀ u : Fin π.clauses.length, π.heightAt u ≤ b) : π.height ≤ b := by
  unfold ResWeakProof.height
  have hfold : ∀ (l : List (Fin π.clauses.length)) (init : ℕ), init ≤ b →
      l.foldl (fun acc x => max acc (π.heightAt x)) init ≤ b := by
    intro l
    induction l with
    | nil => intro init hinit; exact hinit
    | cons a l ih =>
      intro init hinit
      exact ih (max init (π.heightAt a)) (max_le hinit (hb a))
  exact hfold _ 0 (Nat.zero_le b)

/-- A resolution-with-weakening refutation ends with the empty clause. -/
@[expose] def ResWeakProof.IsRefutation [DecidableEq V] {φ : CNF V} (π : ResWeakProof φ) : Prop :=
  ∃ h : π.clauses ≠ [], π.clauses.getLast h = []

/-- Helper: drop prefix lines of a `CNF.IsProof` until a chosen clause `c` is at the head. -/
private theorem isProof_exists_head [DecidableEq V] {φ : CNF V} {ls : List (Clause V)}
    {c : Clause V} (h : φ.IsProof ls) (hc : c ∈ ls) :
    ∃ ls', φ.IsProof (c :: ls') ∧ (c :: ls').length ≤ ls.length := by
  induction h with
  | nil => simp at hc
  | @mem ls d h' hd ih =>
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨ls, h'.mem hd, le_rfl⟩
    · obtain ⟨ls', hls', hlen⟩ := ih hc
      exact ⟨ls', hls', Nat.le_succ_of_le hlen⟩
  | @resolvent ls c₁ c₂ v h' h₁ h₂ hv₁ hv₂ ih =>
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨ls, h'.resolvent v h₁ h₂ hv₁ hv₂, le_rfl⟩
    · obtain ⟨ls', hls', hlen⟩ := ih hc
      exact ⟨ls', hls', Nat.le_succ_of_le hlen⟩

/-- Helper: a `CNF.IsProof` of length `n` reverses to a `ResWeakProof` with the same clauses. -/
private theorem resWeakProof_of_isProof [DecidableEq V] {φ : CNF V} {ls : List (Clause V)}
    (h : φ.IsProof ls) :
    ∃ π : ResWeakProof φ, π.clauses = ls.reverse := by
  induction h with
  | nil =>
    exact ⟨⟨[], fun u => Fin.elim0 u, fun u => Fin.elim0 u⟩, rfl⟩
  | @mem ls c h' hc ih =>
    obtain ⟨π, hπ⟩ := ih
    classical
    refine ⟨⟨π.clauses ++ [c], fun u =>
      if hu : u.val < π.clauses.length then π.steps ⟨u.val, hu⟩ else .ax c, ?_⟩,
      by simp [hπ]⟩
    intro u
    by_cases hu : u.val < π.clauses.length
    · simp only [hu, ↓reduceDIte]
      have hval := π.valid ⟨u.val, hu⟩
      cases hs : π.steps ⟨u.val, hu⟩ with
      | ax d =>
        rw [hs] at hval
        simpa [List.getElem_append_left hu] using hval
      | res v w x =>
        rw [hs] at hval
        obtain ⟨hv, hw, hres⟩ := hval
        refine ⟨hv, hw, ?_⟩
        have hv' : v < π.clauses.length := hv.trans hu
        have hw' : w < π.clauses.length := hw.trans hu
        simpa [List.getElem_append_left hu, List.getElem_append_left hv',
          List.getElem_append_left hw'] using hres
    · simp only [hu, ↓reduceDIte]
      have heq : u.val = π.clauses.length := by
        have := u.isLt; simp at this; omega
      refine ⟨hc, fun l hl => ?_⟩
      have hget : (π.clauses ++ [c])[u.val] = c := by
        simp [heq]
      simpa [hget] using hl
  | @resolvent ls c₁ c₂ x h' h₁ h₂ hx₁ hx₂ ih =>
    obtain ⟨π, hπ⟩ := ih
    have h₁' : c₁ ∈ π.clauses := by rw [hπ]; exact List.mem_reverse.2 h₁
    have h₂' : c₂ ∈ π.clauses := by rw [hπ]; exact List.mem_reverse.2 h₂
    obtain ⟨v, hv_lt, hv_eq⟩ := List.getElem_of_mem h₁'
    obtain ⟨w, hw_lt, hw_eq⟩ := List.getElem_of_mem h₂'
    classical
    refine ⟨⟨π.clauses ++ [c₁.resolvent c₂ x], fun u =>
      if hu : u.val < π.clauses.length then π.steps ⟨u.val, hu⟩ else .res v w x, ?_⟩,
      by simp [hπ]⟩
    intro u
    by_cases hu : u.val < π.clauses.length
    · simp only [hu, ↓reduceDIte]
      have hval := π.valid ⟨u.val, hu⟩
      cases hs : π.steps ⟨u.val, hu⟩ with
      | ax d =>
        rw [hs] at hval
        simpa [List.getElem_append_left hu] using hval
      | res v' w' x' =>
        rw [hs] at hval
        obtain ⟨hv', hw', hres⟩ := hval
        refine ⟨hv', hw', ?_⟩
        have hv'' : v' < π.clauses.length := hv'.trans hu
        have hw'' : w' < π.clauses.length := hw'.trans hu
        simpa [List.getElem_append_left hu, List.getElem_append_left hv'',
          List.getElem_append_left hw''] using hres
    · simp only [hu, ↓reduceDIte]
      have heq : u.val = π.clauses.length := by
        have := u.isLt; simp at this; omega
      refine ⟨by omega, by omega, ?_⟩
      have hget : (π.clauses ++ [c₁.resolvent c₂ x])[u.val] = c₁.resolvent c₂ x := by
        simp [heq]
      have hgetv : (π.clauses ++ [c₁.resolvent c₂ x])[v]'(by simp; omega) = c₁ := by
        simp [List.getElem_append_left hv_lt, hv_eq]
      have hgetw : (π.clauses ++ [c₁.resolvent c₂ x])[w]'(by simp; omega) = c₂ := by
        simp [List.getElem_append_left hw_lt, hw_eq]
      refine ⟨?_, ?_, fun l hl => ?_⟩
      · simpa [hgetv] using hx₁
      · simpa [hgetw] using hx₂
      · simpa [hget, hgetv, hgetw] using hl

/-- Eliminating weakening from a `ResWeakProof`: every prefix of length `k` yields a `CNF.IsProof`
of length at most `k` containing a subclause of each of the first `k` lines. -/
private theorem isProof_of_resWeakProof_prefix [DecidableEq V] {φ : CNF V} (π : ResWeakProof φ) :
    ∀ k (hk : k ≤ π.clauses.length),
      ∃ ls : List (Clause V), φ.IsProof ls ∧ ls.length ≤ k ∧
        ∀ i (hi : i < k), ∃ c' ∈ ls, Clause.IsWeakening (π.clauses[i]'(hi.trans_le hk)) c' := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨[], .nil, le_rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ k ih =>
    intro hk
    obtain ⟨ls, hls, hlen, hsub⟩ := ih (Nat.le_of_succ_le hk)
    have hval := π.valid ⟨k, hk⟩
    cases hs : π.steps ⟨k, hk⟩ with
    | ax d =>
      rw [hs] at hval
      obtain ⟨hd, hwk⟩ := hval
      refine ⟨d :: ls, hls.mem hd, by simp; omega, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
      · obtain ⟨c', hc', hc'w⟩ := hsub i hlt
        exact ⟨c', List.mem_cons_of_mem _ hc', hc'w⟩
      · exact ⟨d, List.mem_cons_self, hwk⟩
    | res v w x =>
      rw [hs] at hval
      obtain ⟨hv, hw, hx₁, hx₂, hwk⟩ := hval
      obtain ⟨c₁', hc₁', hsub₁⟩ := hsub v hv
      obtain ⟨c₂', hc₂', hsub₂⟩ := hsub w hw
      by_cases hx₁' : (x, true) ∈ c₁'
      · by_cases hx₂' : (x, false) ∈ c₂'
        · refine ⟨c₁'.resolvent c₂' x :: ls, hls.resolvent x hc₁' hc₂' hx₁' hx₂',
            by simp; omega, fun i hi => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
          · obtain ⟨c', hc', hc'w⟩ := hsub i hlt
            exact ⟨c', List.mem_cons_of_mem _ hc', hc'w⟩
          · refine ⟨c₁'.resolvent c₂' x, List.mem_cons_self, fun l hl => ?_⟩
            exact hwk l (Clause.resolvent_subset_resolvent hsub₁ hsub₂ l hl)
        · refine ⟨ls, hls, by omega, fun i hi => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
          · exact hsub i hlt
          · exact ⟨c₂', hc₂', fun l hl => hwk l (Clause.subset_resolvent_right hsub₂ hx₂' l hl)⟩
      · refine ⟨ls, hls, by omega, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
        · exact hsub i hlt
        · exact ⟨c₁', hc₁', fun l hl => hwk l (Clause.subset_resolvent_left hsub₁ hx₁' l hl)⟩

/-- **Weakening elimination**: a CNF has a resolution-with-weakening refutation of length at most
`L` if and only if it is refutable in size `L` in `Cslib.Logic.PL.CNF.RefutableInSize`. -/
theorem exists_resWeakRefutation_length_le_iff_refutableInSize [DecidableEq V] {φ : CNF V}
    {L : ℕ} :
    (∃ π : ResWeakProof φ, π.IsRefutation ∧ π.clauses.length ≤ L) ↔ φ.RefutableInSize L := by
  constructor
  · rintro ⟨π, ⟨hne, hlast⟩, hlen⟩
    obtain ⟨ls, hls, hls_len, hsub⟩ := isProof_of_resWeakProof_prefix π π.clauses.length le_rfl
    have hpos : 0 < π.clauses.length := List.length_pos_of_ne_nil hne
    have hidx : π.clauses.length - 1 < π.clauses.length := Nat.sub_lt hpos Nat.one_pos
    obtain ⟨c', hc', hc'w⟩ := hsub (π.clauses.length - 1) hidx
    have hgetLast : π.clauses[π.clauses.length - 1] = [] := by
      rw [← List.getLast_eq_getElem hne]
      exact hlast
    have hc'nil : c' = [] := by
      cases c' with
      | nil => rfl
      | cons l rest =>
        have : l ∈ ([] : Clause V) := hgetLast ▸ hc'w l List.mem_cons_self
        simp at this
    exact ⟨ls, hls, hc'nil ▸ hc', hls_len.trans hlen⟩
  · rintro ⟨ls, hls, hnil, hlen⟩
    obtain ⟨ls', hls', hls'_len⟩ := isProof_exists_head hls hnil
    obtain ⟨π, hπ⟩ := resWeakProof_of_isProof hls'
    refine ⟨π, ⟨?_, ?_⟩, ?_⟩
    · rw [hπ]; simp
    · simp only [hπ, List.reverse_cons, List.getLast_append_singleton]
    · rw [hπ, List.length_reverse]
      exact hls'_len.trans hlen

/-! ### Disjoint-variable splitting and literal substitutions for Resolution -/

/-- **Disjoint-variable splitting**: if `φ₁` and `φ₂` share no variables, any resolution refutation
of `φ₁ ++ φ₂` yields a resolution refutation of `φ₁` or of `φ₂` in no more lines. -/
theorem refutableInSize_append_disjoint [DecidableEq V] {φ₁ φ₂ : CNF V} {L : ℕ}
    (hdisj : ∀ v ∈ φ₁.vars, v ∉ φ₂.vars) (href : (φ₁ ++ φ₂).RefutableInSize L) :
    φ₁.RefutableInSize L ∨ φ₂.RefutableInSize L := by
  obtain ⟨ls, hls, hnil, hlen⟩ := href
  have hsplit : ∀ {ls' : List (Clause V)}, (φ₁ ++ φ₂).IsProof ls' →
      ∃ (ls₁ ls₂ : List (Clause V)),
        φ₁.IsProof ls₁ ∧ φ₂.IsProof ls₂ ∧ ls₁.length + ls₂.length ≤ ls'.length ∧
        ∀ c ∈ ls', c ∈ ls₁ ∨ c ∈ ls₂ := by
    intro ls' h
    induction h with
    | nil => exact ⟨[], [], .nil, .nil, le_rfl, by simp⟩
    | @mem ls' c h' hc ih =>
      obtain ⟨ls₁, ls₂, h₁, h₂, hlen', hmem⟩ := ih
      rcases List.mem_append.1 hc with hc₁ | hc₂
      · refine ⟨c :: ls₁, ls₂, h₁.mem hc₁, h₂, by simp; omega, fun d hd => ?_⟩
        rcases List.mem_cons.1 hd with rfl | hd
        · exact Or.inl List.mem_cons_self
        · exact (hmem d hd).imp (List.mem_cons_of_mem _) id
      · refine ⟨ls₁, c :: ls₂, h₁, h₂.mem hc₂, by simp; omega, fun d hd => ?_⟩
        rcases List.mem_cons.1 hd with rfl | hd
        · exact Or.inr List.mem_cons_self
        · exact (hmem d hd).imp id (List.mem_cons_of_mem _)
    | @resolvent ls' c₁ c₂ v h' hc₁ hc₂ hv₁ hv₂ ih =>
      obtain ⟨ls₁, ls₂, h₁, h₂, hlen', hmem⟩ := ih
      rcases hmem c₁ hc₁ with hc₁' | hc₁' <;> rcases hmem c₂ hc₂ with hc₂' | hc₂'
      · refine ⟨c₁.resolvent c₂ v :: ls₁, ls₂, h₁.resolvent v hc₁' hc₂' hv₁ hv₂, h₂,
          by simp; omega, fun d hd => ?_⟩
        rcases List.mem_cons.1 hd with rfl | hd
        · exact Or.inl List.mem_cons_self
        · exact (hmem d hd).imp (List.mem_cons_of_mem _) id
      · exfalso
        exact hdisj v (h₁.fst_mem_vars hc₁' hv₁) (h₂.fst_mem_vars hc₂' hv₂)
      · exfalso
        exact hdisj v (h₁.fst_mem_vars hc₂' hv₂) (h₂.fst_mem_vars hc₁' hv₁)
      · refine ⟨ls₁, c₁.resolvent c₂ v :: ls₂, h₁, h₂.resolvent v hc₁' hc₂' hv₁ hv₂,
          by simp; omega, fun d hd => ?_⟩
        rcases List.mem_cons.1 hd with rfl | hd
        · exact Or.inr List.mem_cons_self
        · exact (hmem d hd).imp id (List.mem_cons_of_mem _)
  obtain ⟨ls₁, ls₂, h₁, h₂, hsum, hmem⟩ := hsplit hls
  rcases hmem [] hnil with hnil₁ | hnil₂
  · exact Or.inl ⟨ls₁, h₁, hnil₁, by omega⟩
  · exact Or.inr ⟨ls₂, h₂, hnil₂, by omega⟩

/-- A substitution mapping each variable in `V` either to a constant `Bool` (`Sum.inl b`) or to a
literal over `W` (`Sum.inr l`). -/
abbrev LitSubst (V W : Type*) : Type _ := V → Sum Bool (Literal W)

/-- Apply a substitution `τ` to a literal `(v, b)`. -/
def Literal.subst (τ : LitSubst V W) (l : Literal V) : Sum Bool (Literal W) :=
  match τ l.1 with
  | .inl b => .inl (b == l.2)
  | .inr l' => .inr (if l.2 then l' else l'.negate)

/-- Whether a clause `c` is satisfied by the constant part of `τ`. -/
def Clause.isSatBySubst (τ : LitSubst V W) (c : Clause V) : Bool :=
  c.any fun l =>
    match Literal.subst τ l with
    | .inl true => true
    | _ => false

/-- The residual clause after applying `τ` to a clause not satisfied by `τ`, dropping falsified
literals. -/
def Clause.subst (τ : LitSubst V W) (c : Clause V) : Clause W :=
  c.filterMap fun l =>
    match Literal.subst τ l with
    | .inr l' => some l'
    | .inl _ => none

/-- Decidable non-tautology test on a clause. -/
def Clause.isNonTautBool [DecidableEq V] (c : Clause V) : Bool :=
  c.all fun l => decide (l.negate ∉ c)

/-- `Clause.isNonTautBool c = true` iff `Clause.IsNonTaut c`. -/
theorem Clause.isNonTautBool_eq_true_iff [DecidableEq V] (c : Clause V) :
    Clause.isNonTautBool c = true ↔ Clause.IsNonTaut c := by
  simp only [Clause.isNonTautBool, List.all_eq_true, decide_eq_true_eq, Clause.IsNonTaut]
  constructor
  · intro h v ⟨ht, hf⟩
    exact h (v, true) ht hf
  · rintro h ⟨v, b⟩ hlb hneg
    cases b
    · exact h v ⟨hneg, hlb⟩
    · exact h v ⟨hlb, hneg⟩

/-- Applying `τ` to a CNF: drop clauses satisfied by the constant part of `τ` and drop clauses that
become tautological. -/
def CNF.substNonTaut [DecidableEq W] (φ : CNF V) (τ : LitSubst V W) : CNF W :=
  ((φ.filter fun c => !Clause.isSatBySubst τ c).map (Clause.subst τ)).filter Clause.isNonTautBool

/-- Value of `Literal.subst` when `τ v = Sum.inl b'`. -/
theorem Literal.subst_of_eq_inl {τ : LitSubst V W} {v : V} {b b' : Bool}
    (h : τ v = .inl b') : Literal.subst τ (v, b) = .inl (b' == b) := by
  simp [Literal.subst, h]

/-- Value of `Literal.subst` when `τ v = Sum.inr l'`. -/
theorem Literal.subst_of_eq_inr {τ : LitSubst V W} {v : V} {b : Bool} {l' : Literal W}
    (h : τ v = .inr l') : Literal.subst τ (v, b) = .inr (if b then l' else l'.negate) := by
  simp [Literal.subst, h]

/-- Substituting into the empty clause gives the empty clause. -/
@[simp] theorem Clause.subst_nil (τ : LitSubst V W) : Clause.subst τ [] = [] := by
  simp [Clause.subst]

/-- Substituting into `l :: c` when `l` maps to a constant drops `l`. -/
theorem Clause.subst_cons_of_inl {τ : LitSubst V W} {l : Literal V} {c : Clause V} {b : Bool}
    (h : Literal.subst τ l = .inl b) : Clause.subst τ (l :: c) = Clause.subst τ c := by
  simp [Clause.subst, h]

/-- Substituting into `l :: c` when `l` maps to a literal `l'` prepends `l'`. -/
theorem Clause.subst_cons_of_inr {τ : LitSubst V W} {l : Literal V} {c : Clause V}
    {l' : Literal W} (h : Literal.subst τ l = .inr l') :
    Clause.subst τ (l :: c) = l' :: Clause.subst τ c := by
  simp [Clause.subst, h]

/-- Membership in `CNF.substNonTaut φ τ`. -/
theorem CNF.mem_substNonTaut [DecidableEq W] {φ : CNF V} {τ : LitSubst V W} {d : Clause W} :
    d ∈ CNF.substNonTaut φ τ ↔
      (∃ c ∈ φ, Clause.isSatBySubst τ c = false ∧ Clause.subst τ c = d) ∧ Clause.IsNonTaut d := by
  simp only [CNF.substNonTaut, List.mem_filter, List.mem_map, Bool.not_eq_true',
    Clause.isNonTautBool_eq_true_iff]
  constructor
  · rintro ⟨⟨c, ⟨hc, hsat⟩, rfl⟩, hnt⟩
    exact ⟨⟨c, hc, hsat, rfl⟩, hnt⟩
  · rintro ⟨⟨c, hc, hsat, rfl⟩, hnt⟩
    exact ⟨⟨c, ⟨hc, hsat⟩, rfl⟩, hnt⟩

/-- Membership in `Clause.subst τ c`. -/
theorem Clause.mem_subst {τ : LitSubst V W} {c : Clause V} {l' : Literal W} :
    l' ∈ Clause.subst τ c ↔ ∃ l ∈ c, Literal.subst τ l = .inr l' := by
  simp only [Clause.subst, List.mem_filterMap]
  constructor
  · rintro ⟨l, hl, h⟩
    cases hs : Literal.subst τ l with
    | inl b => simp [hs] at h
    | inr l'' =>
      simp only [hs, Option.some.injEq] at h
      exact ⟨l, hl, by rw [hs, h]⟩
  · rintro ⟨l, hl, hs⟩
    exact ⟨l, hl, by simp [hs]⟩

/-- Negating a literal commutes with `Literal.subst`. -/
theorem Literal.subst_negate (τ : LitSubst V W) (l : Literal V) :
    Literal.subst τ l.negate =
      match Literal.subst τ l with
      | .inl b => .inl (!b)
      | .inr l' => .inr l'.negate := by
  obtain ⟨v, b⟩ := l
  simp only [Literal.subst, Std.Sat.Literal.negate]
  cases τ v with
  | inl b' => cases b <;> cases b' <;> rfl
  | inr l' => cases b <;> simp

/-- `Clause.isSatBySubst τ c = true` iff some literal of `c` substitutes to `.inl true`. -/
theorem Clause.isSatBySubst_eq_true_iff {τ : LitSubst V W} {c : Clause V} :
    Clause.isSatBySubst τ c = true ↔ ∃ l ∈ c, Literal.subst τ l = .inl true := by
  simp only [Clause.isSatBySubst, List.any_eq_true]
  constructor
  · rintro ⟨l, hl, h⟩
    cases hs : Literal.subst τ l with
    | inl b =>
      cases b
      · simp [hs] at h
      · exact ⟨l, hl, hs⟩
    | inr _ => simp [hs] at h
  · rintro ⟨l, hl, hs⟩
    exact ⟨l, hl, by simp [hs]⟩

/-- A literal substitution transforms a resolution proof into a resolution proof from the
substituted non-tautological formula, keeping non-tautological subclauses of all non-satisfied
lines. -/
private theorem isProof_of_subst [DecidableEq V] [DecidableEq W] {φ : CNF V} {ls : List (Clause V)}
    (h : φ.IsProof ls) (τ : LitSubst V W) :
    ∃ ls' : List (Clause W), (CNF.substNonTaut φ τ).IsProof ls' ∧ ls'.length ≤ ls.length ∧
      ∀ c ∈ ls, Clause.isSatBySubst τ c = false → Clause.IsNonTaut (Clause.subst τ c) →
        ∃ c' ∈ ls', Clause.IsWeakening (Clause.subst τ c) c' := by
  induction h with
  | nil => exact ⟨[], .nil, le_rfl, by simp⟩
  | @mem ls c h' hc ih =>
    obtain ⟨ls', hls', hlen, hsub⟩ := ih
    by_cases hsat : Clause.isSatBySubst τ c = false
    · by_cases hnt : Clause.IsNonTaut (Clause.subst τ c)
      · have hc' : Clause.subst τ c ∈ CNF.substNonTaut φ τ := by
          simp only [CNF.substNonTaut, List.mem_filter, List.mem_map, Bool.not_eq_true']
          exact ⟨⟨c, ⟨hc, hsat⟩, rfl⟩, (Clause.isNonTautBool_eq_true_iff _).2 hnt⟩
        refine ⟨Clause.subst τ c :: ls', hls'.mem hc', by simp; omega, fun d hd hd_sat hd_nt => ?_⟩
        rcases List.mem_cons.1 hd with heq | hd
        · subst heq; exact ⟨Clause.subst τ d, List.mem_cons_self, fun _ hl => hl⟩
        · obtain ⟨c', hc'm, hc'w⟩ := hsub d hd hd_sat hd_nt
          exact ⟨c', List.mem_cons_of_mem _ hc'm, hc'w⟩
      · refine ⟨ls', hls', by simp; omega, fun d hd hd_sat hd_nt => ?_⟩
        rcases List.mem_cons.1 hd with rfl | hd
        · exact absurd hd_nt hnt
        · exact hsub d hd hd_sat hd_nt
    · refine ⟨ls', hls', by simp; omega, fun d hd hd_sat hd_nt => ?_⟩
      rcases List.mem_cons.1 hd with rfl | hd
      · exact absurd hd_sat hsat
      · exact hsub d hd hd_sat hd_nt
  | @resolvent ls c₁ c₂ v h' hc₁ hc₂ hv₁ hv₂ ih =>
    obtain ⟨ls', hls', hlen, hsub⟩ := ih
    let r := c₁.resolvent c₂ v
    have hkeep : ∀ (c' : Clause W), c' ∈ ls' →
        (Clause.isSatBySubst τ r = false → Clause.IsNonTaut (Clause.subst τ r) →
          Clause.IsWeakening (Clause.subst τ r) c') →
        ∃ ls'' : List (Clause W), (CNF.substNonTaut φ τ).IsProof ls'' ∧
          ls''.length ≤ (r :: ls).length ∧
          ∀ d ∈ r :: ls, Clause.isSatBySubst τ d = false →
            Clause.IsNonTaut (Clause.subst τ d) →
            ∃ d' ∈ ls'', Clause.IsWeakening (Clause.subst τ d) d' := by
      intro c' hc' hw
      refine ⟨ls', hls', by simp; omega, fun d hd hd_sat hd_nt => ?_⟩
      rcases List.mem_cons.1 hd with rfl | hd
      · exact ⟨c', hc', hw hd_sat hd_nt⟩
      · exact hsub d hd hd_sat hd_nt
    by_cases hsatr : Clause.isSatBySubst τ r = false
    · by_cases hntr : Clause.IsNonTaut (Clause.subst τ r)
      · have hnot_sat_left : ∀ l ∈ c₁, l ≠ (v, true) → Literal.subst τ l ≠ .inl true := by
          intro l hl hne hs
          have : Clause.isSatBySubst τ r = true :=
            Clause.isSatBySubst_eq_true_iff.2 ⟨l, Clause.mem_resolvent.2 (Or.inl ⟨hl, hne⟩), hs⟩
          simp [hsatr] at this
        have hnot_sat_right : ∀ l ∈ c₂, l ≠ (v, false) → Literal.subst τ l ≠ .inl true := by
          intro l hl hne hs
          have : Clause.isSatBySubst τ r = true :=
            Clause.isSatBySubst_eq_true_iff.2 ⟨l, Clause.mem_resolvent.2 (Or.inr ⟨hl, hne⟩), hs⟩
          simp [hsatr] at this
        cases hτv : τ v with
        | inl b =>
          cases b
          · have hsat₁ : Clause.isSatBySubst τ c₁ = false := by
              rw [Bool.eq_false_iff]
              intro hs
              obtain ⟨l, hl, hsl⟩ := Clause.isSatBySubst_eq_true_iff.1 hs
              by_cases hlv : l = (v, true)
              · subst hlv; simp [Literal.subst, hτv] at hsl
              · exact hnot_sat_left l hl hlv hsl
            have hsub₁r : Clause.IsWeakening (Clause.subst τ r) (Clause.subst τ c₁) := by
              intro l' hl'
              obtain ⟨l, hl, hsl⟩ := Clause.mem_subst.1 hl'
              have hne : l ≠ (v, true) := by
                rintro rfl; simp [Literal.subst, hτv] at hsl
              exact Clause.mem_subst.2 ⟨l, Clause.mem_resolvent.2 (Or.inl ⟨hl, hne⟩), hsl⟩
            obtain ⟨c₁', hc₁'m, hc₁'w⟩ := hsub c₁ hc₁ hsat₁ (hntr.of_weakening hsub₁r)
            exact hkeep c₁' hc₁'m fun _ _ l hl => hsub₁r l (hc₁'w l hl)
          · have hsat₂ : Clause.isSatBySubst τ c₂ = false := by
              rw [Bool.eq_false_iff]
              intro hs
              obtain ⟨l, hl, hsl⟩ := Clause.isSatBySubst_eq_true_iff.1 hs
              by_cases hlv : l = (v, false)
              · subst hlv; simp [Literal.subst, hτv] at hsl
              · exact hnot_sat_right l hl hlv hsl
            have hsub₂r : Clause.IsWeakening (Clause.subst τ r) (Clause.subst τ c₂) := by
              intro l' hl'
              obtain ⟨l, hl, hsl⟩ := Clause.mem_subst.1 hl'
              have hne : l ≠ (v, false) := by
                rintro rfl; simp [Literal.subst, hτv] at hsl
              exact Clause.mem_subst.2 ⟨l, Clause.mem_resolvent.2 (Or.inr ⟨hl, hne⟩), hsl⟩
            obtain ⟨c₂', hc₂'m, hc₂'w⟩ := hsub c₂ hc₂ hsat₂ (hntr.of_weakening hsub₂r)
            exact hkeep c₂' hc₂'m fun _ _ l hl => hsub₂r l (hc₂'w l hl)
        | inr lw =>
          obtain ⟨w, p⟩ := lw
          have hsat₁ : Clause.isSatBySubst τ c₁ = false := by
            rw [Bool.eq_false_iff]
            intro hs
            obtain ⟨l, hl, hsl⟩ := Clause.isSatBySubst_eq_true_iff.1 hs
            by_cases hlv : l = (v, true)
            · subst hlv; simp [Literal.subst, hτv] at hsl
            · exact hnot_sat_left l hl hlv hsl
          have hsat₂ : Clause.isSatBySubst τ c₂ = false := by
            rw [Bool.eq_false_iff]
            intro hs
            obtain ⟨l, hl, hsl⟩ := Clause.isSatBySubst_eq_true_iff.1 hs
            by_cases hlv : l = (v, false)
            · subst hlv; simp [Literal.subst, hτv] at hsl
            · exact hnot_sat_right l hl hlv hsl
          have hsub₁_other : ∀ l' ∈ Clause.subst τ c₁, l' ≠ (w, p) → l' ∈ Clause.subst τ r := by
            intro l' hl' hne
            obtain ⟨l, hl, hsl⟩ := Clause.mem_subst.1 hl'
            have hlv : l ≠ (v, true) := by
              rintro rfl; simp [Literal.subst, hτv] at hsl; exact hne hsl.symm
            exact Clause.mem_subst.2 ⟨l, Clause.mem_resolvent.2 (Or.inl ⟨hl, hlv⟩), hsl⟩
          have hsub₂_other : ∀ l' ∈ Clause.subst τ c₂, l' ≠ (w, !p) → l' ∈ Clause.subst τ r := by
            intro l' hl' hne
            obtain ⟨l, hl, hsl⟩ := Clause.mem_subst.1 hl'
            have hlv : l ≠ (v, false) := by
              rintro rfl
              simp [Literal.subst, hτv, Std.Sat.Literal.negate] at hsl
              exact hne hsl.symm
            exact Clause.mem_subst.2 ⟨l, Clause.mem_resolvent.2 (Or.inr ⟨hl, hlv⟩), hsl⟩
          by_cases hnt₁ : Clause.IsNonTaut (Clause.subst τ c₁)
          · by_cases hnt₂ : Clause.IsNonTaut (Clause.subst τ c₂)
            · obtain ⟨c₁', hc₁'m, hc₁'w⟩ := hsub c₁ hc₁ hsat₁ hnt₁
              obtain ⟨c₂', hc₂'m, hc₂'w⟩ := hsub c₂ hc₂ hsat₂ hnt₂
              by_cases hw₁ : (w, p) ∈ c₁'
              · by_cases hw₂ : (w, !p) ∈ c₂'
                · cases p
                  · have hres_sub : Clause.IsWeakening (Clause.subst τ r)
                        (c₂'.resolvent c₁' w) := by
                      intro l' hl'
                      rcases Clause.mem_resolvent.1 hl' with ⟨hl', hne⟩ | ⟨hl', hne⟩
                      · exact hsub₂_other l' (hc₂'w l' hl') hne
                      · exact hsub₁_other l' (hc₁'w l' hl') hne
                    refine ⟨c₂'.resolvent c₁' w :: ls',
                      hls'.resolvent w hc₂'m hc₁'m hw₂ hw₁, by simp; omega,
                      fun d hd hd_sat hd_nt => ?_⟩
                    rcases List.mem_cons.1 hd with rfl | hd
                    · exact ⟨_, List.mem_cons_self, hres_sub⟩
                    · obtain ⟨d', hd'm, hd'w⟩ := hsub d hd hd_sat hd_nt
                      exact ⟨d', List.mem_cons_of_mem _ hd'm, hd'w⟩
                  · have hres_sub : Clause.IsWeakening (Clause.subst τ r)
                        (c₁'.resolvent c₂' w) := by
                      intro l' hl'
                      rcases Clause.mem_resolvent.1 hl' with ⟨hl', hne⟩ | ⟨hl', hne⟩
                      · exact hsub₁_other l' (hc₁'w l' hl') hne
                      · exact hsub₂_other l' (hc₂'w l' hl') hne
                    refine ⟨c₁'.resolvent c₂' w :: ls',
                      hls'.resolvent w hc₁'m hc₂'m hw₁ hw₂, by simp; omega,
                      fun d hd hd_sat hd_nt => ?_⟩
                    rcases List.mem_cons.1 hd with rfl | hd
                    · exact ⟨_, List.mem_cons_self, hres_sub⟩
                    · obtain ⟨d', hd'm, hd'w⟩ := hsub d hd hd_sat hd_nt
                      exact ⟨d', List.mem_cons_of_mem _ hd'm, hd'w⟩
                · exact hkeep c₂' hc₂'m fun _ _ l' hl' =>
                    hsub₂_other l' (hc₂'w l' hl') fun heq => hw₂ (heq ▸ hl')
              · exact hkeep c₁' hc₁'m fun _ _ l' hl' =>
                  hsub₁_other l' (hc₁'w l' hl') fun heq => hw₁ (heq ▸ hl')
            · have hwp_in_r : (w, p) ∈ Clause.subst τ r := by
                unfold Clause.IsNonTaut at hnt₂
                push Not at hnt₂
                obtain ⟨u, hut, huf⟩ := hnt₂
                by_cases huw : u = w
                · subst huw
                  cases p
                  · exact hsub₂_other (u, false) huf (by simp)
                  · exact hsub₂_other (u, true) hut (by simp)
                · exfalso
                  exact hntr u ⟨hsub₂_other _ hut (by simp [huw]),
                    hsub₂_other _ huf (by simp [huw])⟩
              have hsub₁r : Clause.IsWeakening (Clause.subst τ r) (Clause.subst τ c₁) := by
                intro l' hl'
                by_cases heq : l' = (w, p)
                · exact heq ▸ hwp_in_r
                · exact hsub₁_other l' hl' heq
              obtain ⟨c₁', hc₁'m, hc₁'w⟩ := hsub c₁ hc₁ hsat₁ hnt₁
              exact hkeep c₁' hc₁'m fun _ _ l' hl' => hsub₁r l' (hc₁'w l' hl')
          · have hwnp_in_r : (w, !p) ∈ Clause.subst τ r := by
              unfold Clause.IsNonTaut at hnt₁
              push Not at hnt₁
              obtain ⟨u, hut, huf⟩ := hnt₁
              by_cases huw : u = w
              · subst huw
                cases p
                · exact hsub₁_other (u, true) hut (by simp)
                · exact hsub₁_other (u, false) huf (by simp)
              · exfalso
                exact hntr u ⟨hsub₁_other _ hut (by simp [huw]),
                  hsub₁_other _ huf (by simp [huw])⟩
            have hsub₂r : Clause.IsWeakening (Clause.subst τ r) (Clause.subst τ c₂) := by
              intro l' hl'
              by_cases heq : l' = (w, !p)
              · exact heq ▸ hwnp_in_r
              · exact hsub₂_other l' hl' heq
            obtain ⟨c₂', hc₂'m, hc₂'w⟩ := hsub c₂ hc₂ hsat₂ (hntr.of_weakening hsub₂r)
            exact hkeep c₂' hc₂'m fun _ _ l' hl' => hsub₂r l' (hc₂'w l' hl')
      · refine ⟨ls', hls', by simp; omega, fun d hd hd_sat hd_nt => ?_⟩
        rcases List.mem_cons.1 hd with rfl | hd
        · exact absurd hd_nt hntr
        · exact hsub d hd hd_sat hd_nt
    · refine ⟨ls', hls', by simp; omega, fun d hd hd_sat hd_nt => ?_⟩
      rcases List.mem_cons.1 hd with rfl | hd
      · exact absurd hd_sat hsatr
      · exact hsub d hd hd_sat hd_nt

/-- **Literal substitution preserves resolution refutation length**: if `φ` is refutable in `L`
lines, then `CNF.substNonTaut φ τ` is refutable in `L` lines. -/
theorem refutableInSize_substNonTaut [DecidableEq V] [DecidableEq W] {φ : CNF V} {L : ℕ}
    (τ : LitSubst V W) (h : φ.RefutableInSize L) :
    (CNF.substNonTaut φ τ).RefutableInSize L := by
  obtain ⟨ls, hls, hnil, hlen⟩ := h
  obtain ⟨ls', hls', hlen', hsub⟩ := isProof_of_subst hls τ
  have hsat : Clause.isSatBySubst τ [] = false := rfl
  have hnt : Clause.IsNonTaut (Clause.subst τ []) := by
    simp [Clause.subst]
  obtain ⟨c', hc', hc'w⟩ := hsub [] hnil hsat hnt
  have hc'nil : c' = [] := by
    cases c' with
    | nil => rfl
    | cons l rest =>
      have : l ∈ Clause.subst τ ([] : Clause V) := hc'w l List.mem_cons_self
      simp [Clause.subst] at this
  exact ⟨ls', hls', hc'nil ▸ hc', hlen'.trans hlen⟩

/-- Resolution refutation length is monotone under clause-set inclusion up to literal inclusion
(every clause of `ψ` is a weakening of a clause of `φ` gives a refutation of `φ` of no greater
length). -/
theorem refutableInSize_of_forall_weakening [DecidableEq V] {φ ψ : CNF V} {L : ℕ}
    (hsub : ∀ d ∈ ψ, ∃ c ∈ φ, Clause.IsWeakening d c) (href : ψ.RefutableInSize L) :
    φ.RefutableInSize L := by
  obtain ⟨π, hrefπ, hlen⟩ := exists_resWeakRefutation_length_le_iff_refutableInSize.2 href
  have hvalid : ∀ u : Fin π.clauses.length,
      ∃ s : ResWeakStep V,
        match s with
        | .ax d => d ∈ φ ∧ Clause.IsWeakening π.clauses[u] d
        | .res v w x =>
            ∃ (hv : v < u.val) (hw : w < u.val),
              Clause.IsResWeakOf π.clauses[u]
                (π.clauses[v]'(hv.trans u.isLt)) (π.clauses[w]'(hw.trans u.isLt)) x := by
    intro u
    have hv := π.valid u
    cases hs : π.steps u with
    | ax d =>
      rw [hs] at hv
      obtain ⟨c, hc, hwc⟩ := hsub d hv.1
      exact ⟨.ax c, hc, fun l hl => hv.2 l (hwc l hl)⟩
    | res v w x =>
      rw [hs] at hv
      exact ⟨.res v w x, hv⟩
  classical
  refine exists_resWeakRefutation_length_le_iff_refutableInSize.1
    ⟨⟨π.clauses, fun u => (hvalid u).choose, fun u => (hvalid u).choose_spec⟩, hrefπ, hlen⟩

end Papers.lipics_mfcs_2019_37
