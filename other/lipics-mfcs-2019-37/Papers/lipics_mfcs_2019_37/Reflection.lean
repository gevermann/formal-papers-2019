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

public import CslibFrontier.Logics.Propositional.Pigeonhole
public import CslibFrontier.Logics.Propositional.Resolution.Pigeonhole
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.lipics_mfcs_2019_37.Adversary
public import Papers.lipics_mfcs_2019_37.Res2UpperBound
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reflection Principle Lower Bounds and Res(2) Separation (Theorems 3, 4, 22, 23)

Formalizes Section 5 of Michal Garlík, *Resolution Lower Bounds for Refutation Statements*
(LIPIcs MFCS 2019, `doi:10.4230/LIPIcs.MFCS.2019.37`), proving exponential resolution lower bounds
for the reflection principle `SAT^{n, r} ∧ REF_{s, t}^{n, r}` (Theorems 3 and 22) and exponential
separations between `Res(2)` and Resolution for `A_n ∧ REF_{n + 1, p(n)}^{A_n}` (Theorems 4 and 23),
using Haken's exponential resolution lower bound for the pigeonhole principle from
`CslibFrontier.Logics.Propositional.Resolution.Pigeonhole`.

## Main definitions

* `mapCNF`, `disjointConj`: variable-renaming and disjoint-variable conjunction of CNFs.
* `reflSubst`: the combined `(σ_F, τ_F)` literal substitution mapping
  `SAT^{n, r} ∧ REF_{s, t}^{n, r}` onto `F ∧ REF_{s, t}^F` (up to tautologies and literal order).
* `hardPHPFamily`: padded pigeonhole CNF family on `Fin n` with `r` clauses (`r ≥ n ≥ 50 ^ 12`).

## Main results

* `theorem3_reflection_lower_bound`: exponential resolution lower bound `> 2 ^ (n ^ δ)` for
  `SAT^{n, r} ∧ REF_{s, t}^{n, r}` (generalizing Theorems 3 and 22).
* `theorem3_reflection_separation`: Theorems 3 / 22 with `n^c ≥ t` together with the matching
  polynomial-in-`n` `Res(2)` upper bound from Theorem 5.
* `theorem4_res2_separation`: Theorems 4 and 23 (`A_n ∧ REF_{n + 1, p(n)}^{A_n}` exponentially
  separates `Res(2)` from Resolution for every hard polynomial-clause family `{A_n}_{n ≥ 1}`).
* Concrete non-degenerate joint-hypothesis non-vacuity witnesses for Theorems 1–5.
-/

public section

namespace Papers.lipics_mfcs_2019_37

open Cslib.Logic.PL Polynomial

/-! ### Disjoint-variable conjunctions and the `(σ_F, τ_F)` substitution -/

/-- Rename every variable of a CNF `φ` by a map `f : V → W`. -/
@[expose] def mapCNF {V W : Type*} (f : V → W) (φ : CNF V) : CNF W :=
  φ.map (List.map fun l => (f l.1, l.2))

/-- Disjoint-variable conjunction `φ₁ ∧ φ₂` on `Sum V₁ V₂`. -/
@[expose] def disjointConj {V₁ V₂ : Type*} (φ₁ : CNF V₁) (φ₂ : CNF V₂) : CNF (Sum V₁ V₂) :=
  mapCNF Sum.inl φ₁ ++ mapCNF Sum.inr φ₂

private theorem mem_vars_mapCNF {V W : Type*} {f : V → W} {φ : CNF V} {w : W}
    (hw : w ∈ (mapCNF f φ).vars) : ∃ v : V, f v = w := by
  obtain ⟨c', hc', b, hwb⟩ := CNF.mem_vars.1 hw
  obtain ⟨c, _, rfl⟩ := List.mem_map.1 hc'
  obtain ⟨l, _, hl⟩ := List.mem_map.1 hwb
  exact ⟨l.1, (Prod.mk.inj hl).1⟩

/-- Any resolution refutation of `disjointConj φ₁ φ₂` yields a resolution refutation of `φ₁` or
of `φ₂` in no more lines. -/
theorem refutableInSize_disjointConj {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {φ₁ : CNF V₁} {φ₂ : CNF V₂} {L : ℕ}
    (href : (disjointConj φ₁ φ₂).RefutableInSize L) :
    φ₁.RefutableInSize L ∨ φ₂.RefutableInSize L := by
  have hdisj : ∀ w ∈ (mapCNF (Sum.inl (β := V₂)) φ₁).vars,
      w ∉ (mapCNF (Sum.inr (α := V₁)) φ₂).vars := by
    intro w h1 h2
    obtain ⟨v₁, rfl⟩ := mem_vars_mapCNF h1
    obtain ⟨v₂, heq⟩ := mem_vars_mapCNF h2
    exact nomatch heq
  rcases refutableInSize_append_disjoint hdisj href with h1 | h2
  · left
    let τ₁ : LitSubst (Sum V₁ V₂) V₁ := fun x =>
      match x with
      | .inl v => .inr (v, true)
      | .inr _ => .inl false
    have hsub := refutableInSize_substNonTaut τ₁ h1
    refine refutableInSize_of_forall_weakening (fun d hd => ?_) hsub
    obtain ⟨⟨c', hc', _, rfl⟩, _⟩ := CNF.mem_substNonTaut.1 hd
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
    refine ⟨c, hc, fun ⟨v, b⟩ hl => ?_⟩
    rw [Clause.mem_subst]
    refine ⟨(Sum.inl v, b), List.mem_map.2 ⟨(v, b), hl, rfl⟩, ?_⟩
    rw [Literal.subst_of_eq_inr (show τ₁ (Sum.inl v) = .inr (v, true) from rfl)]
    cases b <;> rfl
  · right
    let τ₂ : LitSubst (Sum V₁ V₂) V₂ := fun x =>
      match x with
      | .inl _ => .inl false
      | .inr v => .inr (v, true)
    have hsub := refutableInSize_substNonTaut τ₂ h2
    refine refutableInSize_of_forall_weakening (fun d hd => ?_) hsub
    obtain ⟨⟨c', hc', _, rfl⟩, _⟩ := CNF.mem_substNonTaut.1 hd
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
    refine ⟨c, hc, fun ⟨v, b⟩ hl => ?_⟩
    rw [Clause.mem_subst]
    refine ⟨(Sum.inr v, b), List.mem_map.2 ⟨(v, b), hl, rfl⟩, ?_⟩
    rw [Literal.subst_of_eq_inr (show τ₂ (Sum.inr v) = .inr (v, true) from rfl)]
    cases b <;> rfl

/-- The combined `(σ_F, τ_F)` literal substitution from Section 5, mapping `ReflVar n r s t` to
`Sum (Fin n) (RefVar n r s t)`. -/
def reflSubst {n r s t : ℕ} (F : Fin r → Clause (Fin n)) :
    LitSubst (ReflVar n r s t) (Sum (Fin n) (RefVar n r s t))
  | ReflVar.C m k b => .inl (decide ((k, b) ∈ F m))
  | ReflVar.T k => .inr (.inl k, true)
  | ReflVar.TM m k b => if (k, b) ∈ F m then .inr (.inl k, b) else .inl false
  | ReflVar.ref v => .inr (.inr v, true)

/-- Every surviving non-tautological clause of `reflectionFormula n r s t` under `reflSubst F` is
either an exact clause of `refFormula F s t` lifted to `Sum.inr` or a weakening of `F m` lifted to
`Sum.inl`. -/
theorem substNonTaut_reflectionFormula_weakening {n r s t : ℕ} (F : Fin r → Clause (Fin n))
    {d : Clause (Sum (Fin n) (RefVar n r s t))}
    (hd : d ∈ CNF.substNonTaut (reflectionFormula n r s t) (reflSubst F)) :
    d ∈ disjointConj (cnfOfFamily F) (refFormula F s t) ∨
      ∃ m : Fin r, Clause.IsWeakening d ((F m).map fun l => (Sum.inl l.1, l.2)) := by
  let τ := reflSubst (s := s) (t := t) F
  obtain ⟨⟨c, hc, hsat, rfl⟩, hnt⟩ := CNF.mem_substNonTaut.1 hd
  have hkeep_lit : ∀ (v : RefVar n r s t) (b : Bool),
      Literal.subst τ (ReflVar.ref v, b) = .inr (Sum.inr v, b) := fun v b => by
    rw [Literal.subst_of_eq_inr (show τ (ReflVar.ref v) = .inr (Sum.inr v, true) from rfl)]
    cases b <;> rfl
  have hkeep_ref : ∀ (c₀ : Clause (RefVar n r s t)),
      Clause.subst τ (liftRefClause c₀) = c₀.map fun l => (Sum.inr l.1, l.2) := by
    intro c₀
    induction c₀ with
    | nil => simp [liftRefClause_nil]
    | cons l rest ih =>
      rw [liftRefClause_cons, Clause.subst_cons_of_inr (hkeep_lit l.1 l.2), ih, List.map_cons]
  have hsubst_T : ∀ (k : Fin n) (b : Bool),
      Literal.subst τ (ReflVar.T k, b) = .inr (.inl k, b) := fun k b => by
    rw [Literal.subst_of_eq_inr (show τ (ReflVar.T k) = .inr (.inl k, true) from rfl)]
    cases b <;> rfl
  have hsubst_C : ∀ (m : Fin r) (k : Fin n) (b p : Bool),
      Literal.subst τ (ReflVar.C m k b, p) = .inl (decide ((k, b) ∈ F m) == p) := fun m k b p =>
    Literal.subst_of_eq_inl (show τ (ReflVar.C m k b) = .inl (decide ((k, b) ∈ F m)) from rfl)
  have hsubst_TM_mem : ∀ {m : Fin r} {k : Fin n} {b : Bool}, (k, b) ∈ F m →
      ∀ p : Bool, Literal.subst τ (ReflVar.TM m k b, p) = .inr (.inl k, if p then b else !b) := by
    intro m k b hm p
    have hτ : τ (ReflVar.TM m k b) = .inr (.inl k, b) := by simp [τ, reflSubst, hm]
    rw [Literal.subst_of_eq_inr hτ]
    cases p <;> rfl
  have hsubst_TM_notMem : ∀ {m : Fin r} {k : Fin n} {b : Bool}, (k, b) ∉ F m →
      ∀ p : Bool, Literal.subst τ (ReflVar.TM m k b, p) = .inl (!p) := by
    intro m k b hm p
    have hτ : τ (ReflVar.TM m k b) = .inl false := by simp [τ, reflSubst, hm]
    rw [Literal.subst_of_eq_inl hτ]
    cases p <;> rfl
  rcases mem_reflectionFormula_iff.1 hc with hSat | hRef
  · rcases mem_satFormula_iff.1 hSat with h20 | h21 | h22 | h23
    · obtain ⟨m, rfl⟩ := mem_satClauses20.1 h20
      right
      refine ⟨m, fun l' hl' => ?_⟩
      obtain ⟨⟨k, b⟩, hkb, rfl⟩ := List.mem_map.1 hl'
      rw [Clause.mem_subst]
      exact ⟨(ReflVar.TM m k b, true),
        List.mem_map.2 ⟨(k, b), mem_allLits n (k, b), rfl⟩, by simpa using hsubst_TM_mem hkb true⟩
    · obtain ⟨m, k, rfl⟩ := mem_satClauses21.1 h21
      exfalso
      by_cases hm : (k, true) ∈ F m
      · exact hnt (Sum.inl k)
          ⟨Clause.mem_subst.2 ⟨(ReflVar.T k, true), by simp, hsubst_T k true⟩,
           Clause.mem_subst.2 ⟨(ReflVar.TM m k true, false), List.mem_cons_self,
             by simpa using hsubst_TM_mem hm false⟩⟩
      · have h1 : Literal.subst τ (ReflVar.TM m k true, false) = .inl true :=
          hsubst_TM_notMem hm false
        have htrue : Clause.isSatBySubst τ [(ReflVar.TM m k true, false), (ReflVar.T k, true)] =
            true := Clause.isSatBySubst_eq_true_iff.2 ⟨_, List.mem_cons_self, h1⟩
        dsimp only [τ] at htrue; rw [hsat] at htrue; cases htrue
    · obtain ⟨m, k, rfl⟩ := mem_satClauses22.1 h22
      exfalso
      by_cases hm : (k, false) ∈ F m
      · exact hnt (Sum.inl k)
          ⟨Clause.mem_subst.2 ⟨(ReflVar.TM m k false, false), List.mem_cons_self,
             by simpa using hsubst_TM_mem hm false⟩,
           Clause.mem_subst.2 ⟨(ReflVar.T k, false), by simp, hsubst_T k false⟩⟩
      · have h1 : Literal.subst τ (ReflVar.TM m k false, false) = .inl true :=
          hsubst_TM_notMem hm false
        have htrue : Clause.isSatBySubst τ [(ReflVar.TM m k false, false), (ReflVar.T k, false)] =
            true := Clause.isSatBySubst_eq_true_iff.2 ⟨_, List.mem_cons_self, h1⟩
        dsimp only [τ] at htrue; rw [hsat] at htrue; cases htrue
    · obtain ⟨m, k, b, rfl⟩ := mem_satClauses23.1 h23
      exfalso
      by_cases hm : (k, b) ∈ F m
      · have h2 : Literal.subst τ (ReflVar.C m k b, true) = .inl true := by
          rw [hsubst_C]; simp [hm]
        have htrue : Clause.isSatBySubst τ [(ReflVar.TM m k b, false), (ReflVar.C m k b, true)] =
            true := Clause.isSatBySubst_eq_true_iff.2 ⟨_, by simp, h2⟩
        dsimp only [τ] at htrue; rw [hsat] at htrue; cases htrue
      · have h1 : Literal.subst τ (ReflVar.TM m k b, false) = .inl true := hsubst_TM_notMem hm false
        have htrue : Clause.isSatBySubst τ [(ReflVar.TM m k b, false), (ReflVar.C m k b, true)] =
            true := Clause.isSatBySubst_eq_true_iff.2 ⟨_, List.mem_cons_self, h1⟩
        dsimp only [τ] at htrue; rw [hsat] at htrue; cases htrue
  · rcases mem_refGenericFormula_iff.1 hRef with h24 | ⟨c₀, rfl, hc₀⟩
    · obtain ⟨hs, j, m, k, b, rfl⟩ := mem_refClauses24.1 h24
      by_cases hm : (k, b) ∈ F m
      · left
        have hC : Literal.subst τ (ReflVar.C m k b, false) = .inl false := by
          rw [hsubst_C]; simp [hm]
        have heq : Clause.subst τ [(ReflVar.ref (RefVar.I j m), false), (ReflVar.C m k b, false),
            (ReflVar.ref (RefVar.D ⟨0, hs⟩ j k b), true)] =
            [(Sum.inr (RefVar.I j m), false), (Sum.inr (RefVar.D ⟨0, hs⟩ j k b), true)] := by
          rw [Clause.subst_cons_of_inr (hkeep_lit _ false), Clause.subst_cons_of_inl hC,
            Clause.subst_cons_of_inr (hkeep_lit _ true), Clause.subst_nil]
        rw [heq]
        refine List.mem_append_right _ (List.mem_map.2
          ⟨[(RefVar.I j m, false), (RefVar.D ⟨0, hs⟩ j k b, true)], ?_, rfl⟩)
        exact mem_refFormula_iff.2 (Or.inl (mem_refClauses1.2 ⟨hs, j, m, k, b, hm, rfl⟩))
      · exfalso
        have hC : Literal.subst τ (ReflVar.C m k b, false) = .inl true := by
          rw [hsubst_C]; simp [hm]
        have htrue : Clause.isSatBySubst τ [(ReflVar.ref (RefVar.I j m), false),
            (ReflVar.C m k b, false), (ReflVar.ref (RefVar.D ⟨0, hs⟩ j k b), true)] = true :=
          Clause.isSatBySubst_eq_true_iff.2 ⟨_, by simp, hC⟩
        dsimp only [τ] at htrue; rw [hsat] at htrue; cases htrue
    · left
      rw [hkeep_ref c₀]
      refine List.mem_append_right _ (List.mem_map.2 ⟨c₀, ?_, rfl⟩)
      exact mem_refFormula_iff.2 (Or.inr hc₀)

/-- Any size-`L` resolution refutation of `SAT^{n, r} ∧ REF_{s, t}^{n, r}` gives a size-`L`
resolution refutation of either `F` or `REF_{s, t}^F` (for any `F : Fin r → Clause (Fin n)`). -/
theorem refutableInSize_reflectionFormula_split {n r s t L : ℕ}
    (F : Fin r → Clause (Fin n)) (href : (reflectionFormula n r s t).RefutableInSize L) :
    (cnfOfFamily F).RefutableInSize L ∨ (refFormula F s t).RefutableInSize L := by
  have hsub := refutableInSize_substNonTaut (reflSubst (s := s) (t := t) F) href
  have hconj : (disjointConj (cnfOfFamily F) (refFormula F s t)).RefutableInSize L := by
    refine refutableInSize_of_forall_weakening (fun d hd => ?_) hsub
    rcases substNonTaut_reflectionFormula_weakening F hd with hmem | ⟨m, hwk⟩
    · exact ⟨d, hmem, fun _ h => h⟩
    · refine ⟨(F m).map fun l => (Sum.inl l.1, l.2), ?_, hwk⟩
      exact List.mem_append_left _ (List.mem_map.2 ⟨F m, mem_cnfOfFamily.2 ⟨m, rfl⟩, rfl⟩)
  exact refutableInSize_disjointConj hconj

/-- Transfer a `Res(2)` proof across clause-set weakening with bounded input clause length `M`. -/
private theorem resKProof_of_forall_weakening {V : Type*} {φ ψ : CNF V} {π : List (DNF V)}
    {M : ℕ} (hπ : ResKProof 2 ψ π)
    (hsub : ∀ d ∈ ψ, d ∈ φ ∨ ∃ c ∈ φ, Clause.IsWeakening d c ∧ c.length ≤ M) :
    ∃ π' : List (DNF V), ResKProof 2 φ π' ∧ (∀ D ∈ π, D ∈ π') ∧
      resKProofSize π' ≤ (M + 2) * resKProofSize π := by
  induction hπ with
  | nil => exact ⟨[], .nil, by simp, by simp⟩
  | @cons prev D hprev hstep ih =>
    obtain ⟨π', hπ', hmem, hsz⟩ := ih
    have hD_pos : 1 ≤ dnfSymbolSize D := one_le_dnfSymbolSize D
    cases hstep with
    | @input d hd hk =>
      rcases hsub d hd with hdφ | ⟨c, hcφ, hwk, hlen⟩
      · refine ⟨Clause.toDNF d :: π', hπ'.cons (.input hdφ hk), fun E hE => ?_, ?_⟩
        · rcases List.mem_cons.1 hE with rfl | hE'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hmem E hE')
        · rw [resKProofSize_cons, resKProofSize_cons]
          nlinarith
      · have h1 : ResKProof 2 φ (Clause.toDNF c :: π') := hπ'.cons (.input hcφ hk)
        have h2 : ResKProof 2 φ (Clause.toDNF d :: Clause.toDNF c :: π') :=
          h1.cons (.weaken List.mem_cons_self (Clause.isKDnf_toDNF hk d) fun u hu => by
            obtain ⟨l, hl, rfl⟩ := Clause.mem_toDNF.1 hu
            exact Clause.mem_toDNF.2 ⟨l, hwk l hl, rfl⟩)
        have hcsz : dnfSymbolSize (Clause.toDNF c) ≤ max 1 M := by
          have h := dnfSymbolSize_le_of_isKDnf (Clause.isKDnf_toDNF (k := 1) le_rfl c) le_rfl
          rw [Clause.length_toDNF, one_mul] at h
          exact h.trans (max_le_max_left 1 hlen)
        refine ⟨Clause.toDNF d :: Clause.toDNF c :: π', h2, fun E hE => ?_, ?_⟩
        · rcases List.mem_cons.1 hE with rfl | hE'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmem E hE'))
        · rw [resKProofSize_cons, resKProofSize_cons, resKProofSize_cons]
          have hleM : max 1 M ≤ M + 1 := by omega
          nlinarith
    | axiomRule x hk =>
      refine ⟨_ :: π', hπ'.cons (.axiomRule x hk), fun E hE => ?_, ?_⟩
      · rcases List.mem_cons.1 hE with rfl | hE'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem E hE')
      · rw [resKProofSize_cons, resKProofSize_cons]; nlinarith
    | weaken hA hD hs =>
      refine ⟨D :: π', hπ'.cons (.weaken (hmem _ hA) hD hs), fun E hE => ?_, ?_⟩
      · rcases List.mem_cons.1 hE with rfl | hE'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem E hE')
      · rw [resKProofSize_cons, resKProofSize_cons]; nlinarith
    | andIntro l₁ t₂ hA hB h1 h2 hD hAs hBs hc =>
      refine ⟨D :: π',
        hπ'.cons (.andIntro l₁ t₂ (hmem _ hA) (hmem _ hB) h1 h2 hD hAs hBs hc),
        fun E hE => ?_, ?_⟩
      · rcases List.mem_cons.1 hE with rfl | hE'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem E hE')
      · rw [resKProofSize_cons, resKProofSize_cons]; nlinarith
    | cut t hA hB h1 h2 hD hAs hBs =>
      refine ⟨D :: π', hπ'.cons (.cut t (hmem _ hA) (hmem _ hB) h1 h2 hD hAs hBs),
        fun E hE => ?_, ?_⟩
      · rcases List.mem_cons.1 hE with rfl | hE'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem E hE')
      · rw [resKProofSize_cons, resKProofSize_cons]; nlinarith

/-- Substituting `reflSubst F` into Theorem 5 yields a `Res(2)` refutation of
`disjointConj (cnfOfFamily F) (refFormula F s t)` whenever every clause of `F` is `Nodup`. -/
theorem res2_disjointConj_upper_bound {n r s t : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (F : Fin r → Clause (Fin n)) (hnd : ∀ m : Fin r, (F m).Nodup) :
    ∃ π : List (DNF (Sum (Fin n) (RefVar n r s t))),
      ResKRefutation 2 (disjointConj (cnfOfFamily F) (refFormula F s t)) π ∧
      resKProofSize π ≤
        440 * (2 * n + 2) * (t * r * n ^ 2 + t * r ^ 2 + s * t ^ 2 * n ^ 3 + s * t ^ 3 * n) := by
  obtain ⟨π₀, href₀, hsz₀⟩ := theorem5_res2_upper_bound (n := n) (r := r) (s := s) (t := t)
    hn hr hs ht
  obtain ⟨π₁, href₁, hsz₁⟩ := ResKRefutation.of_subst href₀ (reflSubst (s := s) (t := t) F)
  obtain ⟨hπ₁, hnil₁⟩ := resKRefutation_iff.1 href₁
  obtain ⟨π₂, hπ₂, hmem₂, hsz₂⟩ := resKProof_of_forall_weakening (M := 2 * n) hπ₁ (fun d hd => by
    rcases substNonTaut_reflectionFormula_weakening F hd with hmem | ⟨m, hwk⟩
    · exact Or.inl hmem
    · right
      refine ⟨(F m).map fun l => (Sum.inl l.1, l.2),
        List.mem_append_left _ (List.mem_map.2 ⟨F m, mem_cnfOfFamily.2 ⟨m, rfl⟩, rfl⟩), hwk, ?_⟩
      rw [List.length_map]
      have hcard : (F m).length = (F m).toFinset.card := (List.toFinset_card_of_nodup (hnd m)).symm
      rw [hcard]
      have hle := Finset.card_le_univ (F m).toFinset
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hle
      omega)
  refine ⟨π₂, resKRefutation_iff.2 ⟨hπ₂, hmem₂ [] hnil₁⟩, ?_⟩
  calc resKProofSize π₂
      ≤ (2 * n + 2) * resKProofSize π₁ := hsz₂
    _ ≤ (2 * n + 2) * (2 * resKProofSize π₀) := Nat.mul_le_mul_left _ hsz₁
    _ ≤ (2 * n + 2) * (2 * (220 * (t * r * n ^ 2 + t * r ^ 2 + s * t ^ 2 * n ^ 3 +
          s * t ^ 3 * n))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsz₀)
    _ = 440 * (2 * n + 2) * (t * r * n ^ 2 + t * r ^ 2 + s * t ^ 2 * n ^ 3 + s * t ^ 3 * n) := by
        ring

/-! ### Padded Pigeonhole Principle family on `Fin n` with `r` clauses (`n ≥ 50 ^ 12`) -/

/-- Threshold `n₀ = 50 ^ 12` above which `PHP^{m + 1}_m` (`m = ⌊n^(1/4)⌋`) embeds cleanly into
`Fin n` with `≤ n` clauses and resolution lower bound `> 2 ^ (n ^ (1 / 6))`. -/
def phpThreshold : ℕ := 50 ^ 12

/-- Hole count `m = ⌊n^(1/4)⌋` used to embed `PHP^{m + 1}_m` inside `Fin n`. -/
noncomputable def phpHoles (n : ℕ) : ℕ :=
  Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 4))

private theorem phpHoles_bounds {n : ℕ} (hn : phpThreshold ≤ n) :
    6 ≤ phpHoles n ∧
    (phpHoles n + 1) * phpHoles n ≤ n ∧
    (CNF.pigeonhole (phpHoles n + 1) (phpHoles n)).length ≤ n ∧
    (n : ℝ) ^ ((1 : ℝ) / 6) < ((phpHoles n / 24 : ℕ) : ℝ) := by
  have hn_one : 1 ≤ n := le_trans (Nat.one_le_pow 12 50 (by omega)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn12 : (50 : ℝ) ^ (12 : ℝ) ≤ (n : ℝ) := by
    have hnat : (50 : ℕ) ^ 12 ≤ n := hn
    have hcast : ((50 : ℕ) : ℝ) ^ (12 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hnat
    simpa [Real.rpow_natCast] using hcast
  have h12 : (50 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 12) := by
    have h := Real.rpow_le_rpow (by positivity) hn12 (by positivity : (0 : ℝ) ≤ (1 : ℝ) / 12)
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 50)] at h
    norm_num at h
    exact h
  have h14_eq : (n : ℝ) ^ ((1 : ℝ) / 4) = ((n : ℝ) ^ ((1 : ℝ) / 12)) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
  have h14_ge : (50 : ℝ) ^ (3 : ℕ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [h14_eq]
    exact pow_le_pow_left₀ (by norm_num) h12 3
  have hm_le : (phpHoles n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
    Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
  have hm_gt : (n : ℝ) ^ ((1 : ℝ) / 4) - 1 < (phpHoles n : ℝ) := by
    have h := Nat.lt_floor_add_one ((n : ℝ) ^ ((1 : ℝ) / 4))
    unfold phpHoles
    linarith
  have hm6 : 6 ≤ phpHoles n := by
    have : (6 : ℝ) ≤ (phpHoles n : ℝ) := by norm_num at h14_ge; linarith
    exact_mod_cast this
  have h14_pow4 : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hm_r : (6 : ℝ) ≤ (phpHoles n : ℝ) := by exact_mod_cast hm6
  have hm2 : (36 : ℝ) ≤ (phpHoles n : ℝ) ^ (2 : ℕ) := by nlinarith
  have hm3_eq : (phpHoles n : ℝ) ^ (3 : ℕ) = (phpHoles n : ℝ) ^ (2 : ℕ) * (phpHoles n : ℝ) := by
    ring
  have hm4_eq : (phpHoles n : ℝ) ^ (4 : ℕ) = (phpHoles n : ℝ) ^ (3 : ℕ) * (phpHoles n : ℝ) := by
    ring
  have hm4_le : (phpHoles n : ℝ) ^ (4 : ℕ) ≤ (n : ℝ) := by
    calc (phpHoles n : ℝ) ^ (4 : ℕ) ≤ ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) :=
          pow_le_pow_left₀ (by linarith) hm_le 4
      _ = (n : ℝ) := h14_pow4
  have hvars : (phpHoles n + 1) * phpHoles n ≤ n := by
    have h1 : ((phpHoles n : ℝ) + 1) * (phpHoles n : ℝ) ≤ (phpHoles n : ℝ) ^ (4 : ℕ) := by
      have hm2_le3 : (phpHoles n : ℝ) ^ (2 : ℕ) ≤ (phpHoles n : ℝ) ^ (3 : ℕ) := by nlinarith
      have hm3_le4 : 6 * (phpHoles n : ℝ) ^ (3 : ℕ) ≤ (phpHoles n : ℝ) ^ (4 : ℕ) := by
        have : (0 : ℝ) ≤ (phpHoles n : ℝ) ^ (3 : ℕ) := by positivity
        nlinarith
      nlinarith
    have hle : (((phpHoles n + 1) * phpHoles n : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
    exact_mod_cast hle
  have hclauses : (CNF.pigeonhole (phpHoles n + 1) (phpHoles n)).length ≤ n := by
    have hlen := CNF.length_pigeonhole_le (phpHoles n + 1) (phpHoles n)
    have hbound : (phpHoles n + 1) + phpHoles n * (phpHoles n + 1) ^ 2 ≤ n := by
      have h1 : ((phpHoles n : ℝ) + 1) + (phpHoles n : ℝ) * ((phpHoles n : ℝ) + 1) ^ 2 ≤
          6 * (phpHoles n : ℝ) ^ (3 : ℕ) := by nlinarith
      have h2 : 6 * (phpHoles n : ℝ) ^ (3 : ℕ) ≤ (phpHoles n : ℝ) ^ (4 : ℕ) := by
        have hm3_nn : (0 : ℝ) ≤ (phpHoles n : ℝ) ^ (3 : ℕ) := by positivity
        nlinarith
      have hreal : (((phpHoles n + 1) + phpHoles n * (phpHoles n + 1) ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
        push_cast; linarith
      exact_mod_cast hreal
    exact hlen.trans hbound
  have hexp : (n : ℝ) ^ ((1 : ℝ) / 6) < ((phpHoles n / 24 : ℕ) : ℝ) := by
    have h16_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 6) :=
      Real.one_le_rpow (by exact_mod_cast hn_one) (by norm_num)
    have hmul : (n : ℝ) ^ ((1 : ℝ) / 6) * (n : ℝ) ^ ((1 : ℝ) / 12) = (n : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h50 : 50 * (n : ℝ) ^ ((1 : ℝ) / 6) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [← hmul]; nlinarith
    have hdiv : phpHoles n ≤ 24 * (phpHoles n / 24) + 23 := by omega
    have hdiv_r : (phpHoles n : ℝ) ≤ 24 * ((phpHoles n / 24 : ℕ) : ℝ) + 23 := by
      exact_mod_cast hdiv
    linarith
  exact ⟨hm6, hvars, hclauses, hexp⟩

/-- Padded pigeonhole principle CNF family `F : Fin r → Clause (Fin n)` (`r ≥ n ≥ phpThreshold`). -/
noncomputable def hardPHPFamily {n r : ℕ} (hn : phpThreshold ≤ n) (_ : n ≤ r) :
    Fin r → Clause (Fin n) := fun idx =>
  let m := phpHoles n
  have hb := phpHoles_bounds hn
  let enc : Fin (m + 1) × Fin m → Fin n := fun p =>
    ⟨m * p.1.val + p.2.val, by
      have h1 : m * p.1.val + p.2.val < (m + 1) * m := by
        have hp1 : p.1.val ≤ m := Nat.le_of_lt_succ p.1.isLt
        have hp2 : p.2.val < m := p.2.isLt
        nlinarith
      exact lt_of_lt_of_le h1 hb.2.1⟩
  let php := CNF.pigeonhole (m + 1) m
  have hphp_ne : 0 < php.length := by
    have hmem : CNF.pigeonClause (m := m + 1) m ⟨0, Nat.zero_lt_succ m⟩ ∈ php :=
      CNF.mem_pigeonhole.2 (Or.inl ⟨⟨0, Nat.zero_lt_succ m⟩, rfl⟩)
    exact List.length_pos_of_mem hmem
  let c : Clause (Fin (m + 1) × Fin m) :=
    if h : idx.val < php.length then php[idx.val] else php[0]
  c.map fun l => (enc l.1, l.2)

private theorem hardPHPFamily_nodup {n r : ℕ} (hn : phpThreshold ≤ n) (hnr : n ≤ r) :
    ∀ idx : Fin r, (hardPHPFamily hn hnr idx).Nodup := by
  intro idx
  unfold hardPHPFamily
  dsimp only
  set m := phpHoles n
  have hb := phpHoles_bounds hn
  let enc : Fin (m + 1) × Fin m → Fin n := fun p =>
    ⟨m * p.1.val + p.2.val, by
      have h1 : m * p.1.val + p.2.val < (m + 1) * m := by
        have hp1 : p.1.val ≤ m := Nat.le_of_lt_succ p.1.isLt
        have hp2 : p.2.val < m := p.2.isLt
        nlinarith
      exact lt_of_lt_of_le h1 hb.2.1⟩
  have henc_inj : Function.Injective enc := by
    rintro ⟨p₁, h₁⟩ ⟨p₂, h₂⟩ heq
    have hv := congrArg Fin.val heq
    dsimp only [enc] at hv
    have hdiv := congrArg (· / m) hv
    have hmod := congrArg (· % m) hv
    have hm_pos : 0 < m := by omega
    rw [Nat.mul_add_div hm_pos, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt h₁.isLt,
      Nat.div_eq_of_lt h₂.isLt, add_zero, add_zero] at hdiv
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt h₁.isLt,
      Nat.mod_eq_of_lt h₂.isLt] at hmod
    exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)
  have hphp_nodup : ∀ c ∈ CNF.pigeonhole (m + 1) m, c.Nodup := by
    intro c hc
    rcases CNF.mem_pigeonhole.1 hc with ⟨i, rfl⟩ | ⟨i, i', j, hii', rfl⟩
    · exact (List.nodup_finRange m).map (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).1).2)
    · rw [CNF.holeClause, List.nodup_cons]
      refine ⟨fun h => ?_, by simp⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      exact hii'.ne (Prod.mk.inj (Prod.mk.inj h).1).1
  have hc_mem : (if h : idx.val < (CNF.pigeonhole (m + 1) m).length then
      (CNF.pigeonhole (m + 1) m)[idx.val] else (CNF.pigeonhole (m + 1) m)[0]'(by
        have hmem : CNF.pigeonClause (m := m + 1) m ⟨0, Nat.zero_lt_succ m⟩ ∈
            CNF.pigeonhole (m + 1) m :=
          CNF.mem_pigeonhole.2 (Or.inl ⟨⟨0, Nat.zero_lt_succ m⟩, rfl⟩)
        exact List.length_pos_of_mem hmem)) ∈ CNF.pigeonhole (m + 1) m := by
    split_ifs <;> exact List.getElem_mem _
  exact (hphp_nodup _ hc_mem).map fun _ _ h =>
    Prod.ext (henc_inj (Prod.mk.inj h).1) (Prod.mk.inj h).2

private theorem hardPHPFamily_unsat {n r : ℕ} (hn : phpThreshold ≤ n) (hnr : n ≤ r) :
    ¬ (cnfOfFamily (hardPHPFamily hn hnr)).Satisfiable := by
  rintro ⟨α, hα⟩
  set m := phpHoles n
  have hb := phpHoles_bounds hn
  let enc : Fin (m + 1) × Fin m → Fin n := fun p =>
    ⟨m * p.1.val + p.2.val, by
      have h1 : m * p.1.val + p.2.val < (m + 1) * m := by
        have hp1 : p.1.val ≤ m := Nat.le_of_lt_succ p.1.isLt
        have hp2 : p.2.val < m := p.2.isLt
        nlinarith
      exact lt_of_lt_of_le h1 hb.2.1⟩
  apply CNF.not_satisfiable_pigeonhole (Nat.lt_succ_self m)
  refine ⟨fun p => α (enc p), (CNF.eval_eq_true_iff _ _).2 fun c hc => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hc
  have hkr : k < r := lt_of_lt_of_le hk (hb.2.2.1.trans hnr)
  have hmem : hardPHPFamily hn hnr ⟨k, hkr⟩ ∈ cnfOfFamily (hardPHPFamily hn hnr) :=
    mem_cnfOfFamily.2 ⟨⟨k, hkr⟩, rfl⟩
  have heval := (CNF.eval_eq_true_iff α _).1 hα _ hmem
  have hfeq : hardPHPFamily hn hnr ⟨k, hkr⟩ =
      ((CNF.pigeonhole (m + 1) m)[k]'hk).map fun l => (enc l.1, l.2) := by
    unfold hardPHPFamily
    dsimp only
    split_ifs with h'
    · rfl
    · exact absurd hk h'
  rw [hfeq, Clause.eval_eq_true_iff] at heval
  obtain ⟨l', hl', hαl'⟩ := heval
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
  exact (Clause.eval_eq_true_iff _ _).2 ⟨l, hl, hαl'⟩

private theorem hardPHPFamily_resolution_lower_bound {n r : ℕ} (hn : phpThreshold ≤ n) (hnr : n ≤ r)
    {ls : List (Clause (Fin n))} (hproof : (cnfOfFamily (hardPHPFamily hn hnr)).IsProof ls)
    (hnil : [] ∈ ls) :
    (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 6)) < (ls.length : ℝ) := by
  set m := phpHoles n
  have hb := phpHoles_bounds hn
  have hm_pos : 0 < m := by omega
  let dec : LitSubst (Fin n) (Fin (m + 1) × Fin m) := fun k =>
    if hk : k.val < (m + 1) * m then
      .inr ((⟨k.val / m, (Nat.div_lt_iff_lt_mul hm_pos).2 hk⟩, ⟨k.val % m, Nat.mod_lt _ hm_pos⟩),
        true)
    else .inl false
  have href_F : (cnfOfFamily (hardPHPFamily hn hnr)).RefutableInSize ls.length :=
    ⟨ls, hproof, hnil, le_rfl⟩
  have hsub := refutableInSize_substNonTaut dec href_F
  have href_php : (CNF.pigeonhole (m + 1) m).RefutableInSize ls.length := by
    refine refutableInSize_of_forall_weakening (fun d hd => ?_) hsub
    obtain ⟨⟨c', hc', _, rfl⟩, _⟩ := CNF.mem_substNonTaut.1 hd
    obtain ⟨idx, rfl⟩ := mem_cnfOfFamily.1 hc'
    unfold hardPHPFamily
    dsimp only
    let php := CNF.pigeonhole (m + 1) m
    have hphp_ne : 0 < php.length := by
      have hmem : CNF.pigeonClause (m := m + 1) m ⟨0, Nat.zero_lt_succ m⟩ ∈ php :=
        CNF.mem_pigeonhole.2 (Or.inl ⟨⟨0, Nat.zero_lt_succ m⟩, rfl⟩)
      exact List.length_pos_of_mem hmem
    let c₀ : Clause (Fin (m + 1) × Fin m) :=
      if h : idx.val < php.length then php[idx.val] else php[0]
    have hc₀_mem : c₀ ∈ php := by dsimp only [c₀]; split_ifs <;> exact List.getElem_mem _
    refine ⟨c₀, hc₀_mem, fun ⟨p, b⟩ hl => ?_⟩
    rw [Clause.mem_subst]
    have hlt : m * p.1.val + p.2.val < (m + 1) * m := by
      have hp1 : p.1.val ≤ m := Nat.le_of_lt_succ p.1.isLt
      have hp2 : p.2.val < m := p.2.isLt
      nlinarith
    refine ⟨(⟨m * p.1.val + p.2.val, lt_of_lt_of_le hlt hb.2.1⟩, b),
      List.mem_map.2 ⟨(p, b), hl, rfl⟩, ?_⟩
    have hdiv : (m * p.1.val + p.2.val) / m = p.1.val := by
      rw [Nat.mul_add_div hm_pos, Nat.div_eq_of_lt p.2.isLt, add_zero]
    have hmod : (m * p.1.val + p.2.val) % m = p.2.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
    have hdec_eq : dec ⟨m * p.1.val + p.2.val, lt_of_lt_of_le hlt hb.2.1⟩ =
        .inr (p, true) := by
      simp only [dec, hlt, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, and_true]
      exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)
    rw [Literal.subst_of_eq_inr hdec_eq]
    cases b <;> rfl
  have hge_nat : 2 ^ (m / 24) ≤ ls.length := by
    by_contra hlt
    exact CNF.not_refutableInSize_pigeonhole (Nat.lt_of_not_ge hlt) href_php
  have hge_r : (2 : ℝ) ^ ((m / 24 : ℕ) : ℝ) ≤ (ls.length : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast hge_nat
  have hlt_r : (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 6)) < (2 : ℝ) ^ ((m / 24 : ℕ) : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hb.2.2.2
  linarith

/-! ### Theorem 3 / Theorem 22: Resolution lower bound for `SAT^{n, r} ∧ REF_{s, t}^{n, r}` -/

/-- **Theorem 3 / Theorem 22** (generalized without the upper bound `t ≤ n^c`):
there exist `δ > 0` and `n₀` such that whenever `t ≥ s ≥ n + 1`, `r ≥ n ≥ n₀`, and `t ≥ r^4`,
any resolution refutation of `SAT^{n, r} ∧ REF_{s, t}^{n, r}` has length strictly greater than
`2 ^ (n ^ δ)`. -/
theorem theorem3_reflection_lower_bound :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, phpThreshold ≤ n₀ ∧
      ∀ (n r s t : ℕ),
        s ≤ t → n + 1 ≤ s → n ≤ r → n₀ ≤ n → (r : ℝ) ^ (4 : ℕ) ≤ (t : ℝ) →
        ∀ ls : List (Clause (ReflVar n r s t)),
          (reflectionFormula n r s t).IsProof ls → [] ∈ ls →
          (2 : ℝ) ^ ((n : ℝ) ^ δ) < (ls.length : ℝ) := by
  obtain ⟨δ₁, hδ₁, t₀, _, h1⟩ := theorem1_ref_lower_bound (ε := 1) zero_lt_one
  refine ⟨min δ₁ ((1 : ℝ) / 6), lt_min hδ₁ (by norm_num), max phpThreshold t₀, le_max_left _ _, ?_⟩
  intro n r s t hst hns hnr hn0 hrt ls hproof hnil
  have hn_php : phpThreshold ≤ n := le_trans (le_max_left _ _) hn0
  have hn_t0 : t₀ ≤ n := le_trans (le_max_right _ _) hn0
  have hn2 : 2 ≤ n := le_trans (by unfold phpThreshold; decide) hn_php
  have hnt : n ≤ t := by omega
  have ht0 : t₀ ≤ t := le_trans hn_t0 hnt
  let F := hardPHPFamily hn_php hnr
  have href : (reflectionFormula n r s t).RefutableInSize ls.length := ⟨ls, hproof, hnil, le_rfl⟩
  rcases refutableInSize_reflectionFormula_split F href with ⟨ls₁, hp₁, hn₁, hl₁⟩ |
      ⟨ls₂, hp₂, hn₂, hl₂⟩
  · have hgt := hardPHPFamily_resolution_lower_bound hn_php hnr hp₁ hn₁
    have hle_len : (ls₁.length : ℝ) ≤ (ls.length : ℝ) := by exact_mod_cast hl₁
    have hle_exp : (n : ℝ) ^ (min δ₁ ((1 : ℝ) / 6)) ≤ (n : ℝ) ^ ((1 : ℝ) / 6) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (min_le_right _ _)
    have hle_pow : (2 : ℝ) ^ ((n : ℝ) ^ (min δ₁ ((1 : ℝ) / 6))) ≤
        (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 6)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hle_exp
    linarith
  · have hrt' : (r : ℝ) ^ ((3 : ℝ) + 1) ≤ (t : ℝ) := by
      have h4 : ((3 : ℝ) + 1) = (4 : ℕ) := by norm_num
      rw [h4, Real.rpow_natCast]; exact hrt
    have hgt := h1 n r s t hst hns hnr hn2 hrt' ht0 F (hardPHPFamily_unsat hn_php hnr)
      ls₂ hp₂ hn₂
    have hle_len : (ls₂.length : ℝ) ≤ (ls.length : ℝ) := by exact_mod_cast hl₂
    have hle_exp1 : (n : ℝ) ^ (min δ₁ ((1 : ℝ) / 6)) ≤ (n : ℝ) ^ δ₁ :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (min_le_left _ _)
    have hle_exp2 : (n : ℝ) ^ δ₁ ≤ (t : ℝ) ^ δ₁ :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hnt) hδ₁.le
    have hle_pow : (2 : ℝ) ^ ((n : ℝ) ^ (min δ₁ ((1 : ℝ) / 6))) ≤ (2 : ℝ) ^ ((t : ℝ) ^ δ₁) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (hle_exp1.trans hle_exp2)
    linarith

/-- **Theorem 3 / Theorem 22 with matching `Res(2)` polynomial upper bound**:
for every `c > 4`, there exist `δ > 0`, `n₀`, and polynomial parameters `(K, D)` such that whenever
`t ≥ s ≥ n + 1`, `r ≥ n ≥ n₀`, and `n^c ≥ t ≥ r^4`, `SAT^{n, r} ∧ REF_{s, t}^{n, r}` requires
resolution refutations of length `> 2 ^ (n ^ δ)` while admitting `Res(2)` refutations of symbol
size at most `K * n ^ D`. -/
theorem theorem3_reflection_separation {c : ℝ} (hc : 4 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ (n₀ K D : ℕ),
      ∀ (n r s t : ℕ),
        s ≤ t → n + 1 ≤ s → n ≤ r → n₀ ≤ n →
        (r : ℝ) ^ (4 : ℕ) ≤ (t : ℝ) → (t : ℝ) ≤ (n : ℝ) ^ c →
        (∀ ls : List (Clause (ReflVar n r s t)),
          (reflectionFormula n r s t).IsProof ls → [] ∈ ls →
          (2 : ℝ) ^ ((n : ℝ) ^ δ) < (ls.length : ℝ)) ∧
        (∃ π : List (DNF (ReflVar n r s t)),
          ResKRefutation 2 (reflectionFormula n r s t) π ∧
          resKProofSize π ≤ K * n ^ D) := by
  obtain ⟨δ, hδ, n₀, hn₀_php, hlb⟩ := theorem3_reflection_lower_bound
  let d : ℕ := Nat.ceil c
  have hc_le_d : c ≤ (d : ℝ) := Nat.le_ceil c
  have hd4 : 4 ≤ d := by
    have : (4 : ℝ) ≤ (d : ℝ) := le_trans hc.le hc_le_d
    exact_mod_cast this
  refine ⟨δ, hδ, n₀, 880, 4 * d + 3, ?_⟩
  intro n r s t hst hns hnr hn0 hrt htc
  refine ⟨hlb n r s t hst hns hnr hn0 hrt, ?_⟩
  have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow 12 50 (by omega)) (le_trans hn₀_php hn0)
  have ht_le_nd : t ≤ n ^ d := by
    have h1 : (t : ℝ) ≤ (n : ℝ) ^ (d : ℝ) :=
      htc.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hc_le_d)
    rw [Real.rpow_natCast] at h1
    exact_mod_cast h1
  have hr_le_t : r ≤ t := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    have h1 : (r : ℝ) ≤ (r : ℝ) ^ (4 : ℕ) := by
      have : (r : ℝ) ^ (1 : ℕ) ≤ (r : ℝ) ^ (4 : ℕ) :=
        pow_le_pow_right₀ hr1 (by omega)
      simpa using this
    exact_mod_cast (h1.trans hrt)
  obtain ⟨π, href, hsz⟩ := theorem5_res2_upper_bound (n := n) (r := r) (s := s) (t := t)
    hn1 (by omega) (by omega) (by omega)
  refine ⟨π, href, ?_⟩
  have hpow_mono : ∀ {a b : ℕ}, a ≤ b → n ^ a ≤ n ^ b :=
    fun hab => Nat.pow_le_pow_right hn1 hab
  have hr_nd : r ≤ n ^ d := hr_le_t.trans ht_le_nd
  have hs_nd : s ≤ n ^ d := hst.trans ht_le_nd
  have h1 : t * r * n ^ 2 ≤ n ^ (4 * d + 3) := by
    calc t * r * n ^ 2 ≤ n ^ d * n ^ d * n ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul ht_le_nd hr_nd)
      _ = n ^ (2 * d + 2) := by rw [← pow_add, ← pow_add]; ring_nf
      _ ≤ n ^ (4 * d + 3) := hpow_mono (by omega)
  have h2 : t * r ^ 2 ≤ n ^ (4 * d + 3) := by
    calc t * r ^ 2 ≤ n ^ d * (n ^ d) ^ 2 :=
          Nat.mul_le_mul ht_le_nd (Nat.pow_le_pow_left hr_nd 2)
      _ = n ^ (3 * d) := by rw [← pow_mul, ← pow_add]; ring_nf
      _ ≤ n ^ (4 * d + 3) := hpow_mono (by omega)
  have h3 : s * t ^ 2 * n ^ 3 ≤ n ^ (4 * d + 3) := by
    calc s * t ^ 2 * n ^ 3 ≤ n ^ d * (n ^ d) ^ 2 * n ^ 3 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hs_nd (Nat.pow_le_pow_left ht_le_nd 2))
      _ = n ^ (3 * d + 3) := by rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
      _ ≤ n ^ (4 * d + 3) := hpow_mono (by omega)
  have h4 : s * t ^ 3 * n ≤ n ^ (4 * d + 3) := by
    calc s * t ^ 3 * n ≤ n ^ d * (n ^ d) ^ 3 * n ^ 1 := by
          simpa using Nat.mul_le_mul_right n
            (Nat.mul_le_mul hs_nd (Nat.pow_le_pow_left ht_le_nd 3))
      _ = n ^ (4 * d + 1) := by rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
      _ ≤ n ^ (4 * d + 3) := hpow_mono (by omega)
  have hsum : t * r * n ^ 2 + t * r ^ 2 + s * t ^ 2 * n ^ 3 + s * t ^ 3 * n ≤
      4 * n ^ (4 * d + 3) := by omega
  calc resKProofSize π
      ≤ 220 * (t * r * n ^ 2 + t * r ^ 2 + s * t ^ 2 * n ^ 3 + s * t ^ 3 * n) := hsz
    _ ≤ 220 * (4 * n ^ (4 * d + 3)) := Nat.mul_le_mul_left _ hsum
    _ = 880 * n ^ (4 * d + 3) := by ring

/-! ### Theorem 4 / Theorem 23: Exponential `Res(2)` vs. Resolution separation -/

/-- Helper for `n = 1` in Theorem 4: any unsatisfiable CNF on 1 variable has a non-tautological
2-level resolution refutation of width `t ≥ 2`, so `REF_{2, t}^F` is satisfiable. -/
private theorem refFormula_satisfiable_one_var {r t : ℕ} (ht : 2 ≤ t)
    (F : Fin r → Clause (Fin 1)) (hunsat : ¬ (cnfOfFamily F).Satisfiable) :
    (refFormula F 2 t).Satisfiable := by
  have hpos_ex : ∃ m₁ : Fin r, ∀ l ∈ F m₁, l = (⟨0, by omega⟩, true) := by
    by_contra hno
    push Not at hno
    apply hunsat
    refine ⟨fun _ => false, (CNF.eval_eq_true_iff _ _).2 fun c hc => ?_⟩
    obtain ⟨m, rfl⟩ := mem_cnfOfFamily.1 hc
    obtain ⟨⟨⟨kv, hkv⟩, b⟩, hkb, hne_t⟩ := hno m
    have hk0 : kv = 0 := by omega
    subst hk0
    have hb : b = false := by
      cases b
      · rfl
      · exact absurd rfl hne_t
    exact (Clause.eval_eq_true_iff _ _).2 ⟨(⟨0, hkv⟩, b), hkb, hb.symm⟩
  have hneg_ex : ∃ m₀ : Fin r, ∀ l ∈ F m₀, l = (⟨0, by omega⟩, false) := by
    by_contra hno
    push Not at hno
    apply hunsat
    refine ⟨fun _ => true, (CNF.eval_eq_true_iff _ _).2 fun c hc => ?_⟩
    obtain ⟨m, rfl⟩ := mem_cnfOfFamily.1 hc
    obtain ⟨⟨⟨kv, hkv⟩, b⟩, hkb, hne_f⟩ := hno m
    have hk0 : kv = 0 := by omega
    subst hk0
    have hb : b = true := by
      cases b
      · exact absurd rfl hne_f
      · rfl
    exact (Clause.eval_eq_true_iff _ _).2 ⟨(⟨0, hkv⟩, b), hkb, hb.symm⟩
  obtain ⟨m₁, hm₁⟩ := hpos_ex
  obtain ⟨m₀, hm₀⟩ := hneg_ex
  let M : Fin 2 → Fin t → Clause (Fin 1) := fun i j =>
    if i.val = 0 then
      if j.val = 0 then [(⟨0, by omega⟩, true)] else [(⟨0, by omega⟩, false)]
    else []
  let R : LevelledResRefutation F 2 t :=
    { hs := by omega
      ht := by omega
      clause := M
      levelZero := fun j => by
        by_cases hj : j.val = 0
        · refine ⟨m₁, fun l hl => ?_⟩
          simp only [M, hj, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
          exact hm₁ l hl
        · refine ⟨m₀, fun l hl => ?_⟩
          simp only [M, hj, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
          exact hm₀ l hl
      levelStep := fun i j => by
        have hi0 : i.val = 0 := by omega
        refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ?_, ?_, ?_⟩
        · simp [M]
        · simp [M]
        · intro l hl
          simp only [M, hi0, ↓reduceIte, one_ne_zero, Clause.mem_resolvent] at hl
          rcases hl with ⟨heq, hne'⟩ | ⟨heq, hne'⟩
          · exact absurd (List.mem_singleton.1 heq) hne'
          · exact absurd (List.mem_singleton.1 heq) hne'
      finalEmpty := by simp [M] }
  refine refFormula_satisfiable_of_nonTaut_levelled R fun i j => ?_
  dsimp only [R, M]
  split_ifs
  · intro k ⟨_, hf⟩; simp at hf
  · intro k ⟨ht', _⟩; simp at ht'
  · exact Clause.isNonTaut_nil

/-- Resolution proof soundness: any satisfying assignment of `φ` satisfies every derived clause. -/
private theorem isProof_eval_eq_true {V : Type*} [DecidableEq V] {φ : CNF V}
    {ls : List (Clause V)} (h : φ.IsProof ls) {α : V → Bool} (hφ : φ.eval α = true) :
    ∀ c ∈ ls, c.eval α = true := by
  induction h with
  | nil => simp
  | @mem ls c _ hc ih =>
    intro d hd
    rcases List.mem_cons.1 hd with rfl | hd'
    · exact (CNF.eval_eq_true_iff α φ).1 hφ d hc
    · exact ih d hd'
  | @resolvent ls c₁ c₂ v _ hc₁ hc₂ _ _ ih =>
    intro d hd
    rcases List.mem_cons.1 hd with rfl | hd'
    · have h1 := (Clause.eval_eq_true_iff α c₁).1 (ih c₁ hc₁)
      have h2 := (Clause.eval_eq_true_iff α c₂).1 (ih c₂ hc₂)
      obtain ⟨l₁, hl₁, hα₁⟩ := h1
      obtain ⟨l₂, hl₂, hα₂⟩ := h2
      by_cases h1v : l₁ = (v, true)
      · subst h1v
        have h2ne : l₂ ≠ (v, false) := fun h2v => by subst h2v; simp_all
        exact (Clause.eval_eq_true_iff α _).2
          ⟨l₂, Clause.mem_resolvent.2 (Or.inr ⟨hl₂, h2ne⟩), hα₂⟩
      · exact (Clause.eval_eq_true_iff α _).2
          ⟨l₁, Clause.mem_resolvent.2 (Or.inl ⟨hl₁, h1v⟩), hα₁⟩
    · exact ih d hd'

/-- **Theorem 4 / Theorem 23** (*Resolution Lower Bounds for Refutation Statements*, Garlík 2019):
Let `γ > 0` and let `{A_n}_{n ≥ 1}` be a family of unsatisfiable CNFs (each clause `Nodup` on
`Fin n`, polynomial clause count `r n ≤ C_r * n ^ d_r`) having no resolution refutation of length
at most `2 ^ (n ^ γ)`. Then there exist `δ > 0`, a polynomial `p : Polynomial ℕ`, and polynomial
bounds `(K, D)` such that for every `n ≥ 1`, the disjoint-variable conjunction
`A_n ∧ REF_{n + 1, p(n)}^{A_n}` has no resolution refutation of length at most `2 ^ (n ^ δ)` and
admits a `Res(2)` refutation of symbol size at most `K * n ^ D`. -/
theorem theorem4_res2_separation {γ : ℝ} (hγ : 0 < γ)
    (r : ℕ → ℕ) (C_r d_r : ℕ) (hr_poly : ∀ n, 1 ≤ n → r n ≤ C_r * n ^ d_r)
    (A : ∀ n, Fin (r n) → Clause (Fin n))
    (hnd : ∀ n, 1 ≤ n → ∀ m : Fin (r n), (A n m).Nodup)
    (hunsat : ∀ n, 1 ≤ n → ¬ (cnfOfFamily (A n)).Satisfiable)
    (hhard : ∀ n, 1 ≤ n → ∀ ls : List (Clause (Fin n)),
      (cnfOfFamily (A n)).IsProof ls → [] ∈ ls → (2 : ℝ) ^ ((n : ℝ) ^ γ) < (ls.length : ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ (p : Polynomial ℕ) (K D : ℕ),
      ∀ n, 1 ≤ n →
        (∀ ls : List (Clause (Sum (Fin n) (RefVar n (r n) (n + 1) (p.eval n)))),
          (disjointConj (cnfOfFamily (A n)) (refFormula (A n) (n + 1) (p.eval n))).IsProof ls →
          [] ∈ ls → (2 : ℝ) ^ ((n : ℝ) ^ δ) < (ls.length : ℝ)) ∧
        (∃ π : List (DNF (Sum (Fin n) (RefVar n (r n) (n + 1) (p.eval n)))),
          ResKRefutation 2
            (disjointConj (cnfOfFamily (A n)) (refFormula (A n) (n + 1) (p.eval n))) π ∧
          resKProofSize π ≤ K * n ^ D) := by
  obtain ⟨δ₁, hδ₁, t₀, ht₀, hgen⟩ := theorem8_general (ε := 1) zero_lt_one
  let C₀ : ℕ := C_r + 1
  let d₀ : ℕ := d_r + 1
  let p : Polynomial ℕ := C (C₀ ^ 4) * X ^ (4 * d₀) + C t₀
  let C_p : ℕ := C₀ ^ 4 + t₀
  let D_p : ℕ := 4 * d₀
  have hp_eval : ∀ n, p.eval n = C₀ ^ 4 * n ^ (4 * d₀) + t₀ := fun n => by
    simp [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  have hp_le : ∀ n, 1 ≤ n → p.eval n ≤ C_p * n ^ D_p := fun n hn => by
    rw [hp_eval n]
    have h1 : 1 ≤ n ^ D_p := Nat.one_le_pow _ _ hn
    have h2 : t₀ ≤ t₀ * n ^ D_p := Nat.le_mul_of_pos_right t₀ h1
    dsimp only [C_p, D_p]
    nlinarith
  let M_p : ℕ := max (max C_p C_r) 2
  let D_tot : ℕ := 3 * D_p + 2 * d_r + 5
  refine ⟨min γ δ₁, lt_min hγ hδ₁, p, 440 * 4 * 4 * (2 * M_p ^ 3), D_tot + 1, ?_⟩
  intro n hn
  have hr_pos : 1 ≤ r n := by
    by_contra h0
    have hrz : r n = 0 := by omega
    apply hunsat n hn
    refine ⟨fun _ => false, (CNF.eval_eq_true_iff _ _).2 fun c hc => ?_⟩
    obtain ⟨m, _⟩ := mem_cnfOfFamily.1 hc
    exact absurd m.isLt (by omega)
  have hno_empty : ∀ m : Fin (r n), A n m ≠ [] := fun m hm => by
    have hmem : ([] : Clause (Fin n)) ∈ cnfOfFamily (A n) :=
      mem_cnfOfFamily.2 ⟨m, hm⟩
    have hgt := hhard n hn [[]] (CNF.IsProof.nil.mem hmem) List.mem_cons_self
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hexp : (1 : ℝ) ≤ (n : ℝ) ^ γ := Real.one_le_rpow hn_r hγ.le
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ γ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    simp only [List.length_singleton, Nat.cast_one] at hgt
    linarith
  have hp_ge_t0 : t₀ ≤ p.eval n := by rw [hp_eval]; omega
  have hp_ge_max : (max (r n) n) ^ 4 ≤ p.eval n := by
    rw [hp_eval]
    have hrm : max (r n) n ≤ C₀ * n ^ d₀ := by
      have h1 : r n ≤ C_r * n ^ d_r := hr_poly n hn
      have hpow1 : n ^ d_r ≤ n ^ d₀ := Nat.pow_le_pow_right hn (Nat.le_succ _)
      have hpow2 : n ≤ n ^ d₀ := by
        simpa using Nat.pow_le_pow_right hn (show 1 ≤ d₀ by omega)
      have hcr : r n ≤ C₀ * n ^ d₀ := by
        calc r n ≤ C_r * n ^ d_r := h1
          _ ≤ C_r * n ^ d₀ := Nat.mul_le_mul_left _ hpow1
          _ ≤ C₀ * n ^ d₀ := Nat.mul_le_mul_right _ (by omega)
      have hcn : n ≤ C₀ * n ^ d₀ := by
        calc n ≤ 1 * n ^ d₀ := by simpa using hpow2
          _ ≤ C₀ * n ^ d₀ := Nat.mul_le_mul_right _ (by omega)
      exact max_le hcr hcn
    calc (max (r n) n) ^ 4 ≤ (C₀ * n ^ d₀) ^ 4 := Nat.pow_le_pow_left hrm 4
      _ = C₀ ^ 4 * n ^ (4 * d₀) := by rw [mul_pow, ← pow_mul]; ring_nf
      _ ≤ C₀ ^ 4 * n ^ (4 * d₀) + t₀ := Nat.le_add_right _ _
  have hp_ge_n1 : n + 1 ≤ p.eval n := by
    by_cases hn2 : 2 ≤ n
    · have h1 : n ^ 4 ≤ (max (r n) n) ^ 4 := Nat.pow_le_pow_left (le_max_right _ _) 4
      have h2 : n + 1 ≤ n ^ 4 := by
        have hsq : 4 ≤ n * n := by nlinarith
        have h4 : n ^ 4 = (n * n) * (n * n) := by ring
        nlinarith
      exact h2.trans (h1.trans hp_ge_max)
    · have : n = 1 := by omega
      omega
  constructor
  · intro ls hproof hnil
    have href : (disjointConj (cnfOfFamily (A n))
        (refFormula (A n) (n + 1) (p.eval n))).RefutableInSize ls.length :=
      ⟨ls, hproof, hnil, le_rfl⟩
    rcases refutableInSize_disjointConj href with ⟨ls₁, hp₁, hn₁, hl₁⟩ | ⟨ls₂, hp₂, hn₂, hl₂⟩
    · have hgt := hhard n hn ls₁ hp₁ hn₁
      have hle_len : (ls₁.length : ℝ) ≤ (ls.length : ℝ) := by exact_mod_cast hl₁
      have hle_exp : (n : ℝ) ^ (min γ δ₁) ≤ (n : ℝ) ^ γ :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (min_le_left _ _)
      have hle_pow : (2 : ℝ) ^ ((n : ℝ) ^ (min γ δ₁)) ≤ (2 : ℝ) ^ ((n : ℝ) ^ γ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hle_exp
      linarith
    · by_cases hn2 : 2 ≤ n
      · have hr2 : 2 ≤ r n := by
          by_contra hlt
          have hr1 : r n = 1 := by omega
          have hm0 : A n ⟨0, by omega⟩ ≠ [] := hno_empty ⟨0, by omega⟩
          obtain ⟨⟨k₀, b₀⟩, hkb⟩ := List.exists_mem_of_ne_nil _ hm0
          apply hunsat n hn
          refine ⟨fun _ => b₀, (CNF.eval_eq_true_iff _ _).2 fun c hc => ?_⟩
          obtain ⟨m, rfl⟩ := mem_cnfOfFamily.1 hc
          have hmeq : m = ⟨0, by omega⟩ := Fin.ext (by omega)
          subst hmeq
          exact (Clause.eval_eq_true_iff _ _).2 ⟨(k₀, b₀), hkb, rfl⟩
        have htr : ((max (r n) n : ℕ) : ℝ) ^ ((3 : ℝ) + 1) ≤ ((p.eval n : ℕ) : ℝ) := by
          have h4 : ((3 : ℝ) + 1) = (4 : ℕ) := by norm_num
          rw [h4, Real.rpow_natCast]
          exact_mod_cast hp_ge_max
        have hgt := hgen n (r n) (n + 1) (p.eval n) hp_ge_n1 le_rfl hr2 hn2 htr hp_ge_t0
          (A n) (hunsat n hn) ls₂ hp₂ hn₂
        have hle_len : (ls₂.length : ℝ) ≤ (ls.length : ℝ) := by exact_mod_cast hl₂
        have hle_exp1 : (n : ℝ) ^ (min γ δ₁) ≤ (n : ℝ) ^ δ₁ :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (min_le_right _ _)
        have hle_exp2 : (n : ℝ) ^ δ₁ ≤ ((p.eval n : ℕ) : ℝ) ^ δ₁ :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (by omega : n ≤ p.eval n)) hδ₁.le
        have hle_pow : (2 : ℝ) ^ ((n : ℝ) ^ (min γ δ₁)) ≤
            (2 : ℝ) ^ (((p.eval n : ℕ) : ℝ) ^ δ₁) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (hle_exp1.trans hle_exp2)
        linarith
      · exfalso
        have hn1_eq : n = 1 := by omega
        subst hn1_eq
        have hsat := refFormula_satisfiable_one_var (by omega : 2 ≤ p.eval 1) (A 1)
          (hunsat 1 le_rfl)
        obtain ⟨α, hα⟩ := hsat
        have hnil_ev := isProof_eval_eq_true hp₂ hα [] hn₂
        simp at hnil_ev
  · obtain ⟨π, href, hsz⟩ := res2_disjointConj_upper_bound hn hr_pos (by omega) (by omega)
      (A n) (hnd n hn) (s := n + 1) (t := p.eval n)
    refine ⟨π, href, ?_⟩
    have hpow_mono : ∀ {a b : ℕ}, a ≤ b → n ^ a ≤ n ^ b :=
      fun hab => Nat.pow_le_pow_right hn hab
    have ht_le : p.eval n ≤ M_p * n ^ D_p :=
      (hp_le n hn).trans (Nat.mul_le_mul_right _ (le_trans (le_max_left _ _) (le_max_left _ _)))
    have hr_le : r n ≤ M_p * n ^ d_r :=
      (hr_poly n hn).trans (Nat.mul_le_mul_right _ (le_trans (le_max_right _ _) (le_max_left _ _)))
    have hs_le : n + 1 ≤ 2 * n := by omega
    have h2n2 : 2 * n + 2 ≤ 4 * n := by omega
    have hMp1 : 1 ≤ M_p := le_trans (by omega) (le_max_right _ _)
    have hMp2 : M_p ^ 2 ≤ M_p ^ 3 := Nat.pow_le_pow_right hMp1 (by omega)
    have hMp3 : 2 * M_p ^ 2 ≤ 2 * M_p ^ 3 := Nat.mul_le_mul_left 2 hMp2
    have h1 : p.eval n * r n * n ^ 2 ≤ 2 * M_p ^ 3 * n ^ D_tot := by
      calc p.eval n * r n * n ^ 2
          ≤ M_p * n ^ D_p * (M_p * n ^ d_r) * n ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul ht_le hr_le)
        _ = M_p ^ 2 * n ^ (D_p + d_r + 2) := by
            rw [pow_add, pow_add]; ring
        _ ≤ 2 * M_p ^ 3 * n ^ D_tot :=
            Nat.mul_le_mul (by nlinarith) (hpow_mono (by omega))
    have h2 : p.eval n * r n ^ 2 ≤ 2 * M_p ^ 3 * n ^ D_tot := by
      calc p.eval n * r n ^ 2
          ≤ M_p * n ^ D_p * (M_p * n ^ d_r) ^ 2 :=
            Nat.mul_le_mul ht_le (Nat.pow_le_pow_left hr_le 2)
        _ = M_p ^ 3 * n ^ (D_p + 2 * d_r) := by
            rw [pow_add, pow_mul]; ring
        _ ≤ 2 * M_p ^ 3 * n ^ D_tot :=
            Nat.mul_le_mul (by omega) (hpow_mono (by omega))
    have h3 : (n + 1) * p.eval n ^ 2 * n ^ 3 ≤ 2 * M_p ^ 3 * n ^ D_tot := by
      calc (n + 1) * p.eval n ^ 2 * n ^ 3
          ≤ 2 * n * (M_p * n ^ D_p) ^ 2 * n ^ 3 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hs_le (Nat.pow_le_pow_left ht_le 2))
        _ = 2 * M_p ^ 2 * n ^ (2 * D_p + 4) := by
            rw [pow_add, pow_mul]; ring
        _ ≤ 2 * M_p ^ 3 * n ^ D_tot :=
            Nat.mul_le_mul hMp3 (hpow_mono (by omega))
    have h4 : (n + 1) * p.eval n ^ 3 * n ≤ 2 * M_p ^ 3 * n ^ D_tot := by
      calc (n + 1) * p.eval n ^ 3 * n
          ≤ 2 * n * (M_p * n ^ D_p) ^ 3 * n :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hs_le (Nat.pow_le_pow_left ht_le 3))
        _ = 2 * M_p ^ 3 * n ^ (3 * D_p + 2) := by
            rw [pow_add, pow_mul]; ring
        _ ≤ 2 * M_p ^ 3 * n ^ D_tot :=
            Nat.mul_le_mul le_rfl (hpow_mono (by omega))
    have hsum : p.eval n * r n * n ^ 2 + p.eval n * r n ^ 2 + (n + 1) * p.eval n ^ 2 * n ^ 3 +
        (n + 1) * p.eval n ^ 3 * n ≤ 4 * (2 * M_p ^ 3 * n ^ D_tot) := by omega
    calc resKProofSize π
        ≤ 440 * (2 * n + 2) * (p.eval n * r n * n ^ 2 + p.eval n * r n ^ 2 +
            (n + 1) * p.eval n ^ 2 * n ^ 3 + (n + 1) * p.eval n ^ 3 * n) := hsz
      _ ≤ 440 * (4 * n) * (4 * (2 * M_p ^ 3 * n ^ D_tot)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h2n2) hsum
      _ = 440 * 4 * 4 * (2 * M_p ^ 3) * n ^ (D_tot + 1) := by
          rw [pow_succ]; ring

/-! ### Non-degenerate joint-hypothesis non-vacuity witnesses for Theorems 1–5 -/

/-- Canonical bijection `(Fin n → Bool) ≃ Fin (2 ^ n)`. -/
private noncomputable def completeEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Complete unsatisfiable CNF on `Fin n` with `2 ^ n` full clauses (`Nodup`, length `n`). -/
private noncomputable def completeCNF (n : ℕ) : Fin (2 ^ n) → Clause (Fin n) :=
  fun idx => (List.finRange n).map fun k => (k, !((completeEquiv n).symm idx k))

private theorem completeCNF_nodup (n : ℕ) (idx : Fin (2 ^ n)) : (completeCNF n idx).Nodup :=
  (List.nodup_finRange n).map fun _ _ h => (Prod.mk.inj h).1

private theorem completeCNF_unsat (n : ℕ) : ¬ (cnfOfFamily (completeCNF n)).Satisfiable := by
  rintro ⟨α, hα⟩
  have hmem : completeCNF n (completeEquiv n α) ∈ cnfOfFamily (completeCNF n) :=
    mem_cnfOfFamily.2 ⟨completeEquiv n α, rfl⟩
  have hev := (CNF.eval_eq_true_iff α _).1 hα _ hmem
  rw [Clause.eval_eq_true_iff] at hev
  obtain ⟨l, hl, hαl⟩ := hev
  obtain ⟨k, _, rfl⟩ := List.mem_map.1 hl
  simp only [Equiv.symm_apply_apply] at hαl
  cases h : α k <;> simp [h] at hαl

private theorem completeCNF_lower_bound {n : ℕ} (hn : 1 ≤ n)
    {ls : List (Clause (Fin n))} (hproof : (cnfOfFamily (completeCNF n)).IsProof ls)
    (hnil : [] ∈ ls) :
    2 ^ n + 1 ≤ ls.length := by
  classical
  have hmem_all : ∀ idx : Fin (2 ^ n), completeCNF n idx ∈ ls := by
    intro idx
    by_contra hnot
    let φ' : CNF (Fin n) :=
      (cnfOfFamily (completeCNF n)).filter fun c => decide (c ≠ completeCNF n idx)
    have hfilt_proof : ∀ {qs : List (Clause (Fin n))},
        (cnfOfFamily (completeCNF n)).IsProof qs → completeCNF n idx ∉ qs →
        φ'.IsProof qs := by
      intro qs hq
      induction hq with
      | nil => intro _; exact .nil
      | @mem qs c _ hc ih =>
        intro hnm
        have hne : c ≠ completeCNF n idx := fun heq => hnm (heq ▸ List.mem_cons_self)
        exact (ih fun h => hnm (List.mem_cons_of_mem _ h)).mem
          (List.mem_filter.2 ⟨hc, decide_eq_true hne⟩)
      | @resolvent qs c₁ c₂ v _ hc₁ hc₂ hv₁ hv₂ ih =>
        intro hnm
        exact (ih fun h => hnm (List.mem_cons_of_mem _ h)).resolvent v hc₁ hc₂ hv₁ hv₂
    have hsat : φ'.eval ((completeEquiv n).symm idx) = true := by
      refine (CNF.eval_eq_true_iff _ _).2 fun c hc => ?_
      obtain ⟨hcF, hne⟩ := List.mem_filter.1 hc
      rw [decide_eq_true_eq] at hne
      obtain ⟨idx', rfl⟩ := mem_cnfOfFamily.1 hcF
      have hidx_ne : idx' ≠ idx := fun h => hne (by rw [h])
      have hfn_ne : (completeEquiv n).symm idx' ≠ (completeEquiv n).symm idx :=
        fun h => hidx_ne ((completeEquiv n).symm.injective h)
      obtain ⟨k, hk⟩ : ∃ k : Fin n,
          (completeEquiv n).symm idx' k ≠ (completeEquiv n).symm idx k := by
        by_contra hall; push Not at hall; exact hfn_ne (funext hall)
      refine (Clause.eval_eq_true_iff _ _).2 ⟨(k, !((completeEquiv n).symm idx' k)),
        List.mem_map.2 ⟨k, List.mem_finRange k, rfl⟩, ?_⟩
      cases h1 : (completeEquiv n).symm idx' k <;> cases h2 : (completeEquiv n).symm idx k <;>
        simp_all
    have hnil_ev := isProof_eval_eq_true (hfilt_proof hproof hnot) hsat [] hnil
    simp at hnil_ev
  have hinj : Function.Injective (completeCNF n) := by
    intro i₁ i₂ heq
    by_contra hne
    have hfn : (completeEquiv n).symm i₁ ≠ (completeEquiv n).symm i₂ :=
      fun h => hne ((completeEquiv n).symm.injective h)
    obtain ⟨k, hk⟩ : ∃ k : Fin n, (completeEquiv n).symm i₁ k ≠ (completeEquiv n).symm i₂ k := by
      by_contra hall; push Not at hall; exact hfn (funext hall)
    have hmem1 : (k, !((completeEquiv n).symm i₁ k)) ∈ completeCNF n i₁ :=
      List.mem_map.2 ⟨k, List.mem_finRange k, rfl⟩
    rw [heq] at hmem1
    obtain ⟨k', _, hk'⟩ := List.mem_map.1 hmem1
    obtain ⟨rfl, hb⟩ := Prod.mk.inj hk'
    exact hk (Bool.not_inj hb.symm)
  have hne_nil : ∀ idx : Fin (2 ^ n), completeCNF n idx ≠ [] := fun idx h => by
    have := congrArg List.length h
    simp only [completeCNF, List.length_map, List.length_finRange, List.length_nil] at this
    omega
  have hsub : insert ([] : Clause (Fin n)) (Finset.univ.image (completeCNF n)) ⊆ ls.toFinset := by
    intro c hc
    rcases Finset.mem_insert.1 hc with rfl | hc'
    · exact List.mem_toFinset.2 hnil
    · obtain ⟨idx, _, rfl⟩ := Finset.mem_image.1 hc'
      exact List.mem_toFinset.2 (hmem_all idx)
  have hnot_mem : ([] : Clause (Fin n)) ∉ Finset.univ.image (completeCNF n) := by
    intro h; obtain ⟨idx, _, h0⟩ := Finset.mem_image.1 h; exact hne_nil idx h0
  calc 2 ^ n + 1
      = (Finset.univ : Finset (Fin (2 ^ n))).card + 1 := by simp
    _ = (Finset.univ.image (completeCNF n)).card + 1 := by
        rw [Finset.card_image_of_injective _ hinj]
    _ = (insert ([] : Clause (Fin n)) (Finset.univ.image (completeCNF n))).card :=
        (Finset.card_insert_of_notMem hnot_mem).symm
    _ ≤ ls.toFinset.card := Finset.card_le_card hsub
    _ ≤ ls.length := List.toFinset_card_le ls

/-- Joint non-vacuity witness for **Theorems 1, 2, 3, and 5**: exhibits concrete non-degenerate
parameters `(n, r, s, t)` and unsatisfiable formula `F` satisfying all hypotheses of Theorems 1,
2, 3, and 5 simultaneously. -/
theorem witness_theorems_1_2_3_5 :
    ∃ (n r s t : ℕ) (F : Fin r → Clause (Fin n)),
      2 ≤ n ∧ n ≤ r ∧ n + 1 ≤ s ∧ s ≤ t ∧
      (r : ℝ) ^ (4 : ℕ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ (n : ℝ) ^ (5 : ℝ) ∧
      ¬ (cnfOfFamily F).Satisfiable ∧
      (∃ π, ResKRefutation 2 (reflectionFormula n r s t) π ∧
        resKProofSize π ≤
          220 * (t * r * n ^ 2 + t * r ^ 2 + s * t ^ 2 * n ^ 3 + s * t ^ 3 * n)) := by
  let n := phpThreshold
  let r := n
  let s := n + 1
  let t := n ^ 4
  have hn2 : 2 ≤ n := by unfold n phpThreshold; decide
  have hst : s ≤ t := by
    dsimp only [s, t]
    have hsq : 4 ≤ n * n := by nlinarith
    have h4 : n ^ 4 = (n * n) * (n * n) := by ring
    nlinarith
  have hrt : (r : ℝ) ^ (4 : ℕ) ≤ (t : ℝ) := by
    dsimp only [r, t]; exact_mod_cast le_rfl
  have htc : (t : ℝ) ≤ (n : ℝ) ^ (5 : ℝ) := by
    dsimp only [t]
    have h5 : (5 : ℝ) = (5 : ℕ) := by norm_num
    rw [h5, Real.rpow_natCast]
    exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega : 4 ≤ 5)
  obtain ⟨π, href, hsz⟩ := theorem5_res2_upper_bound (n := n) (r := r) (s := s) (t := t)
    (by omega) (by omega) (by omega) (by omega)
  exact ⟨n, r, s, t, hardPHPFamily le_rfl le_rfl, hn2, le_rfl, le_rfl, hst, hrt, htc,
    hardPHPFamily_unsat le_rfl le_rfl, π, href, hsz⟩

private theorem witness_piecewise_bound (M n : ℕ) (hn : 1 ≤ n) :
    (if M ≤ n then n else 2 ^ n) ≤ (2 ^ M + 1) * n ^ 1 := by
  rw [pow_one]
  split_ifs with h
  · exact Nat.le_mul_of_pos_left n (Nat.add_pos_right (2 ^ M) Nat.one_pos)
  · have hlt : n ≤ M := Nat.le_of_not_ge h
    have h1 : 2 ^ n ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) hlt
    have h2 : 2 ^ M ≤ (2 ^ M + 1) * 1 := by rw [mul_one]; exact Nat.le_add_right _ 1
    exact h1.trans (h2.trans (Nat.mul_le_mul_left _ hn))

/-- Joint non-vacuity witness for **Theorem 4 / Theorem 23**: exhibits a concrete family
`{A_n}_{n ≥ 1}` of `Nodup` unsatisfiable CNFs with polynomial clause count and resolution lower
bound `> 2 ^ (n ^ (1 / 6))` for every `n ≥ 1`, and applies `theorem4_res2_separation` to obtain an
explicit polynomial `p` and exponential `Res(2)`-vs-Resolution separation. -/
theorem witness_theorem4 :
    ∃ (r : ℕ → ℕ) (A : ∀ n, Fin (r n) → Clause (Fin n)) (δ : ℝ) (p : Polynomial ℕ) (K D : ℕ),
      0 < δ ∧
      ∀ n, 1 ≤ n →
        ¬ (cnfOfFamily (A n)).Satisfiable ∧
        (∀ ls : List (Clause (Sum (Fin n) (RefVar n (r n) (n + 1) (p.eval n)))),
          (disjointConj (cnfOfFamily (A n)) (refFormula (A n) (n + 1) (p.eval n))).IsProof ls →
          [] ∈ ls → (2 : ℝ) ^ ((n : ℝ) ^ δ) < (ls.length : ℝ)) ∧
        (∃ π : List (DNF (Sum (Fin n) (RefVar n (r n) (n + 1) (p.eval n)))),
          ResKRefutation 2
            (disjointConj (cnfOfFamily (A n)) (refFormula (A n) (n + 1) (p.eval n))) π ∧
          resKProofSize π ≤ K * n ^ D) := by
  let r : ℕ → ℕ := fun n => if phpThreshold ≤ n then n else 2 ^ n
  let A : ∀ n, Fin (r n) → Clause (Fin n) := fun n =>
    if h : phpThreshold ≤ n then
      fun idx => hardPHPFamily h le_rfl (idx.cast (by simp [r, h]))
    else
      fun idx => completeCNF n (idx.cast (by simp [r, h]))
  have hr_poly : ∀ n, 1 ≤ n → r n ≤ (2 ^ phpThreshold + 1) * n ^ 1 :=
    fun n hn => witness_piecewise_bound phpThreshold n hn
  have hnd : ∀ n, 1 ≤ n → ∀ m : Fin (r n), (A n m).Nodup := fun n _ m => by
    dsimp only [A]
    split_ifs with h
    · exact hardPHPFamily_nodup h le_rfl _
    · exact completeCNF_nodup n _
  have hunsat : ∀ n, 1 ≤ n → ¬ (cnfOfFamily (A n)).Satisfiable := fun n _ => by
    dsimp only [A]
    split_ifs with h
    · rintro ⟨α, hα⟩
      apply hardPHPFamily_unsat h le_rfl
      refine ⟨α, (CNF.eval_eq_true_iff α _).2 fun c hc => ?_⟩
      obtain ⟨m, rfl⟩ := mem_cnfOfFamily.1 hc
      have hmem : hardPHPFamily h le_rfl m ∈
          cnfOfFamily (fun idx : Fin (r n) => hardPHPFamily h le_rfl (idx.cast (by simp [r, h]))) :=
        mem_cnfOfFamily.2 ⟨m.cast (by simp [r, h]), by simp⟩
      exact (CNF.eval_eq_true_iff α _).1 hα _ hmem
    · rintro ⟨α, hα⟩
      apply completeCNF_unsat n
      refine ⟨α, (CNF.eval_eq_true_iff α _).2 fun c hc => ?_⟩
      obtain ⟨m, rfl⟩ := mem_cnfOfFamily.1 hc
      have hmem : completeCNF n m ∈
          cnfOfFamily (fun idx : Fin (r n) => completeCNF n (idx.cast (by simp [r, h]))) :=
        mem_cnfOfFamily.2 ⟨m.cast (by simp [r, h]), by simp⟩
      exact (CNF.eval_eq_true_iff α _).1 hα _ hmem
  have hhard : ∀ n, 1 ≤ n → ∀ ls : List (Clause (Fin n)),
      (cnfOfFamily (A n)).IsProof ls → [] ∈ ls →
      (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 6)) < (ls.length : ℝ) := fun n hn ls hp hnil => by
    dsimp only [A] at hp
    split_ifs at hp with h
    · have hsub : ∀ c ∈ cnfOfFamily (fun idx : Fin (r n) =>
          hardPHPFamily h le_rfl (idx.cast (by simp [r, h]))),
          c ∈ cnfOfFamily (hardPHPFamily h le_rfl) := by
        intro c hc
        obtain ⟨idx, rfl⟩ := mem_cnfOfFamily.1 hc
        exact mem_cnfOfFamily.2 ⟨idx.cast (by simp [r, h]), rfl⟩
      have hmono : ∀ {qs : List (Clause (Fin n))},
          (cnfOfFamily (fun idx : Fin (r n) =>
            hardPHPFamily h le_rfl (idx.cast (by simp [r, h])))).IsProof qs →
          (cnfOfFamily (hardPHPFamily h le_rfl)).IsProof qs := by
        intro qs hq
        induction hq with
        | nil => exact .nil
        | mem _ hc ih => exact ih.mem (hsub _ hc)
        | @resolvent _ _ _ v _ hc₁ hc₂ hv₁ hv₂ ih => exact ih.resolvent v hc₁ hc₂ hv₁ hv₂
      exact hardPHPFamily_resolution_lower_bound h le_rfl (hmono hp) hnil
    · have hsub : ∀ c ∈ cnfOfFamily (fun idx : Fin (r n) =>
          completeCNF n (idx.cast (by simp [r, h]))), c ∈ cnfOfFamily (completeCNF n) := by
        intro c hc
        obtain ⟨idx, rfl⟩ := mem_cnfOfFamily.1 hc
        exact mem_cnfOfFamily.2 ⟨idx.cast (by simp [r, h]), rfl⟩
      have hmono : ∀ {qs : List (Clause (Fin n))},
          (cnfOfFamily (fun idx : Fin (r n) =>
            completeCNF n (idx.cast (by simp [r, h])))).IsProof qs →
          (cnfOfFamily (completeCNF n)).IsProof qs := by
        intro qs hq
        induction hq with
        | nil => exact .nil
        | mem _ hc ih => exact ih.mem (hsub _ hc)
        | @resolvent _ _ _ v _ hc₁ hc₂ hv₁ hv₂ ih => exact ih.resolvent v hc₁ hc₂ hv₁ hv₂
      have hge := completeCNF_lower_bound hn (hmono hp) hnil
      have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hexp : (n : ℝ) ^ ((1 : ℝ) / 6) ≤ (n : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hn_r (by norm_num : (1 : ℝ) / 6 ≤ 1)
      have hpow : (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 6)) ≤ (2 : ℝ) ^ (n : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      have hpow_nat : (2 : ℝ) ^ (n : ℝ) = ((2 ^ n : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]; norm_cast
      have hge_r : ((2 ^ n : ℕ) : ℝ) + 1 ≤ (ls.length : ℝ) := by exact_mod_cast hge
      linarith
  obtain ⟨δ, hδ, p, K, D, hsep⟩ :=
    theorem4_res2_separation (γ := (1 : ℝ) / 6) (by norm_num) r (2 ^ phpThreshold + 1) 1
      hr_poly A hnd hunsat hhard
  exact ⟨r, A, δ, p, K, D, hδ, fun n hn => ⟨hunsat n hn, (hsep n hn).1, (hsep n hn).2⟩⟩

end Papers.lipics_mfcs_2019_37
