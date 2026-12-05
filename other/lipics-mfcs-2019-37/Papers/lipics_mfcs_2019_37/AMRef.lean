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

public import Papers.lipics_mfcs_2019_37.LevelledRef
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# Unlevelled Unary Refutation Statement `REF(F, s̃)`

Formalizes the unlevelled unary resolution refutation statement `REF(F, s̃)` from
Atserias–Müller [2] and its size-preserving reduction to the levelled refutation statement
`REF_{n+1, ⌊s̃/(n+1)⌋}^F`, used to deduce Theorem 2 from Theorem 1 in Michal Garlík, *Resolution
Lower Bounds for Refutation Statements* (LIPIcs MFCS 2019, `doi:10.4230/LIPIcs.MFCS.2019.37`).

## Main definitions

* `AMRefVar`, `amPrevLine`, `amRefFormula`: variables and clauses of `REF(F, s̃)`.

## Main results

* `refutableInSize_ref_of_amRef`: any resolution refutation of `REF(F, s̃)` of length `L` yields
  a resolution refutation of `REF_{n+1, ⌊s̃/(n+1)⌋}^F` of length at most `L`.
-/

public section

namespace Papers.lipics_mfcs_2019_37

open Cslib.Logic.PL

/-- Variables of the unlevelled unary resolution refutation statement `REF(F, s̃)` from
Atserias–Müller [2], encoding a length-`s̃` resolution refutation of `F`. -/
inductive AMRefVar (n r sTilde : ℕ)
  /-- `D(u, k, b)`: literal `x_k^b` belongs to line `u`. -/
  | D (u : Fin sTilde) (k : Fin n) (b : Bool)
  /-- `L(u, v)`: earlier line `v < u` is the left (positive-pivot) premise of line `u`. -/
  | L (u : Fin sTilde) (v : Fin u.val)
  /-- `R(u, v)`: earlier line `v < u` is the right (negative-pivot) premise of line `u`. -/
  | R (u : Fin sTilde) (v : Fin u.val)
  /-- `V(u, k)`: line `u` is derived by resolving on variable `x_k`. -/
  | V (u : Fin sTilde) (k : Fin n)
  /-- `I(u, m)`: line `u` is a weakening of initial clause `F m`. -/
  | I (u : Fin sTilde) (m : Fin r)
  deriving DecidableEq

/-- Embed `v : Fin u.val` into `Fin sTilde`. -/
@[expose] def amPrevLine {sTilde : ℕ} {u : Fin sTilde} (v : Fin u.val) : Fin sTilde :=
  ⟨v.val, v.isLt.trans u.isLt⟩

/-- Clauses of the unlevelled unary resolution refutation statement `REF(F, s̃)` [2]. -/
def amRefFormula {n r : ℕ} (F : Fin r → Clause (Fin n)) (sTilde : ℕ) : CNF (AMRefVar n r sTilde) :=
  ((List.finRange sTilde).flatMap fun u =>
    (List.finRange r).flatMap fun m =>
      (F m).map fun l => [(AMRefVar.I u m, false), (AMRefVar.D u l.1 l.2, true)]) ++
  ((List.finRange sTilde).flatMap fun u =>
    (List.finRange n).map fun k =>
      [(AMRefVar.D u k true, false), (AMRefVar.D u k false, false)]) ++
  ((List.finRange sTilde).flatMap fun u =>
    (List.finRange u.val).flatMap fun v =>
      (List.finRange n).map fun k =>
        [(AMRefVar.L u v, false), (AMRefVar.V u k, false),
          (AMRefVar.D (amPrevLine v) k true, true)]) ++
  ((List.finRange sTilde).flatMap fun u =>
    (List.finRange u.val).flatMap fun v =>
      (List.finRange n).map fun k =>
        [(AMRefVar.R u v, false), (AMRefVar.V u k, false),
          (AMRefVar.D (amPrevLine v) k false, true)]) ++
  ((List.finRange sTilde).flatMap fun u =>
    (List.finRange u.val).flatMap fun v =>
      (List.finRange n).flatMap fun k =>
        (List.finRange n).flatMap fun k' =>
          ([false, true].filter fun b => decide ((k', b) ≠ (k, true))).map fun b =>
            [(AMRefVar.L u v, false), (AMRefVar.V u k, false),
              (AMRefVar.D (amPrevLine v) k' b, false), (AMRefVar.D u k' b, true)]) ++
  ((List.finRange sTilde).flatMap fun u =>
    (List.finRange u.val).flatMap fun v =>
      (List.finRange n).flatMap fun k =>
        (List.finRange n).flatMap fun k' =>
          ([false, true].filter fun b => decide ((k', b) ≠ (k, false))).map fun b =>
            [(AMRefVar.R u v, false), (AMRefVar.V u k, false),
              (AMRefVar.D (amPrevLine v) k' b, false), (AMRefVar.D u k' b, true)]) ++
  (if hs : 0 < sTilde then
    (List.finRange n).flatMap fun k =>
      [false, true].map fun b => [(AMRefVar.D ⟨sTilde - 1, by omega⟩ k b, false)]
   else []) ++
  ((List.finRange sTilde).map fun u =>
    ((List.finRange r).map fun m => (AMRefVar.I u m, true)) ++
    ((List.finRange n).map fun k => (AMRefVar.V u k, true))) ++
  ((List.finRange sTilde).map fun u =>
    ((List.finRange r).map fun m => (AMRefVar.I u m, true)) ++
    ((List.finRange u.val).map fun v => (AMRefVar.L u v, true))) ++
  ((List.finRange sTilde).map fun u =>
    ((List.finRange r).map fun m => (AMRefVar.I u m, true)) ++
    ((List.finRange u.val).map fun v => (AMRefVar.R u v, true))) ++
  ((List.finRange sTilde).flatMap fun u =>
    (List.finRange n).flatMap fun k =>
      ((List.finRange n).filter fun k' => decide (k ≠ k')).map fun k' =>
        [(AMRefVar.V u k, false), (AMRefVar.V u k', false)]) ++
  ((List.finRange sTilde).flatMap fun u =>
    (List.finRange r).flatMap fun m =>
      ((List.finRange r).filter fun m' => decide (m ≠ m')).map fun m' =>
        [(AMRefVar.I u m, false), (AMRefVar.I u m', false)]) ++
  ((List.finRange sTilde).flatMap fun u =>
    (List.finRange u.val).flatMap fun v =>
      ((List.finRange u.val).filter fun v' => decide (v ≠ v')).map fun v' =>
        [(AMRefVar.L u v, false), (AMRefVar.L u v', false)]) ++
  ((List.finRange sTilde).flatMap fun u =>
    (List.finRange u.val).flatMap fun v =>
      ((List.finRange u.val).filter fun v' => decide (v ≠ v')).map fun v' =>
        [(AMRefVar.R u v, false), (AMRefVar.R u v', false)]) ++
  ((List.finRange sTilde).flatMap fun u =>
    (List.finRange r).flatMap fun m =>
      (List.finRange n).map fun k =>
        [(AMRefVar.I u m, false), (AMRefVar.V u k, false)])

/-- **Reduction from `REF(F, s̃)` to `REF_{n+1, ⌊s̃/(n+1)⌋}^F`**: any resolution refutation of
`amRefFormula F sTilde` of length `L` yields a resolution refutation of `refFormula F (n + 1) t`
(`t = sTilde / (n + 1)`) of length at most `L`, whenever `1 ≤ t` and `F` has at least one
non-tautological clause. -/
theorem refutableInSize_ref_of_amRef {n r sTilde L : ℕ} {F : Fin r → Clause (Fin n)}
    (ht : 1 ≤ sTilde / (n + 1)) (hntF : ∃ m₀ : Fin r, Clause.IsNonTaut (F m₀))
    (href : (amRefFormula F sTilde).RefutableInSize L) :
    (refFormula F (n + 1) (sTilde / (n + 1))).RefutableInSize L := by
  classical
  set s := n + 1
  set t := sTilde / s
  have hs_pos : 0 < s := Nat.succ_pos n
  have hst_le : s * t ≤ sTilde := Nat.mul_div_le sTilde s
  set off := sTilde - s * t
  have hoff_eq : off + s * t = sTilde := Nat.sub_add_cancel hst_le
  have hsTilde_pos : 0 < sTilde := by
    have : 0 < s * t := Nat.mul_pos hs_pos (by omega)
    omega
  obtain ⟨m₀, hm₀⟩ := hntF
  let τ : LitSubst (AMRefVar n r sTilde) (RefVar n r s t) := fun x =>
    match x with
    | .D u k b =>
      if hu : off ≤ u.val then
        let rel := u.val - off
        .inr (.D ⟨rel / t, by
          have : rel < s * t := by omega
          exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ ⟨rel % t, Nat.mod_lt _ (by omega)⟩ k b,
          true)
      else
        .inl (decide ((k, b) ∈ F m₀))
    | .I u m =>
      if hu : off ≤ u.val then
        let rel := u.val - off
        if h0 : rel / t = 0 then
          .inr (.I ⟨rel % t, Nat.mod_lt _ (by omega)⟩ m, true)
        else .inl false
      else .inl (decide (m = m₀))
    | .V u k =>
      if hu : off ≤ u.val then
        let rel := u.val - off
        if h0 : 0 < rel / t then
          .inr (.V ⟨rel / t - 1, by
            have : rel < s * t := by omega
            have hlt : rel / t < s := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
            omega⟩ ⟨rel % t, Nat.mod_lt _ (by omega)⟩ k, true)
        else .inl false
      else .inl false
    | .L u v =>
      if hu : off ≤ u.val then
        if hv : off ≤ v.val then
          let relu := u.val - off
          let relv := v.val - off
          if hstep : relu / t = relv / t + 1 then
            .inr (.L ⟨relv / t, by
              have : relu < s * t := by omega
              have hlt : relu / t < s := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
              omega⟩ ⟨relu % t, Nat.mod_lt _ (by omega)⟩ ⟨relv % t, Nat.mod_lt _ (by omega)⟩,
              true)
          else .inl false
        else .inl false
      else .inl false
    | .R u v =>
      if hu : off ≤ u.val then
        if hv : off ≤ v.val then
          let relu := u.val - off
          let relv := v.val - off
          if hstep : relu / t = relv / t + 1 then
            .inr (.R ⟨relv / t, by
              have : relu < s * t := by omega
              have hlt : relu / t < s := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
              omega⟩ ⟨relu % t, Nat.mod_lt _ (by omega)⟩ ⟨relv % t, Nat.mod_lt _ (by omega)⟩,
              true)
          else .inl false
        else .inl false
      else .inl false
  have hsub := refutableInSize_substNonTaut τ href
  apply refutableInSize_of_forall_weakening _ hsub
  intro d hd
  obtain ⟨⟨c, hc, hsat, rfl⟩, _⟩ := CNF.mem_substNonTaut.1 hd
  have hkeep : ∀ (w : AMRefVar n r sTilde) (v : RefVar n r s t) (b : Bool),
      τ w = .inr (v, true) → Literal.subst τ (w, b) = .inr (v, b) := by
    intro w v b hw; rw [Literal.subst_of_eq_inr hw]; cases b <;> rfl
  have hsat_false : ∀ (w : AMRefVar n r sTilde), (w, false) ∈ c → τ w = .inl false → False := by
    intro w hw hτw
    have : Clause.isSatBySubst τ c = true :=
      Clause.isSatBySubst_eq_true_iff.2 ⟨(w, false), hw, by rw [Literal.subst_of_eq_inl hτw]; rfl⟩
    simp [hsat] at this
  have hsat_true : ∀ (w : AMRefVar n r sTilde), (w, true) ∈ c → τ w = .inl true → False := by
    intro w hw hτw
    have : Clause.isSatBySubst τ c = true :=
      Clause.isSatBySubst_eq_true_iff.2 ⟨(w, true), hw, by rw [Literal.subst_of_eq_inl hτw]; rfl⟩
    simp [hsat] at this
  have hmem_of_lit : ∀ (w : AMRefVar n r sTilde) (v : RefVar n r s t) (b : Bool),
      (w, b) ∈ c → τ w = .inr (v, true) → (v, b) ∈ Clause.subst τ c := fun w v b hw hτw =>
    Clause.mem_subst.2 ⟨(w, b), hw, hkeep w v b hτw⟩
  simp only [amRefFormula, List.mem_append] at hc
  rcases hc with (((((((((((((hc1 | hc2) | hc3) | hc4) | hc5) | hc6) | hc7) | hc8) | hc9) | hc10) |
      hc11) | hc12) | hc13) | hc14) | hc15
  · -- (A1) Initial clause inclusion
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hc1
    obtain ⟨u, m, ⟨k, b⟩, hkb, rfl⟩ := hc1
    by_cases hu : off ≤ u.val
    · by_cases h0 : (u.val - off) / t = 0
      · let j : Fin t := ⟨(u.val - off) % t, Nat.mod_lt _ (by omega)⟩
        refine ⟨[(RefVar.I j m, false), (RefVar.D ⟨0, hs_pos⟩ j k b, true)],
          mem_refFormula_iff.2 (Or.inl (mem_refClauses1.2 ⟨hs_pos, j, m, k, b, hkb, rfl⟩)), ?_⟩
        intro l hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact hmem_of_lit (AMRefVar.I u m) (RefVar.I j m) false (by simp)
            (by simp only [τ, hu, h0, ↓reduceDIte, j])
        · apply hmem_of_lit (AMRefVar.D u k b) (RefVar.D ⟨0, hs_pos⟩ j k b) true (by simp)
          simp only [τ, hu, ↓reduceDIte, j]
          congr 3; ext; exact h0
      · exact absurd (by simp only [τ, hu, h0, ↓reduceDIte])
          (hsat_false (AMRefVar.I u m) (by simp))
    · by_cases hm : m = m₀
      · subst hm
        exact absurd (by simp [τ, hu, hkb]) (hsat_true (AMRefVar.D u k b) (by simp))
      · exact absurd (by simp [τ, hu, hm]) (hsat_false (AMRefVar.I u m) (by simp))
  · -- (A2) Non-tautology
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hc2
    obtain ⟨u, k, rfl⟩ := hc2
    by_cases hu : off ≤ u.val
    · let i : Fin s := ⟨(u.val - off) / t,
        Nat.div_lt_of_lt_mul (by have := u.isLt; rw [mul_comm]; omega)⟩
      let j : Fin t := ⟨(u.val - off) % t, Nat.mod_lt _ (by omega)⟩
      refine ⟨[(RefVar.D i j k true, false), (RefVar.D i j k false, false)],
        mem_refFormula_iff.2 (Or.inr (Or.inl (mem_refClauses2.2 ⟨i, j, k, rfl⟩))), ?_⟩
      intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact hmem_of_lit (AMRefVar.D u k true) (RefVar.D i j k true) false (by simp)
          (by simp only [τ, hu, ↓reduceDIte, i, j])
      · exact hmem_of_lit (AMRefVar.D u k false) (RefVar.D i j k false) false (by simp)
          (by simp only [τ, hu, ↓reduceDIte, i, j])
    · by_cases ht_mem : (k, true) ∈ F m₀
      · have hf_mem : (k, false) ∉ F m₀ := fun hf => hm₀ k ⟨ht_mem, hf⟩
        exact absurd (by simp [τ, hu, hf_mem]) (hsat_false (AMRefVar.D u k false) (by simp))
      · exact absurd (by simp [τ, hu, ht_mem]) (hsat_false (AMRefVar.D u k true) (by simp))
  · -- (A3) Left pivot presence
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hc3
    obtain ⟨u, v, k, rfl⟩ := hc3
    by_cases hu : off ≤ u.val
    · by_cases hv : off ≤ v.val
      · by_cases hstep : (u.val - off) / t = (v.val - off) / t + 1
        · have h0u : 0 < (u.val - off) / t := by rw [hstep]; exact Nat.succ_pos _
          have hi_lt : (v.val - off) / t < s - 1 := by
            have hlt : (u.val - off) / t < s :=
              Nat.div_lt_of_lt_mul (by have := u.isLt; rw [mul_comm]; omega)
            rw [hstep] at hlt; omega
          let i : Fin (s - 1) := ⟨(v.val - off) / t, hi_lt⟩
          let j : Fin t := ⟨(u.val - off) % t, Nat.mod_lt _ (by omega)⟩
          let j' : Fin t := ⟨(v.val - off) % t, Nat.mod_lt _ (by omega)⟩
          refine ⟨[(RefVar.L i j j', false), (RefVar.V i j k, false),
            (RefVar.D (finLevelPred i) j' k true, true)],
            mem_refFormula_iff.2 (Or.inr (Or.inr (Or.inl (mem_refClauses3.2
              ⟨i, j, j', k, rfl⟩)))), ?_⟩
          intro l hl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl
          · exact hmem_of_lit (AMRefVar.L u v) (RefVar.L i j j') false (by simp)
              (by simp only [τ, hu, hv, hstep, ↓reduceDIte, i, j, j'])
          · apply hmem_of_lit (AMRefVar.V u k) (RefVar.V i j k) false (by simp)
            simp only [τ, hu, h0u, ↓reduceDIte, i, j]
            congr 3; ext; dsimp; rw [hstep]; omega
          · apply hmem_of_lit (AMRefVar.D (amPrevLine v) k true)
              (RefVar.D (finLevelPred i) j' k true) true (by simp)
            simp only [τ, amPrevLine, hv, ↓reduceDIte, j']
            congr 3
        · exact absurd (by simp only [τ, hu, hv, hstep, ↓reduceDIte])
            (hsat_false (AMRefVar.L u v) (by simp))
      · exact absurd (by simp only [τ, hu, hv, ↓reduceDIte]) (hsat_false (AMRefVar.L u v) (by simp))
    · exact absurd (by simp only [τ, hu, ↓reduceDIte]) (hsat_false (AMRefVar.L u v) (by simp))
  · -- (A4) Right pivot presence
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hc4
    obtain ⟨u, v, k, rfl⟩ := hc4
    by_cases hu : off ≤ u.val
    · by_cases hv : off ≤ v.val
      · by_cases hstep : (u.val - off) / t = (v.val - off) / t + 1
        · have h0u : 0 < (u.val - off) / t := by rw [hstep]; exact Nat.succ_pos _
          have hi_lt : (v.val - off) / t < s - 1 := by
            have hlt : (u.val - off) / t < s :=
              Nat.div_lt_of_lt_mul (by have := u.isLt; rw [mul_comm]; omega)
            rw [hstep] at hlt; omega
          let i : Fin (s - 1) := ⟨(v.val - off) / t, hi_lt⟩
          let j : Fin t := ⟨(u.val - off) % t, Nat.mod_lt _ (by omega)⟩
          let j' : Fin t := ⟨(v.val - off) % t, Nat.mod_lt _ (by omega)⟩
          refine ⟨[(RefVar.R i j j', false), (RefVar.V i j k, false),
            (RefVar.D (finLevelPred i) j' k false, true)],
            mem_refFormula_iff.2 (Or.inr (Or.inr (Or.inr (Or.inl (mem_refClauses4.2
              ⟨i, j, j', k, rfl⟩))))), ?_⟩
          intro l hl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl
          · exact hmem_of_lit (AMRefVar.R u v) (RefVar.R i j j') false (by simp)
              (by simp only [τ, hu, hv, hstep, ↓reduceDIte, i, j, j'])
          · apply hmem_of_lit (AMRefVar.V u k) (RefVar.V i j k) false (by simp)
            simp only [τ, hu, h0u, ↓reduceDIte, i, j]
            congr 3; ext; dsimp; rw [hstep]; omega
          · apply hmem_of_lit (AMRefVar.D (amPrevLine v) k false)
              (RefVar.D (finLevelPred i) j' k false) true (by simp)
            simp only [τ, amPrevLine, hv, ↓reduceDIte, j']
            congr 3
        · exact absurd (by simp only [τ, hu, hv, hstep, ↓reduceDIte])
            (hsat_false (AMRefVar.R u v) (by simp))
      · exact absurd (by simp only [τ, hu, hv, ↓reduceDIte]) (hsat_false (AMRefVar.R u v) (by simp))
    · exact absurd (by simp only [τ, hu, ↓reduceDIte]) (hsat_false (AMRefVar.R u v) (by simp))
  · -- (A5) Left literal propagation
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at hc5
    obtain ⟨u, v, k, k', b, ⟨_, hne⟩, rfl⟩ := hc5
    by_cases hu : off ≤ u.val
    · by_cases hv : off ≤ v.val
      · by_cases hstep : (u.val - off) / t = (v.val - off) / t + 1
        · have h0u : 0 < (u.val - off) / t := by rw [hstep]; exact Nat.succ_pos _
          have hi_lt : (v.val - off) / t < s - 1 := by
            have hlt : (u.val - off) / t < s :=
              Nat.div_lt_of_lt_mul (by have := u.isLt; rw [mul_comm]; omega)
            rw [hstep] at hlt; omega
          let i : Fin (s - 1) := ⟨(v.val - off) / t, hi_lt⟩
          let j : Fin t := ⟨(u.val - off) % t, Nat.mod_lt _ (by omega)⟩
          let j' : Fin t := ⟨(v.val - off) % t, Nat.mod_lt _ (by omega)⟩
          refine ⟨[(RefVar.L i j j', false), (RefVar.V i j k, false),
            (RefVar.D (finLevelPred i) j' k' b, false),
            (RefVar.D (finLevelSucc i) j k' b, true)],
            mem_refFormula_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_refClauses5.2
              ⟨i, j, j', k, k', b, hne, rfl⟩)))))), ?_⟩
          intro l hl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl
          · exact hmem_of_lit (AMRefVar.L u v) (RefVar.L i j j') false (by simp)
              (by simp only [τ, hu, hv, hstep, ↓reduceDIte, i, j, j'])
          · apply hmem_of_lit (AMRefVar.V u k) (RefVar.V i j k) false (by simp)
            simp only [τ, hu, h0u, ↓reduceDIte, i, j]
            congr 3; ext; dsimp; rw [hstep]; omega
          · apply hmem_of_lit (AMRefVar.D (amPrevLine v) k' b)
              (RefVar.D (finLevelPred i) j' k' b) false (by simp)
            simp only [τ, amPrevLine, hv, ↓reduceDIte, j']
            congr 3
          · apply hmem_of_lit (AMRefVar.D u k' b) (RefVar.D (finLevelSucc i) j k' b) true (by simp)
            simp only [τ, hu, ↓reduceDIte, j]
            congr 3; ext; exact hstep.trans (val_finLevelSucc i).symm
        · exact absurd (by simp only [τ, hu, hv, hstep, ↓reduceDIte])
            (hsat_false (AMRefVar.L u v) (by simp))
      · exact absurd (by simp only [τ, hu, hv, ↓reduceDIte]) (hsat_false (AMRefVar.L u v) (by simp))
    · exact absurd (by simp only [τ, hu, ↓reduceDIte]) (hsat_false (AMRefVar.L u v) (by simp))
  · -- (A6) Right literal propagation
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at hc6
    obtain ⟨u, v, k, k', b, ⟨_, hne⟩, rfl⟩ := hc6
    by_cases hu : off ≤ u.val
    · by_cases hv : off ≤ v.val
      · by_cases hstep : (u.val - off) / t = (v.val - off) / t + 1
        · have h0u : 0 < (u.val - off) / t := by rw [hstep]; exact Nat.succ_pos _
          have hi_lt : (v.val - off) / t < s - 1 := by
            have hlt : (u.val - off) / t < s :=
              Nat.div_lt_of_lt_mul (by have := u.isLt; rw [mul_comm]; omega)
            rw [hstep] at hlt; omega
          let i : Fin (s - 1) := ⟨(v.val - off) / t, hi_lt⟩
          let j : Fin t := ⟨(u.val - off) % t, Nat.mod_lt _ (by omega)⟩
          let j' : Fin t := ⟨(v.val - off) % t, Nat.mod_lt _ (by omega)⟩
          refine ⟨[(RefVar.R i j j', false), (RefVar.V i j k, false),
            (RefVar.D (finLevelPred i) j' k' b, false),
            (RefVar.D (finLevelSucc i) j k' b, true)],
            mem_refFormula_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              (mem_refClauses6.2 ⟨i, j, j', k, k', b, hne, rfl⟩))))))), ?_⟩
          intro l hl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl
          · exact hmem_of_lit (AMRefVar.R u v) (RefVar.R i j j') false (by simp)
              (by simp only [τ, hu, hv, hstep, ↓reduceDIte, i, j, j'])
          · apply hmem_of_lit (AMRefVar.V u k) (RefVar.V i j k) false (by simp)
            simp only [τ, hu, h0u, ↓reduceDIte, i, j]
            congr 3; ext; dsimp; rw [hstep]; omega
          · apply hmem_of_lit (AMRefVar.D (amPrevLine v) k' b)
              (RefVar.D (finLevelPred i) j' k' b) false (by simp)
            simp only [τ, amPrevLine, hv, ↓reduceDIte, j']
            congr 3
          · apply hmem_of_lit (AMRefVar.D u k' b) (RefVar.D (finLevelSucc i) j k' b) true (by simp)
            simp only [τ, hu, ↓reduceDIte, j]
            congr 3; ext; exact hstep.trans (val_finLevelSucc i).symm
        · exact absurd (by simp only [τ, hu, hv, hstep, ↓reduceDIte])
            (hsat_false (AMRefVar.R u v) (by simp))
      · exact absurd (by simp only [τ, hu, hv, ↓reduceDIte]) (hsat_false (AMRefVar.R u v) (by simp))
    · exact absurd (by simp only [τ, hu, ↓reduceDIte]) (hsat_false (AMRefVar.R u v) (by simp))
  · -- (A7) Final clause empty
    simp only [hsTilde_pos, ↓reduceDIte, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_map] at hc7
    obtain ⟨k, b, _, rfl⟩ := hc7
    have hu_last : off ≤ sTilde - 1 := by
      have : 1 ≤ s * t := Nat.mul_pos hs_pos (by omega)
      omega
    have hrel_last : sTilde - 1 - off = t * (s - 1) + (t - 1) := by
      have h1 : s * t = (s - 1) * t + t := by
        conv_lhs => rw [show s = (s - 1) + 1 by omega]
        rw [Nat.add_mul, one_mul]
      rw [mul_comm t (s - 1)]; omega
    have hdiv_last : (sTilde - 1 - off) / t = s - 1 := by
      rw [hrel_last, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    have hmod_last : (sTilde - 1 - off) % t = t - 1 := by
      rw [hrel_last, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    refine ⟨[(RefVar.D ⟨s - 1, by omega⟩ ⟨t - 1, by omega⟩ k b, false)],
      mem_refFormula_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (mem_refClauses7.2 ⟨hs_pos, by omega, k, b, rfl⟩)))))))), ?_⟩
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl
    apply hmem_of_lit (AMRefVar.D ⟨sTilde - 1, by omega⟩ k b)
      (RefVar.D ⟨s - 1, by omega⟩ ⟨t - 1, by omega⟩ k b) false (by simp)
    simp only [τ, hu_last, ↓reduceDIte]
    congr 3 <;> ext <;> dsimp
    · exact hdiv_last
    · exact hmod_last
  · -- (A8) Justification clause
    simp only [List.mem_map, List.mem_finRange, true_and] at hc8
    obtain ⟨u, rfl⟩ := hc8
    by_cases hu : off ≤ u.val
    · by_cases h0 : (u.val - off) / t = 0
      · let j : Fin t := ⟨(u.val - off) % t, Nat.mod_lt _ (by omega)⟩
        refine ⟨_, mem_refFormula_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl (mem_refClauses9.2 ⟨j, rfl⟩)))))))))), ?_⟩
        intro l hl
        obtain ⟨m, _, rfl⟩ := List.mem_map.1 hl
        exact hmem_of_lit (AMRefVar.I u m) (RefVar.I j m) true
          (List.mem_append_left _ (List.mem_map.2 ⟨m, List.mem_finRange m, rfl⟩))
          (by simp only [τ, hu, h0, ↓reduceDIte, j])
      · have h0pos : 0 < (u.val - off) / t := Nat.pos_of_ne_zero h0
        let i : Fin (s - 1) := ⟨(u.val - off) / t - 1, by
          have : (u.val - off) / t < s :=
            Nat.div_lt_of_lt_mul (by have := u.isLt; rw [mul_comm]; omega)
          omega⟩
        let j : Fin t := ⟨(u.val - off) % t, Nat.mod_lt _ (by omega)⟩
        refine ⟨_, mem_refFormula_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl (mem_refClauses8.2 ⟨i, j, rfl⟩))))))))), ?_⟩
        intro l hl
        obtain ⟨k, _, rfl⟩ := List.mem_map.1 hl
        exact hmem_of_lit (AMRefVar.V u k) (RefVar.V i j k) true
          (List.mem_append_right _ (List.mem_map.2 ⟨k, List.mem_finRange k, rfl⟩))
          (by simp only [τ, hu, h0pos, ↓reduceDIte, i, j])
    · exact absurd (by simp [τ, hu]) (hsat_true (AMRefVar.I u m₀)
        (List.mem_append_left _ (List.mem_map.2 ⟨m₀, List.mem_finRange m₀, rfl⟩)))
  · -- (A9) Left premise existence
    simp only [List.mem_map, List.mem_finRange, true_and] at hc9
    obtain ⟨u, rfl⟩ := hc9
    by_cases hu : off ≤ u.val
    · by_cases h0 : (u.val - off) / t = 0
      · let j : Fin t := ⟨(u.val - off) % t, Nat.mod_lt _ (by omega)⟩
        refine ⟨_, mem_refFormula_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl (mem_refClauses9.2 ⟨j, rfl⟩)))))))))), ?_⟩
        intro l hl
        obtain ⟨m, _, rfl⟩ := List.mem_map.1 hl
        exact hmem_of_lit (AMRefVar.I u m) (RefVar.I j m) true
          (List.mem_append_left _ (List.mem_map.2 ⟨m, List.mem_finRange m, rfl⟩))
          (by simp only [τ, hu, h0, ↓reduceDIte, j])
      · have h0pos : 0 < (u.val - off) / t := Nat.pos_of_ne_zero h0
        let i : Fin (s - 1) := ⟨(u.val - off) / t - 1, by
          have : (u.val - off) / t < s :=
            Nat.div_lt_of_lt_mul (by have := u.isLt; rw [mul_comm]; omega)
          omega⟩
        let j : Fin t := ⟨(u.val - off) % t, Nat.mod_lt _ (by omega)⟩
        refine ⟨_, mem_refFormula_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl (mem_refClauses10.2 ⟨i, j, rfl⟩))))))))))), ?_⟩
        intro l hl
        obtain ⟨j', _, rfl⟩ := List.mem_map.1 hl
        have hv_lt : off + t * i.val + j'.val < u.val := by
          have hmul : t * (i.val + 1) ≤ u.val - off := by
            have : i.val + 1 = (u.val - off) / t := by dsimp [i]; omega
            rw [this]; exact Nat.mul_div_le (u.val - off) t
          have hmul2 : t * i.val + j'.val < t * (i.val + 1) := by
            rw [Nat.mul_add, mul_one]; omega
          omega
        let v : Fin u.val := ⟨off + t * i.val + j'.val, hv_lt⟩
        have hv_ge : off ≤ v.val := by dsimp [v]; omega
        have hv_rel : v.val - off = t * i.val + j'.val := by dsimp [v]; omega
        have hv_div : (v.val - off) / t = i.val := by
          rw [hv_rel, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j'.isLt, add_zero]
        have hv_mod : (v.val - off) % t = j'.val := by
          rw [hv_rel, Nat.mul_add_mod, Nat.mod_eq_of_lt j'.isLt]
        have hstep : (u.val - off) / t = (v.val - off) / t + 1 := by
          rw [hv_div]; dsimp [i]; omega
        refine hmem_of_lit (AMRefVar.L u v) (RefVar.L i j j') true
          (List.mem_append_right _ (List.mem_map.2 ⟨v, List.mem_finRange v, rfl⟩)) ?_
        simp only [τ, hu, hv_ge, hstep, ↓reduceDIte, i, j]
        congr 3
        exact Fin.ext hv_mod
    · exact absurd (by simp [τ, hu]) (hsat_true (AMRefVar.I u m₀)
        (List.mem_append_left _ (List.mem_map.2 ⟨m₀, List.mem_finRange m₀, rfl⟩)))
  · -- (A10) Right premise existence
    simp only [List.mem_map, List.mem_finRange, true_and] at hc10
    obtain ⟨u, rfl⟩ := hc10
    by_cases hu : off ≤ u.val
    · by_cases h0 : (u.val - off) / t = 0
      · let j : Fin t := ⟨(u.val - off) % t, Nat.mod_lt _ (by omega)⟩
        refine ⟨_, mem_refFormula_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl (mem_refClauses9.2 ⟨j, rfl⟩)))))))))), ?_⟩
        intro l hl
        obtain ⟨m, _, rfl⟩ := List.mem_map.1 hl
        exact hmem_of_lit (AMRefVar.I u m) (RefVar.I j m) true
          (List.mem_append_left _ (List.mem_map.2 ⟨m, List.mem_finRange m, rfl⟩))
          (by simp only [τ, hu, h0, ↓reduceDIte, j])
      · have h0pos : 0 < (u.val - off) / t := Nat.pos_of_ne_zero h0
        let i : Fin (s - 1) := ⟨(u.val - off) / t - 1, by
          have : (u.val - off) / t < s :=
            Nat.div_lt_of_lt_mul (by have := u.isLt; rw [mul_comm]; omega)
          omega⟩
        let j : Fin t := ⟨(u.val - off) % t, Nat.mod_lt _ (by omega)⟩
        refine ⟨_, mem_refFormula_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inl (mem_refClauses11.2 ⟨i, j, rfl⟩)))))))))))), ?_⟩
        intro l hl
        obtain ⟨j', _, rfl⟩ := List.mem_map.1 hl
        have hv_lt : off + t * i.val + j'.val < u.val := by
          have hmul : t * (i.val + 1) ≤ u.val - off := by
            have : i.val + 1 = (u.val - off) / t := by dsimp [i]; omega
            rw [this]; exact Nat.mul_div_le (u.val - off) t
          have hmul2 : t * i.val + j'.val < t * (i.val + 1) := by
            rw [Nat.mul_add, mul_one]; omega
          omega
        let v : Fin u.val := ⟨off + t * i.val + j'.val, hv_lt⟩
        have hv_ge : off ≤ v.val := by dsimp [v]; omega
        have hv_rel : v.val - off = t * i.val + j'.val := by dsimp [v]; omega
        have hv_div : (v.val - off) / t = i.val := by
          rw [hv_rel, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j'.isLt, add_zero]
        have hv_mod : (v.val - off) % t = j'.val := by
          rw [hv_rel, Nat.mul_add_mod, Nat.mod_eq_of_lt j'.isLt]
        have hstep : (u.val - off) / t = (v.val - off) / t + 1 := by
          rw [hv_div]; dsimp [i]; omega
        refine hmem_of_lit (AMRefVar.R u v) (RefVar.R i j j') true
          (List.mem_append_right _ (List.mem_map.2 ⟨v, List.mem_finRange v, rfl⟩)) ?_
        simp only [τ, hu, hv_ge, hstep, ↓reduceDIte, i, j]
        congr 3
        exact Fin.ext hv_mod
    · exact absurd (by simp [τ, hu]) (hsat_true (AMRefVar.I u m₀)
        (List.mem_append_left _ (List.mem_map.2 ⟨m₀, List.mem_finRange m₀, rfl⟩)))
  · -- (A11a) V uniqueness -> (12)
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at hc11
    obtain ⟨u, k, k', hne, rfl⟩ := hc11
    by_cases hu : off ≤ u.val
    · by_cases h0 : 0 < (u.val - off) / t
      · let i : Fin (s - 1) := ⟨(u.val - off) / t - 1, by
          have : (u.val - off) / t < s :=
            Nat.div_lt_of_lt_mul (by have := u.isLt; rw [mul_comm]; omega)
          omega⟩
        let j : Fin t := ⟨(u.val - off) % t, Nat.mod_lt _ (by omega)⟩
        refine ⟨_, mem_refFormula_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            (mem_refClauses12.2 ⟨i, j, k, k', hne, rfl⟩))))))))))))), ?_⟩
        intro l hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact hmem_of_lit (AMRefVar.V u k) (RefVar.V i j k) false (by simp)
            (by simp only [τ, hu, h0, ↓reduceDIte, i, j])
        · exact hmem_of_lit (AMRefVar.V u k') (RefVar.V i j k') false (by simp)
            (by simp only [τ, hu, h0, ↓reduceDIte, i, j])
      · exact absurd (by simp only [τ, hu, h0, ↓reduceDIte])
          (hsat_false (AMRefVar.V u k) (by simp))
    · exact absurd (by simp only [τ, hu, ↓reduceDIte]) (hsat_false (AMRefVar.V u k) (by simp))
  · -- (A11b) I uniqueness -> (13)
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at hc12
    obtain ⟨u, m, m', hne, rfl⟩ := hc12
    by_cases hu : off ≤ u.val
    · by_cases h0 : (u.val - off) / t = 0
      · let j : Fin t := ⟨(u.val - off) % t, Nat.mod_lt _ (by omega)⟩
        refine ⟨_, mem_refFormula_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            (mem_refClauses13.2 ⟨j, m, m', hne, rfl⟩)))))))))))))), ?_⟩
        intro l hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact hmem_of_lit (AMRefVar.I u m) (RefVar.I j m) false (by simp)
            (by simp only [τ, hu, h0, ↓reduceDIte, j])
        · exact hmem_of_lit (AMRefVar.I u m') (RefVar.I j m') false (by simp)
            (by simp only [τ, hu, h0, ↓reduceDIte, j])
      · exact absurd (by simp only [τ, hu, h0, ↓reduceDIte])
          (hsat_false (AMRefVar.I u m) (by simp))
    · by_cases hm : m = m₀
      · have hm' : m' ≠ m₀ := fun h => hne (hm.trans h.symm)
        exact absurd (by simp [τ, hu, hm']) (hsat_false (AMRefVar.I u m') (by simp))
      · exact absurd (by simp [τ, hu, hm]) (hsat_false (AMRefVar.I u m) (by simp))
  · -- (A11c) L uniqueness -> (14)
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at hc13
    obtain ⟨u, v, v', hne, rfl⟩ := hc13
    by_cases hu : off ≤ u.val
    · by_cases hv : off ≤ v.val
      · by_cases hv' : off ≤ v'.val
        · by_cases hs1 : (u.val - off) / t = (v.val - off) / t + 1
          · by_cases hs2 : (u.val - off) / t = (v'.val - off) / t + 1
            · have hi_lt : (v.val - off) / t < s - 1 := by
                have hlt : (u.val - off) / t < s :=
                  Nat.div_lt_of_lt_mul (by have := u.isLt; rw [mul_comm]; omega)
                rw [hs1] at hlt; omega
              let i : Fin (s - 1) := ⟨(v.val - off) / t, hi_lt⟩
              let j : Fin t := ⟨(u.val - off) % t, Nat.mod_lt _ (by omega)⟩
              let j1 : Fin t := ⟨(v.val - off) % t, Nat.mod_lt _ (by omega)⟩
              let j2 : Fin t := ⟨(v'.val - off) % t, Nat.mod_lt _ (by omega)⟩
              have hdiv_eq : (v'.val - off) / t = (v.val - off) / t := by omega
              have hne_j : j1 ≠ j2 := by
                intro heq
                have hmod : (v.val - off) % t = (v'.val - off) % t := congrArg Fin.val heq
                have hrel : v.val - off = v'.val - off := by
                  have h1 := Nat.div_add_mod (v.val - off) t
                  have h2 := Nat.div_add_mod (v'.val - off) t
                  rw [hdiv_eq, ← hmod] at h2; omega
                exact hne (Fin.ext (by omega))
              refine ⟨_, mem_refFormula_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                  (mem_refClauses14.2 ⟨i, j, j1, j2, hne_j, rfl⟩))))))))))))))), ?_⟩
              intro l hl
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl
              · exact hmem_of_lit (AMRefVar.L u v) (RefVar.L i j j1) false (by simp)
                  (by simp only [τ, hu, hv, hs1, ↓reduceDIte, i, j, j1])
              · apply hmem_of_lit (AMRefVar.L u v') (RefVar.L i j j2) false (by simp)
                simp only [τ, hu, hv', hs2, ↓reduceDIte, i, j, j2]
                congr 3; ext; exact hdiv_eq
            · exact absurd (by simp only [τ, hu, hv', hs2, ↓reduceDIte])
                (hsat_false (AMRefVar.L u v') (by simp))
          · exact absurd (by simp only [τ, hu, hv, hs1, ↓reduceDIte])
              (hsat_false (AMRefVar.L u v) (by simp))
        · exact absurd (by simp only [τ, hu, hv', ↓reduceDIte])
            (hsat_false (AMRefVar.L u v') (by simp))
      · exact absurd (by simp only [τ, hu, hv, ↓reduceDIte]) (hsat_false (AMRefVar.L u v) (by simp))
    · exact absurd (by simp only [τ, hu, ↓reduceDIte]) (hsat_false (AMRefVar.L u v) (by simp))
  · -- (A11d) R uniqueness -> (15)
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at hc14
    obtain ⟨u, v, v', hne, rfl⟩ := hc14
    by_cases hu : off ≤ u.val
    · by_cases hv : off ≤ v.val
      · by_cases hv' : off ≤ v'.val
        · by_cases hs1 : (u.val - off) / t = (v.val - off) / t + 1
          · by_cases hs2 : (u.val - off) / t = (v'.val - off) / t + 1
            · have hi_lt : (v.val - off) / t < s - 1 := by
                have hlt : (u.val - off) / t < s :=
                  Nat.div_lt_of_lt_mul (by have := u.isLt; rw [mul_comm]; omega)
                rw [hs1] at hlt; omega
              let i : Fin (s - 1) := ⟨(v.val - off) / t, hi_lt⟩
              let j : Fin t := ⟨(u.val - off) % t, Nat.mod_lt _ (by omega)⟩
              let j1 : Fin t := ⟨(v.val - off) % t, Nat.mod_lt _ (by omega)⟩
              let j2 : Fin t := ⟨(v'.val - off) % t, Nat.mod_lt _ (by omega)⟩
              have hdiv_eq : (v'.val - off) / t = (v.val - off) / t := by omega
              have hne_j : j1 ≠ j2 := by
                intro heq
                have hmod : (v.val - off) % t = (v'.val - off) % t := congrArg Fin.val heq
                have hrel : v.val - off = v'.val - off := by
                  have h1 := Nat.div_add_mod (v.val - off) t
                  have h2 := Nat.div_add_mod (v'.val - off) t
                  rw [hdiv_eq, ← hmod] at h2; omega
                exact hne (Fin.ext (by omega))
              refine ⟨_, mem_refFormula_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (mem_refClauses15.2 ⟨i, j, j1, j2, hne_j, rfl⟩))))))))))))))), ?_⟩
              intro l hl
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl
              · exact hmem_of_lit (AMRefVar.R u v) (RefVar.R i j j1) false (by simp)
                  (by simp only [τ, hu, hv, hs1, ↓reduceDIte, i, j, j1])
              · apply hmem_of_lit (AMRefVar.R u v') (RefVar.R i j j2) false (by simp)
                simp only [τ, hu, hv', hs2, ↓reduceDIte, i, j, j2]
                congr 3; ext; exact hdiv_eq
            · exact absurd (by simp only [τ, hu, hv', hs2, ↓reduceDIte])
                (hsat_false (AMRefVar.R u v') (by simp))
          · exact absurd (by simp only [τ, hu, hv, hs1, ↓reduceDIte])
              (hsat_false (AMRefVar.R u v) (by simp))
        · exact absurd (by simp only [τ, hu, hv', ↓reduceDIte])
            (hsat_false (AMRefVar.R u v') (by simp))
      · exact absurd (by simp only [τ, hu, hv, ↓reduceDIte]) (hsat_false (AMRefVar.R u v) (by simp))
    · exact absurd (by simp only [τ, hu, ↓reduceDIte]) (hsat_false (AMRefVar.R u v) (by simp))
  · -- (A11e) Mutual exclusion of I and V
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hc15
    obtain ⟨u, m, k, rfl⟩ := hc15
    by_cases hu : off ≤ u.val
    · by_cases h0 : (u.val - off) / t = 0
      · have hnot0 : ¬ 0 < (u.val - off) / t := by omega
        exact absurd (by simp only [τ, hu, hnot0, ↓reduceDIte])
          (hsat_false (AMRefVar.V u k) (by simp))
      · exact absurd (by simp only [τ, hu, h0, ↓reduceDIte])
          (hsat_false (AMRefVar.I u m) (by simp))
    · exact absurd (by simp only [τ, hu, ↓reduceDIte]) (hsat_false (AMRefVar.V u k) (by simp))

end Papers.lipics_mfcs_2019_37
