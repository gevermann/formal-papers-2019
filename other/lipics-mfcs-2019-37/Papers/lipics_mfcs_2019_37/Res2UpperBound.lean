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
public import Papers.lipics_mfcs_2019_37.ResK
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reflection Principle Formula and Res(2) Upper Bound (Theorem 5)

Defines the propositional reflection principle formula `SAT^{n, r} ∧ REF_{s, t}^{n, r}` from
Section 5 of Michal Garlík, *Resolution Lower Bounds for Refutation Statements* (LIPIcs MFCS 2019,
`doi:10.4230/LIPIcs.MFCS.2019.37`), and proves Theorem 5: `SAT^{n, r} ∧ REF_{s, t}^{n, r}` admits
a `Res(2)` refutation of symbol size `O(t r n^2 + t r^2 + s t^2 n^3 + s t^3 n)`.

## Main definitions

* `ReflVar`: propositional variables `C(m, k, b)`, `T(k)`, `TM(m, k, b)`, and `ref v` of
  `SAT^{n, r} ∧ REF_{s, t}^{n, r}`.
* `satFormula`, `refGenericFormula`, `reflectionFormula`: clauses (20)–(23), (24) + (2)–(15), and
  their conjunction `SAT^{n, r} ∧ REF_{s, t}^{n, r}`.

## Main results

* `theorem5_res2_upper_bound`: for all `1 ≤ n, r, s, t`, `reflectionFormula n r s t` has a `Res(2)`
  refutation of symbol size at most `220 * (t * r * n ^ 2 + t * r ^ 2 + s * t ^ 2 * n ^ 3 +
  s * t ^ 3 * n)`.
-/

public section

namespace Papers.lipics_mfcs_2019_37

open Cslib.Logic.PL

/-! ### Reflection principle variables and clauses (Section 5) -/

/-- Variables of `SAT^{n, r} ∧ REF_{s, t}^{n, r}` (Section 5). -/
inductive ReflVar (n r s t : ℕ) : Type
  /-- `C(m, k, b)`: literal `x_k^b` belongs to clause `C_m`. -/
  | C (m : Fin r) (k : Fin n) (b : Bool)
  /-- `T(k)`: variable `x_k` is set to `true` by the satisfying assignment. -/
  | T (k : Fin n)
  /-- `T(m, k, b)`: clause `C_m` is satisfied through literal `x_k^b`. -/
  | TM (m : Fin r) (k : Fin n) (b : Bool)
  /-- Variables of `REF_{s, t}^F` (`D`, `L`, `R`, `V`, `I`). -/
  | ref (v : RefVar n r s t)
  deriving DecidableEq

/-- Canonical ordered list of all `2 * n` literals `(k, b)` on `Fin n`. -/
def allLits (n : ℕ) : List (Fin n × Bool) :=
  (List.finRange n).flatMap fun k => [(k, true), (k, false)]

/-- `allLits n` has length `2 * n`. -/
theorem length_allLits (n : ℕ) : (allLits n).length = 2 * n := by
  have hlen : ∀ l : List (Fin n),
      (l.flatMap fun k => [(k, true), (k, false)]).length = 2 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih => simp only [List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil, ih]; omega
  rw [allLits, hlen, List.length_finRange]

/-- Membership in `allLits n`. -/
theorem mem_allLits (n : ℕ) (lb : Fin n × Bool) : lb ∈ allLits n := by
  rcases lb with ⟨k, b⟩
  unfold allLits
  rw [List.mem_flatMap]
  refine ⟨k, List.mem_finRange k, ?_⟩
  cases b <;> simp

/-- Clause (20): `⋁_{k, b} T(m, k, b)` for `m : Fin r`. -/
def satClauses20 (n r s t : ℕ) : CNF (ReflVar n r s t) :=
  (List.finRange r).map fun m =>
    (allLits n).map fun lb => (ReflVar.TM m lb.1 lb.2, true)

/-- Clause (21): `¬T(m, k, true) ∨ T(k)`. -/
def satClauses21 (n r s t : ℕ) : CNF (ReflVar n r s t) :=
  (List.finRange r).flatMap fun m =>
    (List.finRange n).map fun k =>
      [(ReflVar.TM m k true, false), (ReflVar.T k, true)]

/-- Clause (22): `¬T(m, k, false) ∨ ¬T(k)`. -/
def satClauses22 (n r s t : ℕ) : CNF (ReflVar n r s t) :=
  (List.finRange r).flatMap fun m =>
    (List.finRange n).map fun k =>
      [(ReflVar.TM m k false, false), (ReflVar.T k, false)]

/-- Clause (23): `¬T(m, k, b) ∨ C(m, k, b)`. -/
def satClauses23 (n r s t : ℕ) : CNF (ReflVar n r s t) :=
  (List.finRange r).flatMap fun m =>
    (List.finRange n).flatMap fun k =>
      [false, true].map fun b =>
        [(ReflVar.TM m k b, false), (ReflVar.C m k b, true)]

/-- Formula `SAT^{n, r}` (union of clauses (20)–(23)). -/
def satFormula (n r s t : ℕ) : CNF (ReflVar n r s t) :=
  satClauses20 n r s t ++ satClauses21 n r s t ++ satClauses22 n r s t ++ satClauses23 n r s t

/-- Clause (24): `¬I(j, m) ∨ ¬C(m, k, b) ∨ D(0, j, k, b)`. -/
def refClauses24 (n r s t : ℕ) : CNF (ReflVar n r s t) :=
  if hs : 0 < s then
    (List.finRange t).flatMap fun j =>
      (List.finRange r).flatMap fun m =>
        (List.finRange n).flatMap fun k =>
          [false, true].map fun b =>
            [(ReflVar.ref (RefVar.I j m), false), (ReflVar.C m k b, false),
              (ReflVar.ref (RefVar.D ⟨0, hs⟩ j k b), true)]
  else []

/-- Lift a clause on `RefVar n r s t` to `ReflVar n r s t`. -/
@[expose] def liftRefClause {n r s t : ℕ} (c : Clause (RefVar n r s t)) :
    Clause (ReflVar n r s t) :=
  c.map fun l => (ReflVar.ref l.1, l.2)

/-- Lifting the empty clause yields the empty clause. -/
@[simp] theorem liftRefClause_nil {n r s t : ℕ} :
    liftRefClause (n := n) (r := r) (s := s) (t := t) [] = [] := by
  rfl

/-- Lifting a cons clause lifts its head literal and tail clause. -/
@[simp] theorem liftRefClause_cons {n r s t : ℕ} (l : Literal (RefVar n r s t))
    (c : Clause (RefVar n r s t)) :
    liftRefClause (l :: c) = (ReflVar.ref l.1, l.2) :: liftRefClause c := by
  rfl

/-- Formula `REF_{s, t}^{n, r}` (clauses (24) together with clauses (2)–(15) of `REF_{s, t}^F`). -/
def refGenericFormula (n r s t : ℕ) : CNF (ReflVar n r s t) :=
  refClauses24 n r s t ++
    (refClauses2 n r s t ++ refClauses3 n r s t ++ refClauses4 n r s t ++
     refClauses5 n r s t ++ refClauses6 n r s t ++ refClauses7 n r s t ++
     refClauses8 n r s t ++ refClauses9 n r s t ++ refClauses10 n r s t ++
     refClauses11 n r s t ++ refClauses12 n r s t ++ refClauses13 n r s t ++
     refClauses14 n r s t ++ refClauses15 n r s t).map liftRefClause

/-- The negation of the reflection principle `SAT^{n, r} ∧ REF_{s, t}^{n, r}` (Section 5). -/
def reflectionFormula (n r s t : ℕ) : CNF (ReflVar n r s t) :=
  satFormula n r s t ++ refGenericFormula n r s t

/-! ### Membership lemmas for `reflectionFormula` -/

theorem mem_satClauses20 {n r s t : ℕ} {c : Clause (ReflVar n r s t)} :
    c ∈ satClauses20 n r s t ↔
      ∃ m : Fin r, c = (allLits n).map fun lb => (ReflVar.TM m lb.1 lb.2, true) := by
  simp [satClauses20, eq_comm]

theorem mem_satClauses21 {n r s t : ℕ} {c : Clause (ReflVar n r s t)} :
    c ∈ satClauses21 n r s t ↔
      ∃ (m : Fin r) (k : Fin n), c = [(ReflVar.TM m k true, false), (ReflVar.T k, true)] := by
  simp [satClauses21, eq_comm]

theorem mem_satClauses22 {n r s t : ℕ} {c : Clause (ReflVar n r s t)} :
    c ∈ satClauses22 n r s t ↔
      ∃ (m : Fin r) (k : Fin n), c = [(ReflVar.TM m k false, false), (ReflVar.T k, false)] := by
  simp [satClauses22, eq_comm]

theorem mem_satClauses23 {n r s t : ℕ} {c : Clause (ReflVar n r s t)} :
    c ∈ satClauses23 n r s t ↔
      ∃ (m : Fin r) (k : Fin n) (b : Bool),
        c = [(ReflVar.TM m k b, false), (ReflVar.C m k b, true)] := by
  simp only [satClauses23, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨m, k, b, _, rfl⟩; exact ⟨m, k, b, rfl⟩
  · rintro ⟨m, k, b, rfl⟩; exact ⟨m, k, b, by cases b <;> simp, rfl⟩

theorem mem_refClauses24 {n r s t : ℕ} {c : Clause (ReflVar n r s t)} :
    c ∈ refClauses24 n r s t ↔
      ∃ (hs : 0 < s) (j : Fin t) (m : Fin r) (k : Fin n) (b : Bool),
        c = [(ReflVar.ref (RefVar.I j m), false), (ReflVar.C m k b, false),
          (ReflVar.ref (RefVar.D ⟨0, hs⟩ j k b), true)] := by
  unfold refClauses24
  split_ifs with hs
  · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨j, m, k, b, _, rfl⟩; exact ⟨hs, j, m, k, b, rfl⟩
    · rintro ⟨_, j, m, k, b, rfl⟩; exact ⟨j, m, k, b, by cases b <;> simp, rfl⟩
  · simp [hs]

/-- Membership characterization for `satFormula`. -/
theorem mem_satFormula_iff {n r s t : ℕ} {c : Clause (ReflVar n r s t)} :
    c ∈ satFormula n r s t ↔
      c ∈ satClauses20 n r s t ∨ c ∈ satClauses21 n r s t ∨
      c ∈ satClauses22 n r s t ∨ c ∈ satClauses23 n r s t := by
  simp only [satFormula, List.mem_append]; tauto

/-- Membership characterization for `refGenericFormula`. -/
theorem mem_refGenericFormula_iff {n r s t : ℕ} {c : Clause (ReflVar n r s t)} :
    c ∈ refGenericFormula n r s t ↔
      c ∈ refClauses24 n r s t ∨
      ∃ c₀, c = liftRefClause c₀ ∧
        (c₀ ∈ refClauses2 n r s t ∨ c₀ ∈ refClauses3 n r s t ∨ c₀ ∈ refClauses4 n r s t ∨
         c₀ ∈ refClauses5 n r s t ∨ c₀ ∈ refClauses6 n r s t ∨ c₀ ∈ refClauses7 n r s t ∨
         c₀ ∈ refClauses8 n r s t ∨ c₀ ∈ refClauses9 n r s t ∨ c₀ ∈ refClauses10 n r s t ∨
         c₀ ∈ refClauses11 n r s t ∨ c₀ ∈ refClauses12 n r s t ∨ c₀ ∈ refClauses13 n r s t ∨
         c₀ ∈ refClauses14 n r s t ∨ c₀ ∈ refClauses15 n r s t) := by
  simp only [refGenericFormula, List.mem_append, List.mem_map]
  constructor
  · rintro (h24 | ⟨c₀, hc₀, rfl⟩)
    · exact Or.inl h24
    · exact Or.inr ⟨c₀, rfl, by tauto⟩
  · rintro (h24 | ⟨c₀, rfl, hc₀⟩)
    · exact Or.inl h24
    · exact Or.inr ⟨c₀, by tauto, rfl⟩

/-- Membership characterization for `reflectionFormula`. -/
theorem mem_reflectionFormula_iff {n r s t : ℕ} {c : Clause (ReflVar n r s t)} :
    c ∈ reflectionFormula n r s t ↔
      c ∈ satFormula n r s t ∨ c ∈ refGenericFormula n r s t := by
  simp [reflectionFormula]

private theorem mem_refl_of_sat20 {n r s t : ℕ} (m : Fin r) :
    ((allLits n).map fun lb => (ReflVar.TM m lb.1 lb.2, true)) ∈ reflectionFormula n r s t :=
  mem_reflectionFormula_iff.2 (Or.inl (mem_satFormula_iff.2 (Or.inl (mem_satClauses20.2 ⟨m, rfl⟩))))

private theorem mem_refl_of_sat2122 {n r s t : ℕ} (m : Fin r) (k : Fin n) (b : Bool) :
    [(ReflVar.TM m k b, false), (ReflVar.T k, b)] ∈ reflectionFormula n r s t := by
  cases b
  · exact mem_reflectionFormula_iff.2 (Or.inl (mem_satFormula_iff.2
      (Or.inr (Or.inr (Or.inl (mem_satClauses22.2 ⟨m, k, rfl⟩))))))
  · exact mem_reflectionFormula_iff.2 (Or.inl (mem_satFormula_iff.2
      (Or.inr (Or.inl (mem_satClauses21.2 ⟨m, k, rfl⟩)))))

private theorem mem_refl_of_sat23 {n r s t : ℕ} (m : Fin r) (k : Fin n) (b : Bool) :
    [(ReflVar.TM m k b, false), (ReflVar.C m k b, true)] ∈ reflectionFormula n r s t :=
  mem_reflectionFormula_iff.2 (Or.inl (mem_satFormula_iff.2
    (Or.inr (Or.inr (Or.inr (mem_satClauses23.2 ⟨m, k, b, rfl⟩))))))

private theorem mem_refl_of_24 {n r s t : ℕ} (hs : 0 < s) (j : Fin t) (m : Fin r) (k : Fin n)
    (b : Bool) :
    [(ReflVar.ref (RefVar.I j m), false), (ReflVar.C m k b, false),
      (ReflVar.ref (RefVar.D ⟨0, hs⟩ j k b), true)] ∈ reflectionFormula n r s t :=
  mem_reflectionFormula_iff.2 (Or.inr (mem_refGenericFormula_iff.2
    (Or.inl (mem_refClauses24.2 ⟨hs, j, m, k, b, rfl⟩))))

/-! ### Generic `Res(2)` derivation combinators -/

/-- Cut away a list of terms `ts` from `ts ++ rest`, given a killer line for each `t ∈ ts`. -/
private theorem derive_cut_list {V : Type*} {φ : CNF V} {π : List (DNF V)}
    (hπ : ResKProof 2 φ π) (ts rest : DNF V)
    (hts_pos : ∀ t ∈ ts, 1 ≤ t.length) (hts_le : ∀ t ∈ ts, t.length ≤ 2)
    (hrest : DNF.IsKDnf 2 rest)
    (hstart : ts ++ rest ∈ π)
    (hkill : ∀ t ∈ ts, ∃ B ∈ π, ∀ u ∈ B, (∃ l ∈ t, u = [l.negate]) ∨ u ∈ rest) :
    ∃ π', ResKProof 2 φ (π' ++ π) ∧ rest ∈ (π' ++ π) ∧
      resKProofSize π' ≤ ts.length * max 1 (2 * (ts.length + rest.length)) := by
  induction ts generalizing π with
  | nil =>
    exact ⟨[], hπ, by simpa using hstart, by simp⟩
  | cons t ts' ih =>
    have ht_pos : 1 ≤ t.length := hts_pos t List.mem_cons_self
    have ht_le : t.length ≤ 2 := hts_le t List.mem_cons_self
    obtain ⟨B, hB, hBsub⟩ := hkill t List.mem_cons_self
    have hD_k : DNF.IsKDnf 2 (ts' ++ rest) := DNF.isKDnf_iff.2 fun u hu => by
      rcases List.mem_append.1 hu with hu' | hu'
      · exact hts_le u (List.mem_cons_of_mem _ hu')
      · exact DNF.isKDnf_iff.1 hrest u hu'
    have hstep : ResKStep 2 φ π (ts' ++ rest) :=
      .cut t hstart hB ht_pos ht_le hD_k
        (fun u hu => by
          rcases List.mem_cons.1 hu with rfl | hu'
          · exact Or.inl rfl
          · exact Or.inr hu')
        (fun u hu => by
          rcases hBsub u hu with hneg | hmr
          · exact Or.inl hneg
          · exact Or.inr (List.mem_append_right _ hmr))
    have hπ1 : ResKProof 2 φ ((ts' ++ rest) :: π) := hπ.cons hstep
    obtain ⟨π', hπ', hmem', hsz'⟩ := ih hπ1
      (fun u hu => hts_pos u (List.mem_cons_of_mem _ hu))
      (fun u hu => hts_le u (List.mem_cons_of_mem _ hu))
      List.mem_cons_self
      (fun u hu => let ⟨B', hB', hB's⟩ := hkill u (List.mem_cons_of_mem _ hu);
        ⟨B', List.mem_cons_of_mem _ hB', hB's⟩)
    refine ⟨π' ++ [ts' ++ rest], by simpa [List.append_assoc] using hπ',
      by simpa [List.append_assoc] using hmem', ?_⟩
    have hD_sz : dnfSymbolSize (ts' ++ rest) ≤ max 1 (2 * (ts'.length + rest.length)) := by
      have h := dnfSymbolSize_le_of_isKDnf hD_k (by omega)
      simpa [List.length_append] using h
    have hmono : max 1 (2 * (ts'.length + rest.length)) ≤
        max 1 (2 * ((t :: ts').length + rest.length)) := by
      simp only [List.length_cons]; omega
    have hstep_sz : resKProofSize (π' ++ [ts' ++ rest]) =
        resKProofSize π' + dnfSymbolSize (ts' ++ rest) := by
      rw [resKProofSize_append, resKProofSize_cons, resKProofSize_nil, add_zero]
    rw [hstep_sz]
    calc resKProofSize π' + dnfSymbolSize (ts' ++ rest)
        ≤ ts'.length * max 1 (2 * (ts'.length + rest.length)) +
            max 1 (2 * (ts'.length + rest.length)) := add_le_add hsz' hD_sz
      _ = (ts'.length + 1) * max 1 (2 * (ts'.length + rest.length)) := (Nat.succ_mul _ _).symm
      _ ≤ (t :: ts').length * max 1 (2 * ((t :: ts').length + rest.length)) := by
          simp only [List.length_cons]
          exact Nat.mul_le_mul_left _ hmono

/-- Iterate a per-element derivation lemma over a list `xs`, accumulating all derived lines. -/
private theorem derive_forall {V α : Type*} {φ : CNF V} {π : List (DNF V)}
    (hπ : ResKProof 2 φ π) (xs : List α) (f : α → DNF V) (B : ℕ)
    (hstep : ∀ x ∈ xs, ∀ {π₀ : List (DNF V)}, ResKProof 2 φ π₀ →
      (∀ d ∈ π, d ∈ π₀) →
      ∃ π', ResKProof 2 φ (π' ++ π₀) ∧ f x ∈ (π' ++ π₀) ∧ resKProofSize π' ≤ B) :
    ∃ π', ResKProof 2 φ (π' ++ π) ∧ (∀ x ∈ xs, f x ∈ (π' ++ π)) ∧
      resKProofSize π' ≤ xs.length * B := by
  induction xs with
  | nil => exact ⟨[], hπ, by simp, by simp⟩
  | cons x xs' ih =>
    obtain ⟨π₁, hπ₁, hmem₁, hsz₁⟩ := ih fun y hy π₀ hπ₀ hsub =>
      hstep y (List.mem_cons_of_mem _ hy) hπ₀ hsub
    obtain ⟨π₂, hπ₂, hfx, hsz₂⟩ := hstep x List.mem_cons_self hπ₁
      (fun d hd => List.mem_append_right _ hd)
    refine ⟨π₂ ++ π₁, by simpa [List.append_assoc] using hπ₂, fun y hy => ?_, ?_⟩
    · rcases List.mem_cons.1 hy with rfl | hy'
      · simpa [List.append_assoc] using hfx
      · simpa [List.append_assoc] using List.mem_append_right π₂ (hmem₁ y hy')
    · rw [resKProofSize_append, List.length_cons, Nat.succ_mul]
      omega

/-- Helper: start from an input clause `c ∈ φ` whose `1`-DNF is `ts`, weaken to `ts ++ rest`, and
cut away `ts` using `derive_cut_list`. -/
private theorem derive_input_cut_list {V : Type*} {φ : CNF V} {π : List (DNF V)}
    (hπ : ResKProof 2 φ π) (c : Clause V) (hc : c ∈ φ) (rest : DNF V)
    (hrest : DNF.IsKDnf 2 rest)
    (hkill : ∀ l ∈ c, ∃ B ∈ π, ∀ u ∈ B, u = [l.negate] ∨ u ∈ rest) :
    ∃ π', ResKProof 2 φ (π' ++ π) ∧ rest ∈ (π' ++ π) ∧
      resKProofSize π' ≤
        max 1 c.length + max 1 (2 * (c.length + rest.length)) +
          c.length * max 1 (2 * (c.length + rest.length)) := by
  let ts : DNF V := Clause.toDNF c
  have hts_k : DNF.IsKDnf 2 ts := Clause.isKDnf_toDNF (by omega) c
  have hts_len : ts.length = c.length := Clause.length_toDNF c
  have hπ1 : ResKProof 2 φ (ts :: π) := hπ.cons (.input hc (by omega))
  have hwk_k : DNF.IsKDnf 2 (ts ++ rest) := DNF.isKDnf_iff.2 fun u hu => by
    rcases List.mem_append.1 hu with hu' | hu'
    · exact DNF.isKDnf_iff.1 hts_k u hu'
    · exact DNF.isKDnf_iff.1 hrest u hu'
  have hπ2 : ResKProof 2 φ ((ts ++ rest) :: ts :: π) :=
    hπ1.cons (.weaken List.mem_cons_self hwk_k fun u hu => List.mem_append_left _ hu)
  obtain ⟨π', hπ', hmem', hsz'⟩ := derive_cut_list hπ2 ts rest
    (fun t ht => by
      obtain ⟨l, _, rfl⟩ := Clause.mem_toDNF.1 ht; simp)
    (fun t ht => by
      obtain ⟨l, _, rfl⟩ := Clause.mem_toDNF.1 ht; simp)
    hrest List.mem_cons_self
    (fun t ht => by
      obtain ⟨l, hl, rfl⟩ := Clause.mem_toDNF.1 ht
      obtain ⟨B, hB, hBs⟩ := hkill l hl
      refine ⟨B, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hB), fun u hu => ?_⟩
      rcases hBs u hu with rfl | hmr
      · exact Or.inl ⟨l, List.mem_cons_self, rfl⟩
      · exact Or.inr hmr)
  refine ⟨π' ++ [ts ++ rest, ts], by simpa [List.append_assoc] using hπ',
    by simpa [List.append_assoc] using hmem', ?_⟩
  have hts_sz : dnfSymbolSize ts ≤ max 1 c.length := by
    have h := dnfSymbolSize_le_of_isKDnf (Clause.isKDnf_toDNF (k := 1) le_rfl c) le_rfl
    simpa [ts, Clause.length_toDNF] using h
  have hwk_sz : dnfSymbolSize (ts ++ rest) ≤ max 1 (2 * (c.length + rest.length)) := by
    have h := dnfSymbolSize_le_of_isKDnf hwk_k (by omega)
    simpa [List.length_append, hts_len] using h
  rw [hts_len] at hsz'
  simp only [resKProofSize_append, resKProofSize_cons, resKProofSize_nil]
  omega

/-! ### Invariant 2-DNF `satLine i j` and stages of Theorem 5 -/

/-- The `2`-DNF `⋁_{k, b} (D(i, j, k, b) ∧ T(k)^b)` asserting that clause `C_{i, j}` is satisfied
by the assignment `T`. -/
def satLine {n r s t : ℕ} (i : Fin s) (j : Fin t) : DNF (ReflVar n r s t) :=
  (allLits n).map fun lb =>
    [(ReflVar.ref (RefVar.D i j lb.1 lb.2), true), (ReflVar.T lb.1, lb.2)]

private theorem length_satLine {n r s t : ℕ} (i : Fin s) (j : Fin t) :
    (satLine (n := n) (r := r) i j).length = 2 * n := by
  simp [satLine, length_allLits]

private theorem isKDnf_satLine {n r s t : ℕ} (i : Fin s) (j : Fin t) :
    DNF.IsKDnf 2 (satLine (n := n) (r := r) i j) :=
  DNF.isKDnf_iff.2 fun u hu => by
    obtain ⟨lb, _, rfl⟩ := List.mem_map.1 hu
    simp

private theorem mem_satLine {n r s t : ℕ} (i : Fin s) (j : Fin t) (k : Fin n) (b : Bool) :
    [(ReflVar.ref (RefVar.D i j k b), true), (ReflVar.T k, b)] ∈
      satLine (n := n) (r := r) i j :=
  List.mem_map.2 ⟨(k, b), mem_allLits n (k, b), rfl⟩

/-- Stage 1a: For fixed `(j, m)`, derive `¬I(j, m) ∨ satLine 0 j` in `O(n²)` symbols. -/
private theorem derive_base_jm {n r s t : ℕ} (hn : 1 ≤ n) (hs : 0 < s)
    {π : List (DNF (ReflVar n r s t))} (hπ : ResKProof 2 (reflectionFormula n r s t) π)
    (j : Fin t) (m : Fin r) :
    ∃ π', ResKProof 2 (reflectionFormula n r s t) (π' ++ π) ∧
      ([(ReflVar.ref (RefVar.I j m), false)] :: satLine ⟨0, hs⟩ j) ∈ (π' ++ π) ∧
      resKProofSize π' ≤ 76 * n ^ 2 := by
  let φ := reflectionFormula n r s t
  let rest : DNF (ReflVar n r s t) := [(ReflVar.ref (RefVar.I j m), false)] :: satLine ⟨0, hs⟩ j
  have hrest_k : DNF.IsKDnf 2 rest := DNF.isKDnf_iff.2 fun u hu => by
    rcases List.mem_cons.1 hu with rfl | hu'
    · simp
    · exact DNF.isKDnf_iff.1 (isKDnf_satLine _ _) u hu'
  have hrest_len : rest.length = 2 * n + 1 := by simp [rest, length_satLine]
  -- Build killer `B lb` for each `lb = (k, b) ∈ allLits n` (5 steps, ≤ 20 symbols each).
  let killer (lb : Fin n × Bool) : DNF (ReflVar n r s t) :=
    [[(ReflVar.TM m lb.1 lb.2, false)], [(ReflVar.ref (RefVar.I j m), false)],
      [(ReflVar.ref (RefVar.D ⟨0, hs⟩ j lb.1 lb.2), true), (ReflVar.T lb.1, lb.2)]]
  obtain ⟨πK, hπK, hmemK, hszK⟩ := derive_forall hπ (allLits n) killer 20 (fun lb _ π₀ hπ₀ _ => by
    rcases lb with ⟨k, b⟩
    let d23 : DNF (ReflVar n r s t) :=
      Clause.toDNF [(ReflVar.TM m k b, false), (ReflVar.C m k b, true)]
    let d24 : DNF (ReflVar n r s t) :=
      Clause.toDNF [(ReflVar.ref (RefVar.I j m), false), (ReflVar.C m k b, false),
        (ReflVar.ref (RefVar.D ⟨0, hs⟩ j k b), true)]
    let dCut : DNF (ReflVar n r s t) :=
      [[(ReflVar.TM m k b, false)], [(ReflVar.ref (RefVar.I j m), false)],
        [(ReflVar.ref (RefVar.D ⟨0, hs⟩ j k b), true)]]
    let d21 : DNF (ReflVar n r s t) :=
      Clause.toDNF [(ReflVar.TM m k b, false), (ReflVar.T k, b)]
    let dK : DNF (ReflVar n r s t) := killer (k, b)
    have h1 : ResKProof 2 φ (d23 :: π₀) := hπ₀.cons (.input (mem_refl_of_sat23 m k b) (by omega))
    have h2 : ResKProof 2 φ (d24 :: d23 :: π₀) :=
      h1.cons (.input (mem_refl_of_24 hs j m k b) (by omega))
    have hdCut_k : DNF.IsKDnf 2 dCut := DNF.isKDnf_iff.2 fun u hu => by
      simp only [dCut, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl <;> simp
    have h3 : ResKProof 2 φ (dCut :: d24 :: d23 :: π₀) :=
      h2.cons (.cut [(ReflVar.C m k b, true)]
        (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
        (by simp) (by simp) hdCut_k
        (fun u hu => by
          simp only [d23, Clause.toDNF_cons, Clause.toDNF_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact Or.inr (by simp [dCut])
          · exact Or.inl rfl)
        (fun u hu => by
          simp only [d24, Clause.toDNF_cons, Clause.toDNF_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl
          · exact Or.inr (by simp [dCut])
          · exact Or.inl ⟨(ReflVar.C m k b, true), List.mem_cons_self, rfl⟩
          · exact Or.inr (by simp [dCut])))
    have h4 : ResKProof 2 φ (d21 :: dCut :: d24 :: d23 :: π₀) :=
      h3.cons (.input (mem_refl_of_sat2122 m k b) (by omega))
    have hdK_k : DNF.IsKDnf 2 dK := DNF.isKDnf_iff.2 fun u hu => by
      simp only [dK, killer, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl <;> simp
    have h5 : ResKProof 2 φ (dK :: d21 :: dCut :: d24 :: d23 :: π₀) :=
      h4.cons (.andIntro (ReflVar.ref (RefVar.D ⟨0, hs⟩ j k b), true) [(ReflVar.T k, b)]
        (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
        (by simp) (by simp) hdK_k
        (fun u hu => by
          simp only [dCut, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl
          · exact Or.inr (by simp [dK, killer])
          · exact Or.inr (by simp [dK, killer])
          · exact Or.inl rfl)
        (fun u hu => by
          simp only [d21, Clause.toDNF_cons, Clause.toDNF_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact Or.inr (by simp [dK, killer])
          · exact Or.inl rfl)
        (by simp [dK, killer]))
    refine ⟨[dK, d21, dCut, d24, d23], h5, List.mem_cons_self, ?_⟩
    have s1 : dnfSymbolSize dK ≤ 6 :=
      (dnfSymbolSize_le_of_isKDnf hdK_k (by omega)).trans (by simp [dK, killer])
    have s2 : dnfSymbolSize d21 ≤ 2 :=
      (dnfSymbolSize_le_of_isKDnf (Clause.isKDnf_toDNF (k := 1) le_rfl _) le_rfl).trans (by simp)
    have s3 : dnfSymbolSize dCut ≤ 6 :=
      (dnfSymbolSize_le_of_isKDnf hdCut_k (by omega)).trans (by simp [dCut])
    have s4 : dnfSymbolSize d24 ≤ 3 :=
      (dnfSymbolSize_le_of_isKDnf (Clause.isKDnf_toDNF (k := 1) le_rfl _) le_rfl).trans (by simp)
    have s5 : dnfSymbolSize d23 ≤ 2 :=
      (dnfSymbolSize_le_of_isKDnf (Clause.isKDnf_toDNF (k := 1) le_rfl _) le_rfl).trans (by simp)
    simp only [resKProofSize_cons, resKProofSize_nil]
    omega)
  -- Now cut clause (20) using `derive_input_cut_list`.
  let c20 : Clause (ReflVar n r s t) :=
    (allLits n).map fun lb => (ReflVar.TM m lb.1 lb.2, true)
  have hc20_len : c20.length = 2 * n := by simp [c20, length_allLits]
  obtain ⟨πC, hπC, hmemC, hszC⟩ := derive_input_cut_list hπK c20 (mem_refl_of_sat20 m) rest hrest_k
    (fun l hl => by
      obtain ⟨lb, hlb, rfl⟩ := List.mem_map.1 hl
      refine ⟨killer lb, hmemK lb hlb, fun u hu => ?_⟩
      simp only [killer, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (by simp [rest])
      · exact Or.inr (List.mem_cons_of_mem _ (mem_satLine ⟨0, hs⟩ j lb.1 lb.2)))
  refine ⟨πC ++ πK, by simpa [List.append_assoc] using hπC,
    by rw [List.append_assoc]; exact hmemC, ?_⟩
  rw [resKProofSize_append]
  rw [length_allLits] at hszK
  rw [hc20_len, hrest_len] at hszC
  have hmax1 : max 1 (2 * n) = 2 * n := by omega
  have hmax2 : max 1 (2 * (2 * n + (2 * n + 1))) = 8 * n + 2 := by omega
  rw [hmax1, hmax2] at hszC
  have hn2 : n ≤ n ^ 2 := by nlinarith
  nlinarith

/-- Stage 1b: For fixed `j : Fin t`, derive `satLine ⟨0, hs⟩ j` in `O(r * n² + r²)` symbols. -/
private theorem derive_base_j {n r s t : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hs : 0 < s)
    {π : List (DNF (ReflVar n r s t))} (hπ : ResKProof 2 (reflectionFormula n r s t) π)
    (j : Fin t) :
    ∃ π', ResKProof 2 (reflectionFormula n r s t) (π' ++ π) ∧
      satLine ⟨0, hs⟩ j ∈ (π' ++ π) ∧
      resKProofSize π' ≤ 88 * (r * n ^ 2 + r ^ 2) := by
  let f (m : Fin r) : DNF (ReflVar n r s t) :=
    [(ReflVar.ref (RefVar.I j m), false)] :: satLine ⟨0, hs⟩ j
  obtain ⟨π₁, hπ₁, hmem₁, hsz₁⟩ := derive_forall hπ (List.finRange r) f (76 * n ^ 2)
    (fun m _ _ hπ₀ _ => derive_base_jm hn hs hπ₀ j m)
  let c9 : Clause (ReflVar n r s t) :=
    liftRefClause ((List.finRange r).map fun m => (RefVar.I j m, true))
  have hc9_mem : c9 ∈ reflectionFormula n r s t :=
    mem_reflectionFormula_iff.2 (Or.inr (mem_refGenericFormula_iff.2
      (Or.inr ⟨_, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl (mem_refClauses9.2 ⟨j, rfl⟩))))))))⟩)))
  have hc9_len : c9.length = r := by simp [c9, liftRefClause]
  obtain ⟨π₂, hπ₂, hmem₂, hsz₂⟩ := derive_input_cut_list hπ₁ c9 hc9_mem
    (satLine ⟨0, hs⟩ j) (isKDnf_satLine _ _) (fun l hl => by
      obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl0
      refine ⟨f m, hmem₁ m hm, fun u hu => ?_⟩
      rcases List.mem_cons.1 hu with rfl | hu'
      · exact Or.inl rfl
      · exact Or.inr hu')
  refine ⟨π₂ ++ π₁, by simpa [List.append_assoc] using hπ₂,
    by rw [List.append_assoc]; exact hmem₂, ?_⟩
  rw [resKProofSize_append]
  rw [List.length_finRange] at hsz₁
  rw [hc9_len, length_satLine] at hsz₂
  have hm1 : max 1 r = r := by omega
  have hm2 : max 1 (2 * (r + 2 * n)) = 2 * r + 4 * n := by omega
  rw [hm1, hm2] at hsz₂
  have h1 : n ≤ n ^ 2 := by nlinarith
  have h2 : r ≤ r ^ 2 := by nlinarith
  have h3 : r * n ≤ r * n ^ 2 := Nat.mul_le_mul_left r h1
  nlinarith

/-- Stage 2a/2b (unified over `bSide : Bool`, where `true` uses clause (5)/`L` and `false` uses
clause (6)/`R`): given `satLine (finLevelPred i) j' ∈ π`, derive
`¬LR(i, j, j') ∨ ¬V(i, j, k) ∨ T(k)^bSide ∨ satLine (finLevelSucc i) j` in `O(n²)` symbols. -/
private theorem derive_step_side {n r s t : ℕ} (hn : 1 ≤ n)
    {π : List (DNF (ReflVar n r s t))} (hπ : ResKProof 2 (reflectionFormula n r s t) π)
    (i : Fin (s - 1)) (j j' : Fin t) (k : Fin n) (bSide : Bool)
    (hsat : satLine (finLevelPred i) j' ∈ π) :
    ∃ π', ResKProof 2 (reflectionFormula n r s t) (π' ++ π) ∧
      ([(ReflVar.ref (if bSide then RefVar.L i j j' else RefVar.R i j j'), false)] ::
        [(ReflVar.ref (RefVar.V i j k), false)] ::
        [(ReflVar.T k, bSide)] :: satLine (finLevelSucc i) j) ∈ (π' ++ π) ∧
      resKProofSize π' ≤ 78 * n ^ 2 := by
  let φ := reflectionFormula n r s t
  let vLR : ReflVar n r s t :=
    ReflVar.ref (if bSide then RefVar.L i j j' else RefVar.R i j j')
  let rest : DNF (ReflVar n r s t) :=
    [(vLR, false)] :: [(ReflVar.ref (RefVar.V i j k), false)] ::
      [(ReflVar.T k, bSide)] :: satLine (finLevelSucc i) j
  have hrest_k : DNF.IsKDnf 2 rest := DNF.isKDnf_iff.2 fun u hu => by
    rcases List.mem_cons.1 hu with rfl | hu
    · simp
    · rcases List.mem_cons.1 hu with rfl | hu
      · simp
      · rcases List.mem_cons.1 hu with rfl | hu
        · simp
        · exact DNF.isKDnf_iff.1 (isKDnf_satLine _ _) u hu
  have hrest_len : rest.length = 2 * n + 3 := by simp [rest, length_satLine]
  -- Killer for each `lb = (k', b) ∈ allLits n` (≤ 18 symbols each).
  let killer (lb : Fin n × Bool) : DNF (ReflVar n r s t) :=
    if lb = (k, bSide) then
      [[(ReflVar.T k, true)], [(ReflVar.T k, false)]]
    else
      [[(vLR, false)], [(ReflVar.ref (RefVar.V i j k), false)],
        [(ReflVar.ref (RefVar.D (finLevelPred i) j' lb.1 lb.2), false)],
        [(ReflVar.T lb.1, !lb.2)],
        [(ReflVar.ref (RefVar.D (finLevelSucc i) j lb.1 lb.2), true), (ReflVar.T lb.1, lb.2)]]
  obtain ⟨πK, hπK, hmemK, hszK⟩ := derive_forall hπ (allLits n) killer 18 (fun lb _ π₀ hπ₀ _ => by
    rcases lb with ⟨k', b⟩
    by_cases hkb : (k', b) = (k, bSide)
    · have hk' : k' = k := (Prod.mk.inj hkb).1
      subst hk'
      let dAx : DNF (ReflVar n r s t) := [[(ReflVar.T k', true)], [(ReflVar.T k', false)]]
      have h1 : ResKProof 2 φ (dAx :: π₀) := hπ₀.cons (.axiomRule (ReflVar.T k') (by omega))
      have hAx_k : DNF.IsKDnf 1 dAx := DNF.isKDnf_iff.2 fun u hu => by
        simp only [dAx, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl <;> simp
      have sAx : dnfSymbolSize dAx ≤ 2 :=
        (dnfSymbolSize_le_of_isKDnf hAx_k le_rfl).trans (by simp [dAx])
      refine ⟨[dAx], h1, ?_, ?_⟩
      · simp [killer, hkb, dAx]
      · simp only [resKProofSize_cons, resKProofSize_nil]; omega
    · let c56 : Clause (ReflVar n r s t) :=
        [(vLR, false), (ReflVar.ref (RefVar.V i j k), false),
          (ReflVar.ref (RefVar.D (finLevelPred i) j' k' b), false),
          (ReflVar.ref (RefVar.D (finLevelSucc i) j k' b), true)]
      have hc56_mem : c56 ∈ φ := by
        cases bSide
        · exact mem_reflectionFormula_iff.2 (Or.inr (mem_refGenericFormula_iff.2
            (Or.inr ⟨_, rfl, Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl (mem_refClauses6.2 ⟨i, j, j', k, k', b, hkb, rfl⟩)))))⟩)))
        · exact mem_reflectionFormula_iff.2 (Or.inr (mem_refGenericFormula_iff.2
            (Or.inr ⟨_, rfl, Or.inr (Or.inr (Or.inr
              (Or.inl (mem_refClauses5.2 ⟨i, j, j', k, k', b, hkb, rfl⟩))))⟩)))
      let d56 : DNF (ReflVar n r s t) := Clause.toDNF c56
      let dAx : DNF (ReflVar n r s t) := [[(ReflVar.T k', true)], [(ReflVar.T k', false)]]
      let dK : DNF (ReflVar n r s t) := killer (k', b)
      have h1 : ResKProof 2 φ (d56 :: π₀) := hπ₀.cons (.input hc56_mem (by omega))
      have h2 : ResKProof 2 φ (dAx :: d56 :: π₀) := h1.cons (.axiomRule (ReflVar.T k') (by omega))
      have hdK_eq : dK = [[(vLR, false)], [(ReflVar.ref (RefVar.V i j k), false)],
          [(ReflVar.ref (RefVar.D (finLevelPred i) j' k' b), false)],
          [(ReflVar.T k', !b)],
          [(ReflVar.ref (RefVar.D (finLevelSucc i) j k' b), true), (ReflVar.T k', b)]] := by
        simp [dK, killer, hkb]
      have hdK_k : DNF.IsKDnf 2 dK := DNF.isKDnf_iff.2 fun u hu => by
        rw [hdK_eq] at hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl <;> simp
      have h3 : ResKProof 2 φ (dK :: dAx :: d56 :: π₀) :=
        h2.cons (.andIntro (ReflVar.ref (RefVar.D (finLevelSucc i) j k' b), true)
          [(ReflVar.T k', b)]
          (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
          (by simp) (by simp) hdK_k
          (fun u hu => by
            simp only [d56, c56, Clause.toDNF_cons, Clause.toDNF_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl | rfl | rfl
            · exact Or.inr (by rw [hdK_eq]; simp)
            · exact Or.inr (by rw [hdK_eq]; simp)
            · exact Or.inr (by rw [hdK_eq]; simp)
            · exact Or.inl rfl)
          (fun u hu => by
            simp only [dAx, List.mem_cons, List.not_mem_nil, or_false] at hu
            cases b <;> rcases hu with rfl | rfl
            · exact Or.inr (by rw [hdK_eq]; simp)
            · exact Or.inl rfl
            · exact Or.inl rfl
            · exact Or.inr (by rw [hdK_eq]; simp))
          (by rw [hdK_eq]; simp))
      refine ⟨[dK, dAx, d56], h3, List.mem_cons_self, ?_⟩
      have sK : dnfSymbolSize dK ≤ 10 :=
        (dnfSymbolSize_le_of_isKDnf hdK_k (by omega)).trans (by rw [hdK_eq]; simp)
      have hAx_k : DNF.IsKDnf 1 dAx := DNF.isKDnf_iff.2 fun u hu => by
        simp only [dAx, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl <;> simp
      have sAx : dnfSymbolSize dAx ≤ 2 :=
        (dnfSymbolSize_le_of_isKDnf hAx_k le_rfl).trans (by simp [dAx])
      have s56 : dnfSymbolSize d56 ≤ 4 :=
        (dnfSymbolSize_le_of_isKDnf (Clause.isKDnf_toDNF (k := 1) le_rfl _) le_rfl).trans
          (by simp [c56])
      simp only [resKProofSize_cons, resKProofSize_nil]
      omega)
  -- Weaken `satLine (finLevelPred i) j'` to `satLine (finLevelPred i) j' ++ rest`, then cut.
  let ts := satLine (n := n) (r := r) (finLevelPred i) j'
  have hwk_k : DNF.IsKDnf 2 (ts ++ rest) := DNF.isKDnf_iff.2 fun u hu => by
    rcases List.mem_append.1 hu with hu' | hu'
    · exact DNF.isKDnf_iff.1 (isKDnf_satLine _ _) u hu'
    · exact DNF.isKDnf_iff.1 hrest_k u hu'
  have hπ1 : ResKProof 2 φ ((ts ++ rest) :: (πK ++ π)) :=
    hπK.cons (.weaken (List.mem_append_right _ hsat) hwk_k fun u hu => List.mem_append_left _ hu)
  obtain ⟨πC, hπC, hmemC, hszC⟩ := derive_cut_list hπ1 ts rest
    (fun u hu => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 hu; simp)
    (fun u hu => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 hu; simp)
    hrest_k List.mem_cons_self
    (fun u hu => by
      obtain ⟨⟨k', b⟩, hlb, rfl⟩ := List.mem_map.1 hu
      refine ⟨killer (k', b), List.mem_cons_of_mem _ (hmemK (k', b) hlb), fun w hw => ?_⟩
      by_cases hkb : (k', b) = (k, bSide)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkb
        simp only [killer, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hw
        cases b <;> rcases hw with rfl | rfl
        · exact Or.inl ⟨(ReflVar.T k', false), by simp, rfl⟩
        · exact Or.inr (by simp [rest])
        · exact Or.inr (by simp [rest])
        · exact Or.inl ⟨(ReflVar.T k', true), by simp, rfl⟩
      · simp only [killer, hkb, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (by simp [rest])
        · exact Or.inr (by simp [rest])
        · exact Or.inl ⟨(ReflVar.ref (RefVar.D (finLevelPred i) j' k' b), true), by simp, rfl⟩
        · exact Or.inl ⟨(ReflVar.T k', b), by simp, rfl⟩
        · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (mem_satLine (finLevelSucc i) j k' b)))))
  refine ⟨πC ++ ((ts ++ rest) :: πK), by simpa [List.append_assoc] using hπC,
    by rw [List.append_assoc]; exact hmemC, ?_⟩
  rw [resKProofSize_append, resKProofSize_cons]
  rw [length_allLits] at hszK
  have hts_len : ts.length = 2 * n := length_satLine _ _
  have hwk_sz : dnfSymbolSize (ts ++ rest) ≤ max 1 (2 * (ts.length + rest.length)) := by
    have h := dnfSymbolSize_le_of_isKDnf hwk_k (by omega)
    simpa [List.length_append] using h
  rw [hts_len, hrest_len] at hszC hwk_sz
  have hm : max 1 (2 * (2 * n + (2 * n + 3))) = 8 * n + 6 := by omega
  rw [hm] at hszC hwk_sz
  have h1 : (1 : ℕ) ≤ n ^ 2 := by nlinarith
  have hn2 : n ≤ n ^ 2 := by nlinarith
  nlinarith

/-- Stage 2c: For fixed `(i, j, k)`, given `∀ j', satLine (finLevelPred i) j' ∈ π`, derive
`¬V(i, j, k) ∨ satLine (finLevelSucc i) j` in `O(t * n² + t²)` symbols. -/
private theorem derive_step_ijk {n r s t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    {π : List (DNF (ReflVar n r s t))} (hπ : ResKProof 2 (reflectionFormula n r s t) π)
    (i : Fin (s - 1)) (j : Fin t) (k : Fin n)
    (hsat : ∀ j' : Fin t, satLine (finLevelPred i) j' ∈ π) :
    ∃ π', ResKProof 2 (reflectionFormula n r s t) (π' ++ π) ∧
      ([(ReflVar.ref (RefVar.V i j k), false)] :: satLine (finLevelSucc i) j) ∈ (π' ++ π) ∧
      resKProofSize π' ≤ 180 * (t * n ^ 2 + t ^ 2) := by
  let φ := reflectionFormula n r s t
  have hside : ∀ (bSide : Bool) {π₀ : List (DNF (ReflVar n r s t))},
      ResKProof 2 φ π₀ → (∀ j' : Fin t, satLine (finLevelPred i) j' ∈ π₀) →
      ∃ π', ResKProof 2 φ (π' ++ π₀) ∧
        ([(ReflVar.ref (RefVar.V i j k), false)] :: [(ReflVar.T k, bSide)] ::
          satLine (finLevelSucc i) j) ∈ (π' ++ π₀) ∧
        resKProofSize π' ≤ 86 * (t * n ^ 2 + t ^ 2) := by
    intro bSide π₀ hπ₀ hsat₀
    let f (j' : Fin t) : DNF (ReflVar n r s t) :=
      [(ReflVar.ref (if bSide then RefVar.L i j j' else RefVar.R i j j'), false)] ::
        [(ReflVar.ref (RefVar.V i j k), false)] :: [(ReflVar.T k, bSide)] ::
          satLine (finLevelSucc i) j
    obtain ⟨π₁, hπ₁, hmem₁, hsz₁⟩ := derive_forall hπ₀ (List.finRange t) f (78 * n ^ 2)
      (fun j' _ _ hπc hsub => derive_step_side hn hπc i j j' k bSide (hsub _ (hsat₀ j')))
    let rest : DNF (ReflVar n r s t) :=
      [(ReflVar.ref (RefVar.V i j k), false)] :: [(ReflVar.T k, bSide)] ::
        satLine (finLevelSucc i) j
    have hrest_k : DNF.IsKDnf 2 rest := DNF.isKDnf_iff.2 fun u hu => by
      rcases List.mem_cons.1 hu with rfl | hu
      · simp
      · rcases List.mem_cons.1 hu with rfl | hu
        · simp
        · exact DNF.isKDnf_iff.1 (isKDnf_satLine _ _) u hu
    let cLR : Clause (ReflVar n r s t) :=
      liftRefClause ((List.finRange t).map fun j' =>
        (if bSide then RefVar.L i j j' else RefVar.R i j j', true))
    have hcLR_mem : cLR ∈ φ := by
      cases bSide
      · exact mem_reflectionFormula_iff.2 (Or.inr (mem_refGenericFormula_iff.2
          (Or.inr ⟨_, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl (mem_refClauses11.2 ⟨i, j, rfl⟩))))))))))⟩)))
      · exact mem_reflectionFormula_iff.2 (Or.inr (mem_refGenericFormula_iff.2
          (Or.inr ⟨_, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl (mem_refClauses10.2 ⟨i, j, rfl⟩)))))))))⟩)))
    have hcLR_len : cLR.length = t := by simp [cLR, liftRefClause]
    obtain ⟨π₂, hπ₂, hmem₂, hsz₂⟩ := derive_input_cut_list hπ₁ cLR hcLR_mem rest hrest_k
      (fun l hl => by
        obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
        obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hl0
        refine ⟨f j', hmem₁ j' hj', fun u hu => ?_⟩
        rcases List.mem_cons.1 hu with rfl | hu'
        · exact Or.inl rfl
        · exact Or.inr hu')
    refine ⟨π₂ ++ π₁, by simpa [List.append_assoc] using hπ₂,
      by simpa [List.append_assoc] using hmem₂, ?_⟩
    rw [resKProofSize_append]
    rw [List.length_finRange] at hsz₁
    have hrest_len : rest.length = 2 * n + 2 := by simp [rest, length_satLine]
    rw [hcLR_len, hrest_len] at hsz₂
    have hm1 : max 1 t = t := by omega
    have hm2 : max 1 (2 * (t + (2 * n + 2))) = 2 * t + 4 * n + 4 := by omega
    rw [hm1, hm2] at hsz₂
    have h1 : n ≤ n ^ 2 := by nlinarith
    have h2 : t ≤ t ^ 2 := by nlinarith
    have h3 : t * n ≤ t * n ^ 2 := Nat.mul_le_mul_left t h1
    nlinarith
  obtain ⟨πL, hπL, hLmem, hszL⟩ := hside true hπ hsat
  obtain ⟨πR, hπR, hRmem, hszR⟩ := hside false hπL
    (fun j' => List.mem_append_right _ (hsat j'))
  let dV : DNF (ReflVar n r s t) :=
    [(ReflVar.ref (RefVar.V i j k), false)] :: satLine (finLevelSucc i) j
  have hdV_k : DNF.IsKDnf 2 dV := DNF.isKDnf_iff.2 fun u hu => by
    rcases List.mem_cons.1 hu with rfl | hu'
    · simp
    · exact DNF.isKDnf_iff.1 (isKDnf_satLine _ _) u hu'
  have hcut : ResKStep 2 φ (πR ++ (πL ++ π)) dV :=
    .cut [(ReflVar.T k, true)] (List.mem_append_right _ hLmem) hRmem
      (by simp) (by simp) hdV_k
      (fun u hu => by
        rcases List.mem_cons.1 hu with rfl | hu
        · exact Or.inr List.mem_cons_self
        · rcases List.mem_cons.1 hu with rfl | hu
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem _ hu))
      (fun u hu => by
        rcases List.mem_cons.1 hu with rfl | hu
        · exact Or.inr List.mem_cons_self
        · rcases List.mem_cons.1 hu with rfl | hu
          · exact Or.inl ⟨(ReflVar.T k, true), List.mem_cons_self, rfl⟩
          · exact Or.inr (List.mem_cons_of_mem _ hu))
  have hπF : ResKProof 2 φ ((dV :: (πR ++ πL)) ++ π) := by
    simpa [List.append_assoc] using hπR.cons hcut
  refine ⟨dV :: (πR ++ πL), hπF, List.mem_cons_self, ?_⟩
  have hdV_sz : dnfSymbolSize dV ≤ 4 * n + 2 := by
    have h := dnfSymbolSize_le_of_isKDnf hdV_k (by omega)
    have hlen : dV.length = 2 * n + 1 := by simp [dV, length_satLine]
    rw [hlen] at h
    exact h.trans (max_le (by omega) (by omega))
  rw [resKProofSize_cons, resKProofSize_append]
  have h1 : n ≤ n ^ 2 := by nlinarith
  have h2 : n ^ 2 ≤ t * n ^ 2 := Nat.le_mul_of_pos_left _ ht
  nlinarith

/-- Stage 2d: For fixed `(i, j)`, given `∀ j', satLine (finLevelPred i) j' ∈ π`, derive
`satLine (finLevelSucc i) j` in `O(t * n³ + t² * n)` symbols. -/
private theorem derive_step_ij {n r s t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    {π : List (DNF (ReflVar n r s t))} (hπ : ResKProof 2 (reflectionFormula n r s t) π)
    (i : Fin (s - 1)) (j : Fin t)
    (hsat : ∀ j' : Fin t, satLine (finLevelPred i) j' ∈ π) :
    ∃ π', ResKProof 2 (reflectionFormula n r s t) (π' ++ π) ∧
      satLine (finLevelSucc i) j ∈ (π' ++ π) ∧
      resKProofSize π' ≤ 200 * (t * n ^ 3 + t ^ 2 * n) := by
  let f (k : Fin n) : DNF (ReflVar n r s t) :=
    [(ReflVar.ref (RefVar.V i j k), false)] :: satLine (finLevelSucc i) j
  obtain ⟨π₁, hπ₁, hmem₁, hsz₁⟩ := derive_forall hπ (List.finRange n) f
    (180 * (t * n ^ 2 + t ^ 2))
    (fun k _ _ hπ₀ hsub => derive_step_ijk hn ht hπ₀ i j k (fun j' => hsub _ (hsat j')))
  let c8 : Clause (ReflVar n r s t) :=
    liftRefClause ((List.finRange n).map fun k => (RefVar.V i j k, true))
  have hc8_mem : c8 ∈ reflectionFormula n r s t :=
    mem_reflectionFormula_iff.2 (Or.inr (mem_refGenericFormula_iff.2
      (Or.inr ⟨_, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl (mem_refClauses8.2 ⟨i, j, rfl⟩)))))))⟩)))
  have hc8_len : c8.length = n := by simp [c8, liftRefClause]
  obtain ⟨π₂, hπ₂, hmem₂, hsz₂⟩ := derive_input_cut_list hπ₁ c8 hc8_mem
    (satLine (finLevelSucc i) j) (isKDnf_satLine _ _) (fun l hl => by
      obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl0
      refine ⟨f k, hmem₁ k hk, fun u hu => ?_⟩
      rcases List.mem_cons.1 hu with rfl | hu'
      · exact Or.inl rfl
      · exact Or.inr hu')
  refine ⟨π₂ ++ π₁, by simpa [List.append_assoc] using hπ₂,
    by simpa [List.append_assoc] using hmem₂, ?_⟩
  rw [resKProofSize_append]
  rw [List.length_finRange] at hsz₁
  rw [hc8_len, length_satLine] at hsz₂
  have hm1 : max 1 n = n := by omega
  have hm2 : max 1 (2 * (n + 2 * n)) = 6 * n := by omega
  rw [hm1, hm2] at hsz₂
  have h1 : n ≤ n ^ 3 := by nlinarith
  have h2 : n ^ 2 ≤ n ^ 3 := by nlinarith
  have h3 : n ^ 3 ≤ t * n ^ 3 := Nat.le_mul_of_pos_left _ ht
  nlinarith

/-- Induction across levels `0, 1, …, i`: derive `∀ j, satLine ⟨i, _⟩ j`. -/
private theorem derive_level {n r s t : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ∀ (m : ℕ) (hm : m < s),
      ∃ π : List (DNF (ReflVar n r s t)),
        ResKProof 2 (reflectionFormula n r s t) π ∧
        (∀ j : Fin t, satLine ⟨m, hm⟩ j ∈ π) ∧
        resKProofSize π ≤
          88 * (t * r * n ^ 2 + t * r ^ 2) + m * (200 * (t ^ 2 * n ^ 3 + t ^ 3 * n)) := by
  intro m
  induction m with
  | zero =>
    intro hm
    obtain ⟨π, hπ, hmem, hsz⟩ := derive_forall (V := ReflVar n r s t)
      (φ := reflectionFormula n r s t) .nil (List.finRange t) (fun j => satLine ⟨0, hm⟩ j)
      (88 * (r * n ^ 2 + r ^ 2))
      (fun j _ _ hπ₀ _ => derive_base_j hn hr hm hπ₀ j)
    refine ⟨π, by simpa using hπ, fun j => by simpa using hmem j (List.mem_finRange j), ?_⟩
    rw [List.length_finRange] at hsz
    nlinarith
  | succ m' ih =>
    intro hm
    obtain ⟨π₀, hπ₀, hmem₀, hsz₀⟩ := ih (by omega)
    let i : Fin (s - 1) := ⟨m', by omega⟩
    have hsucc : finLevelSucc i = ⟨m' + 1, hm⟩ := rfl
    obtain ⟨π₁, hπ₁, hmem₁, hsz₁⟩ := derive_forall hπ₀ (List.finRange t)
      (fun j => satLine (finLevelSucc i) j) (200 * (t * n ^ 3 + t ^ 2 * n))
      (fun j _ _ hπc hsub => derive_step_ij hn ht hπc i j (fun j' => hsub _ (hmem₀ j')))
    refine ⟨π₁ ++ π₀, hπ₁, fun j => hsucc ▸ hmem₁ j (List.mem_finRange j), ?_⟩
    rw [resKProofSize_append]
    rw [List.length_finRange] at hsz₁
    nlinarith

/-! ### Theorem 5: `Res(2)` upper bound for `SAT^{n, r} ∧ REF_{s, t}^{n, r}` -/

/-- **Theorem 5** (*Resolution Lower Bounds for Refutation Statements*, Garlík 2019):
For all `1 ≤ n, r, s, t`, the reflection principle formula `SAT^{n, r} ∧ REF_{s, t}^{n, r}` has a
`Res(2)` refutation of symbol size `O(t r n² + t r² + s t² n³ + s t³ n)` (specifically at most
`220 * (t * r * n ^ 2 + t * r ^ 2 + s * t ^ 2 * n ^ 3 + s * t ^ 3 * n)`). -/
theorem theorem5_res2_upper_bound {n r s t : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ∃ π : List (DNF (ReflVar n r s t)),
      ResKRefutation 2 (reflectionFormula n r s t) π ∧
      resKProofSize π ≤
        220 * (t * r * n ^ 2 + t * r ^ 2 + s * t ^ 2 * n ^ 3 + s * t ^ 3 * n) := by
  let φ := reflectionFormula n r s t
  have hs1 : s - 1 < s := by omega
  have ht1 : t - 1 < t := by omega
  obtain ⟨π₀, hπ₀, hmem₀, hsz₀⟩ := derive_level hn hr hs ht (s - 1) hs1
  let topLine := satLine (n := n) (r := r) ⟨s - 1, hs1⟩ ⟨t - 1, ht1⟩
  have htop_mem : topLine ∈ π₀ := hmem₀ ⟨t - 1, ht1⟩
  -- Add unit clauses (7) as killers for every `(k, b) ∈ allLits n`.
  let kill7 (lb : Fin n × Bool) : DNF (ReflVar n r s t) :=
    [[(ReflVar.ref (RefVar.D ⟨s - 1, hs1⟩ ⟨t - 1, ht1⟩ lb.1 lb.2), false)]]
  obtain ⟨πK, hπK, hmemK, hszK⟩ := derive_forall hπ₀ (allLits n) kill7 1 (fun lb _ πc hπc _ => by
    rcases lb with ⟨k, b⟩
    have hc7 : liftRefClause [(RefVar.D ⟨s - 1, hs1⟩ ⟨t - 1, ht1⟩ k b, false)] ∈ φ :=
      mem_reflectionFormula_iff.2 (Or.inr (mem_refGenericFormula_iff.2
        (Or.inr ⟨_, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl (mem_refClauses7.2 ⟨hs, ht, k, b, rfl⟩))))))⟩)))
    have hkeq : kill7 (k, b) =
        Clause.toDNF (liftRefClause [(RefVar.D ⟨s - 1, hs1⟩ ⟨t - 1, ht1⟩ k b, false)]) := by
      simp [kill7, liftRefClause]
    have hstep : ResKStep 2 φ πc (kill7 (k, b)) := by
      rw [hkeq]; exact .input hc7 (by omega)
    have h1 : ResKProof 2 φ (kill7 (k, b) :: πc) := hπc.cons hstep
    refine ⟨[kill7 (k, b)], h1, List.mem_cons_self, ?_⟩
    simp [resKProofSize_cons, resKProofSize_nil, kill7])
  -- Cut away all `2 * n` terms of `topLine` (`topLine ++ [] = topLine`) to obtain `[]`.
  obtain ⟨πC, hπC, hnil, hszC⟩ := derive_cut_list hπK topLine []
    (fun u hu => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 hu; simp)
    (fun u hu => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 hu; simp)
    (DNF.isKDnf_iff.2 fun _ h => nomatch h)
    (by simpa using List.mem_append_right πK htop_mem)
    (fun u hu => by
      obtain ⟨⟨k, b⟩, hlb, rfl⟩ := List.mem_map.1 hu
      refine ⟨kill7 (k, b), hmemK (k, b) hlb, fun w hw => ?_⟩
      simp only [kill7, List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw
      exact Or.inl ⟨(ReflVar.ref (RefVar.D ⟨s - 1, hs1⟩ ⟨t - 1, ht1⟩ k b), true),
        by simp, rfl⟩)
  refine ⟨πC ++ πK ++ π₀, resKRefutation_iff.2 ⟨by simpa [List.append_assoc] using hπC,
    by simpa [List.append_assoc] using hnil⟩, ?_⟩
  rw [resKProofSize_append, resKProofSize_append]
  rw [length_allLits] at hszK
  have htop_len : topLine.length = 2 * n := length_satLine _ _
  rw [htop_len] at hszC
  simp only [List.length_nil, add_zero] at hszC
  have hm : max 1 (2 * (2 * n)) = 4 * n := by omega
  rw [hm] at hszC
  have hs_le : s - 1 ≤ s := Nat.sub_le s 1
  have h1 : n ≤ n ^ 3 := by nlinarith
  have h2 : n ^ 2 ≤ n ^ 3 := by nlinarith
  have h3 : n ^ 3 ≤ s * t ^ 2 * n ^ 3 := by
    have hst : 1 ≤ s * t ^ 2 := by nlinarith
    exact Nat.le_mul_of_pos_left _ hst
  have hmul : (s - 1) * (200 * (t ^ 2 * n ^ 3 + t ^ 3 * n)) ≤
      s * (200 * (t ^ 2 * n ^ 3 + t ^ 3 * n)) := Nat.mul_le_mul_right _ hs_le
  have hdist : s * (200 * (t ^ 2 * n ^ 3 + t ^ 3 * n)) =
      200 * (s * t ^ 2 * n ^ 3 + s * t ^ 3 * n) := by ring
  rw [hdist] at hmul
  have hsq : 2 * n * (4 * n) = 8 * n ^ 2 := by ring
  rw [hsq] at hszC
  rw [mul_one] at hszK
  omega

end Papers.lipics_mfcs_2019_37
