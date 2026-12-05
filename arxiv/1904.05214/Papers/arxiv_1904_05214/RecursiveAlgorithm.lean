module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhartha Gadgil, "Homogeneous length
   functions on Groups: Intertwined computer & human proofs", arXiv:1904.05214 (v1),
   https://arxiv.org/abs/1904.05214. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1904_05214.Basic
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Recursive Bounding Algorithm and Memoized Homogeneity Sequences

Formalization of Sections 3.5–3.6 of Siddhartha Gadgil, *"Homogeneous length functions on Groups:
Intertwined computer & human proofs"* (`arXiv:1904.05214v1`).

## Main declarations

- `Papers.arxiv_1904_05214.recbound_plus1`, `Papers.arxiv_1904_05214.recbound_pair`:
  recursive word-length bounding inequalities (Lemma 3.1).
- `Papers.arxiv_1904_05214.MemoTable`, `Papers.arxiv_1904_05214.lookupMemo`,
  `Papers.arxiv_1904_05214.insertMemo`, `Papers.arxiv_1904_05214.algoMemo`,
  `Papers.arxiv_1904_05214.algoBound`, `Papers.arxiv_1904_05214.algoConjBound`:
  memoized recursive algorithm (Figure 1), soundness, and integrality of `L_c`.
- `Papers.arxiv_1904_05214.homogSeqBound`, `Papers.arxiv_1904_05214.homogSeqBoundConj`,
  `Papers.arxiv_1904_05214.pairAlgoBound`, `Papers.arxiv_1904_05214.pairAlgoBoundConj`:
  fresh-dictionary and persistent-memoization homogeneity sequence algorithms and their
  conjugacy-closed variants, with monotonicity and strict separation `memoGapSeq`.
- `Papers.arxiv_1904_05214.WordSplitTree`, `Papers.arxiv_1904_05214.evalWordSplitTree`:
  certificate-tree evaluator bounding `algoMemo` and `homogSeqBoundConj`.

## Source correspondence

- `main.tex:310-338` (Lemma 3.1): `recbound_plus1`, `recbound_pair`.
- `main.tex:346-369, 405` (Figure 1): `algoMemo`, `algoBound`, `algoConjBound`,
  `algoMemo_sound`, `algoBound_sound`, `algoMemo_nil_isNat`, `algoMemo_nil_table_isNat`.
- `main.tex:268-303, 407-419` (Section 3.4, Section 3.6, Remark 3.6.1):
  `homogSeqBound`, `homogSeqBoundConj`, `pairAlgoBound`, `pairAlgoBoundConj`,
  `homogSeqBound_le_pairAlgoBound`, `homogSeqBound_lt_pairAlgoBound_memoGapSeq`.
- `main.tex:346-369, 421-438` (unclosed dictionary): `algoBound_gamma_commAB_pow`,
  `algoBound_gamma_commAB`.

## Formalization notes

- Figure 1 and Section 3.6 (`main.tex:355, 363-365, 411-415`): the pseudocode updates the
  dictionary `L_0` only at `g_i` itself without closing under conjugacy (cyclic shifts). Without
  conjugacy closure, any bounds on words containing adjacent `\alpha\alpha` (such as `\gamma_k`)
  leave `algoBound B commAB = 2` (`algoBound_gamma_commAB`), whereas closing under cyclic shifts
  (`homogSeqBoundConj`, `pairAlgoBoundConj`) reproduces the paper's sub-`1` bounds.
- Remark 3.6.1 (`main.tex:417-419`): `homogMemoStep` and `homogMemoStepConj` cap each inserted
  elementary bound by `min (L(g^n)/n) (L(g))` (and `insertMemo` retains the minimum on duplicate
  keys), ensuring universal monotonicity `homogSeqBound ≤ pairAlgoBound` and
  `homogSeqBoundConj ≤ pairAlgoBoundConj` across all homogeneity pair sequences.
-/

public section

namespace Papers.arxiv_1904_05214

section RecBound

private theorem recbound_split {ℓ : GroupSeminorm (FreeGroup (Fin 2))} (hconj : ℓ.IsConjInvariant)
    {a : Fin 2 × Bool} {t l r : List (Fin 2 × Bool)} (h : t = l ++ (a.1, !a.2) :: r) :
    ℓ (FreeGroup.mk (a :: t)) ≤ ℓ (FreeGroup.mk l) + ℓ (FreeGroup.mk r) := by
  have hi : FreeGroup.mk [(a.1, !a.2)] = (FreeGroup.mk [a])⁻¹ := by
    rw [show ([(a.1, !a.2)] : List _) = FreeGroup.invRev [a] from rfl, ← FreeGroup.inv_mk]
  rw [show FreeGroup.mk (a :: t) = (FreeGroup.mk [a] * FreeGroup.mk l * (FreeGroup.mk [a])⁻¹) *
    FreeGroup.mk r by rw [show a :: t = ([a] ++ l ++ [(a.1, !a.2)]) ++ r by
      rw [h]; simp [List.append_assoc], ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk,
      hi]]
  exact (map_mul_le_add ℓ _ _).trans_eq (by rw [hconj.map_conj])
/-- Dropping the leading letter increases the pseudo-length bound by at most `1`. -/
theorem recbound_plus1 {ℓ : GroupSeminorm (FreeGroup (Fin 2))} (hnorm : IsNormalized ℓ)
    (w : List (Fin 2 × Bool)) (hw : 1 < w.length) :
    ℓ (FreeGroup.mk w) ≤ 1 + ℓ (FreeGroup.mk w.tail) := by
  cases w with | nil => simp at hw | cons a t =>
    rw [List.tail_cons, show FreeGroup.mk (a :: t) = FreeGroup.mk [a] * FreeGroup.mk t by
      rw [FreeGroup.mul_mk, List.singleton_append]]
    exact (map_mul_le_add ℓ _ _).trans (add_le_add_left (hnorm.apply_mk_singleton_le a.1 a.2) _)
/-- Pairing the leading letter with its inverse at index `k` bounds `w` by the inner slice plus
the remaining suffix. -/
theorem recbound_pair {ℓ : GroupSeminorm (FreeGroup (Fin 2))} (hconj : ℓ.IsConjInvariant)
    (w : List (Fin 2 × Bool)) (hw : 1 < w.length) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < w.length)
    (hinv : w[k] = (w[0].1, !w[0].2)) : ℓ (FreeGroup.mk w) ≤
      ℓ (FreeGroup.mk ((w.drop 1).take (k - 1))) + ℓ (FreeGroup.mk (w.drop (k + 1))) := by
  cases w with | nil => simp at hw | cons a t =>
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk1).symm⟩
    have hm : m < t.length := by simp only [List.length_cons] at hkn; omega
    simpa using recbound_split hconj (by
      conv_lhs => rw [← List.take_append_drop m t, List.drop_eq_getElem_cons hm,
        show t[m] = (a.1, !a.2) from by simpa using hinv])

end RecBound

section MemoAlgorithm

private theorem foldl_rel {α β γ : Type*} {R : α → β → Prop} {f : α → γ → α} {g : β → γ → β}
    {l : List γ} {a : α} {b : β} (hab : R a b)
    (h : ∀ c ∈ l, ∀ x y, R x y → R (f x c) (g y c)) : R (l.foldl f a) (l.foldl g b) := by
  induction l generalizing a b with
  | nil => exact hab
  | cons c _ ih =>
    exact ih (h c List.mem_cons_self a b hab) fun d hd ↦ h d (List.mem_cons_of_mem c hd)
private theorem foldl_inv {α γ : Type*} {P : α → Prop} {f : α → γ → α} {l : List γ} {a : α}
    (ha : P a) (h : ∀ c ∈ l, ∀ x, P x → P (f x c)) : P (l.foldl f a) :=
  foldl_rel (R := fun x (_ : Unit) ↦ P x) (g := fun _ _ ↦ ()) (b := ()) ha
    fun c hc x _ hx ↦ h c hc x hx
/-- Association-list memoization table mapping reduced words to rational upper bounds. -/
abbrev MemoTable : Type := List (List (Fin 2 × Bool) × ℚ)
/-- Lookup of a word in a memoization table. -/
def lookupMemo : MemoTable → List (Fin 2 × Bool) → Option ℚ
  | [], _ => none | (k, v) :: rest, w => if w = k then some v else lookupMemo rest w
/-- Definitional characterization of `lookupMemo` via `List.lookup`. -/
theorem lookupMemo_def (D : MemoTable) (w : List (Fin 2 × Bool)) : lookupMemo D w = D.lookup w := by
  induction D with | nil => rfl | cons p _ ih =>
    by_cases h : w = p.1 <;> simp [lookupMemo, List.lookup, h, beq_false_of_ne, ih]
/-- Lookup in an empty memoization table returns `none`. -/
@[simp] theorem lookupMemo_nil (w : List (Fin 2 × Bool)) : lookupMemo [] w = none := by rfl
/-- Lookup after prepending `(w, v)` hits `some v` at `w`. -/
@[simp] theorem lookupMemo_cons_self (D : MemoTable) (w : List (Fin 2 × Bool)) (v : ℚ) :
    lookupMemo ((w, v) :: D) w = some v := by simp [lookupMemo]
/-- Lookup after prepending `(w', v)` preserves lookups at `w ≠ w'`. -/
@[simp] theorem lookupMemo_cons_ne (D : MemoTable) {w w' : List (Fin 2 × Bool)} (hne : w ≠ w')
    (v : ℚ) : lookupMemo ((w', v) :: D) w = lookupMemo D w := by simp [lookupMemo, hne]
private theorem lookupMemo_mem {D : MemoTable} {w : List (Fin 2 × Bool)} {v : ℚ}
    (h : lookupMemo D w = some v) : (w, v) ∈ D := by
  induction D with | nil => cases h | cons p _ ih =>
    simp only [lookupMemo] at h; split_ifs at h with hwk
    · obtain rfl := Option.some.inj h; subst hwk; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)
/-- Update a memoization table with `(w, x)`, keeping the sharper bound if `w` is present. -/
def insertMemo (D : MemoTable) (w : List (Fin 2 × Bool)) (x : ℚ) : MemoTable :=
  match lookupMemo D w with | some v => (w, min x v) :: D | none => (w, x) :: D
/-- Definitional unfolding of `insertMemo`. -/
theorem insertMemo_def (D : MemoTable) (w : List (Fin 2 × Bool)) (x : ℚ) :
    insertMemo D w x = match lookupMemo D w with
      | some v => (w, min x v) :: D | none => (w, x) :: D := by rfl
/-- Lookup at `w` after `insertMemo D w x` yields the minimum with any existing entry. -/
@[simp] theorem lookupMemo_insertMemo_self (D : MemoTable) (w : List (Fin 2 × Bool)) (x : ℚ) :
    lookupMemo (insertMemo D w x) w =
      some (match lookupMemo D w with | some v => min x v | none => x) := by
  cases h : lookupMemo D w <;> simp [insertMemo, h]
/-- Lookup at `w ≠ w'` is unchanged by `insertMemo D w' x`. -/
@[simp] theorem lookupMemo_insertMemo_ne (D : MemoTable) {w w' : List (Fin 2 × Bool)}
    (hne : w ≠ w') (x : ℚ) : lookupMemo (insertMemo D w' x) w = lookupMemo D w := by
  cases h : lookupMemo D w' <;> simp [insertMemo, h, hne]
/-- All `(left, right)` splits obtained by removing an occurrence of `target` from `t`. -/
@[expose] def splitAtLetter (target : Fin 2 × Bool) :
    List (Fin 2 × Bool) → List (List (Fin 2 × Bool) × List (Fin 2 × Bool))
  | [] => [] | b :: rest => let ts := (splitAtLetter target rest).map fun p ↦ (b :: p.1, p.2)
    if b = target then ([], rest) :: ts else ts
private theorem splitAtLetter_decomp {target : Fin 2 × Bool} {t l r : List (Fin 2 × Bool)}
    (h : (l, r) ∈ splitAtLetter target t) : t = l ++ target :: r := by
  induction t generalizing l r with | nil => cases h | cons b _ ih =>
    simp only [splitAtLetter] at h; split_ifs at h with hb
    · rcases List.mem_cons.mp h with ⟨rfl, rfl⟩ | h1
      · simp [hb]
      · rcases List.mem_map.mp h1 with ⟨_, hm, hp⟩; cases hp; simpa using ih hm
    · rcases List.mem_map.mp h with ⟨_, hm, hp⟩; cases hp; simpa using ih hm
private theorem splitAtLetter_length {target : Fin 2 × Bool} {t l r : List (Fin 2 × Bool)}
    (h : (l, r) ∈ splitAtLetter target t) : l.length < t.length ∧ r.length < t.length := by
  rw [splitAtLetter_decomp h, List.length_append, List.length_cons]; omega
private theorem fuel_eq_length {α : Type*} (F : ℕ → List (Fin 2 × Bool) → α)
    (hstep : ∀ f w, w.length ≤ f → F (f + 1) w = F f w) {fuel : ℕ} {w : List (Fin 2 × Bool)}
    (hw : w.length ≤ fuel) : F fuel w = F w.length w := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hw; induction k with
  | zero => simp | succ k ih => rw [← Nat.add_assoc, hstep _ _ (by omega), ih (by omega)]
private abbrev memoStep (f : MemoTable → List (Fin 2 × Bool) → ℚ × MemoTable)
    (acc : ℚ × MemoTable) (p : List (Fin 2 × Bool) × List (Fin 2 × Bool)) : ℚ × MemoTable :=
  let r1 := f acc.2 p.1; let r2 := f r1.2 p.2; (min acc.1 (r1.1 + r2.1), r2.2)
private def algoMemoFuel : ℕ → MemoTable → List (Fin 2 × Bool) → ℚ × MemoTable
  | 0, D, _ | _ + 1, D, [] => (0, D) | _ + 1, D, [_] => (1, D)
  | fuel + 1, D, w@(a :: b :: rest) => match lookupMemo D w with
    | some v => (v, D)
    | none => let r0 := algoMemoFuel fuel D (b :: rest)
      let res := (splitAtLetter (a.1, !a.2) (b :: rest)).foldl
        (memoStep (algoMemoFuel fuel)) (1 + r0.1, r0.2)
      (res.1, (w, res.1) :: res.2)
private theorem algoMemoFuel_eq_of_le (D : MemoTable) {fuel : ℕ} {w : List (Fin 2 × Bool)}
    (hw : w.length ≤ fuel) : algoMemoFuel (fuel + 1) D w = algoMemoFuel fuel D w := by
  induction fuel generalizing D w with
  | zero => cases w with | nil => rfl | cons => simp at hw
  | succ f ih => match w with
    | [] | [_] => rfl
    | a :: b :: rest =>
      simp only [algoMemoFuel]; cases lookupMemo D (a :: b :: rest) with | some _ => rfl | none =>
        have ht : (b :: rest).length ≤ f := Nat.le_of_succ_le_succ hw; rw [ih D ht]
        refine congrArg (fun (x : ℚ × MemoTable) ↦ (x.1, (a :: b :: rest, x.1) :: x.2))
          (foldl_rel (R := Eq) rfl fun p hp _ _ hxy ↦ ?_)
        subst hxy; have hl := splitAtLetter_length hp
        simp only [memoStep, ih _ (le_trans hl.1.le ht), ih _ (le_trans hl.2.le ht)]
/-- Memoizing recursive algorithm returning an upper bound on `ℓ (FreeGroup.mk w)` and the
updated memoization table. -/
def algoMemo (D : MemoTable) (w : List (Fin 2 × Bool)) : ℚ × MemoTable := algoMemoFuel w.length D w
/-- Definitional unfolding of `algoMemo` on the empty word. -/
@[simp] theorem algoMemo_nil (D : MemoTable) : algoMemo D [] = (0, D) := by rfl
/-- Definitional unfolding of `algoMemo` on a one-letter word. -/
@[simp] theorem algoMemo_singleton (D : MemoTable) (a : Fin 2 × Bool) :
    algoMemo D [a] = (1, D) := by rfl
/-- Equation for `algoMemo` on a word of length at least `2` when already present in `D`. -/
theorem algoMemo_cons_cons_some (D : MemoTable) (a b : Fin 2 × Bool) (rest : List (Fin 2 × Bool))
    {v : ℚ} (hv : lookupMemo D (a :: b :: rest) = some v) :
    algoMemo D (a :: b :: rest) = (v, D) := by simp [algoMemo, algoMemoFuel, hv]
/-- Equation for `algoMemo` on a word of length at least `2` when absent from `D`. -/
theorem algoMemo_cons_cons_none (D : MemoTable) (a b : Fin 2 × Bool) (rest : List (Fin 2 × Bool))
    (hv : lookupMemo D (a :: b :: rest) = none) : algoMemo D (a :: b :: rest) =
      let t := b :: rest; let r0 := algoMemo D t
      let res := (splitAtLetter (a.1, !a.2) t).foldl (fun (acc : ℚ × MemoTable) p ↦
        let r1 := algoMemo acc.2 p.1; let r2 := algoMemo r1.2 p.2
        (min acc.1 (r1.1 + r2.1), r2.2)) (1 + r0.1, r0.2)
      (res.1, (a :: b :: rest, res.1) :: res.2) := by
  conv_lhs => rw [algoMemo]; simp only [List.length_cons, algoMemoFuel, hv]
  refine congrArg (fun (x : ℚ × MemoTable) ↦ (x.1, (a :: b :: rest, x.1) :: x.2))
    (foldl_rel (R := Eq) rfl fun p hp _ _ hxy ↦ ?_)
  subst hxy; have hl := splitAtLetter_length hp; simp only [List.length_cons] at hl
  simp only [memoStep, algoMemo,
    fuel_eq_length (fun n v ↦ algoMemoFuel n _ v) (fun _ _ ↦ algoMemoFuel_eq_of_le _) hl.1.le,
    fuel_eq_length (fun n v ↦ algoMemoFuel n _ v) (fun _ _ ↦ algoMemoFuel_eq_of_le _) hl.2.le]
/-- Algorithmic upper bound `L_b(g; B)` starting from a list `B` of elementary bounds. -/
def algoBound (B : List (FreeGroup (Fin 2) × ℚ)) (g : FreeGroup (Fin 2)) : ℚ :=
  (algoMemo (B.map fun p ↦ (p.1.toWord, p.2)) g.toWord).1
/-- Definitional unfolding of `algoBound`. -/
theorem algoBound_def (B : List (FreeGroup (Fin 2) × ℚ)) (g : FreeGroup (Fin 2)) :
    algoBound B g = (algoMemo (B.map fun p ↦ (p.1.toWord, p.2)) g.toWord).1 := by rfl
/-- Unconditional algorithmic upper bound `L_c(g) = L_b(g; [])`. -/
def algoConjBound (g : FreeGroup (Fin 2)) : ℚ := algoBound [] g
/-- Definitional unfolding of `algoConjBound`. -/
theorem algoConjBound_def (g : FreeGroup (Fin 2)) : algoConjBound g = algoBound [] g := by rfl
/-- Soundness invariant for a memoization table with respect to a pseudo-length `ℓ`. -/
def MemoSound (ℓ : GroupSeminorm (FreeGroup (Fin 2))) (D : MemoTable) : Prop :=
  ∀ w v, lookupMemo D w = some v → ℓ (FreeGroup.mk w) ≤ (v : ℝ)
/-- Definitional unfolding of `MemoSound`. -/
theorem memoSound_def (ℓ : GroupSeminorm (FreeGroup (Fin 2))) (D : MemoTable) :
    MemoSound ℓ D = ∀ w v, lookupMemo D w = some v → ℓ (FreeGroup.mk w) ≤ (v : ℝ) := by rfl
/-- Characterization of `MemoSound`. -/
@[simp, grind =] theorem memoSound_iff {ℓ : GroupSeminorm (FreeGroup (Fin 2))} {D : MemoTable} :
    MemoSound ℓ D ↔ ∀ w v, lookupMemo D w = some v → ℓ (FreeGroup.mk w) ≤ (v : ℝ) := Iff.rfl

end MemoAlgorithm

section PureDP

private theorem len_ind {P : List (Fin 2 × Bool) → Prop} (h0 : P []) (h1 : ∀ a, P [a])
    (h2 : ∀ a b rest, (∀ u, u.length < (a :: b :: rest).length → P u) → P (a :: b :: rest))
    (w : List (Fin 2 × Bool)) : P w := by
  suffices h : ∀ n u, u.length = n → P u from h _ w rfl
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro u hu; match u with
    | [] => exact h0 | [a] => exact h1 a
    | a :: b :: rest => exact h2 a b rest fun v hv ↦ ih v.length (hu ▸ hv) v rfl
private def dpFuel {α : Type*} [Add α] [Min α] (z o : α)
    (eb : List (Fin 2 × Bool) → Option α) : ℕ → List (Fin 2 × Bool) → α
  | 0, _ | _ + 1, [] => z | _ + 1, [_] => o
  | fuel + 1, w@(a :: b :: rest) => match eb w with
    | some v => v | none => (splitAtLetter (a.1, !a.2) (b :: rest)).foldl
        (fun acc p ↦ min acc (dpFuel z o eb fuel p.1 + dpFuel z o eb fuel p.2))
        (o + dpFuel z o eb fuel (b :: rest))
private theorem dpFuel_eq_of_le {α : Type*} [Add α] [Min α] (z o : α)
    (eb : List (Fin 2 × Bool) → Option α) {fuel : ℕ} {w : List (Fin 2 × Bool)}
    (hw : w.length ≤ fuel) : dpFuel z o eb (fuel + 1) w = dpFuel z o eb fuel w := by
  induction fuel generalizing w with
  | zero => cases w with | nil => rfl | cons => simp at hw
  | succ f ih => match w with
    | [] | [_] => rfl
    | a :: b :: rest =>
      simp only [dpFuel]; cases eb (a :: b :: rest) with | some _ => rfl | none =>
        have ht : (b :: rest).length ≤ f := Nat.le_of_succ_le_succ hw; rw [ih ht]
        exact foldl_rel (R := Eq) rfl fun p hp _ _ hxy ↦ by
          subst hxy; have hl := splitAtLetter_length hp
          rw [ih (le_trans hl.1.le ht), ih (le_trans hl.2.le ht)]
private theorem dpFuel_cons_cons_none {α : Type*} [Add α] [Min α] (z o : α)
    (eb : List (Fin 2 × Bool) → Option α) (a b : Fin 2 × Bool) (rest : List (Fin 2 × Bool))
    (hv : eb (a :: b :: rest) = none) :
    dpFuel z o eb (a :: b :: rest).length (a :: b :: rest) =
      (splitAtLetter (a.1, !a.2) (b :: rest)).foldl
        (fun acc p ↦ min acc (dpFuel z o eb p.1.length p.1 + dpFuel z o eb p.2.length p.2))
        (o + dpFuel z o eb (b :: rest).length (b :: rest)) := by
  simp only [List.length_cons, dpFuel, hv]
  exact foldl_rel (R := Eq) rfl fun p hp _ _ hxy ↦ by
    subst hxy; have hl := splitAtLetter_length hp; simp only [List.length_cons] at hl
    rw [fuel_eq_length (dpFuel z o eb) (fun _ _ ↦ dpFuel_eq_of_le z o eb) hl.1.le,
      fuel_eq_length (dpFuel z o eb) (fun _ _ ↦ dpFuel_eq_of_le z o eb) hl.2.le]
private abbrev algoPure (eb : List (Fin 2 × Bool) → Option ℚ) (w : List (Fin 2 × Bool)) : ℚ :=
  dpFuel 0 1 eb w.length w
private theorem algoPure_some (eb : List (Fin 2 × Bool) → Option ℚ) (a b : Fin 2 × Bool)
    (rest : List (Fin 2 × Bool)) {v : ℚ} (hv : eb (a :: b :: rest) = some v) :
    algoPure eb (a :: b :: rest) = v := by simp [algoPure, dpFuel, hv]
private theorem algoPure_none (eb : List (Fin 2 × Bool) → Option ℚ) (a b : Fin 2 × Bool)
    (rest : List (Fin 2 × Bool)) (hv : eb (a :: b :: rest) = none) :
    algoPure eb (a :: b :: rest) = (splitAtLetter (a.1, !a.2) (b :: rest)).foldl
      (fun acc p ↦ min acc (algoPure eb p.1 + algoPure eb p.2)) (1 + algoPure eb (b :: rest)) :=
  dpFuel_cons_cons_none 0 1 eb a b rest hv
private def OracleLe (eb₁ eb₂ : List (Fin 2 × Bool) → Option ℚ) (u : List (Fin 2 × Bool)) :
    Prop := 1 < u.length → match eb₁ u, eb₂ u with
  | some v₁, some v₂ => v₁ ≤ v₂ | none, some v₂ => algoPure eb₁ u ≤ v₂
  | some v₁, none => v₁ ≤ algoPure eb₂ u | none, none => True
private theorem algoPure_le_of_oracleLe {eb₁ eb₂ : List (Fin 2 × Bool) → Option ℚ}
    (w : List (Fin 2 × Bool)) (hor : ∀ u, u.length ≤ w.length → OracleLe eb₁ eb₂ u) :
    algoPure eb₁ w ≤ algoPure eb₂ w := by
  refine len_ind (P := fun w ↦ (∀ u, u.length ≤ w.length → OracleLe eb₁ eb₂ u) →
    algoPure eb₁ w ≤ algoPure eb₂ w) (fun _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (fun a b rest ih hw ↦ ?_)
    w hor
  have hu := hw (a :: b :: rest) le_rfl (by simp)
  have hor' : ∀ (u : List (Fin 2 × Bool)), u.length < (a :: b :: rest).length →
      ∀ v, v.length ≤ u.length → OracleLe eb₁ eb₂ v := fun _ _ _ hv ↦ hw _ (by omega)
  cases h1 : eb₁ (a :: b :: rest) <;> cases h2 : eb₂ (a :: b :: rest)
  · rw [algoPure_none _ a b rest h1, algoPure_none _ a b rest h2]
    exact foldl_rel (R := (· ≤ ·)) (add_le_add_right (ih _ (Nat.lt_succ_self _)
      (hor' _ (Nat.lt_succ_self _))) 1) fun p hp _ _ hxy ↦
      have hl := splitAtLetter_length hp
      min_le_min hxy (add_le_add (ih p.1 (Nat.lt_succ_of_lt hl.1) (hor' _ (Nat.lt_succ_of_lt hl.1)))
        (ih p.2 (Nat.lt_succ_of_lt hl.2) (hor' _ (Nat.lt_succ_of_lt hl.2))))
  · rw [algoPure_some _ a b rest h2]; simpa [h1, h2] using hu
  · rw [algoPure_some _ a b rest h1]; simpa [h1, h2] using hu
  · rw [algoPure_some _ a b rest h1, algoPure_some _ a b rest h2]; simpa [h1, h2] using hu
private def TableExtends (D D' : MemoTable) : Prop :=
  (∀ k v, lookupMemo D k = some v → lookupMemo D' k = some v) ∧
  (∀ k v, lookupMemo D k = none → lookupMemo D' k = some v → v = algoPure (lookupMemo D) k)
private theorem algoPure_eq_of_tableExtends {D D' : MemoTable} (h : TableExtends D D')
    (u : List (Fin 2 × Bool)) : algoPure (lookupMemo D') u = algoPure (lookupMemo D) u := by
  refine le_antisymm ?_ ?_ <;> refine algoPure_le_of_oracleLe u fun v _ _ ↦ ?_ <;>
    cases hD : lookupMemo D v with | some val => rw [h.1 v val hD] | none =>
      cases hD' : lookupMemo D' v with | none => trivial | some _ => simp [h.2 v _ hD hD']
private theorem tableExtends_trans {D D₁ D₂ : MemoTable} (h1 : TableExtends D D₁)
    (h2 : TableExtends D₁ D₂) : TableExtends D D₂ :=
  ⟨fun k v hk ↦ h2.1 k v (h1.1 k v hk), fun k v hk1 hk2 ↦ by
    cases hmid : lookupMemo D₁ k with
    | some v' => rw [h2.1 k v' hmid] at hk2; exact (Option.some.inj hk2) ▸ h1.2 k v' hk1 hmid
    | none => rw [h2.2 k v hmid hk2, algoPure_eq_of_tableExtends h1]⟩
private theorem algoMemo_eq_algoPure_aux (w : List (Fin 2 × Bool)) (D : MemoTable) :
    (algoMemo D w).1 = algoPure (lookupMemo D) w ∧ TableExtends D (algoMemo D w).2 := by
  have hrefl : ∀ T, TableExtends T T := fun _ ↦
    ⟨fun _ _ h ↦ h, fun _ _ h1 h2 ↦ by rw [h1] at h2; cases h2⟩
  refine len_ind (P := fun w ↦ ∀ D,
    (algoMemo D w).1 = algoPure (lookupMemo D) w ∧ TableExtends D (algoMemo D w).2)
    (fun D ↦ ⟨rfl, hrefl D⟩) (fun _ D ↦ ⟨rfl, hrefl D⟩) (fun a b rest ih D ↦ ?_) w D
  cases hv : lookupMemo D (a :: b :: rest) with
  | some _ =>
    rw [algoMemo_cons_cons_some D a b rest hv, algoPure_some _ a b rest hv]; exact ⟨rfl, hrefl D⟩
  | none =>
    rw [algoMemo_cons_cons_none D a b rest hv, algoPure_none _ a b rest hv]
    obtain ⟨h0_eq, h0_ext⟩ := ih _ (Nat.lt_succ_self _) D
    obtain ⟨hres, hext⟩ := foldl_rel (R := fun (acc : ℚ × MemoTable) (ap : ℚ) ↦
        acc.1 = ap ∧ TableExtends D acc.2) (l := splitAtLetter (a.1, !a.2) (b :: rest))
      (f := fun (acc : ℚ × MemoTable) p ↦
        let r1 := algoMemo acc.2 p.1; let r2 := algoMemo r1.2 p.2
        (min acc.1 (r1.1 + r2.1), r2.2))
      (g := fun a p ↦ min a (algoPure (lookupMemo D) p.1 + algoPure (lookupMemo D) p.2))
      (a := (1 + (algoMemo D (b :: rest)).1, (algoMemo D (b :: rest)).2))
      (b := 1 + algoPure (lookupMemo D) (b :: rest))
      ⟨by dsimp only; rw [h0_eq], h0_ext⟩ fun p hp acc ap ⟨ha, he⟩ ↦ by
        have hl := splitAtLetter_length hp
        obtain ⟨r1q, r1e⟩ := ih p.1 (Nat.lt_succ_of_lt hl.1) acc.2
        have e1 := tableExtends_trans he r1e
        obtain ⟨r2q, r2e⟩ := ih p.2 (Nat.lt_succ_of_lt hl.2) (algoMemo acc.2 p.1).2
        exact ⟨by dsimp only; rw [ha, r1q, algoPure_eq_of_tableExtends he, r2q,
          algoPure_eq_of_tableExtends e1], tableExtends_trans e1 r2e⟩
    refine ⟨hres, ⟨fun k v hk ↦ ?_, fun k v hk1 hk2 ↦ ?_⟩⟩
    · rcases eq_or_ne k (a :: b :: rest) with rfl | hkw
      · simp [hv] at hk
      · rw [lookupMemo_cons_ne _ hkw]; exact hext.1 k v hk
    · rcases eq_or_ne k (a :: b :: rest) with rfl | hkw
      · simp only [lookupMemo_cons_self, Option.some.injEq] at hk2
        rw [← hk2, hres, algoPure_none _ a b rest hv]
      · rw [lookupMemo_cons_ne _ hkw] at hk2; exact hext.2 k v hk1 hk2
private theorem algoMemo_fst_eq_algoPure (D : MemoTable) (w : List (Fin 2 × Bool)) :
    (algoMemo D w).1 = algoPure (lookupMemo D) w := (algoMemo_eq_algoPure_aux w D).1
private theorem algoPure_sound {ℓ : GroupSeminorm (FreeGroup (Fin 2))} (hnorm : IsNormalized ℓ)
    (hconj : ℓ.IsConjInvariant) {D : MemoTable} (hD : MemoSound ℓ D) (w : List (Fin 2 × Bool)) :
    ℓ (FreeGroup.mk w) ≤ (algoPure (lookupMemo D) w : ℝ) := by
  refine len_ind (P := fun w ↦ ℓ (FreeGroup.mk w) ≤ (algoPure (lookupMemo D) w : ℝ))
    (by simp [algoPure, dpFuel, ← FreeGroup.one_eq_mk])
    (fun a ↦ by simpa [algoPure, dpFuel] using hnorm.apply_mk_singleton_le a.1 a.2)
    (fun a b rest ih ↦ ?_) w
  cases hv : lookupMemo D (a :: b :: rest) with
  | some _ => rw [algoPure_some _ a b rest hv]; exact hD _ _ hv
  | none =>
    rw [algoPure_none _ a b rest hv]
    have h0 : ℓ (FreeGroup.mk (a :: b :: rest)) ≤
        ((1 + algoPure (lookupMemo D) (b :: rest) : ℚ) : ℝ) := by
      have hp := recbound_plus1 hnorm (a :: b :: rest) (by simp)
      simp only [List.tail_cons] at hp; push_cast; linarith [ih _ (Nat.lt_succ_self _)]
    refine foldl_inv (P := fun (q : ℚ) ↦ ℓ (FreeGroup.mk (a :: b :: rest)) ≤ (q : ℝ)) h0
      fun p hp q hq ↦ ?_
    have hl := splitAtLetter_length hp; have hr := recbound_split hconj (splitAtLetter_decomp hp)
    rw [Rat.cast_min, le_min_iff]; refine ⟨hq, ?_⟩
    push_cast; linarith [hr, ih p.1 (Nat.lt_succ_of_lt hl.1), ih p.2 (Nat.lt_succ_of_lt hl.2)]
/-- Soundness of `algoMemo`: for any normalized, conjugacy-invariant pseudo-length `ℓ` and sound
table `D`, `algoMemo D w` returns a valid upper bound on `ℓ (FreeGroup.mk w)` and preserves
`MemoSound`. -/
theorem algoMemo_sound {ℓ : GroupSeminorm (FreeGroup (Fin 2))} (hnorm : IsNormalized ℓ)
    (hconj : ℓ.IsConjInvariant) (w : List (Fin 2 × Bool)) (D : MemoTable) (hD : MemoSound ℓ D) :
    ℓ (FreeGroup.mk w) ≤ ((algoMemo D w).1 : ℝ) ∧ MemoSound ℓ (algoMemo D w).2 := by
  obtain ⟨h1, hp, hf⟩ := algoMemo_eq_algoPure_aux w D
  refine ⟨h1 ▸ algoPure_sound hnorm hconj hD w, fun k v hk ↦ ?_⟩
  cases hDk : lookupMemo D k with
  | some u => rw [hp k u hDk] at hk; obtain rfl := Option.some.inj hk; exact hD k u hDk
  | none => rw [hf k v hDk hk]; exact algoPure_sound hnorm hconj hD k
/-- Soundness of `algoBound` with respect to an arbitrary finite list of elementary bounds. -/
theorem algoBound_sound {ℓ : GroupSeminorm (FreeGroup (Fin 2))} (hnorm : IsNormalized ℓ)
    (hconj : ℓ.IsConjInvariant) {B : List (FreeGroup (Fin 2) × ℚ)}
    (hB : ∀ p ∈ B, ℓ p.1 ≤ (p.2 : ℝ)) (g : FreeGroup (Fin 2)) : ℓ g ≤ (algoBound B g : ℝ) := by
  have hD : MemoSound ℓ (B.map fun p ↦ (p.1.toWord, p.2)) := fun w v hw ↦ by
    obtain ⟨p, hpB, hp⟩ := List.mem_map.mp (lookupMemo_mem hw)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp; simpa [FreeGroup.mk_toWord] using hB p hpB
  simpa [algoBound, FreeGroup.mk_toWord] using (algoMemo_sound hnorm hconj g.toWord _ hD).1
/-- Soundness of `algoConjBound`: `ℓ g ≤ algoConjBound g` for any normalized,
conjugacy-invariant pseudo-length `ℓ`. -/
theorem algoConjBound_sound {ℓ : GroupSeminorm (FreeGroup (Fin 2))} (hnorm : IsNormalized ℓ)
    (hconj : ℓ.IsConjInvariant) (g : FreeGroup (Fin 2)) :
    ℓ g ≤ (algoConjBound g : ℝ) := algoBound_sound hnorm hconj (by simp) g
private abbrev algoNat (w : List (Fin 2 × Bool)) : ℕ := dpFuel 0 1 (fun _ ↦ none) w.length w
private theorem algoNat_nil : algoNat [] = 0 := rfl
private theorem algoNat_singleton (a : Fin 2 × Bool) : algoNat [a] = 1 := rfl
private theorem algoNat_cons_cons (a b : Fin 2 × Bool) (rest : List (Fin 2 × Bool)) :
    algoNat (a :: b :: rest) = (splitAtLetter (a.1, !a.2) (b :: rest)).foldl
      (fun acc p ↦ min acc (algoNat p.1 + algoNat p.2)) (1 + algoNat (b :: rest)) :=
  dpFuel_cons_cons_none 0 1 (fun _ ↦ none) a b rest rfl
private theorem algoPure_nil_eq_algoNat (w : List (Fin 2 × Bool)) :
    algoPure (lookupMemo []) w = (algoNat w : ℚ) := by
  refine len_ind (P := fun w ↦ algoPure (lookupMemo []) w = (algoNat w : ℚ)) rfl (fun _ ↦ rfl)
    (fun a b rest ih ↦ ?_) w
  rw [algoPure_none _ a b rest (lookupMemo_nil _), algoNat_cons_cons]
  refine foldl_rel (R := fun (q : ℚ) (n : ℕ) ↦ q = (n : ℚ))
    (by rw [ih _ (Nat.lt_succ_self _)]; push_cast; rfl) fun p hp q n hqn ↦ ?_
  have hl := splitAtLetter_length hp
  rw [hqn, ih p.1 (Nat.lt_succ_of_lt hl.1), ih p.2 (Nat.lt_succ_of_lt hl.2), ← Nat.cast_add,
    (Monotone.map_min (f := ((↑) : ℕ → ℚ)) fun _ _ ↦ Nat.cast_le.mpr).symm]
private theorem algoMemo_nil_fst_eq (w : List (Fin 2 × Bool)) (m : ℕ) (hm : algoNat w = m) :
    (algoMemo [] w).1 = (m : ℚ) := by rw [algoMemo_fst_eq_algoPure, algoPure_nil_eq_algoNat, hm]
/-- Starting from the empty table, `algoMemo [] w` always returns a natural-number bound. -/
theorem algoMemo_nil_isNat (w : List (Fin 2 × Bool)) : ∃ n : ℕ, (algoMemo [] w).1 = (n : ℚ) :=
  ⟨algoNat w, algoMemo_nil_fst_eq w _ rfl⟩
/-- Every entry stored in the final memoization table of `algoMemo [] w` is a natural number. -/
theorem algoMemo_nil_table_isNat (w : List (Fin 2 × Bool)) :
    ∀ k v, lookupMemo (algoMemo [] w).2 k = some v → ∃ n : ℕ, v = (n : ℚ) := by
  intro k v hk; rw [(algoMemo_eq_algoPure_aux w []).2.2 k v (lookupMemo_nil k) hk]
  exact ⟨algoNat k, algoPure_nil_eq_algoNat k⟩

end PureDP

section ConjugacyClosureAndHomogSeq

/-- All cyclic rotations of the cyclic reduction of `w`. -/
@[expose] def cycShifts (w : List (Fin 2 × Bool)) : List (List (Fin 2 × Bool)) :=
  let r := FreeGroup.reduceCyclically w; (List.range r.length).map r.rotate
/-- Every word in `cycShifts w` represents a group element conjugate to `FreeGroup.mk w`. -/
theorem isConj_mk_of_mem_cycShifts {w w' : List (Fin 2 × Bool)} (hw' : w' ∈ cycShifts w) :
    IsConj (FreeGroup.mk w) (FreeGroup.mk w') := by
  simp only [cycShifts, List.mem_map, List.mem_range] at hw'; obtain ⟨i, hi, rfl⟩ := hw'
  let r := FreeGroup.reduceCyclically w; let c := FreeGroup.reduceCyclically.conjugator w
  have hw : FreeGroup.mk w = FreeGroup.mk c * FreeGroup.mk r * (FreeGroup.mk c)⁻¹ := by
    rw [FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.mul_mk,
      FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically]
  refine IsConj.trans (b := FreeGroup.mk r)
    (isConj_iff.mpr ⟨(FreeGroup.mk c)⁻¹, by rw [hw]; group⟩)
    (isConj_iff.mpr ⟨(FreeGroup.mk (r.take i))⁻¹, ?_⟩)
  have hr : FreeGroup.mk r = FreeGroup.mk (r.take i) * FreeGroup.mk (r.drop i) := by
    rw [FreeGroup.mul_mk, List.take_append_drop]
  rw [List.rotate_eq_drop_append_take hi.le, ← FreeGroup.mul_mk]; dsimp only [r] at hr ⊢
  rw [hr]; group
private theorem memoSound_insertMemo {ℓ : GroupSeminorm (FreeGroup (Fin 2))} {D : MemoTable}
    (hD : MemoSound ℓ D) {w : List (Fin 2 × Bool)} {x : ℚ}
    (hx : ℓ (FreeGroup.mk w) ≤ (x : ℝ)) : MemoSound ℓ (insertMemo D w x) := fun k u hku ↦ by
  rcases eq_or_ne k w with rfl | hkw
  · simp only [lookupMemo_insertMemo_self, Option.some.injEq] at hku; subst hku
    cases h : lookupMemo D k with | none => exact hx | some _ =>
      rw [Rat.cast_min, le_min_iff]; exact ⟨hx, hD k _ h⟩
  · rw [lookupMemo_insertMemo_ne _ hkw] at hku; exact hD k u hku
/-- Single step of the fresh-dictionary homogeneity sequence algorithm. -/
def homogMemoStep (eb : MemoTable) (p : FreeGroup (Fin 2) × ℕ) : MemoTable :=
  if p.2 = 0 then eb else insertMemo eb p.1.toWord
    (min ((algoMemo eb (p.1 ^ p.2).toWord).1 / (p.2 : ℚ)) (algoMemo eb p.1.toWord).1)
/-- Definitional unfolding of `homogMemoStep`. -/
theorem homogMemoStep_def (eb : MemoTable) (p : FreeGroup (Fin 2) × ℕ) :
    homogMemoStep eb p = if p.2 = 0 then eb else insertMemo eb p.1.toWord
      (min ((algoMemo eb (p.1 ^ p.2).toWord).1 / (p.2 : ℚ)) (algoMemo eb p.1.toWord).1) := by
  rfl
/-- Single step of the conjugacy-closed fresh-dictionary homogeneity sequence algorithm. -/
def homogMemoStepConj (eb : MemoTable) (p : FreeGroup (Fin 2) × ℕ) : MemoTable :=
  if p.2 = 0 then eb else let x : ℚ := (algoMemo eb (p.1 ^ p.2).toWord).1 / (p.2 : ℚ)
    (cycShifts p.1.toWord).foldl (fun acc w' ↦ insertMemo acc w' (min x (algoMemo acc w').1)) eb
/-- Definitional unfolding of `homogMemoStepConj`. -/
theorem homogMemoStepConj_def (eb : MemoTable) (p : FreeGroup (Fin 2) × ℕ) :
    homogMemoStepConj eb p = if p.2 = 0 then eb else
      let x : ℚ := (algoMemo eb (p.1 ^ p.2).toWord).1 / (p.2 : ℚ)
      (cycShifts p.1.toWord).foldl
        (fun acc w' ↦ insertMemo acc w' (min x (algoMemo acc w').1)) eb := by rfl
/-- Single step of the persistent-memoization homogeneity sequence algorithm. -/
def pairAlgoStep (D : MemoTable) (p : FreeGroup (Fin 2) × ℕ) : MemoTable :=
  if p.2 = 0 then D else
    let res := algoMemo D (p.1 ^ p.2).toWord; insertMemo res.2 p.1.toWord (res.1 / (p.2 : ℚ))
/-- Definitional unfolding of `pairAlgoStep`. -/
theorem pairAlgoStep_def (D : MemoTable) (p : FreeGroup (Fin 2) × ℕ) :
    pairAlgoStep D p = if p.2 = 0 then D else
      let res := algoMemo D (p.1 ^ p.2).toWord; insertMemo res.2 p.1.toWord (res.1 / (p.2 : ℚ)) :=
  by rfl
/-- Single step of the conjugacy-closed persistent-memoization homogeneity sequence algorithm. -/
def pairAlgoStepConj (D : MemoTable) (p : FreeGroup (Fin 2) × ℕ) : MemoTable :=
  if p.2 = 0 then D else let res := algoMemo D (p.1 ^ p.2).toWord
    (cycShifts p.1.toWord).foldl (fun acc w' ↦ insertMemo acc w' (res.1 / (p.2 : ℚ))) res.2
/-- Definitional unfolding of `pairAlgoStepConj`. -/
theorem pairAlgoStepConj_def (D : MemoTable) (p : FreeGroup (Fin 2) × ℕ) :
    pairAlgoStepConj D p = if p.2 = 0 then D else let res := algoMemo D (p.1 ^ p.2).toWord
      (cycShifts p.1.toWord).foldl (fun acc w' ↦ insertMemo acc w' (res.1 / (p.2 : ℚ))) res.2 :=
  by rfl
/-- Upper bound obtained by the fresh-dictionary homogeneity sequence algorithm. -/
def homogSeqBound (seq : List (FreeGroup (Fin 2) × ℕ)) (g : FreeGroup (Fin 2)) : ℚ :=
  (algoMemo (seq.foldl homogMemoStep []) g.toWord).1
/-- Definitional unfolding of `homogSeqBound`. -/
theorem homogSeqBound_def (seq : List (FreeGroup (Fin 2) × ℕ)) (g : FreeGroup (Fin 2)) :
    homogSeqBound seq g = (algoMemo (seq.foldl homogMemoStep []) g.toWord).1 := by rfl
/-- Upper bound obtained by the conjugacy-closed fresh-dictionary homogeneity sequence
algorithm. -/
def homogSeqBoundConj (seq : List (FreeGroup (Fin 2) × ℕ)) (g : FreeGroup (Fin 2)) : ℚ :=
  (algoMemo (seq.foldl homogMemoStepConj []) g.toWord).1
/-- Definitional unfolding of `homogSeqBoundConj`. -/
theorem homogSeqBoundConj_def (seq : List (FreeGroup (Fin 2) × ℕ)) (g : FreeGroup (Fin 2)) :
    homogSeqBoundConj seq g = (algoMemo (seq.foldl homogMemoStepConj []) g.toWord).1 := by rfl
/-- Upper bound obtained by the persistent-memoization homogeneity sequence algorithm. -/
def pairAlgoBound (seq : List (FreeGroup (Fin 2) × ℕ)) (g : FreeGroup (Fin 2)) : ℚ :=
  (algoMemo (seq.foldl pairAlgoStep []) g.toWord).1
/-- Definitional unfolding of `pairAlgoBound`. -/
theorem pairAlgoBound_def (seq : List (FreeGroup (Fin 2) × ℕ)) (g : FreeGroup (Fin 2)) :
    pairAlgoBound seq g = (algoMemo (seq.foldl pairAlgoStep []) g.toWord).1 := by rfl
/-- Upper bound obtained by the conjugacy-closed persistent-memoization homogeneity sequence
algorithm. -/
def pairAlgoBoundConj (seq : List (FreeGroup (Fin 2) × ℕ)) (g : FreeGroup (Fin 2)) : ℚ :=
  (algoMemo (seq.foldl pairAlgoStepConj []) g.toWord).1
/-- Definitional unfolding of `pairAlgoBoundConj`. -/
theorem pairAlgoBoundConj_def (seq : List (FreeGroup (Fin 2) × ℕ)) (g : FreeGroup (Fin 2)) :
    pairAlgoBoundConj seq g = (algoMemo (seq.foldl pairAlgoStepConj []) g.toWord).1 := by rfl
private theorem step_homog_bound {ℓ : GroupSeminorm (FreeGroup (Fin 2))} (hnorm : IsNormalized ℓ)
    (hconj : ℓ.IsConjInvariant) {D : MemoTable} (hD : MemoSound ℓ D) {g : FreeGroup (Fin 2)}
    {n : ℕ} (hg : ℓ g ≤ ℓ (g ^ n) / (n : ℝ)) :
    ℓ g ≤ (((algoMemo D (g ^ n).toWord).1 / (n : ℚ) : ℚ) : ℝ) := by
  have hpow := (algoMemo_sound hnorm hconj (g ^ n).toWord D hD).1
  rw [FreeGroup.mk_toWord] at hpow; rw [Rat.cast_div, Rat.cast_natCast]
  exact le_trans hg (div_le_div_of_nonneg_right hpow (Nat.cast_nonneg n))
private theorem le_of_mem_cycShifts {ℓ : GroupSeminorm (FreeGroup (Fin 2))}
    (hconj : ℓ.IsConjInvariant) {g : FreeGroup (Fin 2)} {w' : List (Fin 2 × Bool)}
    (hw' : w' ∈ cycShifts g.toWord) {r : ℝ} (hg : ℓ g ≤ r) : ℓ (FreeGroup.mk w') ≤ r := by
  obtain ⟨c, hc⟩ := isConj_iff.mp (isConj_mk_of_mem_cycShifts hw')
  rw [← hc, hconj.map_conj, FreeGroup.mk_toWord]; exact hg
private theorem bound_sound_of_foldl {ℓ : GroupSeminorm (FreeGroup (Fin 2))}
    (hnorm : IsNormalized ℓ) (hconj : ℓ.IsConjInvariant)
    (step : MemoTable → FreeGroup (Fin 2) × ℕ → MemoTable) (h0 : ∀ D p, p.2 = 0 → step D p = D)
    (hpos : ∀ D p, MemoSound ℓ D → 0 < p.2 → ℓ p.1 ≤ ℓ (p.1 ^ p.2) / (p.2 : ℝ) →
      MemoSound ℓ (step D p)) {seq : List (FreeGroup (Fin 2) × ℕ)}
    (hseq : ∀ p ∈ seq, 0 < p.2 → ℓ p.1 ≤ ℓ (p.1 ^ p.2) / (p.2 : ℝ)) (g : FreeGroup (Fin 2)) :
    ℓ g ≤ ((algoMemo (seq.foldl step []) g.toWord).1 : ℝ) := by
  simpa [FreeGroup.mk_toWord] using (algoMemo_sound hnorm hconj g.toWord _
    (foldl_inv (P := MemoSound ℓ) (by simp) fun p hp D hD ↦ by
      by_cases hp0 : p.2 = 0
      · rwa [h0 D p hp0]
      · exact hpos D p hD (Nat.pos_of_ne_zero hp0) (hseq p hp (Nat.pos_of_ne_zero hp0)))).1
/-- Soundness of `homogSeqBound`. -/
theorem homogSeqBound_sound {ℓ : GroupSeminorm (FreeGroup (Fin 2))} (hnorm : IsNormalized ℓ)
    (hconj : ℓ.IsConjInvariant) {seq : List (FreeGroup (Fin 2) × ℕ)}
    (hseq : ∀ p ∈ seq, 0 < p.2 → ℓ p.1 ≤ ℓ (p.1 ^ p.2) / (p.2 : ℝ)) (g : FreeGroup (Fin 2)) :
    ℓ g ≤ (homogSeqBound seq g : ℝ) :=
  bound_sound_of_foldl hnorm hconj homogMemoStep (fun _ _ hp ↦ by simp [homogMemoStep, hp])
    (fun D p hD hn hp ↦ by
      simp only [homogMemoStep, hn.ne', ite_false]; refine memoSound_insertMemo hD ?_
      rw [Rat.cast_min, le_min_iff]
      exact ⟨by simpa [FreeGroup.mk_toWord] using step_homog_bound hnorm hconj hD hp,
        (algoMemo_sound hnorm hconj p.1.toWord D hD).1⟩) hseq g
/-- Soundness of `homogSeqBoundConj`. -/
theorem homogSeqBoundConj_sound {ℓ : GroupSeminorm (FreeGroup (Fin 2))} (hnorm : IsNormalized ℓ)
    (hconj : ℓ.IsConjInvariant) {seq : List (FreeGroup (Fin 2) × ℕ)}
    (hseq : ∀ p ∈ seq, 0 < p.2 → ℓ p.1 ≤ ℓ (p.1 ^ p.2) / (p.2 : ℝ)) (g : FreeGroup (Fin 2)) :
    ℓ g ≤ (homogSeqBoundConj seq g : ℝ) :=
  bound_sound_of_foldl hnorm hconj homogMemoStepConj
    (fun _ _ hp ↦ by simp [homogMemoStepConj, hp]) (fun D p hD hn hp ↦ by
      simp only [homogMemoStepConj, hn.ne', ite_false]
      have hx := step_homog_bound hnorm hconj hD hp
      refine foldl_inv (P := MemoSound ℓ) hD fun w' hw' acc hacc ↦ memoSound_insertMemo hacc ?_
      rw [Rat.cast_min, le_min_iff]
      exact ⟨le_of_mem_cycShifts hconj hw' hx, (algoMemo_sound hnorm hconj w' acc hacc).1⟩) hseq g
/-- Soundness of `pairAlgoBound`. -/
theorem pairAlgoBound_sound {ℓ : GroupSeminorm (FreeGroup (Fin 2))} (hnorm : IsNormalized ℓ)
    (hconj : ℓ.IsConjInvariant) {seq : List (FreeGroup (Fin 2) × ℕ)}
    (hseq : ∀ p ∈ seq, 0 < p.2 → ℓ p.1 ≤ ℓ (p.1 ^ p.2) / (p.2 : ℝ)) (g : FreeGroup (Fin 2)) :
    ℓ g ≤ (pairAlgoBound seq g : ℝ) :=
  bound_sound_of_foldl hnorm hconj pairAlgoStep (fun _ _ hp ↦ by simp [pairAlgoStep, hp])
    (fun D p hD hn hp ↦ by
      simp only [pairAlgoStep, hn.ne', ite_false]
      exact memoSound_insertMemo (algoMemo_sound hnorm hconj (p.1 ^ p.2).toWord D hD).2
        (by simpa [FreeGroup.mk_toWord] using step_homog_bound hnorm hconj hD hp)) hseq g
/-- Soundness of `pairAlgoBoundConj`. -/
theorem pairAlgoBoundConj_sound {ℓ : GroupSeminorm (FreeGroup (Fin 2))} (hnorm : IsNormalized ℓ)
    (hconj : ℓ.IsConjInvariant) {seq : List (FreeGroup (Fin 2) × ℕ)}
    (hseq : ∀ p ∈ seq, 0 < p.2 → ℓ p.1 ≤ ℓ (p.1 ^ p.2) / (p.2 : ℝ)) (g : FreeGroup (Fin 2)) :
    ℓ g ≤ (pairAlgoBoundConj seq g : ℝ) :=
  bound_sound_of_foldl hnorm hconj pairAlgoStepConj (fun _ _ hp ↦ by simp [pairAlgoStepConj, hp])
    (fun D p hD hn hp ↦ by
      simp only [pairAlgoStepConj, hn.ne', ite_false]
      have hx := step_homog_bound hnorm hconj hD hp
      exact foldl_inv (P := MemoSound ℓ) (algoMemo_sound hnorm hconj (p.1 ^ p.2).toWord D hD).2
        fun w' hw' _ hacc ↦ memoSound_insertMemo hacc (le_of_mem_cycShifts hconj hw' hx)) hseq g

end ConjugacyClosureAndHomogSeq

section MemoMonotonicityAndSeparation

private def BoundLe (eb D : MemoTable) : Prop :=
  (∀ k, 1 < k.length → (lookupMemo eb k).isSome → (lookupMemo D k).isSome) ∧
  (∀ k v, 1 < k.length → lookupMemo D k = some v →
    match lookupMemo eb k with | some u => u ≤ v | none => algoPure (lookupMemo eb) k ≤ v)
private theorem algoPure_le_of_boundLe {eb D : MemoTable} (h : BoundLe eb D)
    (w : List (Fin 2 × Bool)) : algoPure (lookupMemo eb) w ≤ algoPure (lookupMemo D) w := by
  refine algoPure_le_of_oracleLe w fun u _ hu1 ↦ ?_
  cases h2 : lookupMemo D u with
  | some v => cases h1 : lookupMemo eb u <;> simpa [h1] using h.2 u v hu1 h2
  | none => cases h1 : lookupMemo eb u with
    | none => trivial | some _ => have hs := h.1 u hu1 (by simp [h1]); simp [h2] at hs
private theorem boundLe_algoMemo_snd {eb D : MemoTable} (h : BoundLe eb D)
    (w : List (Fin 2 × Bool)) : BoundLe eb (algoMemo D w).2 := by
  have hext := (algoMemo_eq_algoPure_aux w D).2
  refine ⟨fun k hk1 hsome ↦ ?_, fun k v hk1 hk2 ↦ ?_⟩
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h.1 k hk1 hsome); simp [hext.1 k v hv]
  · cases hD : lookupMemo D k with
    | some v' => rw [hext.1 k v' hD] at hk2; exact (Option.some.inj hk2) ▸ h.2 k v' hk1 hD
    | none =>
      have heb : lookupMemo eb k = none := by
        by_contra hne; obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hne
        have hs := h.1 k hk1 (by simp [hu]); simp [hD] at hs
      simpa [heb, hext.2 k v hD hk2] using algoPure_le_of_boundLe h k
private theorem boundLe_insert_single {eb D : MemoTable} (h : BoundLe eb D)
    (w : List (Fin 2 × Bool)) {x₁ x₂ : ℚ} (hx : x₁ ≤ x₂) :
    BoundLe (insertMemo eb w (min x₁ (algoMemo eb w).1)) (insertMemo D w x₂) := by
  have hx_pure : min x₁ (algoMemo eb w).1 ≤ algoPure (lookupMemo eb) w := by
    rw [algoMemo_fst_eq_algoPure]; exact min_le_right _ _
  have hins : ∀ s, algoPure (lookupMemo (insertMemo eb w (min x₁ (algoMemo eb w).1))) s ≤
      algoPure (lookupMemo eb) s := fun s ↦ algoPure_le_of_oracleLe s fun u _ _ ↦ by
    rcases eq_or_ne u w with rfl | huw
    · rw [lookupMemo_insertMemo_self]
      cases h0 : lookupMemo eb u <;> [simpa [h0] using hx_pure; exact min_le_right _ _]
    · rw [lookupMemo_insertMemo_ne eb huw _]; cases lookupMemo eb u <;> simp
  refine ⟨fun k hk1 hsome ↦ ?_, fun k v hk1 hDv ↦ ?_⟩
  · rcases eq_or_ne k w with rfl | hkw
    · simp [lookupMemo_insertMemo_self]
    · simp only [lookupMemo_insertMemo_ne _ hkw] at hsome ⊢; exact h.1 k hk1 hsome
  · rcases eq_or_ne k w with rfl | hkw
    · simp only [lookupMemo_insertMemo_self] at hDv ⊢
      have hmx : min x₁ (algoMemo eb k).1 ≤ x₂ := le_trans (min_le_left _ _) hx
      cases hD : lookupMemo D k <;> simp only [hD, Option.some.injEq] at hDv <;> subst hDv
      · cases lookupMemo eb k <;> [exact hmx; exact le_trans (min_le_left _ _) hmx]
      · have hent := h.2 k _ hk1 hD; cases heb : lookupMemo eb k <;> simp only [le_min_iff]
        · exact ⟨hmx, le_trans hx_pure (by simpa [heb] using hent)⟩
        · exact ⟨le_trans (min_le_left _ _) hmx,
            le_trans (min_le_right _ _) (by simpa [heb] using hent)⟩
    · rw [lookupMemo_insertMemo_ne _ hkw] at hDv ⊢; have hent := h.2 k v hk1 hDv
      cases heb : lookupMemo eb k with
      | some _ => simpa [heb] using hent
      | none => simpa [heb] using le_trans (hins k) (by simpa [heb] using hent)
private theorem boundLe_div_pow_le {eb D : MemoTable} (h : BoundLe eb D)
    (p : FreeGroup (Fin 2) × ℕ) : (algoMemo eb (p.1 ^ p.2).toWord).1 / (p.2 : ℚ) ≤
      (algoMemo D (p.1 ^ p.2).toWord).1 / (p.2 : ℚ) := by
  rw [algoMemo_fst_eq_algoPure, algoMemo_fst_eq_algoPure]
  exact div_le_div_of_nonneg_right (algoPure_le_of_boundLe h _) (Nat.cast_nonneg _)
/-- Fresh-dictionary homogeneity sequences always produce bounds at least as sharp as the
persistent-memoization algorithm. -/
theorem homogSeqBound_le_pairAlgoBound (seq : List (FreeGroup (Fin 2) × ℕ))
    (g : FreeGroup (Fin 2)) : homogSeqBound seq g ≤ pairAlgoBound seq g := by
  have hB : BoundLe (seq.foldl homogMemoStep []) (seq.foldl pairAlgoStep []) :=
    foldl_rel ⟨fun _ _ h ↦ by simp at h, fun _ _ _ h ↦ by simp at h⟩ fun p _ eb D h ↦ by
      by_cases hp0 : p.2 = 0
      · simpa [homogMemoStep, pairAlgoStep, hp0] using h
      · simp only [homogMemoStep, pairAlgoStep, hp0, ite_false]
        exact boundLe_insert_single (boundLe_algoMemo_snd h _) p.1.toWord (boundLe_div_pow_le h p)
  simpa [homogSeqBound, pairAlgoBound, algoMemo_fst_eq_algoPure] using algoPure_le_of_boundLe hB _
/-- Conjugacy-closed fresh-dictionary homogeneity sequences always produce bounds at least as
sharp as the conjugacy-closed persistent-memoization algorithm. -/
theorem homogSeqBoundConj_le_pairAlgoBoundConj (seq : List (FreeGroup (Fin 2) × ℕ))
    (g : FreeGroup (Fin 2)) : homogSeqBoundConj seq g ≤ pairAlgoBoundConj seq g := by
  have hB : BoundLe (seq.foldl homogMemoStepConj []) (seq.foldl pairAlgoStepConj []) :=
    foldl_rel ⟨fun _ _ h ↦ by simp at h, fun _ _ _ h ↦ by simp at h⟩ fun p _ eb D h ↦ by
      by_cases hp0 : p.2 = 0
      · simpa [homogMemoStepConj, pairAlgoStepConj, hp0] using h
      · simp only [homogMemoStepConj, pairAlgoStepConj, hp0, ite_false]
        exact foldl_rel (R := BoundLe) (boundLe_algoMemo_snd h _) fun w' _ _ _ h' ↦
          boundLe_insert_single h' w' (boundLe_div_pow_le h p)
  simpa [homogSeqBoundConj, pairAlgoBoundConj, algoMemo_fst_eq_algoPure] using
    algoPure_le_of_boundLe hB g.toWord

end MemoMonotonicityAndSeparation

section UnclosedDictionary

/-- Reduced word of `commAB ^ n`: concatenation of `n` copies of `commAB.toWord`. -/
theorem toWord_commAB_pow (n : ℕ) :
    (commAB ^ n).toWord = (List.replicate n commAB.toWord).flatten := by
  rw [FreeGroup.toWord_pow]
  have hcyc : FreeGroup.IsCyclicallyReduced commAB.toWord := by
    rw [toWord_commAB, FreeGroup.isCyclicallyReduced_iff]
    refine ⟨by rw [FreeGroup.isReduced_iff_reduce_eq]; decide, fun a ha b hb ↦ ?_⟩
    simp only [List.getLast?_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at ha hb
    subst ha hb; decide
  exact (hcyc.flatten_replicate n).isReduced.reduce_eq
/-- No power of `commAB` contains two consecutive `(0, true)` letters as a contiguous infix. -/
theorem not_infix_aa_commAB_pow (n : ℕ) : ¬ [(0, true), (0, true)] <:+: (commAB ^ n).toWord := by
  rw [toWord_commAB_pow, toWord_commAB]; induction n with | zero => simp | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append]; intro h
    repeat (rcases List.infix_cons_iff.mp h with hpre | h; · simp at hpre)
    exact ih h
/-- For every `k ≥ 1`, `genA * commAB ^ k` contains two consecutive `(0, true)` letters. -/
theorem infix_aa_gamma {k : ℕ} (hk : 1 ≤ k) :
    [(0, true), (0, true)] <:+: (genA * commAB ^ k).toWord := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hpow : (commAB ^ (m + 1)).toWord = (0, true) :: (1, true) :: (0, false) :: (1, false) ::
      (List.replicate m commAB.toWord).flatten := by
    rw [toWord_commAB_pow, List.replicate_succ, List.flatten_cons, toWord_commAB]; rfl
  have hmul : (genA * commAB ^ (m + 1)).toWord = (0, true) :: (commAB ^ (m + 1)).toWord := by
    rw [genA_def, show FreeGroup.of (0 : Fin 2) = FreeGroup.mk [(0, true)] from rfl,
      FreeGroup.toWord_mk_mul_eq, hpow]; simp
  rw [hmul, hpow]; exact ⟨[], _, rfl⟩
private theorem algoPure_eq_nil_of_not_infix {D : MemoTable} {w : List (Fin 2 × Bool)}
    (hD : ∀ k v, lookupMemo D k = some v → ¬ k <:+: w) :
    ∀ u, u <:+: w → algoPure (lookupMemo D) u = algoPure (lookupMemo []) u := by
  refine len_ind (P := fun u ↦ u <:+: w → algoPure (lookupMemo D) u = algoPure (lookupMemo []) u)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) fun a b rest ih huw ↦ ?_
  have hDu : lookupMemo D (a :: b :: rest) = none := by
    cases h : lookupMemo D (a :: b :: rest) with
    | none => rfl | some v => exact absurd huw (hD _ v h)
  rw [algoPure_none _ a b rest hDu, algoPure_none _ a b rest (lookupMemo_nil _)]
  have ht_inf : b :: rest <:+: w := (List.tail_suffix (a :: b :: rest)).isInfix.trans huw
  rw [ih _ (Nat.lt_succ_self _) ht_inf]
  exact foldl_rel (R := Eq) rfl fun p hp _ _ hxy ↦ by
    subst hxy; have hl := splitAtLetter_length hp; have hd := splitAtLetter_decomp hp
    rw [ih p.1 (Nat.lt_succ_of_lt hl.1) (List.IsInfix.trans ⟨[], (a.1, !a.2) :: p.2, by simp [hd]⟩
      ht_inf), ih p.2 (Nat.lt_succ_of_lt hl.2) (List.IsInfix.trans ⟨p.1 ++ [(a.1, !a.2)], [],
      by simp [hd]⟩ ht_inf)]
/-- Whenever no elementary bound key in `B` occurs as a contiguous infix of `g.toWord`,
`algoBound` without conjugacy closure agrees with `algoConjBound`. -/
theorem algoBound_eq_conjBound_of_not_infix {B : List (FreeGroup (Fin 2) × ℚ)}
    {g : FreeGroup (Fin 2)} (hB : ∀ p ∈ B, ¬ p.1.toWord <:+: g.toWord) :
    algoBound B g = algoConjBound g := by
  simp only [algoBound, algoConjBound, algoMemo_fst_eq_algoPure]
  refine algoPure_eq_nil_of_not_infix (fun k v hk ↦ ?_) g.toWord List.infix_rfl
  obtain ⟨q, hqB, hqp⟩ := List.mem_map.mp (lookupMemo_mem hk)
  rw [← (Prod.mk.inj hqp).1]; exact hB q hqB
/-- Elementary bounds whose reduced words contain adjacent `(0, true)` letters are never matched
when bounding `commAB ^ n` without conjugacy closure. -/
theorem algoBound_gamma_commAB_pow (B : List (FreeGroup (Fin 2) × ℚ))
    (hB : ∀ p ∈ B, [(0, true), (0, true)] <:+: p.1.toWord) (n : ℕ) :
    algoBound B (commAB ^ n) = algoConjBound (commAB ^ n) :=
  algoBound_eq_conjBound_of_not_infix fun p hp hinf ↦
    not_infix_aa_commAB_pow n ((hB p hp).trans hinf)
/-- Exact evaluation `algoConjBound commAB = 2`. -/
theorem algoConjBound_commAB : algoConjBound commAB = 2 := by
  rw [algoConjBound_def, algoBound_def, List.map_nil, toWord_commAB]
  exact_mod_cast algoMemo_nil_fst_eq _ 2
    (by simp [algoNat_nil, algoNat_singleton, algoNat_cons_cons, splitAtLetter])
/-- Without conjugacy closure, adding any list of elementary bounds on words containing adjacent
`(0, true)` letters leaves the upper bound on `commAB` at `2`. -/
theorem algoBound_gamma_commAB (B : List (FreeGroup (Fin 2) × ℚ))
    (hB : ∀ p ∈ B, [(0, true), (0, true)] <:+: p.1.toWord) : algoBound B commAB = 2 := by
  simpa [pow_one, algoConjBound_commAB] using algoBound_gamma_commAB_pow B hB 1

end UnclosedDictionary

section SeparationWitness

/-- Concrete homogeneity sequence witnessing strict separation between fresh-dictionary and
persistent-memoization bounds. -/
def memoGapSeq : List (FreeGroup (Fin 2) × ℕ) := [(genA ^ 2 * commAB, 1), (commAB, 3)]
/-- Definitional unfolding of `memoGapSeq`. -/
theorem memoGapSeq_def : memoGapSeq = [(genA ^ 2 * commAB, 1), (commAB, 3)] := by rfl
/-- Witness group element `genA * commAB` on which `memoGapSeq` yields `7 / 3 < 3`. -/
def memoGapWord : FreeGroup (Fin 2) := genA * commAB
/-- Definitional unfolding of `memoGapWord`. -/
theorem memoGapWord_def : memoGapWord = genA * commAB := by rfl
private theorem toWord_memoGap_p1 : (genA ^ 2 * commAB).toWord =
    [(0, true), (0, true), (0, true), (1, true), (0, false), (1, false)] := by
  rw [FreeGroup.toWord_mul, FreeGroup.toWord_pow, toWord_genA, toWord_commAB]; decide
private theorem toWord_memoGapWord :
    memoGapWord.toWord = [(0, true), (0, true), (1, true), (0, false), (1, false)] := by
  rw [memoGapWord, FreeGroup.toWord_mul, toWord_genA, toWord_commAB]; decide
private theorem lookupMemo_foldl_ne {f : MemoTable → List (Fin 2 × Bool) → ℚ}
    {ws : List (List (Fin 2 × Bool))} (k : List (Fin 2 × Bool)) (hne : ∀ w' ∈ ws, k ≠ w')
    (D : MemoTable) :
    lookupMemo (ws.foldl (fun acc w' ↦ insertMemo acc w' (f acc w')) D) k = lookupMemo D k :=
  foldl_inv (P := fun T ↦ lookupMemo T k = lookupMemo D k) rfl fun w' hw' _ hT ↦ by
    rw [lookupMemo_insertMemo_ne _ (hne w' hw'), hT]
private theorem lookupMemo_foldl_len {f : MemoTable → List (Fin 2 × Bool) → ℚ}
    {ws : List (List (Fin 2 × Bool))} {m : ℕ} (hws : ∀ w' ∈ ws, w'.length = m)
    {k : List (Fin 2 × Bool)} (hk : k.length ≠ m) (D : MemoTable) :
    lookupMemo (ws.foldl (fun acc w' ↦ insertMemo acc w' (f acc w')) D) k = lookupMemo D k :=
  lookupMemo_foldl_ne k (fun w' hw' heq ↦ hk (heq ▸ hws w' hw')) D
private theorem algoPure_memoGapWord_of_table {D : MemoTable}
    (h5 : lookupMemo D memoGapWord.toWord = none) (h4 : lookupMemo D commAB.toWord = some (4 / 3))
    (h2 : lookupMemo D [(0, true), (1, true)] = none) :
    algoPure (lookupMemo D) memoGapWord.toWord = 7 / 3 := by
  rw [toWord_memoGapWord] at h5 ⊢; rw [algoPure_none _ (0, true) (0, true) _ h5]
  rw [show splitAtLetter ((0 : Fin 2), !true) [(0, true), (1, true), (0, false), (1, false)] =
    [([(0, true), (1, true)], [(1, false)])] by decide, List.foldl_cons, List.foldl_nil]
  have h1 (x : Fin 2 × Bool) : algoPure (lookupMemo D) [x] = 1 := rfl
  have h2' : algoPure (lookupMemo D) [(0, true), (1, true)] = 2 := by
    rw [algoPure_none _ (0, true) (1, true) [] h2,
      show splitAtLetter ((0 : Fin 2), !true) [(1, true)] = [] by decide,
      List.foldl_nil, h1]; norm_num
  rw [toWord_commAB] at h4
  rw [algoPure_some (lookupMemo D) (0, true) (1, true) [(0, false), (1, false)] h4, h2', h1]
  norm_num
private theorem cycShifts_of_ne {a b : Fin 2 × Bool} {mid : List (Fin 2 × Bool)}
    (hne : a ≠ (b.1, !b.2)) : cycShifts (a :: (mid ++ [b])) =
      let r := a :: (mid ++ [b]); (List.range r.length).map r.rotate := by
  simp only [cycShifts, FreeGroup.reduceCyclically.cons_append]; split_ifs with heq
  · exact absurd (show a = (b.1, !b.2) from Prod.ext heq.1.symm heq.2.symm) hne
  · rfl
private theorem cycShifts_memoGap_p1 : ∀ w' ∈ cycShifts (genA ^ 2 * commAB).toWord,
    w'.length = 6 ∧ [(0, true), (0, true)] <:+: w' := by
  rw [toWord_memoGap_p1, show ([(0, true), (0, true), (0, true), (1, true), (0, false),
      (1, false)] : List (Fin 2 × Bool)) = (0, true) :: ([(0, true), (0, true), (1, true),
      (0, false)] ++ [(1, false)]) from rfl, cycShifts_of_ne (by decide)]; decide
private theorem cycShifts_commAB_eq : cycShifts commAB.toWord =
    [[(0, true), (1, true), (0, false), (1, false)], [(1, true), (0, false), (1, false), (0, true)],
      [(0, false), (1, false), (0, true), (1, true)],
      [(1, false), (0, true), (1, true), (0, false)]] := by
  rw [toWord_commAB, show ([(0, true), (1, true), (0, false), (1, false)] : List (Fin 2 × Bool)) =
    (0, true) :: ([(1, true), (0, false)] ++ [(1, false)]) from rfl, cycShifts_of_ne (by decide)]
  decide
private theorem cycShifts_commAB_len : ∀ w' ∈ cycShifts commAB.toWord, w'.length = 4 := by
  rw [cycShifts_commAB_eq]; decide
private theorem lookupMemo_r1_memoGapWord :
    lookupMemo (algoMemo [] (genA ^ 2 * commAB).toWord).2 memoGapWord.toWord = some 3 := by
  rw [toWord_memoGap_p1, algoMemo_cons_cons_none _ (0, true) (0, true) _ (lookupMemo_nil _)]
  dsimp only; rw [lookupMemo_cons_ne _ (by rw [toWord_memoGapWord]; decide),
    show ((0, true) :: [(0, true), (1, true), (0, false), (1, false)]) = memoGapWord.toWord from
      toWord_memoGapWord.symm]
  refine foldl_inv (P := fun acc : ℚ × MemoTable ↦ lookupMemo acc.2 memoGapWord.toWord = some 3) ?_
    fun p _ acc hk ↦ (algoMemo_eq_algoPure_aux p.2 _).2.1 _ _
      ((algoMemo_eq_algoPure_aux p.1 acc.2).2.1 _ _ hk)
  have hval : (algoMemo [] memoGapWord.toWord).1 = 3 := by
    rw [toWord_memoGapWord]; exact_mod_cast algoMemo_nil_fst_eq _ 3
      (by simp [algoNat_nil, algoNat_singleton, algoNat_cons_cons, splitAtLetter])
  rw [← hval, toWord_memoGapWord,
    algoMemo_cons_cons_none _ (0, true) (0, true) _ (lookupMemo_nil _)]
  dsimp only; rw [lookupMemo_cons_self]
private theorem algoMemo_commAB_of_not_aa {D : MemoTable}
    (hD : ∀ k v, lookupMemo D k = some v → [(0, true), (0, true)] <:+: k) :
    (algoMemo D (commAB ^ 3).toWord).1 = 4 ∧ (algoMemo D commAB.toWord).1 = 2 := by
  have hc0 : algoNat [(0, true), (1, true), (0, false), (1, false), (0, true), (1, true)] = 2 :=
    by simp [algoNat_nil, algoNat_singleton, algoNat_cons_cons, splitAtLetter]
  have hc1 : algoNat [(1, true), (0, false), (1, false), (0, true), (1, true), (0, false)] = 2 :=
    by simp [algoNat_nil, algoNat_singleton, algoNat_cons_cons, splitAtLetter]
  have hc2 : algoNat [(0, false), (1, false), (0, true), (1, true), (0, false), (1, false)] = 2 :=
    by simp [algoNat_nil, algoNat_singleton, algoNat_cons_cons, splitAtLetter]
  have hcube : (algoMemo [] (commAB ^ 3).toWord).1 = 4 := by
    rw [toWord_commAB_pow, toWord_commAB]; exact_mod_cast algoMemo_nil_fst_eq _ 4
      (by simp [algoNat_nil, algoNat_singleton, algoNat_cons_cons, splitAtLetter, hc0, hc1, hc2])
  have hnot (u : List (Fin 2 × Bool)) (hu : ¬ [(0, true), (0, true)] <:+: u) :
      ∀ k v, lookupMemo D k = some v → ¬ k <:+: u := fun k v hk hinf ↦ hu ((hD k v hk).trans hinf)
  exact ⟨by rw [algoMemo_fst_eq_algoPure, algoPure_eq_nil_of_not_infix
      (hnot _ (not_infix_aa_commAB_pow 3)) _ List.infix_rfl, ← algoMemo_fst_eq_algoPure, hcube],
    by rw [algoMemo_fst_eq_algoPure, algoPure_eq_nil_of_not_infix
      (hnot _ (by simpa using not_infix_aa_commAB_pow 1)) _ List.infix_rfl,
      ← algoMemo_fst_eq_algoPure]; exact algoConjBound_commAB⟩
private theorem algoMemo_memoGap_of_lookup {D : MemoTable}
    (h : lookupMemo D memoGapWord.toWord = some 3) : (algoMemo D memoGapWord.toWord).1 = 3 := by
  rw [toWord_memoGapWord] at h ⊢
  exact congrArg Prod.fst (algoMemo_cons_cons_some _ (0, true) (0, true) _ h)
/-- Evaluation of `homogSeqBound` on the separation witness, yielding `7 / 3`. -/
theorem homogSeqBound_memoGapSeq : homogSeqBound memoGapSeq memoGapWord = 7 / 3 := by
  rw [homogSeqBound, memoGapSeq, List.foldl_cons, List.foldl_cons, List.foldl_nil]
  have hp1 : (algoMemo [] (genA ^ 2 * commAB).toWord).1 = 4 := by
    rw [toWord_memoGap_p1]; exact_mod_cast algoMemo_nil_fst_eq _ 4
      (by simp [algoNat_nil, algoNat_singleton, algoNat_cons_cons, splitAtLetter])
  have hs1 : homogMemoStep [] (genA ^ 2 * commAB, 1) = [((genA ^ 2 * commAB).toWord, 4)] := by
    simp [homogMemoStep, hp1, insertMemo]
  have hD0 : ∀ k v, lookupMemo (homogMemoStep [] (genA ^ 2 * commAB, 1)) k = some v →
      [(0, true), (0, true)] <:+: k := fun k v hk ↦ by
    rw [hs1] at hk; simp only [lookupMemo] at hk; split_ifs at hk with hkeq
    rw [hkeq, toWord_memoGap_p1]; exact ⟨[], _, rfl⟩
  obtain ⟨hc3, hc1⟩ := algoMemo_commAB_of_not_aa hD0; rw [hs1] at hc3 hc1
  have hs2 : homogMemoStep (homogMemoStep [] (genA ^ 2 * commAB, 1)) (commAB, 3) =
      [(commAB.toWord, 4 / 3), ((genA ^ 2 * commAB).toWord, 4)] := by
    rw [hs1, homogMemoStep]; simp only [show (3 : ℕ) ≠ 0 by decide, ite_false, hc3, hc1]
    rw [insertMemo_def, show lookupMemo [((genA ^ 2 * commAB).toWord, 4)] commAB.toWord = none by
      rw [toWord_commAB, toWord_memoGap_p1]; decide]; norm_num
  rw [hs2, algoMemo_fst_eq_algoPure]; refine algoPure_memoGapWord_of_table ?_ (by simp) ?_ <;>
    simp only [lookupMemo, toWord_memoGapWord, toWord_commAB, toWord_memoGap_p1] <;> decide
/-- Evaluation of `pairAlgoBound` on the separation witness, yielding `3`. -/
theorem pairAlgoBound_memoGapSeq : pairAlgoBound memoGapSeq memoGapWord = 3 := by
  rw [pairAlgoBound, memoGapSeq, List.foldl_cons, List.foldl_cons, List.foldl_nil]
  refine algoMemo_memoGap_of_lookup ?_
  have hD1 : lookupMemo (pairAlgoStep [] (genA ^ 2 * commAB, 1)) memoGapWord.toWord = some 3 := by
    simp only [pairAlgoStep, show (1 : ℕ) ≠ 0 by decide, ite_false, pow_one]
    rw [lookupMemo_insertMemo_ne _ (by rw [toWord_memoGapWord, toWord_memoGap_p1]; decide)]
    exact lookupMemo_r1_memoGapWord
  simp only [pairAlgoStep, show (3 : ℕ) ≠ 0 by decide, ite_false]
  rw [lookupMemo_insertMemo_ne _ (by rw [toWord_memoGapWord, toWord_commAB]; decide)]
  exact (algoMemo_eq_algoPure_aux _ _).2.1 _ _ hD1
/-- Strict separation `homogSeqBound < pairAlgoBound` on `memoGapSeq` and `memoGapWord`. -/
theorem homogSeqBound_lt_pairAlgoBound_memoGapSeq :
    homogSeqBound memoGapSeq memoGapWord < pairAlgoBound memoGapSeq memoGapWord := by
  rw [homogSeqBound_memoGapSeq, pairAlgoBound_memoGapSeq]; norm_num
/-- Evaluation of `homogSeqBoundConj` on the separation witness, yielding `7 / 3`. -/
theorem homogSeqBoundConj_memoGapSeq : homogSeqBoundConj memoGapSeq memoGapWord = 7 / 3 := by
  rw [homogSeqBoundConj, memoGapSeq, List.foldl_cons, List.foldl_cons, List.foldl_nil]
  set D₁ := homogMemoStepConj [] (genA ^ 2 * commAB, 1)
  have hD₁_aa : ∀ k v, lookupMemo D₁ k = some v → [(0, true), (0, true)] <:+: k := by
    simpa [D₁, homogMemoStepConj] using foldl_inv
      (P := fun T ↦ ∀ k v, lookupMemo T k = some v → [(0, true), (0, true)] <:+: k)
      (fun _ _ hk ↦ by simp at hk) fun w' hw' T hT k v hk ↦ by
        rcases eq_or_ne k w' with rfl | hkw
        · exact (cycShifts_memoGap_p1 k hw').2
        · rw [lookupMemo_insertMemo_ne _ hkw] at hk; exact hT k v hk
  obtain ⟨hc3, hc1⟩ := algoMemo_commAB_of_not_aa hD₁_aa
  have hD₁_none : lookupMemo D₁ commAB.toWord = none := by
    simp only [D₁, homogMemoStepConj, show (1 : ℕ) ≠ 0 by decide, ite_false]
    rw [lookupMemo_foldl_len (fun w' hw' ↦ (cycShifts_memoGap_p1 w' hw').1)
      (by rw [toWord_commAB]; decide), lookupMemo_nil]
  set D₂ := homogMemoStepConj D₁ (commAB, 3)
  have hD₂_4 : lookupMemo D₂ commAB.toWord = some (4 / 3) := by
    simp only [D₂, homogMemoStepConj, show (3 : ℕ) ≠ 0 by decide, ite_false, hc3]
    rw [cycShifts_commAB_eq, List.foldl_cons, lookupMemo_foldl_ne commAB.toWord
      (by rw [toWord_commAB]; decide), ← toWord_commAB, lookupMemo_insertMemo_self, hD₁_none, hc1]
    norm_num
  have hD₂_none (k : List (Fin 2 × Bool)) (h6 : k.length ≠ 6) (h4 : k.length ≠ 4) :
      lookupMemo D₂ k = none := by
    simp only [D₂, D₁, homogMemoStepConj, show (3 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 0 by decide,
      ite_false]
    rw [lookupMemo_foldl_len cycShifts_commAB_len h4,
      lookupMemo_foldl_len (fun w' hw' ↦ (cycShifts_memoGap_p1 w' hw').1) h6, lookupMemo_nil]
  rw [algoMemo_fst_eq_algoPure]
  exact algoPure_memoGapWord_of_table (hD₂_none _ (by rw [toWord_memoGapWord]; decide)
    (by rw [toWord_memoGapWord]; decide)) hD₂_4 (hD₂_none _ (by decide) (by decide))
/-- Evaluation of `pairAlgoBoundConj` on the separation witness, yielding `3`. -/
theorem pairAlgoBoundConj_memoGapSeq : pairAlgoBoundConj memoGapSeq memoGapWord = 3 := by
  rw [pairAlgoBoundConj, memoGapSeq, List.foldl_cons, List.foldl_cons, List.foldl_nil]
  refine algoMemo_memoGap_of_lookup ?_
  have hlen5 : memoGapWord.toWord.length = 5 := by rw [toWord_memoGapWord]; rfl
  have hD1 : lookupMemo (pairAlgoStepConj [] (genA ^ 2 * commAB, 1)) memoGapWord.toWord =
      some 3 := by
    simp only [pairAlgoStepConj, show (1 : ℕ) ≠ 0 by decide, ite_false, pow_one]
    rw [lookupMemo_foldl_len (fun w' hw' ↦ (cycShifts_memoGap_p1 w' hw').1) (by omega)]
    exact lookupMemo_r1_memoGapWord
  simp only [pairAlgoStepConj, show (3 : ℕ) ≠ 0 by decide, ite_false]
  rw [lookupMemo_foldl_len cycShifts_commAB_len (by omega)]
  exact (algoMemo_eq_algoPure_aux _ _).2.1 _ _ hD1
/-- Strict separation `homogSeqBoundConj < pairAlgoBoundConj` on `memoGapSeq` and
`memoGapWord`. -/
theorem homogSeqBoundConj_lt_pairAlgoBoundConj_memoGapSeq :
    homogSeqBoundConj memoGapSeq memoGapWord < pairAlgoBoundConj memoGapSeq memoGapWord := by
  rw [homogSeqBoundConj_memoGapSeq, pairAlgoBoundConj_memoGapSeq]; norm_num

end SeparationWitness

section WordSplitCertificates

/-- Compact certificate tree witnessing an upper bound derived from `recbound_plus1`,
`recbound_pair`, and bounded table lookups. -/
inductive WordSplitTree where
  | empty : WordSplitTree
  | one : WordSplitTree
  | lookup : WordSplitTree
  | plus1 (child : WordSplitTree) : WordSplitTree
  | pair (k : ℕ) (inner outer : WordSplitTree) : WordSplitTree
  deriving DecidableEq, Repr

/-- Evaluate a `WordSplitTree` on a reduced letter list `w` against a table `sub`, returning
`some q` when the certificate validly bounds `algoPure (lookupMemo sub) w ≤ q`. -/
@[expose] def evalWordSplitTree (sub : MemoTable) :
    List (Fin 2 × Bool) → WordSplitTree → Option ℚ
  | [], .empty => some 0
  | [_], .one => some 1
  | w@(_ :: _ :: _), .lookup => sub.lookup w
  | w@(_ :: b :: rest), .plus1 t =>
    match sub.lookup w with
    | some _ => none
    | none => (evalWordSplitTree sub (b :: rest) t).map (1 + ·)
  | w@(a :: b :: rest), .pair k t₁ t₂ =>
    match sub.lookup w with
    | some _ => none
    | none =>
      match (b :: rest)[k]? with
      | some c =>
        if c == (a.1, !a.2) then
          match evalWordSplitTree sub ((b :: rest).take k) t₁,
                evalWordSplitTree sub (rest.drop k) t₂ with
          | some v₁, some v₂ => some (v₁ + v₂)
          | _, _ => none
        else none
      | none => none
  | _, _ => none

private theorem take_drop_mem_splitAtLetter {target : Fin 2 × Bool} :
    ∀ (t : List (Fin 2 × Bool)) (k : ℕ), t[k]? = some target →
      (t.take k, t.drop (k + 1)) ∈ splitAtLetter target t
  | [], _, h => by simp at h
  | b :: rest, 0, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    simp [splitAtLetter, h]
  | b :: rest, k + 1, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := take_drop_mem_splitAtLetter rest k h
    simp only [splitAtLetter, List.take_succ_cons, List.drop_succ_cons]
    split_ifs
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, ih, rfl⟩)
    · exact List.mem_map.mpr ⟨_, ih, rfl⟩

private theorem algoPure_le_of_table_eq {D sub : MemoTable}
    (hD : ∀ k v, 1 < k.length → lookupMemo D k = some v →
      ∃ q, lookupMemo sub k = some q ∧ v ≤ q)
    (hsub : ∀ k q, 1 < k.length → lookupMemo sub k = some q →
      ∃ v, lookupMemo D k = some v ∧ v ≤ q) :
    ∀ u, algoPure (lookupMemo D) u ≤ algoPure (lookupMemo sub) u := by
  intro u
  refine algoPure_le_of_oracleLe u fun k _ hk1 ↦ ?_
  cases h1 : lookupMemo D k <;> cases h2 : lookupMemo sub k
  · trivial
  · obtain ⟨v, hv, _⟩ := hsub k _ hk1 h2; rw [h1] at hv; cases hv
  · obtain ⟨q, hq, _⟩ := hD k _ hk1 h1; rw [h2] at hq; cases hq
  · obtain ⟨q, hq, hvq⟩ := hD k _ hk1 h1; rw [h2] at hq; cases hq; exact hvq

private theorem evalWordSplitTree_sound_aux (sub : MemoTable) :
    ∀ (t : WordSplitTree) (w : List (Fin 2 × Bool)) (q : ℚ),
      evalWordSplitTree sub w t = some q → algoPure (lookupMemo sub) w ≤ q
  | .empty, [], q, h => by
    simp only [evalWordSplitTree, Option.some.injEq] at h; subst h; rfl
  | .one, [a], q, h => by
    simp only [evalWordSplitTree, Option.some.injEq] at h; subst h; rfl
  | .lookup, a :: b :: rest, q, h => by
    simp only [evalWordSplitTree] at h
    have hl : lookupMemo sub (a :: b :: rest) = some q := by rw [lookupMemo_def]; exact h
    rw [algoPure_some _ a b rest hl]
  | .plus1 t, a :: b :: rest, q, h => by
    simp only [evalWordSplitTree] at h
    cases hlu : sub.lookup (a :: b :: rest) with
    | some _ => simp [hlu] at h
    | none =>
      simp only [hlu, Option.map_eq_some_iff] at h
      obtain ⟨v, hv, rfl⟩ := h
      have hl : lookupMemo sub (a :: b :: rest) = none := by rw [lookupMemo_def]; exact hlu
      rw [algoPure_none _ a b rest hl]
      have hfold : ∀ (l : List (List (Fin 2 × Bool) × List (Fin 2 × Bool))) (acc : ℚ),
          (l.foldl (fun acc p ↦ min acc (algoPure (lookupMemo sub) p.1 +
            algoPure (lookupMemo sub) p.2)) acc) ≤ acc := fun l acc ↦ by
        induction l generalizing acc with
        | nil => exact le_rfl
        | cons x xs ih => exact (ih _).trans (min_le_left _ _)
      exact (hfold _ _).trans
        (add_le_add_right (evalWordSplitTree_sound_aux sub t (b :: rest) v hv) 1)
  | .pair k t₁ t₂, a :: b :: rest, q, h => by
    simp only [evalWordSplitTree] at h
    cases hlu : sub.lookup (a :: b :: rest) with
    | some _ => simp [hlu] at h
    | none =>
      simp only [hlu] at h
      cases hc : (b :: rest)[k]? with
      | none => simp [hc] at h
      | some c =>
        simp only [hc] at h
        split_ifs at h with hceq
        cases hv₁ : evalWordSplitTree sub ((b :: rest).take k) t₁ with
        | none => simp [hv₁] at h
        | some v₁ =>
          cases hv₂ : evalWordSplitTree sub (rest.drop k) t₂ with
          | none => simp [hv₁, hv₂] at h
          | some v₂ =>
            simp only [hv₁, hv₂, Option.some.injEq] at h
            subst h
            have hl : lookupMemo sub (a :: b :: rest) = none := by rw [lookupMemo_def]; exact hlu
            rw [algoPure_none _ a b rest hl]
            have hmem := take_drop_mem_splitAtLetter (b :: rest) k (by
              rw [hc, eq_of_beq hceq])
            have hfold : ∀ (l : List (List (Fin 2 × Bool) × List (Fin 2 × Bool))) (acc : ℚ)
                {p : List (Fin 2 × Bool) × List (Fin 2 × Bool)}, p ∈ l →
                l.foldl (fun acc p ↦ min acc (algoPure (lookupMemo sub) p.1 +
                  algoPure (lookupMemo sub) p.2)) acc ≤
                  algoPure (lookupMemo sub) p.1 + algoPure (lookupMemo sub) p.2 := by
              intro l acc p hp
              induction l generalizing acc with
              | nil => cases hp
              | cons x xs ih =>
                rcases List.mem_cons.mp hp with rfl | hpx
                · clear ih
                  have hdec : ∀ (m : List (List (Fin 2 × Bool) × List (Fin 2 × Bool))) (z : ℚ),
                      m.foldl (fun acc p ↦ min acc (algoPure (lookupMemo sub) p.1 +
                        algoPure (lookupMemo sub) p.2)) z ≤ z := fun m z ↦ by
                    induction m generalizing z with
                    | nil => exact le_rfl
                    | cons y ys ihy => exact (ihy _).trans (min_le_left _ _)
                  exact (hdec xs _).trans (min_le_right _ _)
                · exact ih _ hpx
            have hv₂' := evalWordSplitTree_sound_aux sub t₂ _ v₂ hv₂
            rw [← List.drop_succ_cons (a := b) (l := rest) (i := k)] at hv₂'
            exact (hfold _ _ hmem).trans (add_le_add
              (evalWordSplitTree_sound_aux sub t₁ _ v₁ hv₁) hv₂')
  | .empty, _ :: _, _, h => by simp [evalWordSplitTree] at h
  | .one, [], _, h | .one, _ :: _ :: _, _, h => by simp [evalWordSplitTree] at h
  | .lookup, [], _, h | .lookup, [_], _, h => by simp [evalWordSplitTree] at h
  | .plus1 _, [], _, h | .plus1 _, [_], _, h => by simp [evalWordSplitTree] at h
  | .pair _ _ _, [], _, h | .pair _ _ _, [_], _, h => by simp [evalWordSplitTree] at h

/-- If `D` and `sub` agree on keys of length `> 1` with `D ≤ sub`, then any `WordSplitTree`
evaluating to `some q` against `sub` bounds `(algoMemo D w).1 ≤ q`. -/
theorem algoMemo_fst_le_of_evalWordSplitTree {D sub : MemoTable}
    (hD : ∀ k v, 1 < k.length → lookupMemo D k = some v →
      ∃ q, lookupMemo sub k = some q ∧ v ≤ q)
    (hsub : ∀ k q, 1 < k.length → lookupMemo sub k = some q →
      ∃ v, lookupMemo D k = some v ∧ v ≤ q)
    {w : List (Fin 2 × Bool)} {t : WordSplitTree} {q : ℚ}
    (ht : evalWordSplitTree sub w t = some q) :
    (algoMemo D w).1 ≤ q := by
  rw [algoMemo_fst_eq_algoPure]
  exact (algoPure_le_of_table_eq hD hsub w).trans
    (evalWordSplitTree_sound_aux sub t w q ht)

private theorem algoMemo_insertMemo_min_le (D : MemoTable) (w' : List (Fin 2 × Bool)) (x : ℚ)
    (u : List (Fin 2 × Bool)) :
    (algoMemo (insertMemo D w' (min x (algoMemo D w').1)) u).1 ≤ (algoMemo D u).1 := by
  simp only [algoMemo_fst_eq_algoPure]
  refine algoPure_le_of_oracleLe u fun k _ _ ↦ ?_
  rcases eq_or_ne k w' with rfl | hkw
  · rw [lookupMemo_insertMemo_self]
    cases lookupMemo D k <;> simp
  · rw [lookupMemo_insertMemo_ne D hkw]
    cases lookupMemo D k <;> simp

/-- Every `homogMemoStepConj` step can only tighten `algoMemo` bounds. -/
theorem algoMemo_homogMemoStepConj_le (D : MemoTable) (p : FreeGroup (Fin 2) × ℕ)
    (u : List (Fin 2 × Bool)) :
    (algoMemo (homogMemoStepConj D p) u).1 ≤ (algoMemo D u).1 := by
  by_cases hp : p.2 = 0
  · simp [homogMemoStepConj, hp]
  · simp only [homogMemoStepConj, hp, ite_false]
    refine foldl_inv (P := fun T ↦ (algoMemo T u).1 ≤ (algoMemo D u).1) le_rfl
      fun w' _ T hT ↦ (algoMemo_insertMemo_min_le T w' _ u).trans hT

/-- Appending further steps with `homogMemoStepConj` can only tighten `algoMemo` bounds. -/
theorem algoMemo_foldl_homogMemoStepConj_le (seq : List (FreeGroup (Fin 2) × ℕ)) (D : MemoTable)
    (u : List (Fin 2 × Bool)) :
    (algoMemo (seq.foldl homogMemoStepConj D) u).1 ≤ (algoMemo D u).1 :=
  foldl_inv (P := fun T ↦ (algoMemo T u).1 ≤ (algoMemo D u).1) le_rfl
    fun p _ T hT ↦ (algoMemo_homogMemoStepConj_le T p u).trans hT

private theorem lookupMemo_insertMemo_self_le (D : MemoTable) (w : List (Fin 2 × Bool)) (x : ℚ) :
    ∃ v, lookupMemo (insertMemo D w x) w = some v ∧ v ≤ x := by
  rw [lookupMemo_insertMemo_self]
  cases lookupMemo D w <;> exact ⟨_, rfl, by simp⟩

private theorem lookupMemo_foldl_homog_mem (x : ℚ) :
    ∀ (ws : List (List (Fin 2 × Bool))) (D : MemoTable) {w' : List (Fin 2 × Bool)},
      w' ∈ ws →
      ∃ v, lookupMemo (ws.foldl (fun acc u ↦ insertMemo acc u (min x (algoMemo acc u).1)) D) w' =
        some v ∧ v ≤ x
  | [], _, _, h => by cases h
  | u :: us, D, w', hw' => by
    rcases List.mem_cons.mp hw' with rfl | hmem
    · obtain ⟨v0, hv0, hv0x⟩ := lookupMemo_insertMemo_self_le D w' (min x (algoMemo D w').1)
      have hv0le : v0 ≤ x := hv0x.trans (min_le_left _ _)
      clear hw'
      have hfold : ∀ (l : List (List (Fin 2 × Bool))) (T : MemoTable) (a : ℚ),
          lookupMemo T w' = some a → a ≤ x →
          ∃ v, lookupMemo (l.foldl (fun acc z ↦ insertMemo acc z (min x (algoMemo acc z).1)) T)
            w' = some v ∧ v ≤ x := by
        intro l
        induction l with
        | nil => intro T a ha hax; exact ⟨a, ha, hax⟩
        | cons z zs ih =>
          intro T a ha hax
          rcases eq_or_ne w' z with rfl | hwz
          · obtain ⟨b, hb, hbx⟩ := lookupMemo_insertMemo_self_le T w' (min x (algoMemo T w').1)
            exact ih _ b hb (hbx.trans (min_le_left _ _))
          · exact ih _ a (by rwa [lookupMemo_insertMemo_ne _ hwz]) hax
      exact hfold us _ v0 hv0 hv0le
    · exact lookupMemo_foldl_homog_mem x us _ hmem

/-- After executing `homogMemoStepConj D p` with `0 < p.2`, every `w' ∈ cycShifts p.1.toWord`
is stored in the table with value at most `(algoMemo D (p.1 ^ p.2).toWord).1 / p.2`. -/
theorem lookupMemo_homogMemoStepConj_mem_le (D : MemoTable) {p : FreeGroup (Fin 2) × ℕ}
    (hp : 0 < p.2) {w' : List (Fin 2 × Bool)} (hw' : w' ∈ cycShifts p.1.toWord) :
    ∃ v, lookupMemo (homogMemoStepConj D p) w' = some v ∧
      v ≤ (algoMemo D (p.1 ^ p.2).toWord).1 / (p.2 : ℚ) := by
  simp only [homogMemoStepConj, hp.ne', ite_false]
  exact lookupMemo_foldl_homog_mem _ (cycShifts p.1.toWord) D hw'

/-- Every key stored in `seq.foldl homogMemoStepConj D` was either already in `D` or belongs to
`cycShifts p.1.toWord` for some `p ∈ seq`. -/
theorem lookupMemo_foldl_homogMemoStepConj_keys :
    ∀ (seq : List (FreeGroup (Fin 2) × ℕ)) (D : MemoTable) (k : List (Fin 2 × Bool)) (v : ℚ),
      lookupMemo (seq.foldl homogMemoStepConj D) k = some v →
      (∃ v₀, lookupMemo D k = some v₀) ∨ ∃ p ∈ seq, k ∈ cycShifts p.1.toWord
  | [], D, k, v, hk => Or.inl ⟨v, hk⟩
  | p :: ps, D, k, v, hk => by
    rcases lookupMemo_foldl_homogMemoStepConj_keys ps (homogMemoStepConj D p) k v hk with
      ⟨v₁, hv₁⟩ | ⟨q, hq, hkq⟩
    · by_cases hp : p.2 = 0
      · simp only [homogMemoStepConj, hp, ite_true] at hv₁
        exact Or.inl ⟨v₁, hv₁⟩
      · simp only [homogMemoStepConj, hp, ite_false] at hv₁
        have hinv := foldl_inv (l := cycShifts p.1.toWord)
          (f := fun acc u ↦ insertMemo acc u
            (min ((algoMemo D (p.1 ^ p.2).toWord).1 / (p.2 : ℚ)) (algoMemo acc u).1))
          (P := fun T ↦ (∃ a, lookupMemo T k = some a) →
            (∃ v₀, lookupMemo D k = some v₀) ∨ k ∈ cycShifts p.1.toWord)
          (fun h ↦ Or.inl h)
          (fun u hu T hT hlu ↦ by
            rcases eq_or_ne k u with rfl | hku
            · exact Or.inr hu
            · rw [lookupMemo_insertMemo_ne _ hku] at hlu
              exact hT hlu)
        rcases hinv ⟨v₁, hv₁⟩ with h0 | hcyc
        · exact Or.inl h0
        · exact Or.inr ⟨p, List.mem_cons_self, hcyc⟩
    · exact Or.inr ⟨q, List.mem_cons_of_mem p hq, hkq⟩

/-- Lookup values can only decrease along `homogMemoStepConj` steps. -/
theorem lookupMemo_homogMemoStepConj_mono_val (D : MemoTable) (p : FreeGroup (Fin 2) × ℕ)
    {k : List (Fin 2 × Bool)} {v₀ : ℚ} (h₀ : lookupMemo D k = some v₀) :
    ∃ v, lookupMemo (homogMemoStepConj D p) k = some v ∧ v ≤ v₀ := by
  by_cases hp : p.2 = 0
  · simp [homogMemoStepConj, hp, h₀]
  · simp only [homogMemoStepConj, hp, ite_false]
    exact foldl_inv
      (P := fun T ↦ ∃ v, lookupMemo T k = some v ∧ v ≤ v₀)
      ⟨v₀, h₀, le_rfl⟩
      (fun u _ T ⟨v, hv, hv0⟩ ↦ by
        rcases eq_or_ne k u with rfl | hku
        · rw [lookupMemo_insertMemo_self, hv]
          exact ⟨_, rfl, le_trans (min_le_right _ _) hv0⟩
        · exact ⟨v, by rwa [lookupMemo_insertMemo_ne _ hku], hv0⟩)

/-- Lookup values can only decrease along `foldl homogMemoStepConj`. -/
theorem lookupMemo_foldl_homogMemoStepConj_mono_val (seq : List (FreeGroup (Fin 2) × ℕ))
    (D : MemoTable) {k : List (Fin 2 × Bool)} {v₀ : ℚ} (h₀ : lookupMemo D k = some v₀) :
    ∃ v, lookupMemo (seq.foldl homogMemoStepConj D) k = some v ∧ v ≤ v₀ := by
  induction seq generalizing D v₀ with
  | nil => exact ⟨v₀, h₀, le_rfl⟩
  | cons p ps ih =>
    obtain ⟨v₁, hv₁, hv10⟩ := lookupMemo_homogMemoStepConj_mono_val D p h₀
    obtain ⟨v₂, hv₂, hv21⟩ := ih _ hv₁
    exact ⟨v₂, hv₂, hv21.trans hv10⟩

end WordSplitCertificates

end Papers.arxiv_1904_05214
