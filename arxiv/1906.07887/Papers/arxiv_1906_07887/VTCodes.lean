module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kedar Tatwawadi, Shubham Chandak, "Tutorial
   on algebraic deletion correction codes", arXiv:1906.07887 (v1),
   https://arxiv.org/abs/1906.07887. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.AlonDeletionCode
public import PaperLib.InformationTheory.Coding.VarshamovTenengolts
public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_1906_07887.DeletionBall

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Binary Varshamov–Tenengolts Codes, Z-Channel Correction, and Levenshtein Decoding

This module formalizes Section 3 (excluding rate, extremal-cardinality, and systematic-encoding
details in `VTRateAndBounds.lean`, `VTRamanujanSum.lean`, `VTDivisorBounds.lean`,
`VTMinCardinality.lean`, and `VTSystematicEncoding.lean`) of Kedar Tatwawadi and Shubham Chandak,
*Tutorial on algebraic deletion correction codes* (`arXiv:1906.07887v1`):
1. Binary Varshamov–Tenengolts codes $VT_a(n) \subset \mathbb{F}_2^n$ (`vtCode`), defined directly
   as `TauCeti.vtCode n a`.
2. Single $1 \to 0$ Z-channel error correction (`zChannelSyndrome`, `zChannelDecode`,
   `zChannelDecode_flipAt`).
3. Levenshtein's linear-time single-deletion decoder (`vtDecode`, `vtDecode_deleteAt`), the
   1-deletion error-correction property (`isEDeletionCode_vtCode`), perfectness of $VT_a(n)$
   (`vtCode_perfect`), the concrete $VT_0(3)$ example, and non-linearity of $VT_0(5)$
   (`vtCode_five_zero_not_add_closed`).

## Main declarations

* `vtCode`, `mem_vtCode_iff`: binary Varshamov–Tenengolts code $VT_a(n)$.
* `zChannelSyndrome`, `zChannelDecode`, `zChannelDecode_flipAt`: single $1 \to 0$ Z-channel
  syndrome and decoding correctness.
* `insertAt`, `deleteAt_insertAt`, `insertAt_deleteAt`: coordinate insertion dual to
  `TauCeti.deleteAt`.
* `vtDecode`, `vtDecode_spec`, `vtDecode_deleteAt`, `isEDeletionCode_vtCode`:
  Levenshtein's 1-deletion decoder and correctness on $VT_a(n)$.
* `vtCode_perfect`, `vtCode_three_zero_eq`, `vtCode_five_zero_not_add_closed`: perfectness
  for all $n \ge 1$ and $a$, concrete $n = 3$ example, and failure of linearity at $n = 5$.

## Source correspondence

* `main.tex` (Section 3, lines 124–221):
  * Definition (lines 128–133): `vtCode`, `mem_vtCode_iff`.
  * Z-channel correction (lines 138–146): `zChannelSyndrome`, `zChannelDecode`,
    `zChannelDecode_flipAt`.
  * Section 3.1 (lines 147–175): `vtDecode`, `vtDecode_spec`, `vtDecode_deleteAt`,
    `isEDeletionCode_vtCode`.
  * Section 3.3, items 3–4 (lines 210–220): `vtCode_perfect`, `vtCode_three_zero_eq`,
    `vtCode_five_zero_not_add_closed`.
-/

public section

namespace Papers.arxiv_1906_07887

/-! ### Definition of binary Varshamov–Tenengolts codes -/

/-- **Definition (Section 3, lines 128–133)**: Binary Varshamov–Tenengolts code
$VT_a(n) = \{x \in \mathbb{F}_2^n \mid \sum_{i=1}^n i x_i \equiv a \pmod{n+1}\}$. -/
def vtCode (n : ℕ) (a : ZMod (n + 1)) : Set (Fin n → ZMod 2) :=
  TauCeti.vtCode n a

@[simp]
theorem mem_vtCode_iff (n : ℕ) (a : ZMod (n + 1)) (x : Fin n → ZMod 2) :
    x ∈ vtCode n a ↔ (TauCeti.vtSyndrome 1 x : ZMod (n + 1)) = a :=
  TauCeti.mem_vtCode_iff a x

/-! ### Single $1 \to 0$ Z-channel error correction -/

/-- Z-channel syndrome $S = a - \sum_{i=1}^n i \hat{x}_i \pmod{n+1}$ (Section 3, line 143). -/
def zChannelSyndrome (n : ℕ) (a : ZMod (n + 1)) (y : Fin n → ZMod 2) : ZMod (n + 1) :=
  a - (TauCeti.vtSyndrome 1 y : ZMod (n + 1))

/-- **Section 3 (lines 141–145)**: A single $1 \to 0$ flip at position `p` of `x ∈ vtCode n a`
produces syndrome $S \equiv p + 1 \pmod{n + 1}$. -/
theorem zChannelSyndrome_flipAt_of_eq_one {n : ℕ} {a : ZMod (n + 1)} {x : Fin n → ZMod 2}
    (hx : x ∈ vtCode n a) {p : Fin n} (hp : x p = 1) :
    zChannelSyndrome n a (TauCeti.flipAt x p) = ((p.val + 1 : ℕ) : ZMod (n + 1)) := by
  have hdiff := TauCeti.vtSyndrome_flipAt_sub x p
  rw [hp] at hdiff
  have hval1 : ((1 : ZMod 2).val : ℤ) = 1 := rfl
  rw [hval1] at hdiff
  have hint : (TauCeti.vtSyndrome 1 x : ℤ) =
      (TauCeti.vtSyndrome 1 (TauCeti.flipAt x p) : ℤ) + (p.val + 1 : ℤ) := by
    linarith
  have hnat : TauCeti.vtSyndrome 1 x =
      TauCeti.vtSyndrome 1 (TauCeti.flipAt x p) + (p.val + 1) := by
    omega
  rw [mem_vtCode_iff] at hx
  rw [zChannelSyndrome, ← hx, hnat]
  push_cast
  ring

/-- Explicit Z-channel decoder correcting up to one $1 \to 0$ bit-flip in `vtCode n a`. -/
def zChannelDecode (n : ℕ) (a : ZMod (n + 1)) (y : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  let s := (zChannelSyndrome n a y).val
  if h : 1 ≤ s ∧ s ≤ n then
    TauCeti.flipAt y ⟨s - 1, by omega⟩
  else
    y

/-- Z-channel decoding recovers `x ∈ vtCode n a` after any single $1 \to 0$ bit-flip. -/
theorem zChannelDecode_flipAt {n : ℕ} {a : ZMod (n + 1)} {x : Fin n → ZMod 2}
    (hx : x ∈ vtCode n a) {p : Fin n} (hp : x p = 1) :
    zChannelDecode n a (TauCeti.flipAt x p) = x := by
  have hsyn := zChannelSyndrome_flipAt_of_eq_one hx hp
  have hlt : p.val + 1 < n + 1 := Nat.add_lt_add_right p.isLt 1
  have hsval : (zChannelSyndrome n a (TauCeti.flipAt x p)).val = p.val + 1 := by
    rw [hsyn, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  simp only [zChannelDecode]
  split_ifs with hcond
  · have hp_eq : (⟨(zChannelSyndrome n a (TauCeti.flipAt x p)).val - 1, by omega⟩ : Fin n) = p :=
      Fin.ext (by dsimp; omega)
    rw [hp_eq, TauCeti.flipAt_flipAt]
  · exfalso
    exact hcond ⟨by omega, by omega⟩

/-! ### Coordinate insertion and Levenshtein's 1-deletion decoder -/

/-- Insert symbol `b` at position `p : Fin (m + 1)` into `y : Fin m → α`. -/
def insertAt {m : ℕ} {α : Type*} (y : Fin m → α) (p : Fin (m + 1)) (b : α) :
    Fin (m + 1) → α :=
  fun i ↦
    if hlt : i.val < p.val then y ⟨i.val, by omega⟩
    else if heq : i.val = p.val then b
    else y ⟨i.val - 1, by omega⟩

@[simp]
theorem insertAt_apply_self {m : ℕ} {α : Type*} (y : Fin m → α) (p : Fin (m + 1)) (b : α) :
    insertAt y p b p = b := by
  simp [insertAt]

@[simp]
theorem deleteAt_insertAt {m : ℕ} {α : Type*} (y : Fin m → α) (p : Fin (m + 1)) (b : α) :
    TauCeti.deleteAt (insertAt y p b) p = y := by
  ext i
  rw [TauCeti.deleteAt_apply, Fin.deleteIdx_succ]
  dsimp only [insertAt]
  rcases lt_or_ge i.val p.val with hik | hki
  · have h1 : i.castSucc < p := Fin.lt_def.mpr hik
    rw [Fin.succAbove_of_castSucc_lt _ _ h1]
    split_ifs with hlt heq
    · rfl
    · simp only [Fin.val_castSucc] at hlt
      omega
    · simp only [Fin.val_castSucc] at hlt
      omega
  · have h1 : p ≤ i.castSucc := Fin.le_def.mpr hki
    rw [Fin.succAbove_of_le_castSucc _ _ h1]
    split_ifs with hlt heq
    · simp only [Fin.val_succ] at hlt
      omega
    · simp only [Fin.val_succ] at heq
      omega
    · rfl

@[simp]
theorem insertAt_deleteAt {m : ℕ} {α : Type*} (x : Fin (m + 1) → α) (p : Fin (m + 1)) :
    insertAt (TauCeti.deleteAt x p) p (x p) = x := by
  ext i
  dsimp only [insertAt]
  split_ifs with hip1 hip2
  · rw [TauCeti.deleteAt_apply, Fin.deleteIdx_succ]
    have hlt : (⟨i.val, by omega⟩ : Fin m).castSucc < p := Fin.lt_def.mpr hip1
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
    rfl
  · exact congrArg x (Fin.ext hip2.symm)
  · rw [TauCeti.deleteAt_apply, Fin.deleteIdx_succ]
    have hle : p ≤ (⟨i.val - 1, by omega⟩ : Fin m).castSucc := Fin.le_def.mpr (by dsimp; omega)
    rw [Fin.succAbove_of_le_castSucc _ _ hle]
    exact congrArg x (Fin.ext (by simp; omega))

private def rightOnes {m : ℕ} (y : Fin m → ZMod 2) (p : Fin (m + 1)) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ p.val ≤ i.val ∧ y i = 1).card

private def leftZeros {m : ℕ} (y : Fin m → ZMod 2) (p : Fin (m + 1)) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ i.val < p.val ∧ y i = 0).card

private lemma leftZeros_add_rightOnes {m : ℕ} (y : Fin m → ZMod 2) (p : Fin (m + 1)) :
    leftZeros y p + hammingNorm y = p.val + rightOnes y p := by
  have h1 : p.val = (Finset.univ.filter fun i : Fin m ↦ i.val < p.val).card := by
    have hbi : Finset.univ.filter (fun i : Fin m ↦ i.val < p.val) =
        (Finset.range p.val).attachFin (fun k hk ↦
          lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.lt_succ_iff.mp p.isLt)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
        Finset.mem_range]
    rw [hbi, Finset.card_attachFin, Finset.card_range]
  have hp_split : (Finset.univ.filter fun i : Fin m ↦ i.val < p.val).card =
      leftZeros y p + (Finset.univ.filter fun i : Fin m ↦ i.val < p.val ∧ y i = 1).card := by
    rw [leftZeros, ← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      have h01 : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
      rcases h01 (y i) with hy | hy <;> simp [hy]
    · rw [Finset.disjoint_filter]
      intro i _ h1' h2'
      rw [h1'.2] at h2'
      exact absurd h2'.2 (by decide)
  have hw_split : hammingNorm y =
      (Finset.univ.filter fun i : Fin m ↦ i.val < p.val ∧ y i = 1).card + rightOnes y p := by
    change (Finset.univ.filter fun i : Fin m ↦ y i ≠ 0).card = _
    rw [rightOnes, ← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, ne_eq]
      have h01 : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
      rcases h01 (y i) with hy | hy
      · simp [hy]
      · simp only [hy, one_ne_zero, not_false_eq_true, true_iff, and_true]
        exact lt_or_ge i.val p.val
    · rw [Finset.disjoint_filter]
      intro i _ h1' h2'
      omega
  omega

private lemma vtSyndrome_insertAt {m : ℕ} (y : Fin m → ZMod 2) (p : Fin (m + 1)) (b : ZMod 2) :
    TauCeti.vtSyndrome 1 (insertAt y p b) =
      TauCeti.vtSyndrome 1 y + (p.val + 1) * b.val + rightOnes y p := by
  rw [TauCeti.vtSyndrome_one_eq, TauCeti.vtSyndrome_one_eq]
  have hsplit := Fin.sum_univ_succAbove
    (fun i : Fin (m + 1) ↦ (i.val + 1) * (insertAt y p b i).val) p
  rw [hsplit, insertAt_apply_self]
  have hrest :
      (∑ i : Fin m, ((p.succAbove i).val + 1) * (insertAt y p b (p.succAbove i)).val) =
      (∑ i : Fin m, (i.val + 1) * (y i).val) + rightOnes y p := by
    have hterm : ∀ i : Fin m,
        ((p.succAbove i).val + 1) * (insertAt y p b (p.succAbove i)).val =
        (i.val + 1) * (y i).val + (if p.val ≤ i.val ∧ y i = 1 then 1 else 0) := by
      intro i
      have hdel : insertAt y p b (p.succAbove i) = y i :=
        congrFun (deleteAt_insertAt y p b) i
      rw [hdel]
      rcases lt_or_ge i.val p.val with hip | hpi
      · have hlt : i.castSucc < p := Fin.lt_def.mpr hip
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.val_castSucc]
        have hnot : ¬ (p.val ≤ i.val ∧ y i = 1) := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), add_zero]
      · have hle : p ≤ i.castSucc := Fin.le_def.mpr hpi
        rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.val_succ]
        have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        rcases h01 (y i) with hy | hy
        · have hnot : ¬ (p.val ≤ i.val ∧ y i = 1) := by simp [hy]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), hy]
          simp
        · have hyes : p.val ≤ i.val ∧ y i = 1 := ⟨hpi, hy⟩
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hyes h), hy]
          have hv : (1 : ZMod 2).val = 1 := rfl
          rw [hv]
          ring
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    rw [rightOnes, Finset.card_filter]
  rw [hrest]
  ring

private lemma exists_rightOnes_eq {m : ℕ} (y : Fin m → ZMod 2) {r : ℕ} (hr : r ≤ hammingNorm y) :
    ∃ p : Fin (m + 1), rightOnes y p = r := by
  have h0 : rightOnes y 0 = hammingNorm y := by
    rw [rightOnes, hammingNorm]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero, zero_le, ne_eq]
    have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases h01 (y i) with hy | hy <;> simp [hy]
  have hlast : rightOnes y (Fin.last m) = 0 := by
    rw [rightOnes, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ h
    have hi := i.isLt
    simp only [Fin.val_last] at h
    omega
  have hstep : ∀ k : Fin m,
      rightOnes y k.succ ≤ rightOnes y k.castSucc ∧
      rightOnes y k.castSucc ≤ rightOnes y k.succ + 1 := by
    intro k
    have hunion :
        (Finset.univ.filter fun i : Fin m ↦ k.castSucc.val ≤ i.val ∧ y i = 1) =
        (Finset.univ.filter fun i : Fin m ↦ k.succ.val ≤ i.val ∧ y i = 1) ∪
        (if y k = 1 then {k} else ∅) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, Fin.val_succ,
        Finset.mem_union]
      split_ifs with hyk
      · simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩
          rcases eq_or_lt_of_le h1 with heq | hlt
          · right; exact Fin.ext heq.symm
          · left; exact ⟨hlt, h2⟩
        · rintro (⟨h1, h2⟩ | rfl)
          · exact ⟨by omega, h2⟩
          · exact ⟨le_rfl, hyk⟩
      · simp only [Finset.notMem_empty, or_false]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h2⟩
          rcases eq_or_lt_of_le h1 with heq | hlt
          · exact absurd (Fin.ext heq ▸ h2) hyk
          · exact hlt
        · rintro ⟨h1, h2⟩
          exact ⟨by omega, h2⟩
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin m ↦ k.succ.val ≤ i.val ∧ y i = 1)
        (if y k = 1 then {k} else ∅) := by
      split_ifs with hyk
      · rw [Finset.disjoint_singleton_right, Finset.mem_filter]
        simp
      · exact Finset.disjoint_empty_right _
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj] at hcard
    rw [rightOnes, rightOnes, hcard]
    split_ifs <;> simp
  have hex : ∀ v : ℕ, (hv : v ≤ m) → r ≤ rightOnes y ⟨v, Nat.lt_succ_of_le hv⟩ →
      ∃ p : Fin (m + 1), rightOnes y p = r := by
    intro v hv
    obtain ⟨d, hd⟩ : ∃ d, m = v + d := ⟨m - v, by omega⟩
    induction d generalizing v with
    | zero =>
      intro hr_ge
      have hv_eq : (⟨v, Nat.lt_succ_of_le hv⟩ : Fin (m + 1)) = Fin.last m :=
        Fin.ext (by simp; omega)
      rw [hv_eq, hlast] at hr_ge
      exact ⟨Fin.last m, by rw [hlast]; omega⟩
    | succ d ih =>
      intro hr_ge
      rcases eq_or_lt_of_le hr_ge with h_eq | h_gt
      · exact ⟨⟨v, Nat.lt_succ_of_le hv⟩, h_eq.symm⟩
      · have hv1 : v + 1 ≤ m := by omega
        let k : Fin m := ⟨v, by omega⟩
        have hs := hstep k
        have hk_c : k.castSucc = ⟨v, Nat.lt_succ_of_le hv⟩ := Fin.ext rfl
        have hk_s : k.succ = ⟨v + 1, Nat.lt_succ_of_le hv1⟩ := Fin.ext rfl
        rw [hk_c, hk_s] at hs
        exact ih (v + 1) hv1 (by omega) (by omega)
  exact hex 0 (Nat.zero_le m) (by simpa [h0] using hr)

private lemma exists_leftZeros_eq {m : ℕ} (y : Fin m → ZMod 2)
    {ℓ : ℕ} (hℓ : ℓ ≤ m - hammingNorm y) :
    ∃ p : Fin (m + 1), leftZeros y p = ℓ := by
  have h0 : leftZeros y 0 = 0 := by
    rw [leftZeros, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ h
    simp at h
  have hlast : leftZeros y (Fin.last m) = m - hammingNorm y := by
    have hlr := leftZeros_add_rightOnes y (Fin.last m)
    have hr_last : rightOnes y (Fin.last m) = 0 := by
      rw [rightOnes, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ h
      have hi := i.isLt
      simp only [Fin.val_last] at h
      omega
    simp only [Fin.val_last, hr_last, add_zero] at hlr
    omega
  have hstep : ∀ k : Fin m,
      leftZeros y k.castSucc ≤ leftZeros y k.succ ∧
      leftZeros y k.succ ≤ leftZeros y k.castSucc + 1 := by
    intro k
    have hunion :
        (Finset.univ.filter fun i : Fin m ↦ i.val < k.succ.val ∧ y i = 0) =
        (Finset.univ.filter fun i : Fin m ↦ i.val < k.castSucc.val ∧ y i = 0) ∪
        (if y k = 0 then {k} else ∅) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, Fin.val_succ,
        Finset.mem_union]
      split_ifs with hyk
      · simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with hlt | heq
          · left; exact ⟨hlt, h2⟩
          · right; exact Fin.ext heq
        · rintro (⟨h1, h2⟩ | rfl)
          · exact ⟨by omega, h2⟩
          · exact ⟨Nat.lt_succ_self _, hyk⟩
      · simp only [Finset.notMem_empty, or_false]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with hlt | heq
          · exact hlt
          · exact absurd (Fin.ext heq ▸ h2) hyk
        · rintro ⟨h1, h2⟩
          exact ⟨by omega, h2⟩
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin m ↦ i.val < k.castSucc.val ∧ y i = 0)
        (if y k = 0 then {k} else ∅) := by
      split_ifs with hyk
      · rw [Finset.disjoint_singleton_right, Finset.mem_filter]
        simp
      · exact Finset.disjoint_empty_right _
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj] at hcard
    rw [leftZeros, leftZeros, hcard]
    split_ifs <;> simp
  have hex : ∀ v : ℕ, (hv : v ≤ m) → leftZeros y ⟨v, Nat.lt_succ_of_le hv⟩ ≤ ℓ →
      ∃ p : Fin (m + 1), leftZeros y p = ℓ := by
    intro v hv
    obtain ⟨d, hd⟩ : ∃ d, m = v + d := ⟨m - v, by omega⟩
    induction d generalizing v with
    | zero =>
      intro hle
      have hv_eq : (⟨v, Nat.lt_succ_of_le hv⟩ : Fin (m + 1)) = Fin.last m :=
        Fin.ext (by simp; omega)
      rw [hv_eq, hlast] at hle
      exact ⟨Fin.last m, by rw [hlast]; omega⟩
    | succ d ih =>
      intro hle
      rcases eq_or_lt_of_le hle with h_eq | h_lt
      · exact ⟨⟨v, Nat.lt_succ_of_le hv⟩, h_eq⟩
      · have hv1 : v + 1 ≤ m := by omega
        let k : Fin m := ⟨v, by omega⟩
        have hs := hstep k
        have hk_c : k.castSucc = ⟨v, Nat.lt_succ_of_le hv⟩ := Fin.ext rfl
        have hk_s : k.succ = ⟨v + 1, Nat.lt_succ_of_le hv1⟩ := Fin.ext rfl
        rw [hk_c, hk_s] at hs
        exact ih (v + 1) hv1 (by omega) (by omega)
  exact hex 0 (Nat.zero_le m) (by simp [h0])

private noncomputable def findPosRightOnes {m : ℕ} (y : Fin m → ZMod 2)
    {r : ℕ} (hr : r ≤ hammingNorm y) : Fin (m + 1) :=
  (exists_rightOnes_eq y hr).choose

private lemma findPosRightOnes_spec {m : ℕ} (y : Fin m → ZMod 2)
    {r : ℕ} (hr : r ≤ hammingNorm y) :
    rightOnes y (findPosRightOnes y hr) = r :=
  (exists_rightOnes_eq y hr).choose_spec

private noncomputable def findPosLeftZeros {m : ℕ} (y : Fin m → ZMod 2)
    {ℓ : ℕ} (hℓ : ℓ ≤ m - hammingNorm y) : Fin (m + 1) :=
  (exists_leftZeros_eq y hℓ).choose

private lemma findPosLeftZeros_spec {m : ℕ} (y : Fin m → ZMod 2)
    {ℓ : ℕ} (hℓ : ℓ ≤ m - hammingNorm y) :
    leftZeros y (findPosLeftZeros y hℓ) = ℓ :=
  (exists_leftZeros_eq y hℓ).choose_spec

private lemma hammingNorm_le_len {m : ℕ} (y : Fin m → ZMod 2) :
    hammingNorm y ≤ m := by
  rw [hammingNorm]
  exact (Finset.card_filter_le _ _).trans (by simp)

private lemma vtDecode_sub_bound {m : ℕ} (a : ZMod (m + 2)) (y : Fin m → ZMod 2)
    (hs : ¬ (a - (TauCeti.vtSyndrome 1 y : ZMod (m + 2))).val ≤ hammingNorm y) :
    (a - (TauCeti.vtSyndrome 1 y : ZMod (m + 2))).val - hammingNorm y - 1 ≤
      m - hammingNorm y := by
  have hslt : (a - (TauCeti.vtSyndrome 1 y : ZMod (m + 2))).val < m + 2 := ZMod.val_lt _
  have hw : hammingNorm y ≤ m := hammingNorm_le_len y
  omega

/-- **Section 3.1 (lines 153–171)**: Levenshtein's 1-deletion decoder for $VT_a(m + 1)$.
Given received word $y \in \mathbb{F}_2^m$, $w = \mathrm{wt}(y)$, and
$S = (a - \sum_{i=1}^m i y_i) \bmod (m + 2)$: if $S \le w$, insert `0` with $S$ ones to its right;
otherwise insert `1` with $S - w - 1$ zeros to its left. -/
noncomputable def vtDecode (m : ℕ) (a : ZMod (m + 2)) (y : Fin m → ZMod 2) :
    Fin (m + 1) → ZMod 2 :=
  let w := hammingNorm y
  let s := (a - (TauCeti.vtSyndrome 1 y : ZMod (m + 2))).val
  if hs : s ≤ w then
    insertAt y (findPosRightOnes y hs) 0
  else
    insertAt y (findPosLeftZeros y (vtDecode_sub_bound a y hs)) 1

/-- For every received word `y : Fin m → ZMod 2`, `vtDecode m a y` belongs to `vtCode (m + 1) a`
and produces `y` after a single deletion. -/
theorem vtDecode_spec (m : ℕ) (a : ZMod (m + 2)) (y : Fin m → ZMod 2) :
    vtDecode m a y ∈ vtCode (m + 1) a ∧ y ∈ deletionBall (vtDecode m a y) 1 := by
  let w := hammingNorm y
  let s := (a - (TauCeti.vtSyndrome 1 y : ZMod (m + 2))).val
  have hs_cast : (s : ZMod (m + 2)) = a - (TauCeti.vtSyndrome 1 y : ZMod (m + 2)) :=
    ZMod.natCast_zmod_val _
  by_cases hs : s ≤ w
  · have hdec : vtDecode m a y = insertAt y (findPosRightOnes y hs) 0 := by
      simp [vtDecode, hs, s, w]
    rw [hdec]
    refine ⟨?_, ?_⟩
    · rw [mem_vtCode_iff, vtSyndrome_insertAt, findPosRightOnes_spec]
      have hv0 : ((0 : ZMod 2).val : ℕ) = 0 := rfl
      rw [hv0, mul_zero, add_zero]
      push_cast
      rw [hs_cast]
      ring
    · rw [deletionBall_one_eq_range]
      exact ⟨findPosRightOnes y hs, deleteAt_insertAt y _ 0⟩
  · have hℓ := vtDecode_sub_bound a y hs
    have hdec : vtDecode m a y = insertAt y (findPosLeftZeros y hℓ) 1 := by
      simp [vtDecode, hs, s, w]
    rw [hdec]
    refine ⟨?_, ?_⟩
    · rw [mem_vtCode_iff, vtSyndrome_insertAt]
      have hv1 : ((1 : ZMod 2).val : ℕ) = 1 := rfl
      rw [hv1, mul_one]
      have hlr := leftZeros_add_rightOnes y (findPosLeftZeros y hℓ)
      rw [findPosLeftZeros_spec] at hlr
      have hsum : (findPosLeftZeros y hℓ).val + 1 + rightOnes y (findPosLeftZeros y hℓ) = s := by
        change (findPosLeftZeros y hℓ).val + 1 + rightOnes y (findPosLeftZeros y hℓ) =
          (a - (TauCeti.vtSyndrome 1 y : ZMod (m + 2))).val
        have hslt : (a - (TauCeti.vtSyndrome 1 y : ZMod (m + 2))).val < m + 2 := ZMod.val_lt _
        have hw : hammingNorm y ≤ m := hammingNorm_le_len y
        omega
      have htot : TauCeti.vtSyndrome 1 y + ((findPosLeftZeros y hℓ).val + 1) +
          rightOnes y (findPosLeftZeros y hℓ) = TauCeti.vtSyndrome 1 y + s := by
        have htot' : TauCeti.vtSyndrome 1 y +
            ((findPosLeftZeros y hℓ).val + 1 + rightOnes y (findPosLeftZeros y hℓ)) =
            TauCeti.vtSyndrome 1 y + s := congrArg _ hsum
        omega
      rw [htot]
      push_cast
      rw [hs_cast]
      ring
    · rw [deletionBall_one_eq_range]
      exact ⟨findPosLeftZeros y hℓ, deleteAt_insertAt y _ 1⟩

/-- **Section 3.1 (lines 170–171)**: Levenshtein's decoder uniquely recovers any codeword
`x ∈ vtCode (m + 1) a` from any single-deletion descendant `TauCeti.deleteAt x d`. -/
theorem vtDecode_deleteAt {m : ℕ} {a : ZMod (m + 2)} {x : Fin (m + 1) → ZMod 2}
    (hx : x ∈ vtCode (m + 1) a) (d : Fin (m + 1)) :
    vtDecode m a (TauCeti.deleteAt x d) = x := by
  obtain ⟨hmem, hball⟩ := vtDecode_spec m a (TauCeti.deleteAt x d)
  rw [deletionBall_one_eq_range] at hball
  obtain ⟨d', hd'⟩ := hball
  exact TauCeti.vtCode_single_deletion_unique hmem hx hd'

/-- Binary Varshamov–Tenengolts codes `vtCode n a` are 1-deletion error-correcting codes. -/
theorem isEDeletionCode_vtCode (n : ℕ) (a : ZMod (n + 1)) :
    IsEDeletionCode (vtCode n a) 1 := by
  cases n with
  | zero =>
    rw [isEDeletionCode_def]
    intro u _ v _ hne
    exact absurd (Subsingleton.elim u v) hne
  | succ m =>
    rw [isEDeletionCode_def]
    intro x hx y hy hne
    rw [Set.disjoint_left]
    intro z hxz hyz
    rw [deletionBall_one_eq_range] at hxz hyz
    obtain ⟨d₁, rfl⟩ := hxz
    obtain ⟨d₂, hd₂⟩ := hyz
    exact hne (TauCeti.vtCode_single_deletion_unique hx hy hd₂.symm)

/-! ### Perfectness and non-linearity of VT codes (Section 3.3) -/

/-- **Section 3.3, item 3 (lines 210–217)**: Every binary VT code $VT_a(m + 1)$ is a perfect
1-deletion code: its 1-deletion descendant balls partition $\mathbb{F}_2^m$, so
$\bigcup_{x \in VT_a(m + 1)} D_1(x) = \mathbb{F}_2^m$. -/
theorem vtCode_perfect (m : ℕ) (a : ZMod (m + 2)) :
    (⋃ x ∈ vtCode (m + 1) a, deletionBall x 1) = Set.univ := by
  ext y
  simp only [Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true]
  obtain ⟨hmem, hball⟩ := vtDecode_spec m a y
  exact ⟨vtDecode m a y, hmem, hball⟩

/-- Example from Section 3.3 (lines 213–215): $VT_0(3) = \{000, 101\}$ and its 1-deletion
descendants cover all four words of $\mathbb{F}_2^2$. -/
theorem vtCode_three_zero_eq :
    vtCode 3 0 = {![0, 0, 0], ![1, 0, 1]} ∧
      (⋃ x ∈ vtCode 3 0, deletionBall x 1) = Set.univ := by
  refine ⟨?_, vtCode_perfect 2 0⟩
  ext x
  simp only [mem_vtCode_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases x <;> decide

/-- **Section 3.3, item 4 (line 219)**: $VT_0(5)$ is not closed under vector addition
(`10001 ∈ VT_0(5)` and `00111 ∈ VT_0(5)`, while `10001 + 00111 = 10110 ∉ VT_0(5)`). -/
theorem vtCode_five_zero_not_add_closed :
    let u : Fin 5 → ZMod 2 := ![1, 0, 0, 0, 1]
    let v : Fin 5 → ZMod 2 := ![0, 0, 1, 1, 1]
    u ∈ vtCode 5 0 ∧ v ∈ vtCode 5 0 ∧ u + v ∉ vtCode 5 0 := by
  dsimp only
  simp only [mem_vtCode_iff]
  decide

end Papers.arxiv_1906_07887
