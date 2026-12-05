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

public import PaperLib.InformationTheory.Coding.VarshamovTenengolts
public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_1906_07887.DeletionBall
public import Papers.arxiv_1906_07887.VTCodes

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Non-Binary Tenengolts Codes and Single-$s$-Bursty Deletion Codes

This module formalizes Sections 5 and 6 of Kedar Tatwawadi and Shubham Chandak,
*Tutorial on algebraic deletion correction codes* (`arXiv:1906.07887v1`):
1. The naive non-binary VT code using non-zero indicator bits (`buggyNonBinaryVTCode`) and a
   concrete counterexample showing it fails to correct a single deletion
   (`not_isEDeletionCode_buggyNonBinaryVTCode`).
2. Tenengolts's (1984) $q$-ary single-deletion code (`tenengoltsSignature`, `tenengoltsCode`),
   together with all three steps of its decoding proof: deleted symbol recovery
   (`tenengoltsCode_deleted_symbol_eq`), single-deletion preservation on the monotone signature
   (`tenengoltsSignature_deleteAt_mem_deletionBall`), and full single-deletion error correction
   (`tenengoltsCode_single_deletion_unique`, `isEDeletionCode_tenengoltsCode`).
3. Single $s$-bursty deletions (`burstDeleteAt`, `IsBurstDeletionCode`), the example code
   `{0101, 1010}` correcting 2-bursty deletions (`isBurstDeletionCode_burstExampleCode`) while
   failing 1-deletion correction (`not_isEDeletionCode_burstExampleCode`), and the interleaved
   VT construction (`interleavedRow`, `interleavedVTCode`,
   `interleavedRow_burstDeleteAt_eq_deleteAt`, `isBurstDeletionCode_interleavedVTCode`,
   `not_isEDeletionCode_interleavedVTCode_two_three`).

## Main declarations

* `buggyNonBinaryVTCode`, `mem_buggyNonBinaryVTCode_iff`,
  `not_isEDeletionCode_buggyNonBinaryVTCode`: naive non-binary VT code and counterexample.
* `tenengoltsSignature`, `tenengoltsSignature_apply`, `tenengoltsCode`,
  `mem_tenengoltsCode_iff`: Tenengolts's (1984) $q$-ary single-deletion code.
* `tenengoltsCode_deleted_symbol_eq`, `tenengoltsSignature_deleteAt_mem_deletionBall`,
  `tenengoltsCode_single_deletion_unique`, `isEDeletionCode_tenengoltsCode`: decoding steps
  and single-deletion error correction for Tenengolts codes.
* `burstDeleteAt`, `burstDeleteAt_apply`, `IsBurstDeletionCode`, `isBurstDeletionCode_def`,
  `burstExampleCode`, `isBurstDeletionCode_burstExampleCode`,
  `not_isEDeletionCode_burstExampleCode`: single $s$-bursty deletions and `{0101, 1010}`.
* `interleavedRow`, `interleavedRow_apply`, `interleavedVTCode`, `mem_interleavedVTCode_iff`,
  `interleavedRow_burstDeleteAt_eq_deleteAt`, `isBurstDeletionCode_interleavedVTCode`,
  `not_isEDeletionCode_interleavedVTCode_two_three`: interleaved VT bursty deletion codes.

## Source correspondence

* `main.tex` (Sections 5 and 6, lines 291–365):
  * Section 5.1 (lines 293–315): `buggyNonBinaryVTCode`, `mem_buggyNonBinaryVTCode_iff`,
    `not_isEDeletionCode_buggyNonBinaryVTCode`.
  * Section 5.2 (lines 316–338): `tenengoltsSignature`, `tenengoltsCode`,
    `tenengoltsCode_deleted_symbol_eq`, `tenengoltsSignature_deleteAt_mem_deletionBall`,
    `tenengoltsCode_single_deletion_unique`, `isEDeletionCode_tenengoltsCode`.
  * Section 6 (lines 340–343): `burstDeleteAt`, `IsBurstDeletionCode`, `burstExampleCode`,
    `isBurstDeletionCode_burstExampleCode`, `not_isEDeletionCode_burstExampleCode`.
  * Section 6.1 (lines 345–363): `interleavedRow`, `interleavedVTCode`,
    `interleavedRow_burstDeleteAt_eq_deleteAt`, `isBurstDeletionCode_interleavedVTCode`,
    `not_isEDeletionCode_interleavedVTCode_two_three` (repaired from the $VT_a(n)$ and $x_{2s+2}$
    typos at lines 349 and 354; see `README.md`).
-/

public section

namespace Papers.arxiv_1906_07887

/-! ### Section 5.1: Naive non-binary VT code (counterexample) -/

/-- **Section 5.1 (lines 297–308)**: The naive non-binary VT code over `ZMod q` defined by
applying the binary VT constraint to the nonzero indicator vector `β i = 1` iff `x i ≠ 0`
together with the symbol-sum constraint `∑ j, x j ≡ b (mod q)`. -/
def buggyNonBinaryVTCode (n q : ℕ) (a : ZMod (n + 1)) (b : ZMod q) :
    Set (Fin n → ZMod q) :=
  {x |
    let β : Fin n → ZMod 2 := fun i ↦ if x i ≠ 0 then 1 else 0
    (TauCeti.vtSyndrome 1 β : ZMod (n + 1)) = a ∧
      ((∑ j : Fin n, (x j).val : ℕ) : ZMod q) = b}

@[simp]
theorem mem_buggyNonBinaryVTCode_iff (n q : ℕ) (a : ZMod (n + 1)) (b : ZMod q)
    (x : Fin n → ZMod q) :
    x ∈ buggyNonBinaryVTCode n q a b ↔
      (TauCeti.vtSyndrome 1 (fun i : Fin n ↦ if x i ≠ 0 then (1 : ZMod 2) else 0) :
        ZMod (n + 1)) = a ∧
      ((∑ j : Fin n, (x j).val : ℕ) : ZMod q) = b :=
  Iff.rfl

private lemma not_isEDeletionCode_one_of_deleteAt_eq {m : ℕ} {α : Type*}
    {C : Set (Fin (m + 1) → α)} {x y : Fin (m + 1) → α}
    (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y)
    {d₁ d₂ : Fin (m + 1)} (hdel : TauCeti.deleteAt x d₁ = TauCeti.deleteAt y d₂) :
    ¬ IsEDeletionCode C 1 := by
  rw [isEDeletionCode_def]
  intro hcode
  have hxmem : TauCeti.deleteAt x d₁ ∈ deletionBall x 1 := by
    rw [deletionBall_one_eq_range]
    exact ⟨d₁, rfl⟩
  have hymem : TauCeti.deleteAt x d₁ ∈ deletionBall y 1 := by
    rw [deletionBall_one_eq_range]
    exact ⟨d₂, hdel.symm⟩
  exact Set.disjoint_left.mp (hcode x hx y hy hxy) hxmem hymem

/-- **Section 5.1 (lines 310–314)**: `buggyNonBinaryVTCode` is not a 1-deletion code: at
`n = 3, q = 3, a = 3, b = 0`, `![1, 2, 0]` and `![2, 1, 0]` both lie in the code and share
the 1-deletion descendant `![2, 0]`. -/
theorem not_isEDeletionCode_buggyNonBinaryVTCode :
    ¬ IsEDeletionCode (buggyNonBinaryVTCode 3 3 3 0) 1 := by
  refine not_isEDeletionCode_one_of_deleteAt_eq
    (x := (![1, 2, 0] : Fin 3 → ZMod 3)) (y := (![2, 1, 0] : Fin 3 → ZMod 3))
    ?_ ?_ (by decide) (d₁ := 0) (d₂ := 1) ?_
  · rw [mem_buggyNonBinaryVTCode_iff]
    decide
  · rw [mem_buggyNonBinaryVTCode_iff]
    decide
  · ext i
    fin_cases i <;> decide

/-! ### Section 5.2: Tenengolts (1984) $q$-ary single-deletion code -/

/-- **Section 5.2 (lines 318–322)**: The binary monotone-step signature $\alpha \in \mathbb{F}_2^n$
of $x \in (\mathbb{Z}/q\mathbb{Z})^{n+1}$, where $\alpha_i = 1$ iff $x_i \le x_{i+1}$ in canonical
representatives $\{0, \dots, q - 1\}$. -/
def tenengoltsSignature {n q : ℕ} (x : Fin (n + 1) → ZMod q) : Fin n → ZMod 2 :=
  fun i ↦ if (x i.castSucc).val ≤ (x i.succ).val then 1 else 0

@[simp]
theorem tenengoltsSignature_apply {n q : ℕ} (x : Fin (n + 1) → ZMod q) (i : Fin n) :
    tenengoltsSignature x i = if (x i.castSucc).val ≤ (x i.succ).val then 1 else 0 := by
  simp [tenengoltsSignature]

/-- **Section 5.2 (lines 324–329)**: Tenengolts's (1984) $q$-ary single-deletion code of length
`n + 1`, consisting of words whose monotone signature lies in `vtCode n a` and whose symbol sum
equals `b` modulo `q`. -/
def tenengoltsCode (n q : ℕ) (a : ZMod (n + 1)) (b : ZMod q) :
    Set (Fin (n + 1) → ZMod q) :=
  {x | tenengoltsSignature x ∈ vtCode n a ∧
    ((∑ j : Fin (n + 1), (x j).val : ℕ) : ZMod q) = b}

@[simp]
theorem mem_tenengoltsCode_iff (n q : ℕ) (a : ZMod (n + 1)) (b : ZMod q)
    (x : Fin (n + 1) → ZMod q) :
    x ∈ tenengoltsCode n q a b ↔
      tenengoltsSignature x ∈ vtCode n a ∧
        ((∑ j : Fin (n + 1), (x j).val : ℕ) : ZMod q) = b :=
  Iff.rfl

/-- **Section 5.2, Step 1 (line 334)**: When $q > 0$, two codewords in `tenengoltsCode n q a b`
that yield the same word after deleting coordinates `d₁` and `d₂` must have deleted the exact
same symbol `x d₁ = y d₂`. -/
theorem tenengoltsCode_deleted_symbol_eq {n q : ℕ} (hq : 0 < q)
    {a : ZMod (n + 1)} {b : ZMod q}
    {x y : Fin (n + 1) → ZMod q}
    (hx : x ∈ tenengoltsCode n q a b) (hy : y ∈ tenengoltsCode n q a b)
    {d₁ d₂ : Fin (n + 1)} (hdel : TauCeti.deleteAt x d₁ = TauCeti.deleteAt y d₂) :
    x d₁ = y d₂ := by
  have hne : NeZero q := ⟨hq.ne'⟩
  have hsum_x := Fin.sum_univ_succAbove (fun j : Fin (n + 1) ↦ (x j).val) d₁
  have hsum_y := Fin.sum_univ_succAbove (fun j : Fin (n + 1) ↦ (y j).val) d₂
  have htail :
      (∑ i : Fin n, (x (d₁.succAbove i)).val) = ∑ i : Fin n, (y (d₂.succAbove i)).val := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := congrFun hdel i
    simp only [TauCeti.deleteAt_apply, Fin.deleteIdx_succ] at hi
    rw [hi]
  have hmod_x : (((x d₁).val + ∑ i : Fin n, (x (d₁.succAbove i)).val : ℕ) : ZMod q) = b := by
    rw [← hsum_x]
    exact ((mem_tenengoltsCode_iff n q a b x).mp hx).2
  have hmod_y : (((y d₂).val + ∑ i : Fin n, (y (d₂.succAbove i)).val : ℕ) : ZMod q) = b := by
    rw [← hsum_y]
    exact ((mem_tenengoltsCode_iff n q a b y).mp hy).2
  rw [htail] at hmod_x
  have hcast_eq : ((x d₁).val : ZMod q) = ((y d₂).val : ZMod q) := by
    have hsub := congrArg (fun z : ZMod q ↦ z -
      ((∑ i : Fin n, (y (d₂.succAbove i)).val : ℕ) : ZMod q)) (hmod_x.trans hmod_y.symm)
    simpa [Nat.cast_add] using hsub
  have hval_eq : (x d₁).val = (y d₂).val := by
    have hv := congrArg ZMod.val hcast_eq
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (ZMod.val_lt _),
      Nat.mod_eq_of_lt (ZMod.val_lt _)] at hv
  exact ZMod.val_injective q hval_eq

private lemma exists_tenengoltsSignature_deleteAt_eq {m q : ℕ}
    (x : Fin (m + 2) → ZMod q) (d : Fin (m + 2)) :
    ∃ e : Fin (m + 1),
      tenengoltsSignature (TauCeti.deleteAt x d) = TauCeti.deleteAt (tenengoltsSignature x) e := by
  have hcs : ∀ a : Fin m, a.castSucc.succ = a.succ.castSucc := fun _ ↦ Fin.ext rfl
  by_cases hd0 : d.val = 0
  · refine ⟨0, funext fun i ↦ ?_⟩
    have hd_eq : d = 0 := Fin.ext hd0
    subst hd_eq
    simp only [tenengoltsSignature_apply, TauCeti.deleteAt_apply, Fin.deleteIdx_succ,
      Fin.succAbove_zero, hcs]
  · by_cases hdlast : d.val = m + 1
    · refine ⟨Fin.last m, funext fun i ↦ ?_⟩
      have hd_eq : d = Fin.last (m + 1) := Fin.ext hdlast
      subst hd_eq
      simp only [tenengoltsSignature_apply, TauCeti.deleteAt_apply, Fin.deleteIdx_succ,
        Fin.succAbove_last, hcs]
    · let k : Fin m := ⟨d.val - 1, by omega⟩
      have hk_val : k.val = d.val - 1 := rfl
      have hdk : d = k.succ.castSucc :=
        Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
      have hcmp :
          ((x k.castSucc.castSucc).val ≤ (x k.succ.succ).val ↔
            (x k.succ.castSucc).val ≤ (x k.succ.succ).val) ∨
          ((x k.castSucc.castSucc).val ≤ (x k.succ.succ).val ↔
            (x k.castSucc.castSucc).val ≤ (x k.castSucc.succ).val) := by
        rw [← hcs k]
        omega
      have hbody : ∀ (e : Fin (m + 1)),
          (e = k.castSucc ∨ e = k.succ) →
          ((x k.castSucc.castSucc).val ≤ (x k.succ.succ).val ↔
            (x (e.succAbove k).castSucc).val ≤ (x (e.succAbove k).succ).val) →
          tenengoltsSignature (TauCeti.deleteAt x d) =
            TauCeti.deleteAt (tenengoltsSignature x) e := by
        intro e he hiff
        ext i
        simp only [tenengoltsSignature_apply, TauCeti.deleteAt_apply, Fin.deleteIdx_succ]
        rcases lt_trichotomy i k with hik | rfl | hki
        · have h1 : d.succAbove i.castSucc = i.castSucc.castSucc := by
            rw [hdk, Fin.succAbove_of_castSucc_lt _ _
              (Fin.lt_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega))]
          have h2 : d.succAbove i.succ = i.succ.castSucc := by
            rw [hdk, Fin.succAbove_of_castSucc_lt _ _
              (Fin.lt_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega))]
          have h3 : e.succAbove i = i.castSucc := by
            rcases he with rfl | rfl
            · exact Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hik)
            · exact Fin.succAbove_of_castSucc_lt _ _
                ((Fin.castSucc_lt_castSucc_iff.mpr hik).trans (Fin.castSucc_lt_succ (i := k)))
          simp only [h1, h2, h3, hcs]
        · have h1 : d.succAbove k.castSucc = k.castSucc.castSucc := by
            rw [hdk, Fin.succAbove_of_castSucc_lt _ _
              (Fin.lt_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega))]
          have h2 : d.succAbove k.succ = k.succ.succ := by
            rw [hdk, Fin.succAbove_of_le_castSucc _ _
              (Fin.le_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega))]
          have hval1 : (x (d.succAbove k.castSucc)).val = (x k.castSucc.castSucc).val := by
            rw [h1]
          have hval2 : (x (d.succAbove k.succ)).val = (x k.succ.succ).val := by
            rw [h2]
          by_cases hcond : (x k.castSucc.castSucc).val ≤ (x k.succ.succ).val
          · have hcond' : (x (d.succAbove k.castSucc)).val ≤ (x (d.succAbove k.succ)).val := by
              rwa [hval1, hval2]
            have hcond'' : (x (e.succAbove k).castSucc).val ≤ (x (e.succAbove k).succ).val :=
              hiff.mp hcond
            simp [hcond', hcond'']
          · have hcond' :
                ¬ ((x (d.succAbove k.castSucc)).val ≤ (x (d.succAbove k.succ)).val) := by
              rwa [hval1, hval2]
            have hcond'' :
                ¬ ((x (e.succAbove k).castSucc).val ≤ (x (e.succAbove k).succ).val) :=
              fun h ↦ hcond (hiff.mpr h)
            simp [hcond', hcond'']
        · have h1 : d.succAbove i.castSucc = i.castSucc.succ := by
            rw [hdk, Fin.succAbove_of_le_castSucc _ _
              (Fin.le_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega))]
          have h2 : d.succAbove i.succ = i.succ.succ := by
            rw [hdk, Fin.succAbove_of_le_castSucc _ _
              (Fin.le_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega))]
          have h3 : e.succAbove i = i.succ := by
            rcases he with rfl | rfl
            · exact Fin.succAbove_of_le_castSucc k.castSucc i
                (Fin.castSucc_le_castSucc_iff.mpr hki.le)
            · exact Fin.succAbove_of_le_castSucc k.succ i hki
          simp only [h1, h2, h3, hcs]
      rcases hcmp with h1 | h2
      · refine ⟨k.castSucc, hbody k.castSucc (Or.inl rfl) ?_⟩
        rw [Fin.succAbove_of_le_castSucc _ _ le_rfl]
        exact h1
      · refine ⟨k.succ, hbody k.succ (Or.inr rfl) ?_⟩
        rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ (i := k))]
        exact h2

/-- **Section 5.2, Step 2 (line 335)**: Deleting a single coordinate from $x$ induces at most
one deletion in its Tenengolts monotone signature $\alpha(x)$:
$\alpha(\mathrm{deleteAt}(x, d)) \in D_1(\alpha(x))$. -/
theorem tenengoltsSignature_deleteAt_mem_deletionBall {m q : ℕ}
    (x : Fin (m + 2) → ZMod q) (d : Fin (m + 2)) :
    tenengoltsSignature (TauCeti.deleteAt x d) ∈ deletionBall (tenengoltsSignature x) 1 := by
  rw [deletionBall_one_eq_range]
  obtain ⟨e, he⟩ := exists_tenengoltsSignature_deleteAt_eq x d
  exact ⟨e, he.symm⟩

private lemma uniform_step_direction {m q : ℕ} {x y : Fin (m + 2) → ZMod q}
    (hsig_iff : ∀ k : Fin (m + 1),
      (x k.castSucc).val ≤ (x k.succ).val ↔ (y k.castSucc).val ≤ (y k.succ).val)
    {a b : ℕ} (hshift : ∀ k : Fin (m + 1), a ≤ k.val → k.val < b → x k.succ = y k.castSucc)
    (r : ℕ) :
    ∀ a' : ℕ, a ≤ a' → a' + r = b → b < m + 2 →
      (∀ k : Fin (m + 1), a' ≤ k.val → k.val < b → (x k.castSucc).val ≤ (x k.succ).val) ∨
      (∀ k : Fin (m + 1), a' ≤ k.val → k.val < b → (x k.succ).val < (x k.castSucc).val) := by
  induction r with
  | zero =>
    intro a' _ hsum _
    left
    intro k hk1 hk2
    omega
  | succ r ih =>
    intro a' ha' hsum hb
    let k₀ : Fin (m + 1) := ⟨a', by omega⟩
    rcases ih (a' + 1) (by omega) (by omega) hb with hle | hgt
    · by_cases hk₀ : (x k₀.castSucc).val ≤ (x k₀.succ).val
      · left
        intro k hk1 hk2
        rcases eq_or_lt_of_le hk1 with heq | hlt
        · have hk_eq : k = k₀ := Fin.ext heq.symm
          rwa [hk_eq]
        · exact hle k (by omega) hk2
      · right
        intro k hk1 hk2
        rcases eq_or_lt_of_le hk1 with heq | hlt
        · have hk_eq : k = k₀ := Fin.ext heq.symm
          rw [hk_eq]
          exact Nat.lt_of_not_ge hk₀
        · exfalso
          let k₁ : Fin (m + 1) := ⟨a' + 1, by omega⟩
          have hk₁_le := hle k₁ (by simp [k₁]) (by simp [k₁]; omega)
          have hy₀ : (y k₀.succ).val < (y k₀.castSucc).val :=
            Nat.lt_of_not_ge (fun h ↦ hk₀ ((hsig_iff k₀).mpr h))
          have hk₀_succ : k₀.succ = k₁.castSucc := Fin.ext (by simp [k₀, k₁])
          rw [← hshift k₀ ha' (by simp [k₀]; omega), hk₀_succ,
            ← hshift k₁ (by simp [k₁]; omega) (by simp [k₁]; omega)] at hy₀
          omega
    · by_cases hk₀ : (x k₀.succ).val < (x k₀.castSucc).val
      · right
        intro k hk1 hk2
        rcases eq_or_lt_of_le hk1 with heq | hlt
        · have hk_eq : k = k₀ := Fin.ext heq.symm
          rwa [hk_eq]
        · exact hgt k (by omega) hk2
      · left
        intro k hk1 hk2
        rcases eq_or_lt_of_le hk1 with heq | hlt
        · have hk_eq : k = k₀ := Fin.ext heq.symm
          rw [hk_eq]
          exact Nat.le_of_not_gt hk₀
        · exfalso
          let k₁ : Fin (m + 1) := ⟨a' + 1, by omega⟩
          have hk₁_gt := hgt k₁ (by simp [k₁]) (by simp [k₁]; omega)
          have hy₀ := (hsig_iff k₀).mp (Nat.le_of_not_gt hk₀)
          have hk₀_succ : k₀.succ = k₁.castSucc := Fin.ext (by simp [k₀, k₁])
          rw [← hshift k₀ ha' (by simp [k₀]; omega), hk₀_succ,
            ← hshift k₁ (by simp [k₁]; omega) (by simp [k₁]; omega)] at hy₀
          omega

private lemma eq_of_tenengoltsSignature_eq_of_deleteAt_eq_of_le {m q : ℕ} (hq : 0 < q)
    {x y : Fin (m + 2) → ZMod q}
    (hsig : tenengoltsSignature x = tenengoltsSignature y)
    {d₁ d₂ : Fin (m + 2)} (hd : d₁ ≤ d₂) (hsym : x d₁ = y d₂)
    (hdel : TauCeti.deleteAt x d₁ = TauCeti.deleteAt y d₂) :
    x = y := by
  have hne : NeZero q := ⟨hq.ne'⟩
  have hsig_iff : ∀ k : Fin (m + 1),
      (x k.castSucc).val ≤ (x k.succ).val ↔ (y k.castSucc).val ≤ (y k.succ).val := by
    intro k
    have hk := congrFun hsig k
    simp only [tenengoltsSignature_apply] at hk
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    by_cases hx : (x k.castSucc).val ≤ (x k.succ).val <;>
      by_cases hy : (y k.castSucc).val ≤ (y k.succ).val <;>
      simp [hx, hy, h10] at hk ⊢
  have hlt_d1 : ∀ i : Fin (m + 2), i.val < d₁.val → x i = y i := by
    intro i hi
    let j : Fin (m + 1) := ⟨i.val, by omega⟩
    have hj_val : j.val = i.val := rfl
    have hj := congrFun hdel j
    simp only [TauCeti.deleteAt_apply, Fin.deleteIdx_succ] at hj
    have hj1 : j.castSucc < d₁ := Fin.lt_def.mpr hi
    have hj2 : j.castSucc < d₂ := Fin.lt_def.mpr (by simp only [Fin.val_castSucc]; omega)
    have h1 : d₁.succAbove j = i := by
      rw [Fin.succAbove_of_castSucc_lt _ _ hj1]
      exact Fin.ext rfl
    have h2 : d₂.succAbove j = i := by
      rw [Fin.succAbove_of_castSucc_lt _ _ hj2]
      exact Fin.ext rfl
    rwa [h1, h2] at hj
  have hgt_d2 : ∀ i : Fin (m + 2), d₂.val < i.val → x i = y i := by
    intro i hi
    let j : Fin (m + 1) := ⟨i.val - 1, by omega⟩
    have hj := congrFun hdel j
    simp only [TauCeti.deleteAt_apply, Fin.deleteIdx_succ] at hj
    have hj1 : d₁ ≤ j.castSucc := Fin.le_def.mpr (by simp [j]; omega)
    have hj2 : d₂ ≤ j.castSucc := Fin.le_def.mpr (by simp [j]; omega)
    have h1 : d₁.succAbove j = i := by
      rw [Fin.succAbove_of_le_castSucc _ _ hj1]
      exact Fin.ext (by simp [j]; omega)
    have h2 : d₂.succAbove j = i := by
      rw [Fin.succAbove_of_le_castSucc _ _ hj2]
      exact Fin.ext (by simp [j]; omega)
    rwa [h1, h2] at hj
  have hshift : ∀ k : Fin (m + 1), d₁.val ≤ k.val → k.val < d₂.val → x k.succ = y k.castSucc := by
    intro k hk1 hk2
    have hk := congrFun hdel k
    simp only [TauCeti.deleteAt_apply, Fin.deleteIdx_succ] at hk
    have h1 : d₁ ≤ k.castSucc := Fin.le_def.mpr hk1
    have h2 : k.castSucc < d₂ := Fin.lt_def.mpr hk2
    rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2] at hk
    exact hk
  have hmid : ∀ i : Fin (m + 2), d₁.val ≤ i.val → i.val ≤ d₂.val → x i = y d₂ := by
    rcases eq_or_lt_of_le (Fin.le_def.mp hd) with heq | hlt
    · intro i hi1 hi2
      have hid1 : i = d₁ := Fin.ext (by omega)
      rwa [hid1]
    · have hdir := uniform_step_direction hsig_iff hshift (d₂.val - d₁.val) d₁.val le_rfl
        (by omega) d₂.isLt
      rcases hdir with hle | hgt
      · have hinc_from : ∀ (r : ℕ) (i : Fin (m + 2))
            (_hi1 : d₁.val ≤ i.val) (hi2 : i.val + r ≤ d₂.val),
              (x i).val ≤ (x ⟨i.val + r, by { have := d₂.isLt; omega }⟩).val := by
          intro r
          induction r with
          | zero =>
            intro i _ _
            have h0 : (⟨i.val + 0, by omega⟩ : Fin (m + 2)) = i := Fin.ext rfl
            rw [h0]
          | succ r ih =>
            intro i hi1 hi2
            let k : Fin (m + 1) := ⟨i.val + r, by omega⟩
            have hk_cast : k.castSucc = ⟨i.val + r, by omega⟩ := Fin.ext rfl
            have hk_succ : k.succ = ⟨i.val + (r + 1), by omega⟩ := Fin.ext rfl
            have h1 := ih i hi1 (by omega)
            have h2 := hle k (by dsimp only [k]; omega) (by dsimp only [k]; omega)
            rw [hk_cast, hk_succ] at h2
            exact h1.trans h2
        let klast : Fin (m + 1) := ⟨d₂.val - 1, by omega⟩
        have hklast_val : klast.val = d₂.val - 1 := rfl
        have hklast_succ : klast.succ = d₂ :=
          Fin.ext (by simp only [Fin.val_succ]; omega)
        have hy_end : (x d₂).val ≤ (y d₂).val := by
          have hstep := (hsig_iff klast).mp (hle klast (by omega) (by omega))
          rw [← hshift klast (by omega) (by omega), hklast_succ] at hstep
          exact hstep
        intro i hi1 hi2
        have h1 := hinc_from (i.val - d₁.val) d₁ le_rfl (by omega)
        have h1_idx : (⟨d₁.val + (i.val - d₁.val), by { have := d₂.isLt; omega }⟩ :
            Fin (m + 2)) = i := Fin.ext (by dsimp only; omega)
        have h1' : (x d₁).val ≤ (x i).val := h1_idx ▸ h1
        have h2 := hinc_from (d₂.val - i.val) i hi1 (by omega)
        have h2_idx : (⟨i.val + (d₂.val - i.val), by { have := d₂.isLt; omega }⟩ :
            Fin (m + 2)) = d₂ := Fin.ext (by dsimp only; omega)
        have h2' : (x i).val ≤ (x d₂).val := h2_idx ▸ h2
        have hxd1_val : (x d₁).val = (y d₂).val := congrArg ZMod.val hsym
        exact ZMod.val_injective q (by omega)
      · exfalso
        have hdec_from : ∀ (r : ℕ) (hr : d₁.val + r ≤ d₂.val),
            (x ⟨d₁.val + r, by omega⟩).val ≤ (x d₁).val := by
          intro r
          induction r with
          | zero =>
            intro _
            have h0 : (⟨d₁.val + 0, by omega⟩ : Fin (m + 2)) = d₁ := Fin.ext rfl
            rw [h0]
          | succ r ih =>
            intro hr
            let k : Fin (m + 1) := ⟨d₁.val + r, by omega⟩
            have hk_cast : k.castSucc = ⟨d₁.val + r, by omega⟩ := Fin.ext rfl
            have hk_succ : k.succ = ⟨d₁.val + (r + 1), by omega⟩ := Fin.ext rfl
            have h1 := ih (by omega)
            have h2 := hgt k (by dsimp only [k]; omega) (by dsimp only [k]; omega)
            rw [hk_cast, hk_succ] at h2
            omega
        let klast : Fin (m + 1) := ⟨d₂.val - 1, by omega⟩
        have hklast_val : klast.val = d₂.val - 1 := rfl
        have hklast_succ : klast.succ = d₂ :=
          Fin.ext (by simp only [Fin.val_succ]; omega)
        have hklast_cast : klast.castSucc = ⟨d₁.val + (d₂.val - 1 - d₁.val), by omega⟩ :=
          Fin.ext (by simp only [Fin.val_castSucc]; omega)
        have hlast_gt : (x d₂).val < (x klast.castSucc).val := by
          have h := hgt klast (by omega) (by omega)
          rwa [hklast_succ] at h
        have hy_end : (y d₂).val < (x d₂).val := by
          have hnot := Nat.not_le_of_gt hlast_gt
          rw [← hklast_succ] at hnot
          have hy_not : ¬ ((y klast.castSucc).val ≤ (y klast.succ).val) :=
            fun h ↦ hnot ((hsig_iff klast).mpr h)
          rw [← hshift klast (by omega) (by omega), hklast_succ] at hy_not
          exact Nat.lt_of_not_ge hy_not
        have hle_mid := hdec_from (d₂.val - 1 - d₁.val) (by omega)
        rw [hklast_cast] at hlast_gt
        have hxd1_val : (x d₁).val = (y d₂).val := congrArg ZMod.val hsym
        omega
  ext i
  by_cases hi1 : i.val < d₁.val
  · exact hlt_d1 i hi1
  · by_cases hi2 : d₂.val < i.val
    · exact hgt_d2 i hi2
    · have hxi : x i = y d₂ := hmid i (by omega) (by omega)
      by_cases hid2 : i.val = d₂.val
      · have hid2_eq : i = d₂ := Fin.ext hid2
        rw [hid2_eq] at hxi ⊢
        exact hxi
      · let k : Fin (m + 1) := ⟨i.val, by omega⟩
        have hk_val : k.val = i.val := rfl
        have hk_cast : k.castSucc = i := Fin.ext rfl
        have hxk_succ : x k.succ = y d₂ :=
          hmid k.succ (by simp only [Fin.val_succ]; omega) (by simp only [Fin.val_succ]; omega)
        rw [hxi, ← hk_cast, ← hshift k (by omega) (by omega), hxk_succ]

/-- **Section 5.2, Step 3 (lines 336–337)**: Unique single-deletion recovery for Tenengolts's
(1984) $q$-ary code (`q > 0`): if `x, y ∈ tenengoltsCode n q a b` produce the same length-`n`
word after deleting coordinates `d₁` and `d₂`, then `x = y`. -/
theorem tenengoltsCode_single_deletion_unique {n q : ℕ} (hq : 0 < q)
    {a : ZMod (n + 1)} {b : ZMod q}
    {x y : Fin (n + 1) → ZMod q}
    (hx : x ∈ tenengoltsCode n q a b) (hy : y ∈ tenengoltsCode n q a b)
    {d₁ d₂ : Fin (n + 1)} (hdel : TauCeti.deleteAt x d₁ = TauCeti.deleteAt y d₂) :
    x = y := by
  have hsym := tenengoltsCode_deleted_symbol_eq hq hx hy hdel
  cases n with
  | zero =>
    ext i
    have hid1 : i = d₁ := Fin.ext (by omega)
    have hdd : d₁ = d₂ := Fin.ext (by omega)
    rw [hid1, hsym, hdd]
  | succ m =>
    obtain ⟨e₁, he₁⟩ := exists_tenengoltsSignature_deleteAt_eq x d₁
    obtain ⟨e₂, he₂⟩ := exists_tenengoltsSignature_deleteAt_eq y d₂
    have hsig_del :
        TauCeti.deleteAt (tenengoltsSignature x) e₁ =
          TauCeti.deleteAt (tenengoltsSignature y) e₂ := by
      rw [← he₁, ← he₂, hdel]
    have hsig_x : tenengoltsSignature x ∈ TauCeti.vtCode (m + 1) a := by
      rw [TauCeti.mem_vtCode_iff]
      exact (mem_vtCode_iff _ _ _).mp ((mem_tenengoltsCode_iff (m + 1) q a b x).mp hx).1
    have hsig_y : tenengoltsSignature y ∈ TauCeti.vtCode (m + 1) a := by
      rw [TauCeti.mem_vtCode_iff]
      exact (mem_vtCode_iff _ _ _).mp ((mem_tenengoltsCode_iff (m + 1) q a b y).mp hy).1
    have hsig := TauCeti.vtCode_single_deletion_unique hsig_x hsig_y hsig_del
    rcases le_total d₁ d₂ with hd | hd
    · exact eq_of_tenengoltsSignature_eq_of_deleteAt_eq_of_le hq hsig hd hsym hdel
    · exact (eq_of_tenengoltsSignature_eq_of_deleteAt_eq_of_le hq hsig.symm hd hsym.symm
        hdel.symm).symm

/-- **Section 5.2 (lines 317–337)**: For every `q > 0`, `a : ZMod (n + 1)`, and `b : ZMod q`,
`tenengoltsCode n q a b` is a 1-deletion error-correcting code. -/
theorem isEDeletionCode_tenengoltsCode (n q : ℕ) (hq : 0 < q) (a : ZMod (n + 1)) (b : ZMod q) :
    IsEDeletionCode (tenengoltsCode n q a b) 1 := by
  rw [isEDeletionCode_def]
  intro x hx y hy hne
  rw [Set.disjoint_left]
  intro z hzx hzy
  rw [deletionBall_one_eq_range] at hzx hzy
  obtain ⟨d₁, rfl⟩ := hzx
  obtain ⟨d₂, hd₂⟩ := hzy
  exact hne (tenengoltsCode_single_deletion_unique hq hx hy hd₂.symm)

/-! ### Section 6: Single $s$-bursty deletion codes and interleaved VT construction -/

/-- Delete a single contiguous burst of `s` symbols starting at index `j` from a length-`n`
word `x` (`s ≤ n`). -/
def burstDeleteAt {n s : ℕ} {α : Type*} (hs : s ≤ n) (x : Fin n → α) (j : Fin (n - s + 1)) :
    Fin (n - s) → α :=
  fun i ↦ x ⟨if i.val < j.val then i.val else i.val + s, by split_ifs <;> omega⟩

@[simp]
theorem burstDeleteAt_apply {n s : ℕ} {α : Type*} (hs : s ≤ n) (x : Fin n → α)
    (j : Fin (n - s + 1)) (i : Fin (n - s)) :
    burstDeleteAt hs x j i =
      x ⟨if i.val < j.val then i.val else i.val + s, by split_ifs <;> omega⟩ := by
  dsimp only [burstDeleteAt]

/-- **Section 6 (lines 341–343)**: A code `C ⊆ α^n` corrects a single $s$-bursty deletion if
distinct codewords cannot produce the same word after deleting any single contiguous block of `s`
symbols. -/
def IsBurstDeletionCode {n : ℕ} {α : Type*} (C : Set (Fin n → α)) (s : ℕ) (hs : s ≤ n) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ j₁ j₂ : Fin (n - s + 1),
    burstDeleteAt hs x j₁ = burstDeleteAt hs y j₂ → x = y

theorem isBurstDeletionCode_def {n : ℕ} {α : Type*} (C : Set (Fin n → α)) (s : ℕ)
    (hs : s ≤ n) :
    IsBurstDeletionCode C s hs ↔
      ∀ x ∈ C, ∀ y ∈ C, ∀ j₁ j₂ : Fin (n - s + 1),
        burstDeleteAt hs x j₁ = burstDeleteAt hs y j₂ → x = y :=
  Iff.rfl

/-- **Section 6 (line 342)**: The binary code `{0101, 1010}` of length `4`. -/
def burstExampleCode : Set (Fin 4 → ZMod 2) :=
  {![0, 1, 0, 1], ![1, 0, 1, 0]}

/-- **Section 6 (line 342)**: `{0101, 1010}` corrects any single burst deletion of size `2`. -/
theorem isBurstDeletionCode_burstExampleCode :
    IsBurstDeletionCode burstExampleCode 2 (by omega) := by
  rw [isBurstDeletionCode_def]
  intro x hx y hy j₁ j₂ hdel
  simp only [burstExampleCode, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rfl
  · fin_cases j₁ <;> fin_cases j₂ <;> exact absurd (congrFun hdel 0) (by decide)
  · fin_cases j₁ <;> fin_cases j₂ <;> exact absurd (congrFun hdel 0) (by decide)
  · rfl

/-- **Section 6 (line 342)**: `{0101, 1010}` does not correct a single deletion (`0101` and
`1010` both yield `101` upon deleting index `0` and index `3`, respectively). -/
theorem not_isEDeletionCode_burstExampleCode :
    ¬ IsEDeletionCode burstExampleCode 1 := by
  refine not_isEDeletionCode_one_of_deleteAt_eq
    (x := (![0, 1, 0, 1] : Fin 4 → ZMod 2)) (y := (![1, 0, 1, 0] : Fin 4 → ZMod 2))
    (by simp [burstExampleCode]) (by simp [burstExampleCode]) (by decide)
    (d₁ := 0) (d₂ := 3) ?_
  ext i
  fin_cases i <;> decide

/-! ### Section 6.1: Interleaved VT construction for $s$-bursty deletions -/

/-- **Section 6.1 (lines 350–355)**: Extract row `r : Fin s` (stride-`s` subsequence
$x_{r+1}, x_{s+r+1}, \dots, x_{(k-1)s+r+1}$) from a length-`s * k` word. -/
def interleavedRow (s k : ℕ) (x : Fin (s * k) → ZMod 2) (r : Fin s) : Fin k → ZMod 2 :=
  fun c ↦ x ⟨c.val * s + r.val, by nlinarith [c.isLt, r.isLt]⟩

@[simp]
theorem interleavedRow_apply (s k : ℕ) (x : Fin (s * k) → ZMod 2) (r : Fin s) (c : Fin k) :
    interleavedRow s k x r c =
      x ⟨c.val * s + r.val, by nlinarith [c.isLt, r.isLt]⟩ := by
  simp [interleavedRow]

/-- **Section 6.1 (lines 347–355)**: The interleaved VT code of length `s * k` whose `s`
stride-`s` rows each belong to `vtCode k a`. -/
def interleavedVTCode (s k : ℕ) (a : ZMod (k + 1)) : Set (Fin (s * k) → ZMod 2) :=
  {x | ∀ r : Fin s, interleavedRow s k x r ∈ vtCode k a}

@[simp]
theorem mem_interleavedVTCode_iff (s k : ℕ) (a : ZMod (k + 1))
    (x : Fin (s * k) → ZMod 2) :
    x ∈ interleavedVTCode s k a ↔ ∀ r : Fin s, interleavedRow s k x r ∈ vtCode k a :=
  Iff.rfl

/-- **Section 6.1 (lines 359–360)**: Deleting a contiguous burst of `s` symbols at index `j`
from `x : Fin (s * (m + 1)) → ZMod 2` induces a single deletion at column `(j + s - 1 - r) / s` in
each stride row `r : Fin s`, while preserving row alignment across the remaining `m` columns. -/
theorem interleavedRow_burstDeleteAt_eq_deleteAt {s m : ℕ} (hs : s ≤ s * (m + 1))
    (x : Fin (s * (m + 1)) → ZMod 2) (j : Fin (s * (m + 1) - s + 1)) (r : Fin s) :
    interleavedRow s m
        (fun idx : Fin (s * m) ↦
          burstDeleteAt hs x j
            (idx.cast (by
              have hmul : s * (m + 1) = s * m + s := by ring
              exact Nat.eq_sub_of_add_eq hmul.symm))) r =
      TauCeti.deleteAt (interleavedRow s (m + 1) x r)
        ⟨(j.val + s - 1 - r.val) / s,
          Nat.div_lt_of_lt_mul (by
            have hj := j.isLt
            have hr := r.isLt
            have hmul : s * (m + 1) = s * m + s := by ring
            omega)⟩ := by
  have hs_pos : 0 < s := Nat.zero_lt_of_lt r.isLt
  ext c
  simp only [interleavedRow_apply, burstDeleteAt_apply, Fin.val_cast, TauCeti.deleteAt_apply,
    Fin.deleteIdx_succ]
  let d : Fin (m + 1) :=
    ⟨(j.val + s - 1 - r.val) / s,
      Nat.div_lt_of_lt_mul (by
        have hj := j.isLt
        have hr := r.isLt
        have hmul : s * (m + 1) = s * m + s := by ring
        omega)⟩
  have hlt_iff : c.val < d.val ↔ c.val * s + r.val < j.val := by
    dsimp only [d]
    have hr := r.isLt
    have hmul_c : (c.val + 1) * s = c.val * s + s := by ring
    constructor
    · intro hcd
      have hle1 : (c.val + 1) * s ≤ ((j.val + s - 1 - r.val) / s) * s :=
        Nat.mul_le_mul_right s hcd
      have hle2 : ((j.val + s - 1 - r.val) / s) * s ≤ j.val + s - 1 - r.val :=
        Nat.div_mul_le_self (j.val + s - 1 - r.val) s
      have h12 : c.val * s + s ≤ j.val + s - 1 - r.val := by linarith [hle1, hle2, hmul_c]
      clear hle1 hle2 hmul_c
      omega
    · intro hlt
      by_contra hnot
      have hlt2 : j.val + s - 1 - r.val < ((j.val + s - 1 - r.val) / s + 1) * s := by
        rw [Nat.mul_comm ((j.val + s - 1 - r.val) / s + 1) s]
        exact Nat.lt_mul_div_succ (j.val + s - 1 - r.val) hs_pos
      have hle3 : ((j.val + s - 1 - r.val) / s + 1) * s ≤ (c.val + 1) * s :=
        Nat.mul_le_mul_right s (by omega)
      have h12 : j.val + s - 1 - r.val < c.val * s + s := by linarith [hlt2, hle3, hmul_c]
      clear hlt2 hle3 hmul_c
      omega
  by_cases hcd : c.val < d.val
  · have h1 : c.castSucc < d := Fin.lt_def.mpr hcd
    have h2 : c.val * s + r.val < j.val := hlt_iff.mp hcd
    rw [Fin.succAbove_of_castSucc_lt _ _ h1]
    refine congrArg x (Fin.ext ?_)
    simp only [Fin.val_castSucc, h2, ↓reduceIte]
  · have h1 : d ≤ c.castSucc := Fin.le_def.mpr (Nat.le_of_not_gt hcd)
    have h2 : ¬ (c.val * s + r.val < j.val) := fun h ↦ hcd (hlt_iff.mpr h)
    rw [Fin.succAbove_of_le_castSucc _ _ h1]
    refine congrArg x (Fin.ext ?_)
    simp only [Fin.val_succ, h2, ↓reduceIte]
    ring

/-- **Section 6.1 (lines 358–361)**: For all `s, k` with `s ≤ s * k` and any `a : ZMod (k + 1)`,
`interleavedVTCode s k a` corrects any single burst deletion of size `s`. -/
theorem isBurstDeletionCode_interleavedVTCode (s k : ℕ) (hs : s ≤ s * k)
    (a : ZMod (k + 1)) :
    IsBurstDeletionCode (interleavedVTCode s k a) s hs := by
  rw [isBurstDeletionCode_def]
  intro x hx y hy j₁ j₂ hdel
  cases s with
  | zero =>
    ext i
    exact Fin.elim0 (i.cast (Nat.zero_mul k))
  | succ s' =>
    have hs_pos : 0 < s' + 1 := Nat.succ_pos s'
    cases k with
    | zero =>
      simp only [Nat.mul_zero] at hs
      omega
    | succ m =>
      have hrow_eq : ∀ r : Fin (s' + 1),
          interleavedRow (s' + 1) (m + 1) x r = interleavedRow (s' + 1) (m + 1) y r := by
        intro r
        have hdel_r :
            TauCeti.deleteAt (interleavedRow (s' + 1) (m + 1) x r)
              ⟨(j₁.val + (s' + 1) - 1 - r.val) / (s' + 1),
                Nat.div_lt_of_lt_mul (by
                  have hj := j₁.isLt
                  have hr := r.isLt
                  have hmul : (s' + 1) * (m + 1) = (s' + 1) * m + (s' + 1) := by ring
                  omega)⟩ =
            TauCeti.deleteAt (interleavedRow (s' + 1) (m + 1) y r)
              ⟨(j₂.val + (s' + 1) - 1 - r.val) / (s' + 1),
                Nat.div_lt_of_lt_mul (by
                  have hj := j₂.isLt
                  have hr := r.isLt
                  have hmul : (s' + 1) * (m + 1) = (s' + 1) * m + (s' + 1) := by ring
                  omega)⟩ := by
          rw [← interleavedRow_burstDeleteAt_eq_deleteAt hs x j₁ r,
            ← interleavedRow_burstDeleteAt_eq_deleteAt hs y j₂ r]
          congr 2
          ext idx
          exact congrFun hdel (idx.cast (by
            have hmul : (s' + 1) * (m + 1) = (s' + 1) * m + (s' + 1) := by ring
            omega))
        have hxr : interleavedRow (s' + 1) (m + 1) x r ∈ TauCeti.vtCode (m + 1) a := by
          rw [TauCeti.mem_vtCode_iff]
          exact (mem_vtCode_iff _ _ _).mp
            ((mem_interleavedVTCode_iff (s' + 1) (m + 1) a x).mp hx r)
        have hyr : interleavedRow (s' + 1) (m + 1) y r ∈ TauCeti.vtCode (m + 1) a := by
          rw [TauCeti.mem_vtCode_iff]
          exact (mem_vtCode_iff _ _ _).mp
            ((mem_interleavedVTCode_iff (s' + 1) (m + 1) a y).mp hy r)
        exact TauCeti.vtCode_single_deletion_unique hxr hyr hdel_r
      ext idx
      let r : Fin (s' + 1) := ⟨idx.val % (s' + 1), Nat.mod_lt _ hs_pos⟩
      let c : Fin (m + 1) :=
        ⟨idx.val / (s' + 1),
          Nat.div_lt_of_lt_mul (by
            have hi := idx.isLt
            linarith)⟩
      have hidx : (⟨c.val * (s' + 1) + r.val, by nlinarith [c.isLt, r.isLt]⟩ :
          Fin ((s' + 1) * (m + 1))) = idx := by
        apply Fin.ext
        dsimp only [c, r]
        rw [Nat.mul_comm]
        exact Nat.div_add_mod idx.val (s' + 1)
      have hrc := congrFun (hrow_eq r) c
      simp only [interleavedRow_apply, hidx] at hrc
      exact hrc

/-- **Section 6.1 (line 361)**: `interleavedVTCode 2 3 0` corrects any single 2-bursty
deletion, yet fails to correct a single deletion (`010001` and `100010` both belong to the code
and yield `10001` upon deleting index `0` and index `5`, respectively). -/
theorem not_isEDeletionCode_interleavedVTCode_two_three :
    ¬ IsEDeletionCode (interleavedVTCode 2 3 0) 1 := by
  refine not_isEDeletionCode_one_of_deleteAt_eq
    (x := (![0, 1, 0, 0, 0, 1] : Fin (2 * 3) → ZMod 2))
    (y := (![1, 0, 0, 0, 1, 0] : Fin (2 * 3) → ZMod 2))
    ?_ ?_ (by decide) (d₁ := 0) (d₂ := 5) ?_
  · rw [mem_interleavedVTCode_iff]
    intro r
    fin_cases r <;> simp only [mem_vtCode_iff] <;> decide
  · rw [mem_interleavedVTCode_iff]
    intro r
    fin_cases r <;> simp only [mem_vtCode_iff] <;> decide
  · ext i
    fin_cases i <;> decide

end Papers.arxiv_1906_07887
