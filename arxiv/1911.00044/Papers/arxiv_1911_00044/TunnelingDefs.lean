module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uwe Baier, Thomas Büchler, Enno Ohlebusch,
   Pascal Weber, "Edge minimization in de Bruijn graphs", arXiv:1911.00044,
   https://arxiv.org/abs/1911.00044. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1911_00044.Algorithm2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.FinRange

/-!
# BWT Tunneling Definitions and Algorithm 3 (`arXiv:1911.00044`, Section 5)

This module formalizes the BWT tunneling primitives of Baier, Büchler, Ohlebusch, and Weber,
*Edge minimization in de Bruijn graphs* (`arXiv:1911.00044`, Section 5):

## Main definitions

* `lfIter`: the `x`-fold LF-mapping `LF^x[i]` for `x : ℤ` (Definition 6, `main.tex:1187-1194`).
* `PrefixInterval`, `IsPrefixInterval`: `⟨w, [i, j]⟩` prefix intervals (Definition 7,
  `main.tex:1196-1202`), plus `IsSelfDisjointPrefixInterval` for non-overlapping columns.
* `prefixIntervalCells`, `AreDisjointPrefixIntervals`, `TunneledBWT`, `tunnelBWT`:
  disjoint prefix intervals and the 3-step tunneling procedure (Definition 8,
  `main.tex:1209-1224`).
* `altTunnelDIn`, `altTunnelDOut`, `altTunnelBWT`: the alternative tunneling formulation
  (`main.tex:1445-1456`).
* `alg3Phase1`, `alg3Compact`, `alg3BuildTunneledBWT`, `alg3BuildTunneledBWTWithTerm`:
  Algorithm 3 (`alg:tbwt_from_nodebounds`, `main.tex:1476-1533`) constructing a tunneled BWT
  directly from the FM-index and node-boundary bitvector `B`.

## Main results

* `lfIter_prefixInterval_contiguous`: for a valid prefix interval `⟨w, [i, j]⟩`, `LF^m` maps
  `[i, j]` order-preservingly and contiguously for every `0 ≤ m ≤ w`.
* `altTunnelBWT_eq_tunnelBWT`: exact equivalence of the alternative tunneling process and
  Definition 8 (`main.tex:1453-1454`).
* `length_tunnelBWT`: exact length formula `|L'| = |D_out| = |D_in| = |S| - ∑ w_l * (j_l - i_l)`
  for disjoint self-disjoint prefix intervals.

## References

* Uwe Baier, Thomas Büchler, Enno Ohlebusch, and Pascal Weber, *Edge minimization in de Bruijn
  graphs*, `arXiv:1911.00044` (2019), Section 5.
-/

public section

namespace Papers.arxiv_1911_00044

open Cslib.Algorithms.Lean.BurrowsWheeler List

variable {α : Type*} [LinearOrder α]

/-! ## Definition 6: Iterated LF-mapping `LF^x[i]` (`main.tex:1187-1194`) -/

/-- The `x`-fold LF-mapping `LF^x[i]` on `Fin S.length` for `x : ℤ`
(Definition 6, `def:lfmapping`, `main.tex:1187-1194`). -/
noncomputable def lfIter (S : List α) (hS : IsNullTerminated S)
    (x : ℤ) (i : Fin S.length) : Fin S.length :=
  (lfPerm S hS ^ x) i

/-- `LF^0[i] = i`. -/
@[simp]
theorem lfIter_zero (S : List α) (hS : IsNullTerminated S) (i : Fin S.length) :
    lfIter S hS 0 i = i := by
  simp [lfIter]

/-- `LF^1[i] = LF[i]`. -/
@[simp]
theorem lfIter_one (S : List α) (hS : IsNullTerminated S) (i : Fin S.length) :
    lfIter S hS 1 i = lfPerm S hS i := by
  simp [lfIter]

/-- `LF^{-1}[i] = LF⁻¹[i]`. -/
@[simp]
theorem lfIter_neg_one (S : List α) (hS : IsNullTerminated S) (i : Fin S.length) :
    lfIter S hS (-1) i = (lfPerm S hS).symm i := by
  simp [lfIter]

/-- Group-action composition law `LF^{x + y}[i] = LF^x[LF^y[i]]`. -/
theorem lfIter_add (S : List α) (hS : IsNullTerminated S) (x y : ℤ) (i : Fin S.length) :
    lfIter S hS (x + y) i = lfIter S hS x (lfIter S hS y i) := by
  simp [lfIter, zpow_add]

/-- Successor step `LF^{m + 1}[i] = LF[LF^m[i]]` for `m : ℕ`. -/
theorem lfIter_natCast_succ (S : List α) (hS : IsNullTerminated S) (m : ℕ) (i : Fin S.length) :
    lfIter S hS ((m + 1 : ℕ) : ℤ) i = lfPerm S hS (lfIter S hS (m : ℤ) i) := by
  rw [Int.natCast_add, Int.natCast_one, add_comm, lfIter_add, lfIter_one]

/-- `LF^x` is injective for every `x : ℤ`. -/
theorem lfIter_injective (S : List α) (hS : IsNullTerminated S) (x : ℤ) :
    Function.Injective (lfIter S hS x) :=
  (lfPerm S hS ^ x).injective

/-- `LF^x` is bijective for every `x : ℤ`. -/
theorem lfIter_bijective (S : List α) (hS : IsNullTerminated S) (x : ℤ) :
    Function.Bijective (lfIter S hS x) :=
  (lfPerm S hS ^ x).bijective

/-- `L[LF^{-1}[i]]` equals the first character of row `i` of `bwtMatrix S` (`main.tex:1206`). -/
theorem bwtLast_lfIter_neg_one_eq_head? (S : List α) (hS : IsNullTerminated S)
    (i : Fin S.length) :
    some ((bwtLast S)[(lfIter S hS (-1) i).1]'
        (by rw [length_bwtLast]; exact (lfIter S hS (-1) i).2)) =
      ((bwtMatrix S)[i.1]'(by rw [length_bwtMatrix hS.ne_nil]; exact i.2)).head? := by
  have h := head?_bwtMatrix_lfPerm S hS (lfIter S hS (-1) i)
  have hcancel : lfPerm S hS (lfIter S hS (-1) i) = i := by
    rw [lfIter_neg_one, Equiv.apply_symm_apply]
  simpa [hcancel] using h.symm

/-- Rotating row `LF^m[i]` of `bwtMatrix S` left by `m` yields row `i`. -/
theorem rotate_bwtMatrix_lfIter (S : List α) (hS : IsNullTerminated S) (m : ℕ)
    (i : Fin S.length) :
    ((bwtMatrix S)[(lfIter S hS (m : ℤ) i).1]'
        (by rw [length_bwtMatrix hS.ne_nil]; exact (lfIter S hS (m : ℤ) i).2)).rotate m =
      (bwtMatrix S)[i.1]'(by rw [length_bwtMatrix hS.ne_nil]; exact i.2) := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    have hq : lfIter S hS ((m + 1 : ℕ) : ℤ) i = lfIter S hS (m : ℤ) (lfPerm S hS i) := by
      rw [Int.natCast_add, Int.natCast_one, lfIter_add, lfIter_one]
    simp only [hq, ← List.rotate_rotate, ih (lfPerm S hS i), rotate_one_bwtMatrix_lfPerm]

/-! ## Definition 7: Prefix intervals (`main.tex:1196-1202`) -/

/-- A candidate prefix interval `⟨width, [lb, rb]⟩` in 0-based BWT coordinates
(Definition 7, `def:prefixintervals`, `main.tex:1196-1202`). -/
@[ext]
structure PrefixInterval where
  /-- The width `w ≥ 0` (number of backward LF steps of equal preceding characters). -/
  width : ℕ
  /-- 0-based left boundary `i` of the interval `[i, j]`. -/
  lb : ℕ
  /-- 0-based right boundary `j` of the interval `[i, j]`. -/
  rb : ℕ
  deriving DecidableEq, Repr

/-- `IsPrefixInterval S hS pi` states that `pi = ⟨w, [i, j]⟩` is a valid prefix interval in
`bwtLast S` (Definition 7, `def:prefixintervals`, `main.tex:1196-1202`): `[i, j] ⊆ [0, |S|)` and
`L[LF^x[i]] = L[LF^x[i + 1]] = … = L[LF^x[j]]` for all `-1 ≤ x < w`. -/
def IsPrefixInterval (S : List α) (hS : IsNullTerminated S) (pi : PrefixInterval) : Prop :=
  pi.lb ≤ pi.rb ∧ pi.rb < S.length ∧
    ∀ x : ℤ, -1 ≤ x → x < pi.width →
      ∀ (y₁ y₂ : Fin S.length), pi.lb ≤ y₁.1 → y₁.1 ≤ pi.rb →
        pi.lb ≤ y₂.1 → y₂.1 ≤ pi.rb →
        (bwtLast S)[(lfIter S hS x y₁).1]'(by rw [length_bwtLast]; exact (lfIter S hS x y₁).2) =
        (bwtLast S)[(lfIter S hS x y₂).1]'(by rw [length_bwtLast]; exact (lfIter S hS x y₂).2)

/-- Equation lemma for `IsPrefixInterval`. -/
theorem isPrefixInterval_iff (S : List α) (hS : IsNullTerminated S) (pi : PrefixInterval) :
    IsPrefixInterval S hS pi ↔
      pi.lb ≤ pi.rb ∧ pi.rb < S.length ∧
        ∀ x : ℤ, -1 ≤ x → x < pi.width →
          ∀ (y₁ y₂ : Fin S.length), pi.lb ≤ y₁.1 → y₁.1 ≤ pi.rb →
            pi.lb ≤ y₂.1 → y₂.1 ≤ pi.rb →
            (bwtLast S)[(lfIter S hS x y₁).1]'(by rw [length_bwtLast]; exact (lfIter S hS x y₁).2) =
            (bwtLast S)[(lfIter S hS x y₂).1]'(by rw [length_bwtLast]; exact (lfIter S hS x y₂).2)
    := by
  rfl

/-- Contiguity of iterated LF on a valid prefix interval: for `0 ≤ m ≤ pi.width` and
`0 ≤ t ≤ pi.rb - pi.lb`, `LF^m[pi.lb + t] = LF^m[pi.lb] + t`. -/
theorem lfIter_prefixInterval_contiguous {S : List α} {hS : IsNullTerminated S}
    {pi : PrefixInterval} (hpi : IsPrefixInterval S hS pi) {m : ℕ} (hm : m ≤ pi.width)
    {t : ℕ} (ht : t ≤ pi.rb - pi.lb) :
    (lfIter S hS (m : ℤ) ⟨pi.lb + t, by have := hpi.1; have := hpi.2.1; omega⟩).1 =
      (lfIter S hS (m : ℤ) ⟨pi.lb, by have := hpi.1; have := hpi.2.1; omega⟩).1 + t := by
  have hlb_le := hpi.1
  have hrb_lt := hpi.2.1
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    have hm_lt : m < pi.width := by omega
    have hprev : ∀ (s : ℕ) (hs : s ≤ pi.rb - pi.lb),
        (lfIter S hS (m : ℤ) ⟨pi.lb + s, by omega⟩).1 =
          (lfIter S hS (m : ℤ) ⟨pi.lb, by omega⟩).1 + s :=
      fun s hs => ih (by omega) hs
    let r₀ : Fin S.length := lfIter S hS (m : ℤ) ⟨pi.lb, by omega⟩
    let c : α := (bwtLast S)[r₀.1]'(by rw [length_bwtLast]; exact r₀.2)
    have hL_eq : ∀ (s : ℕ) (hs : s ≤ pi.rb - pi.lb),
        (bwtLast S)[r₀.1 + s]'(by
          rw [length_bwtLast]
          have h := (lfIter S hS (m : ℤ) ⟨pi.lb + s, by omega⟩).2
          rwa [hprev s hs] at h) = c := by
      intro s hs
      have h1 := hpi.2.2 (m : ℤ) (by omega) (by omega)
        ⟨pi.lb + s, by omega⟩ ⟨pi.lb, by omega⟩ (by simp only; omega) (by simp only; omega)
        le_rfl (by simp only; omega)
      have hidx : (lfIter S hS (m : ℤ) ⟨pi.lb + s, by omega⟩).1 = r₀.1 + s := hprev s hs
      simpa [r₀, c, hidx] using h1
    have hrank_add : ∀ s ≤ pi.rb - pi.lb, bwtRank S c (r₀.1 + s) = bwtRank S c r₀.1 + s := by
      intro s
      induction s with
      | zero => intro _; simp
      | succ s ihs =>
        intro hs
        have hlt_n : r₀.1 + s < S.length := by
          have h := (lfIter S hS (m : ℤ) ⟨pi.lb + s, by omega⟩).2
          rw [hprev s (by omega)] at h; exact h
        rw [show r₀.1 + (s + 1) = (r₀.1 + s) + 1 by omega, bwtRank_succ S c hlt_n,
          hL_eq s (by omega)]
        simp [ihs (by omega)]; omega
    rw [lfIter_natCast_succ, lfIter_natCast_succ,
      lfPerm_val_eq_cArray_add_bwtRank, lfPerm_val_eq_cArray_add_bwtRank]
    have hrt : (lfIter S hS (m : ℤ) ⟨pi.lb + t, by omega⟩).1 = r₀.1 + t := hprev t ht
    have hLt : (bwtLast S)[(lfIter S hS (m : ℤ) ⟨pi.lb + t, by omega⟩).1]'
        (by rw [length_bwtLast]; exact (lfIter S hS (m : ℤ) ⟨pi.lb + t, by omega⟩).2) = c := by
      simpa [hrt] using hL_eq t ht
    simp only [hLt]
    rw [hrt, hrank_add t ht]
    change cArray S c + (bwtRank S c r₀.1 + t) = cArray S c + bwtRank S c r₀.1 + t
    omega

/-- The `x`-th column `{ LF^x[y] | pi.lb ≤ y ≤ pi.rb }` of a prefix interval `pi`. -/
noncomputable def prefixIntervalCol (S : List α) (hS : IsNullTerminated S)
    (pi : PrefixInterval) (x : ℕ) : Finset (Fin S.length) :=
  ((Finset.univ : Finset (Fin S.length)).filter fun y => pi.lb ≤ y.1 ∧ y.1 ≤ pi.rb).image
    (lfIter S hS (x : ℤ))

/-- Membership characterization for `prefixIntervalCol`. -/
theorem mem_prefixIntervalCol_iff {S : List α} {hS : IsNullTerminated S}
    {pi : PrefixInterval} {x : ℕ} {p : Fin S.length} :
    p ∈ prefixIntervalCol S hS pi x ↔
      ∃ y : Fin S.length, pi.lb ≤ y.1 ∧ y.1 ≤ pi.rb ∧ lfIter S hS (x : ℤ) y = p := by
  simp [prefixIntervalCol, and_assoc]

/-- A prefix interval `pi` is *self-disjoint* if its columns `x = 0, …, pi.width` are pairwise
disjoint (automatically satisfied by every prefix interval arising from a simple fusible path). -/
def IsSelfDisjointPrefixInterval (S : List α) (hS : IsNullTerminated S)
    (pi : PrefixInterval) : Prop :=
  IsPrefixInterval S hS pi ∧
    ∀ x₁ ≤ pi.width, ∀ x₂ ≤ pi.width, x₁ ≠ x₂ →
      Disjoint (prefixIntervalCol S hS pi x₁) (prefixIntervalCol S hS pi x₂)

/-- Equation lemma for `IsSelfDisjointPrefixInterval`. -/
theorem isSelfDisjointPrefixInterval_iff (S : List α) (hS : IsNullTerminated S)
    (pi : PrefixInterval) :
    IsSelfDisjointPrefixInterval S hS pi ↔
      IsPrefixInterval S hS pi ∧
        ∀ x₁ ≤ pi.width, ∀ x₂ ≤ pi.width, x₁ ≠ x₂ →
          Disjoint (prefixIntervalCol S hS pi x₁) (prefixIntervalCol S hS pi x₂) := by
  rfl

/-! ## Definition 8: Disjoint prefix intervals and tunneling (`main.tex:1209-1224`) -/

/-- The cell set `N_l = { LF^x[y] | i_l ≤ y ≤ j_l, 0 ≤ x ≤ w_l }` of a prefix interval
(Definition 8, `def:tunneling`, `main.tex:1212`). -/
noncomputable def prefixIntervalCells (S : List α) (hS : IsNullTerminated S)
    (pi : PrefixInterval) : Finset (Fin S.length) :=
  (((Finset.univ : Finset (Fin S.length)).filter fun y => pi.lb ≤ y.1 ∧ y.1 ≤ pi.rb) ×ˢ
    Finset.range (pi.width + 1)).image fun pair => lfIter S hS (pair.2 : ℤ) pair.1

/-- Membership characterization for `prefixIntervalCells`. -/
theorem mem_prefixIntervalCells_iff {S : List α} {hS : IsNullTerminated S}
    {pi : PrefixInterval} {p : Fin S.length} :
    p ∈ prefixIntervalCells S hS pi ↔
      ∃ (y : Fin S.length) (x : ℕ),
        pi.lb ≤ y.1 ∧ y.1 ≤ pi.rb ∧ x ≤ pi.width ∧ lfIter S hS (x : ℤ) y = p := by
  simp only [prefixIntervalCells, Finset.mem_image, Finset.mem_product, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_range, Nat.lt_succ_iff, Prod.exists]
  constructor
  · rintro ⟨y, x, ⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨y, x, h1, h2, h3, h4⟩
  · rintro ⟨y, x, h1, h2, h3, h4⟩; exact ⟨y, x, ⟨⟨h1, h2⟩, h3⟩, h4⟩

/-- A finite set of prefix intervals is *disjoint* if each is a valid prefix interval and their
cell sets `N_l` are pairwise disjoint (Definition 8, `def:tunneling`, `main.tex:1210-1212`). -/
def AreDisjointPrefixIntervals (S : List α) (hS : IsNullTerminated S)
    (pis : Finset PrefixInterval) : Prop :=
  (∀ pi ∈ pis, IsPrefixInterval S hS pi) ∧
    (pis : Set PrefixInterval).PairwiseDisjoint (prefixIntervalCells S hS)

/-- Equation lemma for `AreDisjointPrefixIntervals`. -/
theorem areDisjointPrefixIntervals_iff (S : List α) (hS : IsNullTerminated S)
    (pis : Finset PrefixInterval) :
    AreDisjointPrefixIntervals S hS pis ↔
      (∀ pi ∈ pis, IsPrefixInterval S hS pi) ∧
        (pis : Set PrefixInterval).PairwiseDisjoint (prefixIntervalCells S hS) := by
  rfl

/-- A tunneled BWT consists of the shortened BWT string `L` together with auxiliary boundary
bitvectors `d_out` and `d_in` (Definition 8, `def:tunneling`, `main.tex:1214-1224`). -/
@[ext]
structure TunneledBWT (α : Type*) where
  /-- The tunneled BWT last-column string `L`. -/
  bwtL : List α
  /-- The outgoing-tunnel boundary bitvector `d_out`. -/
  dOut : List Bool
  /-- The incoming-tunnel boundary bitvector `d_in`. -/
  dIn : List Bool
  deriving DecidableEq, Repr

/-- Step 1 of Definition 8 for `d_in`: `false` at `i_l + 1 .. j_l` of any `pi ∈ pis`, `true`
otherwise (`main.tex:1217`). -/
def tunnelStep1DIn (S : List α) (_hS : IsNullTerminated S)
    (pis : Finset PrefixInterval) (p : Fin S.length) : Bool :=
  !decide (∃ pi ∈ pis, pi.lb < p.1 ∧ p.1 ≤ pi.rb)

/-- Step 1 of Definition 8 for `d_out`: `false` at `LF^{w_l}[i_l + 1 .. j_l]` of any `pi ∈ pis`,
`true` otherwise (`main.tex:1218`). -/
noncomputable def tunnelStep1DOut (S : List α) (hS : IsNullTerminated S)
    (pis : Finset PrefixInterval) (p : Fin S.length) : Bool :=
  !decide (∃ pi ∈ pis, ∃ y : Fin S.length,
    pi.lb < y.1 ∧ y.1 ≤ pi.rb ∧ lfIter S hS (pi.width : ℤ) y = p)

/-- Step 2 of Definition 8 for `L` and `d_out`: marks `LF^x[y]` for `i_l < y ≤ j_l` and
`0 ≤ x < w_l` (`main.tex:1220`). -/
noncomputable def tunnelMarkedL (S : List α) (hS : IsNullTerminated S)
    (pis : Finset PrefixInterval) (p : Fin S.length) : Bool :=
  decide (∃ pi ∈ pis, ∃ y : Fin S.length, ∃ x ∈ Finset.range pi.width,
    pi.lb < y.1 ∧ y.1 ≤ pi.rb ∧ lfIter S hS (x : ℤ) y = p)

/-- Step 2 of Definition 8 for `d_in`: marks `LF^{x + 1}[y]` for `i_l < y ≤ j_l` and
`0 ≤ x < w_l` (`main.tex:1220`). -/
noncomputable def tunnelMarkedDIn (S : List α) (hS : IsNullTerminated S)
    (pis : Finset PrefixInterval) (p : Fin S.length) : Bool :=
  decide (∃ pi ∈ pis, ∃ y : Fin S.length, ∃ x ∈ Finset.range pi.width,
    pi.lb < y.1 ∧ y.1 ≤ pi.rb ∧ lfIter S hS ((x + 1 : ℕ) : ℤ) y = p)

/-- Step 3 of Definition 8 (`def:tunneling`, `main.tex:1209-1224`): tunnel `bwtLast S` along a
set `pis` of prefix intervals by removing all marked entries from `L`, `d_out`, and `d_in`. -/
noncomputable def tunnelBWT (S : List α) (hS : IsNullTerminated S)
    (pis : Finset PrefixInterval) : TunneledBWT α where
  bwtL := ((List.finRange S.length).filter fun p => !tunnelMarkedL S hS pis p).map fun p =>
    (bwtLast S)[p.1]'(by rw [length_bwtLast]; exact p.2)
  dOut := ((List.finRange S.length).filter fun p => !tunnelMarkedL S hS pis p).map
    (tunnelStep1DOut S hS pis)
  dIn := ((List.finRange S.length).filter fun p => !tunnelMarkedDIn S hS pis p).map
    (tunnelStep1DIn S hS pis)

/-- Equation lemma for `(tunnelBWT S hS pis).bwtL`. -/
theorem tunnelBWT_bwtL (S : List α) (hS : IsNullTerminated S) (pis : Finset PrefixInterval) :
    (tunnelBWT S hS pis).bwtL =
      ((List.finRange S.length).filter fun p => !tunnelMarkedL S hS pis p).map fun p =>
        (bwtLast S)[p.1]'(by rw [length_bwtLast]; exact p.2) := by
  rfl

/-- Equation lemma for `(tunnelBWT S hS pis).dOut`. -/
theorem tunnelBWT_dOut (S : List α) (hS : IsNullTerminated S) (pis : Finset PrefixInterval) :
    (tunnelBWT S hS pis).dOut =
      ((List.finRange S.length).filter fun p => !tunnelMarkedL S hS pis p).map
        (tunnelStep1DOut S hS pis) := by
  rfl

/-- Equation lemma for `(tunnelBWT S hS pis).dIn`. -/
theorem tunnelBWT_dIn (S : List α) (hS : IsNullTerminated S) (pis : Finset PrefixInterval) :
    (tunnelBWT S hS pis).dIn =
      ((List.finRange S.length).filter fun p => !tunnelMarkedDIn S hS pis p).map
        (tunnelStep1DIn S hS pis) := by
  rfl

/-! ## Alternative tunneling formulation (`main.tex:1445-1456`) -/

/-- Alternative tunneling bitvector `d_in`: clears start and intermediate non-top entries
`LF^x[y]` (`i_l < y ≤ j_l`, `0 ≤ x < w_l`) (`main.tex:1447-1448`). -/
noncomputable def altTunnelDIn (S : List α) (hS : IsNullTerminated S)
    (pis : Finset PrefixInterval) (p : Fin S.length) : Bool :=
  !tunnelMarkedL S hS pis p

/-- Alternative tunneling bitvector `d_out`: clears end and intermediate non-top entries
`LF^{x + 1}[y]` (`i_l < y ≤ j_l`, `0 ≤ x < w_l`) (`main.tex:1448-1449`). -/
noncomputable def altTunnelDOut (S : List α) (hS : IsNullTerminated S)
    (pis : Finset PrefixInterval) (p : Fin S.length) : Bool :=
  !tunnelMarkedDIn S hS pis p

/-- Alternative tunneling construction (`main.tex:1445-1456`): remove `L[i]` and `d_out[i]` where
`d_in[i] = 0`, and remove `d_in[i]` where `d_out[i] = 0`. -/
noncomputable def altTunnelBWT (S : List α) (hS : IsNullTerminated S)
    (pis : Finset PrefixInterval) : TunneledBWT α where
  bwtL := ((List.finRange S.length).filter fun p => altTunnelDIn S hS pis p).map fun p =>
    (bwtLast S)[p.1]'(by rw [length_bwtLast]; exact p.2)
  dOut := ((List.finRange S.length).filter fun p => altTunnelDIn S hS pis p).map
    (altTunnelDOut S hS pis)
  dIn := ((List.finRange S.length).filter fun p => altTunnelDOut S hS pis p).map
    (altTunnelDIn S hS pis)

/-- Equation lemma for `(altTunnelBWT S hS pis).bwtL`. -/
theorem altTunnelBWT_bwtL (S : List α) (hS : IsNullTerminated S) (pis : Finset PrefixInterval) :
    (altTunnelBWT S hS pis).bwtL =
      ((List.finRange S.length).filter fun p => altTunnelDIn S hS pis p).map fun p =>
        (bwtLast S)[p.1]'(by rw [length_bwtLast]; exact p.2) := by
  rfl

/-- Equation lemma for `(altTunnelBWT S hS pis).dOut`. -/
theorem altTunnelBWT_dOut (S : List α) (hS : IsNullTerminated S) (pis : Finset PrefixInterval) :
    (altTunnelBWT S hS pis).dOut =
      ((List.finRange S.length).filter fun p => altTunnelDIn S hS pis p).map
        (altTunnelDOut S hS pis) := by
  rfl

/-- Equation lemma for `(altTunnelBWT S hS pis).dIn`. -/
theorem altTunnelBWT_dIn (S : List α) (hS : IsNullTerminated S) (pis : Finset PrefixInterval) :
    (altTunnelBWT S hS pis).dIn =
      ((List.finRange S.length).filter fun p => altTunnelDOut S hS pis p).map
        (altTunnelDIn S hS pis) := by
  rfl

/-- Equation lemma for `altTunnelDIn`. -/
theorem altTunnelDIn_eq_true_iff (S : List α) (hS : IsNullTerminated S)
    (pis : Finset PrefixInterval) (p : Fin S.length) :
    altTunnelDIn S hS pis p = true ↔
      ¬ ∃ pi ∈ pis, ∃ (y : Fin S.length) (x : ℕ),
        pi.lb < y.1 ∧ y.1 ≤ pi.rb ∧ x < pi.width ∧ lfIter S hS (x : ℤ) y = p := by
  simp only [altTunnelDIn, tunnelMarkedL, Bool.not_eq_true', decide_eq_false_iff_not,
    Finset.mem_range]
  constructor <;> intro h <;> rintro ⟨pi, hpi, y, x, h1, h2, h3, h4⟩
  · exact h ⟨pi, hpi, y, x, h3, h1, h2, h4⟩
  · exact h ⟨pi, hpi, y, x, h2, h3, h1, h4⟩

/-- Equation lemma for `altTunnelDOut`. -/
theorem altTunnelDOut_eq_true_iff (S : List α) (hS : IsNullTerminated S)
    (pis : Finset PrefixInterval) (p : Fin S.length) :
    altTunnelDOut S hS pis p = true ↔
      ¬ ∃ pi ∈ pis, ∃ (y : Fin S.length) (x : ℕ),
        pi.lb < y.1 ∧ y.1 ≤ pi.rb ∧ x < pi.width ∧ lfIter S hS ((x + 1 : ℕ) : ℤ) y = p := by
  simp only [altTunnelDOut, tunnelMarkedDIn, Bool.not_eq_true', decide_eq_false_iff_not,
    Finset.mem_range]
  constructor <;> intro h <;> rintro ⟨pi, hpi, y, x, h1, h2, h3, h4⟩
  · exact h ⟨pi, hpi, y, x, h3, h1, h2, h4⟩
  · exact h ⟨pi, hpi, y, x, h2, h3, h1, h4⟩

/-- **Equivalence of alternative tunneling and Definition 8 (`main.tex:1453-1454`)**:
for any finite set `pis` of positive-width prefix intervals (`1 ≤ pi.width`),
`altTunnelBWT S hS pis = tunnelBWT S hS pis`. -/
theorem altTunnelBWT_eq_tunnelBWT (S : List α) (hS : IsNullTerminated S)
    {pis : Finset PrefixInterval} (hw : ∀ pi ∈ pis, 1 ≤ pi.width) :
    altTunnelBWT S hS pis = tunnelBWT S hS pis := by
  ext1
  · rfl
  · change ((List.finRange S.length).filter fun p => !tunnelMarkedL S hS pis p).map
        (altTunnelDOut S hS pis) =
      ((List.finRange S.length).filter fun p => !tunnelMarkedL S hS pis p).map
        (tunnelStep1DOut S hS pis)
    refine List.map_congr_left fun p hp => ?_
    have hnotL : ¬ ∃ pi ∈ pis, ∃ (y : Fin S.length) (x : ℕ),
        pi.lb < y.1 ∧ y.1 ≤ pi.rb ∧ x < pi.width ∧ lfIter S hS (x : ℤ) y = p :=
      (altTunnelDIn_eq_true_iff S hS pis p).mp (List.mem_filter.mp hp).2
    apply Bool.eq_iff_iff.mpr
    rw [altTunnelDOut_eq_true_iff]
    simp only [tunnelStep1DOut, Bool.not_eq_true', decide_eq_false_iff_not, not_iff_not]
    constructor
    · rintro ⟨pi, hpi, y, x, hlb, hrb, hx, heq⟩
      by_cases hx1 : x + 1 < pi.width
      · exact absurd ⟨pi, hpi, y, x + 1, hlb, hrb, hx1, heq⟩ hnotL
      · have hxeq : x + 1 = pi.width := by omega
        exact ⟨pi, hpi, y, hlb, hrb, hxeq ▸ heq⟩
    · rintro ⟨pi, hpi, y, hlb, hrb, heq⟩
      have hw1 := hw pi hpi
      exact ⟨pi, hpi, y, pi.width - 1, hlb, hrb, by omega, by
        rwa [show pi.width - 1 + 1 = pi.width by omega]⟩
  · change ((List.finRange S.length).filter fun p => !tunnelMarkedDIn S hS pis p).map
        (altTunnelDIn S hS pis) =
      ((List.finRange S.length).filter fun p => !tunnelMarkedDIn S hS pis p).map
        (tunnelStep1DIn S hS pis)
    refine List.map_congr_left fun p hp => ?_
    have hnotD : ¬ ∃ pi ∈ pis, ∃ (y : Fin S.length) (x : ℕ),
        pi.lb < y.1 ∧ y.1 ≤ pi.rb ∧ x < pi.width ∧ lfIter S hS ((x + 1 : ℕ) : ℤ) y = p :=
      (altTunnelDOut_eq_true_iff S hS pis p).mp (List.mem_filter.mp hp).2
    apply Bool.eq_iff_iff.mpr
    rw [altTunnelDIn_eq_true_iff]
    simp only [tunnelStep1DIn, Bool.not_eq_true', decide_eq_false_iff_not, not_iff_not]
    constructor
    · rintro ⟨pi, hpi, y, x, hlb, hrb, hx, heq⟩
      cases x with
      | zero =>
        simp only [Int.natCast_zero, lfIter_zero] at heq
        subst heq
        exact ⟨pi, hpi, hlb, hrb⟩
      | succ x' =>
        exact absurd ⟨pi, hpi, y, x', hlb, hrb, by omega, heq⟩ hnotD
    · rintro ⟨pi, hpi, hlb, hrb⟩
      have hw1 := hw pi hpi
      exact ⟨pi, hpi, p, 0, hlb, hrb, by omega, by simp⟩

/-! ## Exact length of a tunneled BWT -/

/-- Cardinality of the marked `L`/`d_out` positions of a single self-disjoint prefix interval `pi`
equals `pi.width * (pi.rb - pi.lb)`. -/
private theorem card_markedL_single {S : List α} {hS : IsNullTerminated S}
    {pi : PrefixInterval} (hpi : IsSelfDisjointPrefixInterval S hS pi) :
    (Finset.univ.filter fun p : Fin S.length =>
      ∃ y : Fin S.length, ∃ x ∈ Finset.range pi.width,
        pi.lb < y.1 ∧ y.1 ≤ pi.rb ∧ lfIter S hS (x : ℤ) y = p).card =
      pi.width * (pi.rb - pi.lb) := by
  have hlb_le := hpi.1.1
  have hrb_lt := hpi.1.2.1
  let f : ℕ × ℕ → Fin S.length := fun p =>
    lfIter S hS (p.1 : ℤ) ⟨min (pi.lb + 1 + p.2) (S.length - 1), by have := hS.length_pos; omega⟩
  have hdom_eq : (Finset.univ.filter fun p : Fin S.length =>
      ∃ y : Fin S.length, ∃ x ∈ Finset.range pi.width,
        pi.lb < y.1 ∧ y.1 ≤ pi.rb ∧ lfIter S hS (x : ℤ) y = p) =
      (Finset.range pi.width ×ˢ Finset.range (pi.rb - pi.lb)).image f := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_product,
      Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨y, x, hx, hlb, hrb, rfl⟩
      refine ⟨x, y.1 - (pi.lb + 1), ⟨hx, by omega⟩, ?_⟩
      dsimp only [f]
      congr 1; apply Fin.ext; simp only; omega
    · rintro ⟨x, t, ⟨hx, ht⟩, rfl⟩
      refine ⟨⟨min (pi.lb + 1 + t) (S.length - 1), by have := hS.length_pos; omega⟩, x, hx,
        by simp only; omega, by simp only; omega, rfl⟩
  rw [hdom_eq, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range,
    Finset.card_range]
  intro a ha b hb hab
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at ha hb
  dsimp only [f] at hab
  have ha_eq : min (pi.lb + 1 + a.2) (S.length - 1) = pi.lb + 1 + a.2 := by omega
  have hb_eq : min (pi.lb + 1 + b.2) (S.length - 1) = pi.lb + 1 + b.2 := by omega
  by_cases h1 : a.1 = b.1
  · have h2 := lfIter_injective S hS (b.1 : ℤ) (h1 ▸ hab)
    have hval := congrArg Fin.val h2
    simp only [ha_eq, hb_eq] at hval
    exact Prod.ext h1 (by omega)
  · exfalso
    have hdisj := hpi.2 a.1 (by omega) b.1 (by omega) h1
    have hma : f a ∈ prefixIntervalCol S hS pi a.1 :=
      mem_prefixIntervalCol_iff.mpr ⟨_, by simp only; omega, by simp only; omega, rfl⟩
    have hmb : f a ∈ prefixIntervalCol S hS pi b.1 := by
      dsimp only [f]; rw [hab]
      exact mem_prefixIntervalCol_iff.mpr ⟨_, by simp only; omega, by simp only; omega, rfl⟩
    exact Finset.disjoint_left.mp hdisj hma hmb

/-- Cardinality of the marked `d_in` positions of a single self-disjoint prefix interval `pi`
equals `pi.width * (pi.rb - pi.lb)`. -/
private theorem card_markedDIn_single {S : List α} {hS : IsNullTerminated S}
    {pi : PrefixInterval} (hpi : IsSelfDisjointPrefixInterval S hS pi) :
    (Finset.univ.filter fun p : Fin S.length =>
      ∃ y : Fin S.length, ∃ x ∈ Finset.range pi.width,
        pi.lb < y.1 ∧ y.1 ≤ pi.rb ∧ lfIter S hS ((x + 1 : ℕ) : ℤ) y = p).card =
      pi.width * (pi.rb - pi.lb) := by
  have h1 := card_markedL_single hpi
  rw [← h1]
  have himg : (Finset.univ.filter fun p : Fin S.length =>
      ∃ y : Fin S.length, ∃ x ∈ Finset.range pi.width,
        pi.lb < y.1 ∧ y.1 ≤ pi.rb ∧ lfIter S hS ((x + 1 : ℕ) : ℤ) y = p) =
      (Finset.univ.filter fun p : Fin S.length =>
        ∃ y : Fin S.length, ∃ x ∈ Finset.range pi.width,
          pi.lb < y.1 ∧ y.1 ≤ pi.rb ∧ lfIter S hS (x : ℤ) y = p).image
        (lfPerm S hS) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨y, x, hx, hlb, hrb, rfl⟩
      exact ⟨lfIter S hS (x : ℤ) y, ⟨y, x, hx, hlb, hrb, rfl⟩,
        (lfIter_natCast_succ S hS x y).symm⟩
    · rintro ⟨p, ⟨y, x, hx, hlb, hrb, rfl⟩, rfl⟩
      exact ⟨y, x, hx, hlb, hrb, lfIter_natCast_succ S hS x y⟩
  rw [himg, Finset.card_image_of_injective _ (lfPerm S hS).injective]

/-- **Exact size of a tunneled BWT (`def:tunneling`, `cor:erdbgedgecnttbwtlength`)**:
for any pairwise disjoint family `pis` of self-disjoint prefix intervals,
`bwtL.length = dOut.length = dIn.length = |S| - ∑ pi ∈ pis, pi.width * (pi.rb - pi.lb)`,
and the sum of removed entries is at most `|S|`. -/
theorem length_tunnelBWT {S : List α} {hS : IsNullTerminated S}
    {pis : Finset PrefixInterval}
    (hself : ∀ pi ∈ pis, IsSelfDisjointPrefixInterval S hS pi)
    (hdisj : AreDisjointPrefixIntervals S hS pis) :
    (∑ pi ∈ pis, pi.width * (pi.rb - pi.lb)) ≤ S.length ∧
    (tunnelBWT S hS pis).bwtL.length = S.length - ∑ pi ∈ pis, pi.width * (pi.rb - pi.lb) ∧
    (tunnelBWT S hS pis).dOut.length = S.length - ∑ pi ∈ pis, pi.width * (pi.rb - pi.lb) ∧
    (tunnelBWT S hS pis).dIn.length = S.length - ∑ pi ∈ pis, pi.width * (pi.rb - pi.lb) := by
  let ML : PrefixInterval → Finset (Fin S.length) := fun pi =>
    Finset.univ.filter fun p => ∃ y : Fin S.length, ∃ x ∈ Finset.range pi.width,
      pi.lb < y.1 ∧ y.1 ≤ pi.rb ∧ lfIter S hS (x : ℤ) y = p
  let MD : PrefixInterval → Finset (Fin S.length) := fun pi =>
    Finset.univ.filter fun p => ∃ y : Fin S.length, ∃ x ∈ Finset.range pi.width,
      pi.lb < y.1 ∧ y.1 ≤ pi.rb ∧ lfIter S hS ((x + 1 : ℕ) : ℤ) y = p
  have hML_sub : ∀ pi, ML pi ⊆ prefixIntervalCells S hS pi := by
    intro pi p hp
    simp only [ML, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hp
    obtain ⟨y, x, hx, hlb, hrb, rfl⟩ := hp
    exact mem_prefixIntervalCells_iff.mpr ⟨y, x, by omega, hrb, by omega, rfl⟩
  have hMD_sub : ∀ pi, MD pi ⊆ prefixIntervalCells S hS pi := by
    intro pi p hp
    simp only [MD, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hp
    obtain ⟨y, x, hx, hlb, hrb, rfl⟩ := hp
    exact mem_prefixIntervalCells_iff.mpr ⟨y, x + 1, by omega, hrb, by omega, rfl⟩
  have hML_disj : (pis : Set PrefixInterval).PairwiseDisjoint ML :=
    fun a ha b hb hab => Disjoint.mono (hML_sub a) (hML_sub b) (hdisj.2 ha hb hab)
  have hMD_disj : (pis : Set PrefixInterval).PairwiseDisjoint MD :=
    fun a ha b hb hab => Disjoint.mono (hMD_sub a) (hMD_sub b) (hdisj.2 ha hb hab)
  have hcard_biL : (pis.biUnion ML).card = ∑ pi ∈ pis, pi.width * (pi.rb - pi.lb) := by
    rw [Finset.card_biUnion hML_disj]
    exact Finset.sum_congr rfl fun pi hpi => card_markedL_single (hself pi hpi)
  have hcard_biD : (pis.biUnion MD).card = ∑ pi ∈ pis, pi.width * (pi.rb - pi.lb) := by
    rw [Finset.card_biUnion hMD_disj]
    exact Finset.sum_congr rfl fun pi hpi => card_markedDIn_single (hself pi hpi)
  have hsum_le : (∑ pi ∈ pis, pi.width * (pi.rb - pi.lb)) ≤ S.length := by
    rw [← hcard_biL]
    calc (pis.biUnion ML).card ≤ (Finset.univ : Finset (Fin S.length)).card :=
          Finset.card_le_univ _
      _ = S.length := by simp
  have hlen_filter : ∀ (f : Fin S.length → Bool),
      ((List.finRange S.length).filter fun p => !f p).length =
        S.length - (Finset.univ.filter fun p : Fin S.length => f p = true).card := by
    intro f
    have hnd : ((List.finRange S.length).filter fun p => !f p).Nodup :=
      (List.nodup_finRange S.length).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    have hset : ((List.finRange S.length).filter fun p => !f p).toFinset =
        Finset.univ \ (Finset.univ.filter fun p : Fin S.length => f p = true) := by
      ext p
      simp
    rw [hset, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin]
  have hfiltL : (Finset.univ.filter fun p : Fin S.length => tunnelMarkedL S hS pis p = true) =
      pis.biUnion ML := by
    ext p; simp [tunnelMarkedL, ML]
  have hfiltD : (Finset.univ.filter fun p : Fin S.length => tunnelMarkedDIn S hS pis p = true) =
      pis.biUnion MD := by
    ext p; simp [tunnelMarkedDIn, MD]
  refine ⟨hsum_le, ?_, ?_, ?_⟩
  · rw [tunnelBWT_bwtL, List.length_map, hlen_filter, hfiltL, hcard_biL]
  · rw [tunnelBWT_dOut, List.length_map, hlen_filter, hfiltL, hcard_biL]
  · rw [tunnelBWT_dIn, List.length_map, hlen_filter, hfiltD, hcard_biD]

/-! ## Algorithm 3: Tunneled BWT construction from node boundaries (`main.tex:1476-1533`) -/

/-- Overwrite a bitvector `f` on the closed interval `[lo, hi]` with `firstVal` at `lo` and
`restVal` on `(lo, hi]`. -/
def setRange (f : ℕ → Bool) (lo hi : ℕ) (firstVal restVal : Bool) (p : ℕ) : Bool :=
  if lo ≤ p ∧ p ≤ hi then
    if p = lo then firstVal else restVal
  else f p

/-- Evaluation lemma for `setRange`. -/
theorem setRange_apply (f : ℕ → Bool) (lo hi : ℕ) (firstVal restVal : Bool) (p : ℕ) :
    setRange f lo hi firstVal restVal p =
      if lo ≤ p ∧ p ≤ hi then (if p = lo then firstVal else restVal) else f p := by
  rfl

/-- Mutable state of Algorithm 3 Phase 1 (`main.tex:1485-1508`): active interval start `i`,
outgoing bitvector `dOut`, and incoming bitvector `dIn`. -/
@[ext]
structure Alg3State where
  /-- Current start index `i` of the active `k`-mer interval (`main.tex:1487`). -/
  i : ℕ
  /-- Bitvector `d_out`, initialized to `B` (`main.tex:1485`). -/
  dOut : ℕ → Bool
  /-- Bitvector `d_in`, initialized to a copy of `B` (`main.tex:1486`). -/
  dIn : ℕ → Bool

/-- Single iteration `j` of Algorithm 3 Phase 1 (`main.tex:1488-1508`). -/
def alg3Phase1Step (S : List α) (st : Alg3State) (j : ℕ) : Alg3State :=
  if st.dIn (j + 1) then
    let M := getIntervals S st.i j
    match M with
    | [(_, lb, rb)] =>
      if st.dOut lb && st.dOut (rb + 1) then
        { i := j + 1
          dOut := setRange st.dOut lb rb true false
          dIn := setRange st.dIn st.i j true false }
      else
        { i := j + 1
          dOut := setRange st.dOut lb rb true true
          dIn := setRange st.dIn st.i j true true }
    | _ =>
      { i := j + 1
        dOut := M.foldl (fun d e => setRange d e.2.1 e.2.2 true true) st.dOut
        dIn := setRange st.dIn st.i j true true }
  else
    st

/-- Complete Phase 1 of Algorithm 3 (`main.tex:1485-1508`), scanning `j = 0, …, |S| - 1` from
initial bitvector `B`. -/
def alg3Phase1 (S : List α) (B : ℕ → Bool) : Alg3State :=
  (List.range S.length).foldl (alg3Phase1Step S) { i := 0, dOut := B, dIn := B }

/-- Phase 2 compaction loop of Algorithm 3 (`main.tex:1510-1524`) in 0-based indexing: keeps
`L[i]` and `d_out[i]` where `d_in[i] = true`, and keeps `d_in[i]` where `d_out[i] = true`. -/
def alg3Compact (S : List α) (dOut dIn : ℕ → Bool) : TunneledBWT α :=
  (List.finRange S.length).foldl
    (fun acc idx =>
      let bwtL' := if dIn idx.1 then
        acc.bwtL ++ [(bwtLast S)[idx.1]'(by rw [length_bwtLast]; exact idx.2)] else acc.bwtL
      let dOut' := if dIn idx.1 then acc.dOut ++ [dOut idx.1] else acc.dOut
      let dIn' := if dOut idx.1 then acc.dIn ++ [dIn idx.1] else acc.dIn
      ⟨bwtL', dOut', dIn'⟩)
    ⟨[], [], []⟩

/-- Algorithm 3 (`alg:tbwt_from_nodebounds`, `main.tex:1476-1533`) producing the core tunneled
BWT `(L, d_out, d_in)` matching Definition 8 (without trailing sentinel bits). -/
def alg3BuildTunneledBWT (S : List α) (B : ℕ → Bool) : TunneledBWT α :=
  let st := alg3Phase1 S B
  alg3Compact S st.dOut st.dIn

/-- Algorithm 3 (`alg:tbwt_from_nodebounds`, `main.tex:1476-1533`) with the trailing termination
bits appended to `d_out` and `d_in` (repaired 0-based trim of `main.tex:1525-1526`). -/
def alg3BuildTunneledBWTWithTerm (S : List α) (B : ℕ → Bool) : TunneledBWT α :=
  let res := alg3BuildTunneledBWT S B
  { res with dOut := res.dOut ++ [true], dIn := res.dIn ++ [true] }

/-- `alg3Compact` equals the filter/map compaction over `List.finRange S.length`. -/
theorem alg3Compact_eq_filter_map (S : List α) (dOut dIn : ℕ → Bool) :
    alg3Compact S dOut dIn =
      ⟨((List.finRange S.length).filter fun idx => dIn idx.1).map fun idx =>
          (bwtLast S)[idx.1]'(by rw [length_bwtLast]; exact idx.2),
       ((List.finRange S.length).filter fun idx => dIn idx.1).map fun idx => dOut idx.1,
       ((List.finRange S.length).filter fun idx => dOut idx.1).map fun idx => dIn idx.1⟩ := by
  have hgen : ∀ (l : List (Fin S.length)) (acc : TunneledBWT α),
      l.foldl
        (fun a idx =>
          let bwtL' := if dIn idx.1 then
            a.bwtL ++ [(bwtLast S)[idx.1]'(by rw [length_bwtLast]; exact idx.2)] else a.bwtL
          let dOut' := if dIn idx.1 then a.dOut ++ [dOut idx.1] else a.dOut
          let dIn' := if dOut idx.1 then a.dIn ++ [dIn idx.1] else a.dIn
          ⟨bwtL', dOut', dIn'⟩) acc =
        ⟨acc.bwtL ++ (l.filter fun idx => dIn idx.1).map fun idx =>
            (bwtLast S)[idx.1]'(by rw [length_bwtLast]; exact idx.2),
         acc.dOut ++ (l.filter fun idx => dIn idx.1).map fun idx => dOut idx.1,
         acc.dIn ++ (l.filter fun idx => dOut idx.1).map fun idx => dIn idx.1⟩ := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons idx rest ih =>
      intro acc
      simp only [List.foldl_cons, ih, List.filter_cons]
      cases h1 : dIn idx.1 <;> cases h2 : dOut idx.1 <;> simp [h1, h2, List.append_assoc]
  simpa [alg3Compact] using hgen (List.finRange S.length) ⟨[], [], []⟩

/-- Equation lemma for `alg3BuildTunneledBWT`. -/
theorem alg3BuildTunneledBWT_eq (S : List α) (B : ℕ → Bool) :
    alg3BuildTunneledBWT S B =
      alg3Compact S (alg3Phase1 S B).dOut (alg3Phase1 S B).dIn := by
  rfl

/-- Equation lemma for `alg3BuildTunneledBWTWithTerm`. -/
theorem alg3BuildTunneledBWTWithTerm_eq (S : List α) (B : ℕ → Bool) :
    alg3BuildTunneledBWTWithTerm S B =
      { alg3BuildTunneledBWT S B with
        dOut := (alg3BuildTunneledBWT S B).dOut ++ [true]
        dIn := (alg3BuildTunneledBWT S B).dIn ++ [true] } := by
  rfl

/-- Equation lemma for `alg3Phase1`. -/
theorem alg3Phase1_eq (S : List α) (B : ℕ → Bool) :
    alg3Phase1 S B =
      (List.range S.length).foldl (alg3Phase1Step S) { i := 0, dOut := B, dIn := B } := by
  rfl

/-- `alg3Phase1Step` is a no-op when `st.dIn (j + 1) = false`. -/
theorem alg3Phase1Step_of_false (S : List α) (st : Alg3State) (j : ℕ)
    (hf : st.dIn (j + 1) = false) :
    alg3Phase1Step S st j = st := by
  simp [alg3Phase1Step, hf]

/-- `alg3Phase1Step` when `st.dIn (j + 1) = true`, `getIntervals S st.i j = [(c, lb, rb)]`,
and `st.dOut lb = true ∧ st.dOut (rb + 1) = true`. -/
theorem alg3Phase1Step_of_fusible (S : List α) (st : Alg3State) (j : ℕ)
    (ht : st.dIn (j + 1) = true) {c : α} {lb rb : ℕ}
    (hM : getIntervals S st.i j = [(c, lb, rb)])
    (hB : st.dOut lb = true ∧ st.dOut (rb + 1) = true) :
    alg3Phase1Step S st j =
      { i := j + 1
        dOut := setRange st.dOut lb rb true false
        dIn := setRange st.dIn st.i j true false } := by
  simp [alg3Phase1Step, ht, hM, hB.1, hB.2]

/-- `alg3Phase1Step` when `st.dIn (j + 1) = true` and the interval is not fusible (either
`getIntervals S st.i j` is not a singleton, or `st.dOut lb = false`, or `st.dOut (rb + 1) = false`).
-/
theorem alg3Phase1Step_of_nonfusible (S : List α) (st : Alg3State) (j : ℕ)
    (ht : st.dIn (j + 1) = true)
    (hnf : ∀ c lb rb, getIntervals S st.i j = [(c, lb, rb)] →
      ¬ (st.dOut lb = true ∧ st.dOut (rb + 1) = true)) :
    alg3Phase1Step S st j =
      { i := j + 1
        dOut := (getIntervals S st.i j).foldl
          (fun d e => setRange d e.2.1 e.2.2 true true) st.dOut
        dIn := setRange st.dIn st.i j true true } := by
  dsimp only [alg3Phase1Step]
  rw [ht]; simp only [↓reduceIte]
  cases hM : getIntervals S st.i j with
  | nil => simp
  | cons e rest =>
    cases rest with
    | nil =>
      rcases e with ⟨c, lb, rb⟩
      have hnot := hnf c lb rb hM
      have hbool : (st.dOut lb && st.dOut (rb + 1)) = false := by
        cases h1 : st.dOut lb <;> cases h2 : st.dOut (rb + 1) <;> simp_all
      simp [hbool]
    | cons e₂ rest₂ => simp

end Papers.arxiv_1911_00044
