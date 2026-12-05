module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Elsholtz, Clemens Heuberger,
   Daniel Krenn, "Algorithmic counting of nonequivalent compact Huffman codes", arXiv:1901.11343
   (v4), https://arxiv.org/abs/1901.11343, DOI: https://doi.org/10.1007/s00200-022-00593-0.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.PowerSeries.NewtonInversion
public import Papers.arxiv_1901_11343.Auxiliary
public import Papers.arxiv_1901_11343.Combinatorics

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Coefficient Bounds and Generating Function Identity

This module formalizes the support, monotonicity, exponential growth bounds, and formal power series
generating function of Elsholtz, Heuberger, and Krenn, `arXiv:1901.11343v4`, under standard Lean
axioms:

1. **Support, monotonicity, concrete values, and exponential growth (`Section 1` & `Section 3`,
   `unit-fractions-calc-time.tex:200-235, 485-494`)**:
   - `fSeq_pos_iff`: `0 < f_t(r) ↔ ∃ n, r = 1 + n * (t - 1)`.
   - `fSeq_two_five`: `f_2(5) = 3`.
   - `gSeq_mono`: `g_t(n)` is monotone nondecreasing in `n`.
   - `exists_rho_lt_two_gSeq_le` & `exists_const_lt_one_gSeq_bitLength`: exponential bound
     `g_t(n) ≤ C_t * ρ_t^n` with `1 < ρ_t < 2` and bit-length bound `≤ c_t * N + B_t` with
     `0 < c_t < 1` (`\eqref{eq:asy-coefficients}`).
2. **Generating function identity (`\eqref{eq:power-series}`,
   `unit-fractions-calc-time.tex:549-555`, Flajolet–Prodinger 1987 / Elsholtz–Heuberger–Prodinger
   2013)**:
   - `constantCoeff_huffmanDenSeries_eq_one`: `constantCoeff (D_t) = 1`.
   - `coeff_huffmanGenSeries_mul_denPartial_eq_numPartial`: partial sums up to `J` satisfy
     `H_t * D_{t, J} ≡ N_{t, J} (mod q^{σ_{J+1}})`.
   - `huffmanGenSeries_mul_den_eq_num`: `H_t(q) * D_t(q) = N_t(q)` in `ℤ⟦X⟧`.
   - `huffmanGenSeries_eq_num_mul_invOfUnit`: `H_t(q) = N_t(q) * D_t(q)⁻¹` in `ℤ⟦X⟧`.
   - `gSeq_eq_coeff_divSeriesPoly`: for `n < N`, the `n`-th coefficient of
     `PaperLib.PowerSeries.divSeriesPoly (N_{t, J}) (D_{t, J}) 1 N` (`J = truncIndex t N`) equals
     `g_t(n)`.
-/

public section

namespace Papers.arxiv_1901_11343

open PaperLib

/-! ### 1. Support, monotonicity, concrete values, and exponential growth `< 2^n` -/

private lemma replicate_one_mem_internalDegreeSeqSet {t : ℕ} (ht : 2 ≤ t) (n : ℕ) :
    List.replicate n 1 ∈ InternalDegreeSeqSet t n := by
  refine ⟨?_, by simp only [List.sum_replicate, smul_eq_mul, mul_one]⟩
  rcases n with _ | m
  · trivial
  · simp only [List.replicate_succ, isBoundedDegreeChain_cons_iff, true_and]
    refine ⟨fun x hx ↦ by rw [List.eq_of_mem_replicate hx], ?_⟩
    have : 1 ≤ t * 1 := by omega
    clear ht
    induction m with
    | zero => exact List.isChain_singleton 1
    | succ m ih =>
      rw [List.replicate_succ]
      exact List.isChain_cons_cons.mpr ⟨by omega, ih⟩

/-- `f_t(r) > 0` if and only if `r = 1 + n * (t - 1)` for some `n : ℕ`
(`unit-fractions-calc-time.tex:209-211`). -/
theorem fSeq_pos_iff {t : ℕ} (ht : 2 ≤ t) (r : ℕ) :
    0 < fSeq t r ↔ ∃ n : ℕ, r = 1 + n * (t - 1) := by
  rw [← ncard_boundedDegreeSeqSet_eq_fSeq ht r, Set.ncard_pos (finite_boundedDegreeSeqSet ht r)]
  constructor
  · rintro ⟨b, _, hsum⟩
    exact ⟨b.sum, hsum.symm⟩
  · rintro ⟨n, rfl⟩
    have hmem := replicate_one_mem_internalDegreeSeqSet ht n
    exact ⟨List.replicate n 1, hmem.1, by rw [hmem.2]⟩

/-- For `2 ≤ t`, `1 ≤ g_t(n)` for all `n : ℕ`. -/
theorem gSeq_pos {t : ℕ} (ht : 2 ≤ t) (n : ℕ) : 1 ≤ gSeq t n := by
  rw [← fSeq_one_add_mul_sub_one]
  exact (fSeq_pos_iff ht _).mpr ⟨n, rfl⟩

/-- `g_t(0) = 1` for `2 ≤ t`. -/
theorem gSeq_zero {t : ℕ} (ht : 2 ≤ t) : gSeq t 0 = 1 := by
  rw [← ncard_internalDegreeSeqSet_eq_gSeq ht 0]
  have heq : InternalDegreeSeqSet t 0 = {[]} := by
    ext b
    simp only [mem_internalDegreeSeqSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hc, hsum⟩
      cases b with
      | nil => rfl
      | cons b₀ rest =>
        rcases hc with ⟨rfl, _, _⟩
        simp only [List.sum_cons] at hsum
        omega
    · rintro rfl
      exact ⟨trivial, rfl⟩
  rw [heq, Set.ncard_singleton]

/-- `g_t` is monotone nondecreasing (`g_t(n₁) ≤ g_t(n₂)` for `n₁ ≤ n₂`, `2 ≤ t`). -/
theorem gSeq_mono {t : ℕ} (ht : 2 ≤ t) : Monotone (gSeq t) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [← ncard_internalDegreeSeqSet_eq_gSeq ht n,
    ← ncard_internalDegreeSeqSet_eq_gSeq ht (n + 1)]
  let step : List ℕ → List ℕ := fun b ↦ match b with
    | [] => [1]
    | b₀ :: rest => (b₀ :: rest) ++ [1]
  have hmaps : Set.MapsTo step (InternalDegreeSeqSet t n) (InternalDegreeSeqSet t (n + 1)) := by
    rintro b ⟨hc, hsum⟩
    cases b with
    | nil =>
      simp only [List.sum_nil] at hsum
      subst hsum
      exact replicate_one_mem_internalDegreeSeqSet ht 1
    | cons b₀ rest =>
      rcases hc with ⟨rfl, hpos, hch⟩
      refine ⟨⟨rfl, ?_, ?_⟩, by simp only [step, List.sum_append, List.sum_singleton, hsum]⟩
      · intro x hx
        change x ∈ rest ++ [1] at hx
        rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with hxr | rfl
        · exact hpos x hxr
        · exact le_rfl
      · have hlast_pos : 1 ≤ (1 :: rest).getLast (List.cons_ne_nil _ _) := by
          have hmem_last : (1 :: rest).getLast (List.cons_ne_nil _ _) ∈ (1 :: rest) :=
            List.getLast_mem _
          rcases List.mem_cons.mp hmem_last with h1 | hxr
          · omega
          · exact hpos _ hxr
        change List.IsChain (fun x y ↦ y ≤ t * x) ((1 :: rest) ++ [1])
        rw [List.isChain_append]
        refine ⟨hch, List.isChain_singleton 1, fun x hx y hy ↦ ?_⟩
        rw [Option.mem_def, List.getLast?_eq_some_getLast (List.cons_ne_nil 1 rest),
          Option.some.injEq] at hx
        rw [Option.mem_def, List.head?_cons, Option.some.injEq] at hy
        subst hx hy
        nlinarith
  have hinj : Set.InjOn step (InternalDegreeSeqSet t n) := by
    rintro b₁ ⟨_, hsum₁⟩ b₂ ⟨_, hsum₂⟩ heq
    cases b₁ with
    | nil =>
      cases b₂ with
      | nil => rfl
      | cons c₂ rs₂ =>
        simp only [List.sum_nil] at hsum₁
        subst hsum₁
        simp only [step, List.cons_append] at heq
        have := congrArg List.length heq
        simp only [List.length_cons, List.length_append] at this
        omega
    | cons c₁ rs₁ =>
      cases b₂ with
      | nil =>
        simp only [List.sum_nil] at hsum₂
        subst hsum₂
        simp only [step, List.cons_append] at heq
        have := congrArg List.length heq
        simp only [List.length_cons, List.length_append] at this
        omega
      | cons c₂ rs₂ =>
        exact List.append_inj_left' heq rfl
  have hfin : (InternalDegreeSeqSet t (n + 1)).Finite := by
    refine (finite_boundedDegreeSeqSet ht (1 + (n + 1) * (t - 1))).subset ?_
    rintro b ⟨hc, hsum⟩
    exact ⟨hc, by rw [hsum]⟩
  exact Set.ncard_le_ncard_of_injOn step hmaps hinj hfin

/-- Worked example from Section 1 (`unit-fractions-calc-time.tex:201-207`): `f_2(5) = 3`
(equivalently `g_2(4) = 3`). -/
theorem fSeq_two_five : fSeq 2 5 = 3 := by
  have h5 : 5 = 1 + 4 * (2 - 1) := rfl
  rw [h5, fSeq_one_add_mul_sub_one 2 4,
    ← ncard_internalDegreeSeqSet_eq_gSeq (by decide) 4]
  have heq : InternalDegreeSeqSet 2 4 =
      {([1, 2, 1] : List ℕ), [1, 1, 2], [1, 1, 1, 1]} := by
    ext b
    simp only [mem_internalDegreeSeqSet_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hc, hsum⟩
      cases b with
      | nil => simp at hsum
      | cons b₀ rest =>
        rcases hc with ⟨rfl, hpos, hch⟩
        cases rest with
        | nil => simp at hsum
        | cons b₁ rs₁ =>
          have hb₁ : 1 ≤ b₁ := hpos b₁ List.mem_cons_self
          rw [List.isChain_cons_cons] at hch
          cases rs₁ with
          | nil =>
            simp only [List.sum_cons, List.sum_nil] at hsum
            omega
          | cons b₂ rs₂ =>
            have hb₂ : 1 ≤ b₂ := hpos b₂ (List.mem_cons_of_mem _ List.mem_cons_self)
            rcases hch with ⟨_, hch₁⟩
            rw [List.isChain_cons_cons] at hch₁
            cases rs₂ with
            | nil =>
              simp only [List.sum_cons, List.sum_nil] at hsum
              have : (b₁ = 2 ∧ b₂ = 1) ∨ (b₁ = 1 ∧ b₂ = 2) := by omega
              rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
            | cons b₃ rs₃ =>
              have hb₃ : 1 ≤ b₃ :=
                hpos b₃ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              cases rs₃ with
              | nil =>
                simp only [List.sum_cons, List.sum_nil] at hsum
                have : b₁ = 1 ∧ b₂ = 1 ∧ b₃ = 1 := by omega
                rcases this with ⟨rfl, rfl, rfl⟩
                exact Or.inr (Or.inr rfl)
              | cons b₄ rs₄ =>
                have hb₄ : 1 ≤ b₄ := hpos b₄ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ List.mem_cons_self)))
                simp only [List.sum_cons] at hsum
                omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨rfl, by decide, by decide⟩, rfl⟩
      · exact ⟨⟨rfl, by decide, by decide⟩, rfl⟩
      · exact ⟨⟨rfl, by decide, by decide⟩, rfl⟩
  rw [heq, Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
    Set.ncard_singleton]

private def encCompBits : List ℕ → List Bool
  | [] => []
  | [b] => List.replicate (b - 1) true
  | b :: b₂ :: rest => List.replicate (b - 1) true ++ [false] ++ encCompBits (b₂ :: rest)

private def decCompBits (acc : ℕ) : List Bool → List ℕ
  | [] => [acc]
  | true :: xs => decCompBits (acc + 1) xs
  | false :: xs => acc :: decCompBits 1 xs

private lemma decCompBits_replicate_true_append (acc r : ℕ) (rest : List Bool) :
    decCompBits acc (List.replicate r true ++ rest) = decCompBits (acc + r) rest := by
  induction r generalizing acc with
  | zero => simp only [List.replicate_zero, List.nil_append, add_zero]
  | succ r ih =>
    rw [List.replicate_succ, List.cons_append, decCompBits, ih]
    congr 1
    omega

private lemma decCompBits_encCompBits {bs : List ℕ} (hne : bs ≠ []) (hpos : ∀ b ∈ bs, 1 ≤ b) :
    decCompBits 1 (encCompBits bs) = bs := by
  induction bs with
  | nil => exact absurd rfl hne
  | cons b rest ih =>
    have hb : 1 ≤ b := hpos b List.mem_cons_self
    rcases rest with _ | ⟨b₂, rs⟩
    · simp only [encCompBits]
      have := decCompBits_replicate_true_append 1 (b - 1) []
      rw [List.append_nil] at this
      rw [this, decCompBits]
      congr 1
      omega
    · simp only [encCompBits, List.append_assoc, List.singleton_append]
      rw [decCompBits_replicate_true_append, show 1 + (b - 1) = b by omega, decCompBits,
        ih (List.cons_ne_nil _ _) (fun x hx ↦ hpos x (List.mem_cons_of_mem b hx))]

private lemma length_encCompBits {bs : List ℕ} (hne : bs ≠ []) (hpos : ∀ b ∈ bs, 1 ≤ b) :
    (encCompBits bs).length = bs.sum - 1 := by
  induction bs with
  | nil => exact absurd rfl hne
  | cons b rest ih =>
    have hb : 1 ≤ b := hpos b List.mem_cons_self
    rcases rest with _ | ⟨b₂, rs⟩
    · simp only [encCompBits, List.length_replicate, List.sum_singleton]
    · have hih := ih (List.cons_ne_nil b₂ rs) (fun x hx ↦ hpos x (List.mem_cons_of_mem b hx))
      have hb₂ : 1 ≤ b₂ + rs.sum := by
        have := hpos b₂ (List.mem_cons_of_mem b List.mem_cons_self)
        omega
      simp only [encCompBits, List.length_append, List.length_replicate, List.length_singleton,
        hih, List.sum_cons]
      omega

private lemma decCompBits_ne_nil (acc : ℕ) (w : List Bool) : decCompBits acc w ≠ [] := by
  induction w generalizing acc with
  | nil => exact List.cons_ne_nil acc []
  | cons b xs ih =>
    cases b
    · exact List.cons_ne_nil acc _
    · exact ih (acc + 1)

private lemma le_head_decCompBits (acc : ℕ) (w : List Bool) :
    acc ≤ (decCompBits acc w).head (decCompBits_ne_nil acc w) := by
  induction w generalizing acc with
  | nil => exact le_rfl
  | cons b xs ih =>
    cases b
    · exact le_rfl
    · exact le_trans (Nat.le_succ acc) (ih (acc + 1))

private def forbBlock (t : ℕ) : List Bool :=
  false :: false :: List.replicate t true

private lemma length_forbBlock (t : ℕ) : (forbBlock t).length = t + 2 := by
  simp only [forbBlock, List.length_cons, List.length_replicate]

private lemma not_isChain_decCompBits_of_forbidden (t acc : ℕ) (pref suff : List Bool) :
    ¬ List.IsChain (fun x y ↦ y ≤ t * x)
      (decCompBits acc (pref ++ forbBlock t ++ suff)) := by
  induction pref generalizing acc with
  | nil =>
    simp only [forbBlock, List.nil_append, List.cons_append, decCompBits]
    rw [decCompBits_replicate_true_append]
    set tail := decCompBits (1 + t) suff
    have hne : tail ≠ [] := decCompBits_ne_nil (1 + t) suff
    rcases htail : tail with _ | ⟨h, tl⟩
    · exact absurd htail hne
    · have hh : 1 + t ≤ h := by
        have := le_head_decCompBits (1 + t) suff
        simpa only [tail, htail, List.head_cons] using this
      intro hch
      rw [List.isChain_cons_cons, List.isChain_cons_cons] at hch
      have : h ≤ t * 1 := hch.2.1
      omega
  | cons bit ps ih =>
    cases bit
    · simp only [List.cons_append, decCompBits]
      intro hch
      cases hdec : decCompBits 1 (ps ++ forbBlock t ++ suff) with
      | nil => exact absurd hdec (decCompBits_ne_nil _ _)
      | cons d ds =>
        rw [hdec, List.isChain_cons_cons] at hch
        exact ih 1 (hdec ▸ hch.2)
    · simp only [List.cons_append, decCompBits]
      exact ih (acc + 1)

private def splitBlocks (L : ℕ) : (q : ℕ) → List Bool → (Fin q → List Bool) × List Bool
  | 0, w => (Fin.elim0, w)
  | q + 1, w =>
    let res := splitBlocks L q (w.drop L)
    (Fin.cons (w.take L) res.1, res.2)

private lemma splitBlocks_inj {L : ℕ} :
    ∀ {q : ℕ} {w₁ w₂ : List Bool}, splitBlocks L q w₁ = splitBlocks L q w₂ → w₁ = w₂
  | 0, _, _, h => (Prod.mk.inj h).2
  | q + 1, w₁, w₂, h => by
    have h1 := (Prod.mk.inj h).1
    have h2 := (Prod.mk.inj h).2
    have htake : w₁.take L = w₂.take L := by
      simpa only [Fin.cons_zero] using congrFun h1 0
    have hdrop_eq : splitBlocks L q (w₁.drop L) = splitBlocks L q (w₂.drop L) := by
      refine Prod.ext (funext fun i ↦ ?_) h2
      simpa only [Fin.cons_succ] using congrFun h1 i.succ
    have hdrop := splitBlocks_inj hdrop_eq
    rw [← List.take_append_drop L w₁, ← List.take_append_drop L w₂, htake, hdrop]

private lemma splitBlocks_decomp (L : ℕ) :
    ∀ (q : ℕ) (w : List Bool) (i : Fin q),
      ∃ pref suff : List Bool, w = pref ++ (splitBlocks L q w).1 i ++ suff
  | 0, _, i => Fin.elim0 i
  | q + 1, w, i => by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · refine ⟨[], w.drop L, ?_⟩
      simp only [splitBlocks, Fin.cons_zero, List.nil_append, List.take_append_drop]
    · rcases splitBlocks_decomp L q (w.drop L) j with ⟨pref', suff', hdrop⟩
      refine ⟨w.take L ++ pref', suff', ?_⟩
      simp only [splitBlocks, Fin.cons_succ, List.append_assoc]
      rw [← List.append_assoc pref', ← hdrop, List.take_append_drop]

private lemma splitBlocks_lengths (L : ℕ) :
    ∀ (q rem : ℕ) {w : List Bool}, w.length = q * L + rem →
      (∀ i : Fin q, ((splitBlocks L q w).1 i).length = L) ∧
        (splitBlocks L q w).2.length = rem
  | 0, rem, w, hw => by
    refine ⟨fun i ↦ Fin.elim0 i, ?_⟩
    simpa only [splitBlocks, zero_mul, zero_add] using hw
  | q + 1, rem, w, hw => by
    have hL_le : L ≤ w.length := by
      have : (q + 1) * L = q * L + L := by ring
      omega
    have hdrop_len : (w.drop L).length = q * L + rem := by
      rw [List.length_drop]
      have : (q + 1) * L = q * L + L := by ring
      omega
    rcases splitBlocks_lengths L q rem hdrop_len with ⟨hblk, htl⟩
    refine ⟨fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i, htl⟩
    · simp only [splitBlocks, Fin.cons_zero, List.length_take, Nat.min_eq_left hL_le]
    · simpa only [splitBlocks, Fin.cons_succ] using hblk j

private def listBoolLenEquiv (m : ℕ) : { blk : List Bool // blk.length = m } ≃ (Fin m → Bool) where
  toFun b i := b.1[i.val]'(by rw [b.2]; exact i.isLt)
  invFun f := ⟨List.ofFn f, List.length_ofFn⟩
  left_inv b := by
    apply Subtype.ext
    apply List.ext_getElem
    · simp only [List.length_ofFn, b.2]
    · intro i hi₁ hi₂; simp only [List.getElem_ofFn]
  right_inv f := by
    funext i
    simp only [List.getElem_ofFn]

private lemma gSeq_le_pow_sub_one_blocks {t n : ℕ} (ht : 2 ≤ t) (hn : 2 ≤ n) :
    gSeq t n ≤ (2 ^ (t + 2) - 1) ^ ((n - 2) / (t + 2)) * 2 ^ ((n - 2) % (t + 2)) := by
  rw [← ncard_internalDegreeSeqSet_eq_gSeq ht n]
  set L := t + 2
  set M := n - 2
  set q := M / L
  set rem := M % L
  have hM_eq : M = q * L + rem := by
    have := Nat.div_add_mod M L
    dsimp only [q, rem]
    linarith
  let forbFn : Fin L → Bool := listBoolLenEquiv L ⟨forbBlock t, length_forbBlock t⟩
  let GoodBlk := ↑((Finset.univ : Finset (Fin L → Bool)).erase forbFn)
  let Target := (Fin q → GoodBlk) × (Fin rem → Bool)
  have hcard_target : Fintype.card Target = (2 ^ L - 1) ^ q * 2 ^ rem := by
    simp only [Target, GoodBlk, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.mem_univ forbFn), Finset.card_univ, Fintype.card_bool,
      Fintype.card_fin]
  have hmem_props : ∀ x : InternalDegreeSeqSet t n,
      ∃ rest : List ℕ,
        x.1 = 1 :: rest ∧ rest ≠ [] ∧ (∀ y ∈ rest, 1 ≤ y) ∧
        (encCompBits rest).length = q * L + rem ∧
        List.IsChain (fun a b ↦ b ≤ t * a) (decCompBits 1 (encCompBits rest)) := by
    rintro ⟨b, hc, hsum⟩
    cases b with
    | nil => simp only [List.sum_nil] at hsum; omega
    | cons b₀ rest =>
      rcases hc with ⟨rfl, hpos, hch⟩
      have hrest_ne : rest ≠ [] := by
        rintro rfl
        simp only [List.sum_singleton] at hsum
        omega
      have hlen : (encCompBits rest).length = q * L + rem := by
        rw [length_encCompBits hrest_ne hpos]
        simp only [List.sum_cons] at hsum
        omega
      have hch_rest : List.IsChain (fun a b ↦ b ≤ t * a) (decCompBits 1 (encCompBits rest)) := by
        rw [decCompBits_encCompBits hrest_ne hpos]
        cases rest with
        | nil => exact absurd rfl hrest_ne
        | cons r₀ rs =>
          rw [List.isChain_cons_cons] at hch
          exact hch.2
      exact ⟨rest, rfl, hrest_ne, hpos, hlen, hch_rest⟩
  let phi : InternalDegreeSeqSet t n → Target := fun x ↦
    let rest := x.1.tail
    let w := encCompBits rest
    have hw_len : w.length = q * L + rem := by
      rcases hmem_props x with ⟨rest', hx_eq, _, _, hlen, _⟩
      have : rest = rest' := by simp only [rest, hx_eq, List.tail_cons]
      dsimp only [w]
      rwa [this]
    have hsplit_len := splitBlocks_lengths L q rem hw_len
    (fun i ↦ ⟨listBoolLenEquiv L ⟨(splitBlocks L q w).1 i, hsplit_len.1 i⟩, by
      rw [Finset.mem_erase]
      refine ⟨fun heq ↦ ?_, Finset.mem_univ _⟩
      have hblk_eq : (splitBlocks L q w).1 i = forbBlock t :=
        congrArg Subtype.val ((listBoolLenEquiv L).injective heq)
      rcases splitBlocks_decomp L q w i with ⟨pref, suff, hw_decomp⟩
      rw [hblk_eq] at hw_decomp
      rcases hmem_props x with ⟨rest', hx_eq, _, _, _, hch_w⟩
      have hrest_eq : rest = rest' := by simp only [rest, hx_eq, List.tail_cons]
      have hw_eq : encCompBits rest' = pref ++ forbBlock t ++ suff := by
        rwa [← hrest_eq]
      rw [hw_eq] at hch_w
      exact not_isChain_decCompBits_of_forbidden t 1 pref suff hch_w⟩,
     listBoolLenEquiv rem ⟨(splitBlocks L q w).2, hsplit_len.2⟩)
  have hphi_inj : Function.Injective phi := by
    intro x₁ x₂ hEq
    rcases hmem_props x₁ with ⟨rest₁, hx₁, hne₁, hpos₁, _, _⟩
    rcases hmem_props x₂ with ⟨rest₂, hx₂, hne₂, hpos₂, _, _⟩
    have hsplit_eq : splitBlocks L q (encCompBits x₁.1.tail) =
        splitBlocks L q (encCompBits x₂.1.tail) := by
      refine Prod.ext (funext fun i ↦ ?_) ?_
      · have hi := congrArg Subtype.val (congrFun (Prod.mk.inj hEq).1 i)
        exact congrArg Subtype.val ((listBoolLenEquiv L).injective hi)
      · exact congrArg Subtype.val ((listBoolLenEquiv rem).injective (Prod.mk.inj hEq).2)
    have hw_eq : encCompBits rest₁ = encCompBits rest₂ := by
      simpa only [hx₁, hx₂, List.tail_cons] using splitBlocks_inj hsplit_eq
    have hrest_eq : rest₁ = rest₂ := by
      rw [← decCompBits_encCompBits hne₁ hpos₁, ← decCompBits_encCompBits hne₂ hpos₂, hw_eq]
    exact Subtype.ext (by rw [hx₁, hx₂, hrest_eq])
  classical
  have hfin_int : (InternalDegreeSeqSet t n).Finite :=
    (finite_boundedDegreeSeqSet ht (1 + n * (t - 1))).subset fun b hb ↦ by
      rw [mem_internalDegreeSeqSet_iff] at hb
      rw [mem_boundedDegreeSeqSet_iff]
      exact ⟨hb.1, by rw [hb.2]⟩
  let _ : Fintype (InternalDegreeSeqSet t n) := hfin_int.fintype
  have hcard_eq : (InternalDegreeSeqSet t n).ncard = Fintype.card (InternalDegreeSeqSet t n) := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hle_fin : Fintype.card (InternalDegreeSeqSet t n) ≤ Fintype.card Target := by
    have hinj_on : Set.InjOn phi ↑(Finset.univ : Finset (InternalDegreeSeqSet t n)) :=
      fun _ _ _ _ h ↦ hphi_inj h
    calc Fintype.card (InternalDegreeSeqSet t n)
        = (Finset.univ : Finset (InternalDegreeSeqSet t n)).card := Finset.card_univ.symm
      _ = ((Finset.univ : Finset (InternalDegreeSeqSet t n)).image phi).card :=
          (Finset.card_image_of_injOn hinj_on).symm
      _ ≤ (Finset.univ : Finset Target).card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card Target := Finset.card_univ
  rw [hcard_eq, ← hcard_target]
  exact hle_fin

/-- **Exponential Growth Bound `< 2^n` (`\eqref{eq:asy-coefficients}`,
`unit-fractions-calc-time.tex:129-130, 224-235, 488-493`)**: for every `t ≥ 2`, there exist
`1 < ρ_t < 2` and `C_t > 0` such that `g_t(n) ≤ C_t * ρ_t^n` for all `n : ℕ`. -/
theorem exists_rho_lt_two_gSeq_le {t : ℕ} (ht : 2 ≤ t) :
    ∃ ρ : ℝ, 1 < ρ ∧ ρ < 2 ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (gSeq t n : ℝ) ≤ C * ρ ^ n := by
  set L : ℕ := t + 2
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hL_ge4 : 4 ≤ L := by omega
  have h2L_ge16 : (16 : ℝ) ≤ (2 : ℝ) ^ L := by
    have : (2 : ℝ) ^ 4 ≤ (2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hL_ge4
    norm_num at this ⊢
    exact this
  set base : ℝ := (2 : ℝ) ^ L - 1
  have hbase_gt1 : 1 < base := by dsimp only [base]; linarith
  have hbase_pos : 0 ≤ base := by linarith
  set ρ : ℝ := base ^ ((1 : ℝ) / (L : ℝ))
  have hρ_gt1 : 1 < ρ := Real.one_lt_rpow hbase_gt1 (by positivity)
  have hρ_lt2 : ρ < 2 := by
    have hlt : base < (2 : ℝ) ^ L := by dsimp only [base]; linarith
    calc ρ < ((2 : ℝ) ^ L) ^ ((1 : ℝ) / (L : ℝ)) :=
          Real.rpow_lt_rpow hbase_pos hlt (by positivity)
      _ = (2 : ℝ) ^ ((L : ℝ) * ((1 : ℝ) / (L : ℝ))) := by
          rw [← Real.rpow_natCast (2 : ℝ) L, ← Real.rpow_mul (by norm_num)]
      _ = 2 := by
          rw [mul_one_div_cancel (ne_of_gt hL_pos), Real.rpow_one]
  have hρ_pow_L : ρ ^ L = base := by
    dsimp only [ρ]
    rw [← Real.rpow_natCast _ L, ← Real.rpow_mul hbase_pos, one_div_mul_cancel (ne_of_gt hL_pos),
      Real.rpow_one]
  refine ⟨ρ, hρ_gt1, hρ_lt2, (2 : ℝ) ^ L, by positivity, fun n ↦ ?_⟩
  by_cases hn : 2 ≤ n
  · have hnat := gSeq_le_pow_sub_one_blocks ht hn
    set q := (n - 2) / L
    set rem := (n - 2) % L
    have hrem_le : rem ≤ L := le_of_lt (Nat.mod_lt _ (by omega : 0 < L))
    have hLq_le : L * q ≤ n := by
      have : L * q ≤ n - 2 := Nat.mul_div_le (n - 2) L
      omega
    have hcast : (gSeq t n : ℝ) ≤ base ^ q * (2 : ℝ) ^ rem := by
      have h2_ge1 : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
      have h1 : (gSeq t n : ℝ) ≤ (((2 ^ L - 1 : ℕ) ^ q * 2 ^ rem : ℕ) : ℝ) := by
        exact_mod_cast hnat
      simpa only [base, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h2_ge1, Nat.cast_ofNat,
        Nat.cast_one] using h1
    calc (gSeq t n : ℝ)
        ≤ base ^ q * (2 : ℝ) ^ rem := hcast
      _ = ρ ^ (L * q) * (2 : ℝ) ^ rem := by rw [← hρ_pow_L, pow_mul]
      _ ≤ ρ ^ n * (2 : ℝ) ^ L := by
          refine mul_le_mul (pow_le_pow_right₀ (le_of_lt hρ_gt1) hLq_le)
            (pow_le_pow_right₀ (by norm_num) hrem_le) (by positivity) (by positivity)
      _ = (2 : ℝ) ^ L * ρ ^ n := mul_comm _ _
  · have hn_cases : n = 0 ∨ n = 1 := by omega
    have hg_le1 : gSeq t n ≤ 1 := by
      rcases hn_cases with rfl | rfl
      · rw [gSeq_zero ht]
      · rw [← ncard_internalDegreeSeqSet_eq_gSeq ht 1]
        have heq : InternalDegreeSeqSet t 1 = {[1]} := by
          ext b
          simp only [mem_internalDegreeSeqSet_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hc, hsum⟩
            cases b with
            | nil => simp only [List.sum_nil] at hsum; omega
            | cons b₀ rest =>
              rcases hc with ⟨rfl, hpos, _⟩
              cases rest with
              | nil => rfl
              | cons b₁ rs =>
                have := hpos b₁ List.mem_cons_self
                simp only [List.sum_cons] at hsum
                omega
          · rintro rfl
            exact ⟨⟨rfl, fun _ hx ↦ absurd hx List.not_mem_nil, List.isChain_singleton 1⟩, rfl⟩
        rw [heq, Set.ncard_singleton]
    have hg_real : (gSeq t n : ℝ) ≤ 1 := by exact_mod_cast hg_le1
    have h1_le_ρn : (1 : ℝ) ≤ ρ ^ n := one_le_pow₀ (le_of_lt hρ_gt1)
    nlinarith

/-- **Linear Output Bit-Length Bound `< c_t N + O(1)` with `0 < c_t < 1` (`Abstract` & `Section 3`,
`unit-fractions-calc-time.tex:129-130, 488-493`)**: for every `t ≥ 2`, there exist `0 < c < 1` and
`B ≥ 0` such that for all `N : ℕ` and all `n < N`, `intBitLength (g_t(n)) ≤ c * N + B`. -/
theorem exists_const_lt_one_gSeq_bitLength {t : ℕ} (ht : 2 ≤ t) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∃ B : ℝ, 0 ≤ B ∧
      ∀ N : ℕ, ∀ n < N, (intBitLength (gSeq t n : ℤ) : ℝ) ≤ c * (N : ℝ) + B := by
  rcases exists_rho_lt_two_gSeq_le ht with ⟨ρ, hρ₁, hρ₂, C, hC_pos, hbound⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogρ_pos : 0 < Real.log ρ := Real.log_pos hρ₁
  have hlogρ_lt : Real.log ρ < Real.log 2 := Real.log_lt_log (by linarith) hρ₂
  set c : ℝ := Real.log ρ / Real.log 2
  set C₁ : ℝ := max C 1
  set B : ℝ := Real.log C₁ / Real.log 2 + 1
  have hC₁_ge1 : 1 ≤ C₁ := le_max_right C 1
  have hB_nonneg : 0 ≤ B := by
    have : 0 ≤ Real.log C₁ := Real.log_nonneg hC₁_ge1
    positivity
  refine ⟨c, div_pos hlogρ_pos hlog2, (div_lt_one hlog2).mpr hlogρ_lt, B, hB_nonneg,
    fun N n hn ↦ ?_⟩
  have h1_le : (1 : ℝ) ≤ C₁ * ρ ^ N := by
    have : (1 : ℝ) ≤ ρ ^ N := one_le_pow₀ (le_of_lt hρ₁)
    nlinarith
  have habs_le : (|(gSeq t n : ℤ)| : ℝ) ≤ C₁ * ρ ^ N := by
    rw [abs_of_nonneg (by positivity)]
    calc ((gSeq t n : ℤ) : ℝ) = (gSeq t n : ℝ) := by norm_cast
      _ ≤ C * ρ ^ n := hbound n
      _ ≤ C₁ * ρ ^ n := mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)
      _ ≤ C₁ * ρ ^ N := mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (le_of_lt hρ₁) (le_of_lt hn)) (by linarith)
  have hbit := intBitLength_le_log_div_log_two_add_one h1_le habs_le
  have hlog_expand : Real.log (C₁ * ρ ^ N) / Real.log 2 + 1 = c * (N : ℝ) + B := by
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
    dsimp only [c, B]
    ring
  rwa [hlog_expand] at hbit

/-! ### 2. Generating function identity (`\eqref{eq:power-series}`) -/

private def lastVal : List ℕ → ℕ
  | [] => 0
  | [x] => x
  | _ :: y :: ys => lastVal (y :: ys)

private lemma lastVal_snoc : ∀ (prev : List ℕ) (m : ℕ), lastVal (prev ++ [m]) = m
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: y :: ys, m => lastVal_snoc (y :: ys) m

private lemma snoc_inj :
    ∀ {p₁ p₂ : List ℕ} {m₁ m₂ : ℕ}, p₁ ++ [m₁] = p₂ ++ [m₂] → p₁ = p₂ ∧ m₁ = m₂
  | [], [], _, _, h => ⟨rfl, List.singleton_inj.mp h⟩
  | [], _ :: _, _, _, h => by
    have := congrArg List.length h
    simp only [List.nil_append, List.cons_append, List.length_cons, List.length_append] at this
    omega
  | _ :: _, [], _, _, h => by
    have := congrArg List.length h
    simp only [List.cons_append, List.length_cons, List.length_append, List.nil_append] at this
    omega
  | x :: xs, y :: ys, m₁, m₂, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    rcases snoc_inj h.2 with ⟨rfl, rfl⟩
    exact ⟨h.1 ▸ rfl, rfl⟩

private lemma isChain_snoc_iff {R : ℕ → ℕ → Prop} :
    ∀ {prev : List ℕ}, prev ≠ [] → ∀ (m : ℕ),
      List.IsChain R (prev ++ [m]) ↔ List.IsChain R prev ∧ R (lastVal prev) m
  | [], hne => absurd rfl hne
  | [x], _ => fun m ↦ by
    simp only [List.singleton_append, List.isChain_cons_cons, List.isChain_singleton, lastVal,
      true_and, and_true]
  | x :: y :: ys, _ => fun m ↦ by
    rw [List.cons_append, List.cons_append, List.isChain_cons_cons, ← List.cons_append,
      isChain_snoc_iff (List.cons_ne_nil y ys) m, lastVal, ← and_assoc, ← List.isChain_cons_cons]

private lemma snoc_decomp :
    ∀ {b : List ℕ}, 2 ≤ b.length → ∃ prev m, prev ≠ [] ∧ b = prev ++ [m]
  | [], h => by simp at h
  | [_], h => by simp at h
  | x :: y :: ys, _ => by
    cases ys with
    | nil => exact ⟨[x], y, List.cons_ne_nil x [], rfl⟩
    | cons z zs =>
      rcases snoc_decomp (b := y :: z :: zs) (by simp) with ⟨prev', m, _, hEq⟩
      exact ⟨x :: prev', m, List.cons_ne_nil x prev', by simp only [List.cons_append, hEq]⟩

private def neChains (t : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[1]}
  | k + 1 =>
    (neChains t k).biUnion fun prev ↦
      (Finset.Icc 1 (t * lastVal prev)).image fun m ↦ prev ++ [m]

private lemma mem_neChains_iff (t : ℕ) :
    ∀ (k : ℕ) (b : List ℕ), b ∈ neChains t k ↔ b.length = k + 1 ∧ IsBoundedDegreeChain t b
  | 0, b => by
    simp only [neChains, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨rfl, rfl, fun _ hx ↦ absurd hx List.not_mem_nil, List.isChain_singleton 1⟩
    · rintro ⟨hlen, hc⟩
      cases b with
      | nil => simp at hlen
      | cons b₀ rest =>
        cases rest with
        | nil => exact congrArg (· :: []) hc.1
        | cons b₁ rs => simp at hlen
  | k + 1, b => by
    simp only [neChains, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨prev, hprev, m, ⟨hm₁, hm_le⟩, rfl⟩
      rcases (mem_neChains_iff t k prev).mp hprev with ⟨hlen_p, hc_p⟩
      cases prev with
      | nil => simp at hlen_p
      | cons p₀ ps =>
        rcases hc_p with ⟨rfl, hpos_p, hch_p⟩
        refine ⟨by simp only [List.length_append, List.length_singleton, hlen_p], ?_⟩
        simp only [List.cons_append, isBoundedDegreeChain_cons_iff]
        refine ⟨trivial, fun x hx ↦ ?_, ?_⟩
        · rw [List.mem_append, List.mem_singleton] at hx
          rcases hx with hxp | rfl
          · exact hpos_p x hxp
          · exact hm₁
        · exact (isChain_snoc_iff (List.cons_ne_nil 1 ps) m).mpr ⟨hch_p, hm_le⟩
    · rintro ⟨hlen, hc⟩
      rcases snoc_decomp (b := b) (by omega) with ⟨prev, m, hprev_ne, rfl⟩
      have hlen_p : prev.length = k + 1 := by
        simp only [List.length_append, List.length_singleton] at hlen
        omega
      cases prev with
      | nil => exact absurd rfl hprev_ne
      | cons p₀ ps =>
        simp only [List.cons_append, isBoundedDegreeChain_cons_iff] at hc
        rcases hc with ⟨rfl, hpos, hch⟩
        have hm₁ : 1 ≤ m := hpos m (List.mem_append_right _ (List.mem_singleton.mpr rfl))
        have hpos_p : ∀ x ∈ ps, 1 ≤ x := fun x hx ↦ hpos x (List.mem_append_left _ hx)
        have hch_pair := (isChain_snoc_iff (List.cons_ne_nil 1 ps) m).mp hch
        refine ⟨1 :: ps, (mem_neChains_iff t k (1 :: ps)).mpr ⟨hlen_p, rfl, hpos_p, hch_pair.1⟩,
          m, ⟨hm₁, hch_pair.2⟩, rfl⟩

private lemma neChains_sum_and_last_pos {t : ℕ} :
    ∀ {k : ℕ} {b : List ℕ}, b ∈ neChains t k → k + 1 ≤ b.sum ∧ 1 ≤ lastVal b
  | 0, b, hb => by
    rw [neChains, Finset.mem_singleton] at hb
    subst hb
    exact ⟨le_rfl, le_rfl⟩
  | k + 1, b, hb => by
    simp only [neChains, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc] at hb
    rcases hb with ⟨prev, hprev, m, ⟨hm₁, _⟩, rfl⟩
    rcases neChains_sum_and_last_pos hprev with ⟨hsum_p, _⟩
    rw [List.sum_append, List.sum_singleton, lastVal_snoc]
    exact ⟨by omega, hm₁⟩

private noncomputable def chainPolySeries (t k s : ℕ) : _root_.PowerSeries ℤ :=
  ∑ b ∈ neChains t k, (_root_.PowerSeries.X : _root_.PowerSeries ℤ) ^ (b.sum + s * lastVal b)

private lemma chainPolySeries_zero (t s : ℕ) :
    chainPolySeries t 0 s = (_root_.PowerSeries.X : _root_.PowerSeries ℤ) ^ (s + 1) := by
  simp only [chainPolySeries, neChains, Finset.sum_singleton, List.sum_singleton, lastVal,
    mul_one, add_comm 1 s]

private lemma coeff_chainPolySeries_of_lt {t k s N : ℕ} (hN : N < k + 1 + s) :
    _root_.PowerSeries.coeff N (chainPolySeries t k s) = 0 := by
  rw [chainPolySeries, map_sum]
  apply Finset.sum_eq_zero
  intro b hb
  rcases neChains_sum_and_last_pos hb with ⟨hsum, hlast⟩
  have hs_le : s ≤ s * lastVal b := Nat.le_mul_of_pos_right s hlast
  rw [_root_.PowerSeries.coeff_X_pow, ite_eq_right (by omega)]

private lemma one_sub_mul_sum_Icc_pow {R : Type*} [CommRing R] (q : R) (M : ℕ) :
    (1 - q) * (∑ m ∈ Finset.Icc 1 M, q ^ m) = q - q ^ (M + 1) := by
  induction M with
  | zero =>
    simp only [Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.sum_empty, mul_zero, zero_add,
      pow_one, sub_self]
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos M), mul_add, ih, pow_succ]
    ring

private lemma one_sub_X_pow_mul_chainPolySeries_succ (t k s : ℕ) :
    (1 - (_root_.PowerSeries.X : _root_.PowerSeries ℤ) ^ (s + 1)) *
        chainPolySeries t (k + 1) s =
      (_root_.PowerSeries.X : _root_.PowerSeries ℤ) ^ (s + 1) * chainPolySeries t k 0 -
        (_root_.PowerSeries.X : _root_.PowerSeries ℤ) ^ (s + 1) *
          chainPolySeries t k (t * (s + 1)) := by
  have hne_succ : neChains t (k + 1) =
      (neChains t k).biUnion fun prev ↦
        (Finset.Icc 1 (t * lastVal prev)).image fun m ↦ prev ++ [m] := rfl
  simp only [chainPolySeries, hne_succ]
  have hdisj : Set.PairwiseDisjoint (↑(neChains t k) : Set (List ℕ))
      (fun prev ↦ (Finset.Icc 1 (t * lastVal prev)).image fun m ↦ prev ++ [m]) := by
    intro p₁ _ p₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨m₁, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨m₂, _, heq⟩
    exact hne (snoc_inj heq.symm).1
  rw [Finset.sum_biUnion hdisj, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun prev _ ↦ ?_
  have hinj : Set.InjOn (fun m : ℕ ↦ prev ++ [m]) ↑(Finset.Icc 1 (t * lastVal prev)) := by
    intro m₁ _ m₂ _ heq
    exact (snoc_inj heq).2
  rw [Finset.sum_image hinj]
  set X : _root_.PowerSeries ℤ := _root_.PowerSeries.X
  have hfactor : (∑ m ∈ Finset.Icc 1 (t * lastVal prev),
      X ^ ((prev ++ [m]).sum + s * lastVal (prev ++ [m]))) =
      X ^ prev.sum * ∑ m ∈ Finset.Icc 1 (t * lastVal prev), (X ^ (s + 1)) ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [List.sum_append, List.sum_singleton, lastVal_snoc, ← pow_mul, ← pow_add]
    congr 1
    ring
  rw [hfactor, ← mul_assoc, mul_comm (1 - X ^ (s + 1)) (X ^ prev.sum), mul_assoc,
    one_sub_mul_sum_Icc_pow (X ^ (s + 1)) (t * lastVal prev)]
  simp only [zero_mul, add_zero, ← pow_mul, ← pow_add]
  have heq₁ : prev.sum + (s + 1) = (s + 1) + prev.sum := add_comm _ _
  have heq₂ : prev.sum + (s + 1) * (t * lastVal prev + 1) =
      (s + 1) + (prev.sum + t * (s + 1) * lastVal prev) := by ring
  rw [mul_sub, ← pow_add, ← pow_add, heq₁, heq₂]

private noncomputable def tailGenSeries (t s : ℕ) : _root_.PowerSeries ℤ :=
  _root_.PowerSeries.mk fun N ↦
    ∑ k ∈ Finset.range N, _root_.PowerSeries.coeff N (chainPolySeries t k s)

private lemma coeff_tailGenSeries_eq_sum_of_le {t s M N : ℕ} (hMN : N ≤ M) :
    _root_.PowerSeries.coeff N (tailGenSeries t s) =
      _root_.PowerSeries.coeff N (∑ k ∈ Finset.range M, chainPolySeries t k s) := by
  rw [tailGenSeries, _root_.PowerSeries.coeff_mk, map_sum]
  apply Finset.sum_subset (Finset.range_mono hMN)
  intro k hkM hkN
  rw [Finset.mem_range] at hkM hkN
  exact coeff_chainPolySeries_of_lt (by omega)

private lemma coeff_tailGenSeries_of_lt {t s N : ℕ} (hN : N < s + 1) :
    _root_.PowerSeries.coeff N (tailGenSeries t s) = 0 := by
  rw [tailGenSeries, _root_.PowerSeries.coeff_mk]
  apply Finset.sum_eq_zero
  intro k _
  exact coeff_chainPolySeries_of_lt (by omega)

private lemma one_add_tailGenSeries_zero {t : ℕ} (ht : 2 ≤ t) :
    1 + tailGenSeries t 0 = huffmanGenSeries t := by
  ext n
  rw [map_add, _root_.PowerSeries.coeff_one, coeff_huffmanGenSeries]
  rcases n with _ | n'
  · rw [ite_eq_left rfl, coeff_tailGenSeries_of_lt (by omega : 0 < 0 + 1), add_zero, gSeq_zero ht,
      Nat.cast_one]
  · set n := n' + 1
    have hn_pos : 1 ≤ n := Nat.succ_pos n'
    rw [ite_eq_right (by omega : n ≠ 0), zero_add, tailGenSeries, _root_.PowerSeries.coeff_mk]
    let slice : ℕ → Finset (List ℕ) := fun k ↦ (neChains t k).filter fun b ↦ b.sum = n
    have hcoeff_k : ∀ k : ℕ, _root_.PowerSeries.coeff n (chainPolySeries t k 0) =
        ((slice k).card : ℤ) := by
      intro k
      simp only [chainPolySeries, zero_mul, add_zero, map_sum, _root_.PowerSeries.coeff_X_pow]
      have hboole : (∑ b ∈ neChains t k, if n = b.sum then (1 : ℤ) else 0) =
          ∑ b ∈ neChains t k, if b.sum = n then (1 : ℤ) else 0 :=
        Finset.sum_congr rfl fun b _ ↦ by simp only [eq_comm]
      rw [hboole, Finset.sum_boole]
    simp_rw [hcoeff_k]
    rw [← Nat.cast_sum]
    congr 1
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range n) : Set ℕ) slice := by
      intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro b hb₁ hb₂
      simp only [slice, Finset.mem_filter] at hb₁ hb₂
      have hl₁ := ((mem_neChains_iff t k₁ b).mp hb₁.1).1
      have hl₂ := ((mem_neChains_iff t k₂ b).mp hb₂.1).1
      omega
    rw [← Finset.card_biUnion hdisj, ← ncard_internalDegreeSeqSet_eq_gSeq ht n]
    set S_fin := (Finset.range n).biUnion slice
    have hset_eq : (↑S_fin : Set (List ℕ)) = InternalDegreeSeqSet t n := by
      ext b
      simp only [S_fin, slice, Finset.coe_biUnion, Finset.mem_coe, Finset.mem_range,
        Set.mem_iUnion, Finset.mem_filter, mem_internalDegreeSeqSet_iff]
      constructor
      · rintro ⟨k, _, hmem, hsum⟩
        exact ⟨((mem_neChains_iff t k b).mp hmem).2, hsum⟩
      · rintro ⟨hc, hsum⟩
        have hb_ne : b ≠ [] := by
          rintro rfl
          simp only [List.sum_nil] at hsum
          omega
        have hblen : 1 ≤ b.length := List.length_pos_iff.mpr hb_ne
        set k := b.length - 1
        have hmem : b ∈ neChains t k :=
          (mem_neChains_iff t k b).mpr ⟨by omega, hc⟩
        have hk_lt : k < n := by
          have := (neChains_sum_and_last_pos hmem).1
          omega
        exact ⟨k, hk_lt, hmem, hsum⟩
    rw [← hset_eq, Set.ncard_coe_finset]

private lemma coeff_mul_congr_right {α f₁ f₂ : _root_.PowerSeries ℤ} {N : ℕ}
    (h : ∀ m ≤ N, _root_.PowerSeries.coeff m f₁ = _root_.PowerSeries.coeff m f₂) :
    _root_.PowerSeries.coeff N (α * f₁) = _root_.PowerSeries.coeff N (α * f₂) := by
  rw [_root_.PowerSeries.coeff_mul, _root_.PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
  rw [Finset.mem_antidiagonal] at hab
  rw [h b (by omega)]

private lemma tailGenSeries_step {t : ℕ} (ht : 2 ≤ t) (s : ℕ) :
    tailGenSeries t s =
      shiftedGeomSeries (s + 1) *
        (huffmanGenSeries t - (_root_.PowerSeries.X : _root_.PowerSeries ℤ) ^ (s + 1) -
          tailGenSeries t (t * (s + 1))) := by
  set X : _root_.PowerSeries ℤ := _root_.PowerSeries.X
  have h1_sub : (1 - X ^ (s + 1)) * tailGenSeries t s =
      X ^ (s + 1) * (huffmanGenSeries t - X ^ (s + 1) - tailGenSeries t (t * (s + 1))) := by
    ext N
    set sumS := ∑ k ∈ Finset.range (N + 1), chainPolySeries t k s
    set sum0 := ∑ k ∈ Finset.range N, chainPolySeries t k 0
    set sumT := ∑ k ∈ Finset.range N, chainPolySeries t k (t * (s + 1))
    have hpoly_id : (1 - X ^ (s + 1)) * sumS =
        X ^ (s + 1) * ((1 + sum0) - X ^ (s + 1) - sumT) := by
      dsimp only [sumS, sum0, sumT]
      rw [Finset.sum_range_succ', mul_add, chainPolySeries_zero, Finset.mul_sum,
        Finset.sum_congr rfl fun k _ ↦ one_sub_X_pow_mul_chainPolySeries_succ t k s]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    rw [coeff_mul_congr_right (f₂ := sumS)
      (fun m hm ↦ coeff_tailGenSeries_eq_sum_of_le (by omega)),
      hpoly_id]
    refine coeff_mul_congr_right fun m hm ↦ ?_
    rw [← one_add_tailGenSeries_zero ht]
    simp only [map_sub, map_add]
    rw [coeff_tailGenSeries_eq_sum_of_le (M := N) hm,
      coeff_tailGenSeries_eq_sum_of_le (M := N) hm]
  calc tailGenSeries t s
      = 1 * tailGenSeries t s := (one_mul _).symm
    _ = ((1 - X ^ (s + 1)) * geomSeries (s + 1)) * tailGenSeries t s := by
          rw [one_sub_X_pow_mul_geomSeries (Nat.succ_pos s)]
    _ = geomSeries (s + 1) * ((1 - X ^ (s + 1)) * tailGenSeries t s) := by ring
    _ = geomSeries (s + 1) *
          (X ^ (s + 1) * (huffmanGenSeries t - X ^ (s + 1) - tailGenSeries t (t * (s + 1)))) := by
          rw [h1_sub]
    _ = (X ^ (s + 1) * geomSeries (s + 1)) *
          (huffmanGenSeries t - X ^ (s + 1) - tailGenSeries t (t * (s + 1))) := by ring
    _ = shiftedGeomSeries (s + 1) *
          (huffmanGenSeries t - X ^ (s + 1) - tailGenSeries t (t * (s + 1))) := by
          rw [shiftedGeomSeries_eq_X_pow_mul (Nat.succ_pos s)]

private lemma huffmanGenSeries_mul_denPartial_sub_numPartial {t : ℕ} (ht : 2 ≤ t) (J : ℕ) :
    huffmanGenSeries t * huffmanDenPartial t J - huffmanNumPartial t J =
      (-1 : _root_.PowerSeries ℤ) ^ J * shiftedGeomProdSeries t J *
        tailGenSeries t (hp t (J + 1) - 1) := by
  have ht1 : 1 ≤ t := by omega
  induction J with
  | zero =>
    simp only [huffmanDenPartial_zero, huffmanNumPartial_zero, shiftedGeomProdSeries_zero,
      pow_zero, zero_add, hp_one, Nat.sub_self, mul_one, one_mul, ← one_add_tailGenSeries_zero ht]
    ring
  | succ J ih =>
    have hhp_pos : 1 ≤ hp t (J + 1) := hp_pos ht1 (Nat.succ_pos J)
    have hs_succ : (hp t (J + 1) - 1) + 1 = hp t (J + 1) := Nat.sub_add_cancel hhp_pos
    have ht_mul : t * hp t (J + 1) = hp t (J + 2) - 1 := by
      rw [hp_succ t (J + 1)]
      omega
    have hstep := tailGenSeries_step ht (hp t (J + 1) - 1)
    rw [hs_succ, ht_mul] at hstep
    rw [huffmanDenPartial_succ, huffmanNumPartial_succ, mul_add]
    have hlhs : huffmanGenSeries t * huffmanDenPartial t J +
        huffmanGenSeries t *
          ((-1 : _root_.PowerSeries ℤ) ^ (J + 1) * shiftedGeomProdSeries t (J + 1)) -
        (huffmanNumPartial t J +
          (-1 : _root_.PowerSeries ℤ) ^ (J + 1) *
            (_root_.PowerSeries.X : _root_.PowerSeries ℤ) ^ hp t (J + 1) *
            shiftedGeomProdSeries t (J + 1)) =
        (huffmanGenSeries t * huffmanDenPartial t J - huffmanNumPartial t J) +
        (-1 : _root_.PowerSeries ℤ) ^ (J + 1) * shiftedGeomProdSeries t (J + 1) *
          (huffmanGenSeries t - (_root_.PowerSeries.X : _root_.PowerSeries ℤ) ^ hp t (J + 1)) := by
      ring
    rw [hlhs, ih, hstep, shiftedGeomProdSeries_succ, pow_succ]
    ring

/-- For `2 ≤ t` and every `n < σ_{J + 1}`, the `n`-th coefficient of
`huffmanGenSeries t * huffmanDenPartial t J` equals the `n`-th coefficient of
`huffmanNumPartial t J`. -/
theorem coeff_huffmanGenSeries_mul_denPartial_eq_numPartial {t J n : ℕ} (ht : 2 ≤ t)
    (hn : n < sigma t (J + 1)) :
    _root_.PowerSeries.coeff n (huffmanGenSeries t * huffmanDenPartial t J) =
      _root_.PowerSeries.coeff n (huffmanNumPartial t J) := by
  have ht1 : 1 ≤ t := by omega
  rw [← sub_eq_zero, ← map_sub, huffmanGenSeries_mul_denPartial_sub_numPartial ht J]
  rw [_root_.PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨a, b⟩ hab
  rw [Finset.mem_antidiagonal] at hab
  by_cases hb : b < hp t (J + 1)
  · have hhp_pos : 1 ≤ hp t (J + 1) := hp_pos ht1 (Nat.succ_pos J)
    rw [coeff_tailGenSeries_of_lt (by omega : b < (hp t (J + 1) - 1) + 1), mul_zero]
  · have ha : a < sigma t J := by
      rw [sigma_succ] at hn
      omega
    rw [_root_.PowerSeries.coeff_mul]
    have h0 : (∑ p ∈ Finset.antidiagonal a,
        _root_.PowerSeries.coeff p.1 ((-1 : _root_.PowerSeries ℤ) ^ J) *
          _root_.PowerSeries.coeff p.2 (shiftedGeomProdSeries t J)) = 0 := by
      apply Finset.sum_eq_zero
      rintro ⟨c, d⟩ hcd
      rw [Finset.mem_antidiagonal] at hcd
      rw [coeff_shiftedGeomProdSeries_of_lt_sigma ht1 (by omega : d < sigma t J), mul_zero]
    rw [h0, zero_mul]

/-- **Generating Function Identity (`\eqref{eq:power-series}`,
`unit-fractions-calc-time.tex:549-555`, Flajolet–Prodinger 1987 Theorem 2 /
Elsholtz–Heuberger–Prodinger 2013 Theorem 6)**: for `2 ≤ t`,
`H_t(q) * D_t(q) = N_t(q)` in `ℤ⟦X⟧`. -/
theorem huffmanGenSeries_mul_den_eq_num {t : ℕ} (ht : 2 ≤ t) :
    huffmanGenSeries t * huffmanDenSeries t = huffmanNumSeries t := by
  have ht1 : 1 ≤ t := by omega
  ext n
  have hn_lt : n < sigma t (n + 1) := lt_of_lt_of_le (Nat.lt_succ_self n) (le_sigma ht1 (n + 1))
  have hden_agree : ∀ m ≤ n,
      _root_.PowerSeries.coeff m (huffmanDenSeries t) =
        _root_.PowerSeries.coeff m (huffmanDenPartial t n) := fun m hm ↦ by
    have htrunc : truncIndex t (n + 1) ≤ n := by
      by_contra hgt
      push Not at hgt
      have h1 : n + 1 ≤ truncIndex t (n + 1) := hgt
      rw [le_truncIndex_iff_sigma_lt ht1 (Nat.succ_pos n)] at h1
      exact h1.not_ge (le_sigma ht1 (n + 1))
    exact (coeff_huffmanDenPartial_eq_of_lt ht1 htrunc (Nat.lt_succ_of_le hm)).symm
  rw [coeff_mul_congr_right hden_agree,
    coeff_huffmanGenSeries_mul_denPartial_eq_numPartial ht hn_lt,
    coeff_huffmanNumSeries]

/-- The constant term of `huffmanDenPartial t J` equals `1` for `1 ≤ t`. -/
theorem constantCoeff_huffmanDenPartial_eq_one {t : ℕ} (ht : 1 ≤ t) (J : ℕ) :
    _root_.PowerSeries.constantCoeff (huffmanDenPartial t J) = 1 := by
  rw [← _root_.PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_huffmanDenPartial,
    Finset.sum_range_succ']
  have h0 : _root_.PowerSeries.coeff 0
      ((-1 : _root_.PowerSeries ℤ) ^ 0 * shiftedGeomProdSeries t 0) = 1 := by
    simpa only [pow_zero, one_mul, sigma_zero] using coeff_sigma_shiftedGeomProdSeries ht 0
  have hrest : (∑ k ∈ Finset.range J,
      _root_.PowerSeries.coeff 0
        ((-1 : _root_.PowerSeries ℤ) ^ (k + 1) * shiftedGeomProdSeries t (k + 1))) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    have hpos : 0 < sigma t (k + 1) := lt_of_lt_of_le (Nat.succ_pos k) (le_sigma ht (k + 1))
    rw [_root_.PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_antidiagonal] at hab
    rw [coeff_shiftedGeomProdSeries_of_lt_sigma ht (by omega : b < sigma t (k + 1)), mul_zero]
  rw [hrest, h0, zero_add]

/-- The constant term of `huffmanDenSeries t` equals `1` for `1 ≤ t`
(`unit-fractions-calc-time.tex:726`). -/
theorem constantCoeff_huffmanDenSeries_eq_one {t : ℕ} (ht : 1 ≤ t) :
    _root_.PowerSeries.constantCoeff (huffmanDenSeries t) = 1 := by
  rw [← _root_.PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_huffmanDenSeries,
    _root_.PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_huffmanDenPartial_eq_one ht 0]

/-- **Quotient Representation of `H_t(q)` (`\eqref{eq:power-series}`,
`unit-fractions-calc-time.tex:550-554`)**: `huffmanDenSeries t` has unit constant term `1`, and
`H_t(q) = N_t(q) * D_t(q)⁻¹` in `ℤ⟦X⟧`. -/
theorem huffmanGenSeries_eq_num_mul_invOfUnit {t : ℕ} (ht : 2 ≤ t) :
    huffmanGenSeries t =
      huffmanNumSeries t * _root_.PowerSeries.invOfUnit (huffmanDenSeries t) 1 := by
  have hconst : _root_.PowerSeries.constantCoeff (huffmanDenSeries t) = ↑(1 : ℤˣ) :=
    constantCoeff_huffmanDenSeries_eq_one (by omega)
  calc huffmanGenSeries t
      = huffmanGenSeries t * 1 := (mul_one _).symm
    _ = huffmanGenSeries t *
          (huffmanDenSeries t * _root_.PowerSeries.invOfUnit (huffmanDenSeries t) 1) := by
          rw [mul_comm (huffmanDenSeries t), _root_.PowerSeries.invOfUnit_mul _ 1 hconst]
    _ = (huffmanGenSeries t * huffmanDenSeries t) *
          _root_.PowerSeries.invOfUnit (huffmanDenSeries t) 1 := (mul_assoc _ _ _).symm
    _ = huffmanNumSeries t * _root_.PowerSeries.invOfUnit (huffmanDenSeries t) 1 := by
          rw [huffmanGenSeries_mul_den_eq_num ht]

/-- **Exact Truncated Division Formula for `g_t(n)`**: for `2 ≤ t`, any precision `N`, and any
`J ≥ truncIndex t N`, the truncated polynomial quotient
`PaperLib.PowerSeries.divSeriesPoly (huffmanNumPartial t J) (huffmanDenPartial t J) 1 N` has
`n`-th coefficient `(gSeq t n : ℤ)` for all `n < N` (and `0` for `n ≥ N`). -/
theorem gSeq_eq_coeff_divSeriesPoly {t N J n : ℕ} (ht : 2 ≤ t) (hJ : truncIndex t N ≤ J) :
    (PaperLib.PowerSeries.divSeriesPoly
        (huffmanNumPartial t J) (huffmanDenPartial t J) 1 N).coeff n =
      if n < N then (gSeq t n : ℤ) else 0 := by
  have ht1 : 1 ≤ t := by omega
  have hconst : _root_.PowerSeries.constantCoeff (huffmanDenPartial t J) = ↑(1 : ℤˣ) :=
    constantCoeff_huffmanDenPartial_eq_one ht1 J
  rw [PaperLib.PowerSeries.coeff_divSeriesPoly_eq hconst N n]
  split_ifs with hn
  · have hN_pos : 1 ≤ N := by omega
    have hsig_ge : N ≤ sigma t (J + 1) := by
      by_contra hlt
      push Not at hlt
      have := (le_truncIndex_iff_sigma_lt ht1 hN_pos).mpr hlt
      omega
    have hdiff : huffmanGenSeries t -
        huffmanNumPartial t J * _root_.PowerSeries.invOfUnit (huffmanDenPartial t J) 1 =
        (huffmanGenSeries t * huffmanDenPartial t J - huffmanNumPartial t J) *
          _root_.PowerSeries.invOfUnit (huffmanDenPartial t J) 1 := by
      rw [sub_mul, mul_assoc, mul_comm (huffmanDenPartial t J),
        _root_.PowerSeries.invOfUnit_mul _ 1 hconst, mul_one]
    have hzero : _root_.PowerSeries.coeff n
        (huffmanGenSeries t -
          huffmanNumPartial t J * _root_.PowerSeries.invOfUnit (huffmanDenPartial t J) 1) = 0 := by
      rw [hdiff, _root_.PowerSeries.coeff_mul]
      apply Finset.sum_eq_zero
      rintro ⟨a, b⟩ hab
      rw [Finset.mem_antidiagonal] at hab
      rw [map_sub,
        coeff_huffmanGenSeries_mul_denPartial_eq_numPartial ht (by omega : a < sigma t (J + 1)),
        sub_self, zero_mul]
    rw [map_sub, sub_eq_zero] at hzero
    rw [← hzero, coeff_huffmanGenSeries]
  · rfl

end Papers.arxiv_1901_11343
