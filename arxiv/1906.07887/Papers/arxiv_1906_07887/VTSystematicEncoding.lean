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
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_1906_07887.VTCodes
public import Papers.arxiv_1906_07887.VTRateAndBounds

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring

/-!
# Systematic Encoding and Exact Size of Binary VT Codes of Length $2^q - 1$

This module formalizes Section 3.2 (item 3) and Section 3.4 of Kedar Tatwawadi and Shubham Chandak,
*Tutorial on algebraic deletion correction codes* (`arXiv:1906.07887v1`):
1. Parity positions $1, 2, 2^2, \dots, 2^{q-1}$ (`parityPos`) and the complementary ordered data
   positions (`dataPos`, `posEquiv`) in $\mathrm{Fin}(2^q - 1)$.
2. The Abdel-Ghaffar–Ferreira systematic encoder (`vtSystematicEncode`) mapping $m = 2^q - q - 1$
   data bits to $VT_a(2^q - 1)$ by placing data bits in the non-power-of-two coordinates and
   setting the $q$ power-of-two coordinates to the $q$-bit binary expansion of the target syndrome
   residue $\hat{a} \in \mathbb{Z}_{2^q}$ (`vtSystematicEncode_systematic`,
   `vtSystematicEncode_parity`, `vtSystematicEncode_mem_vtCode`).
3. Uniform exact cardinality $|VT_a(2^q - 1)| = 2^{2^q - q - 1}$ for every $a \in \mathbb{Z}_{2^q}$
   (`card_vtCode_two_pow_sub_one`) and the resulting bijection
   `vtSystematicEquiv : (Fin (2 ^ q - q - 1) → ZMod 2) ≃ vtCodeFinset (2 ^ q - 1) a`.

## Main declarations

* `parityPos`, `dataPos`, `posEquiv`: decomposition of $\mathrm{Fin}(2^q - 1)$ into the $m$ data
  coordinates and the $q$ power-of-two parity coordinates $2^j - 1$ ($j \in \mathrm{Fin}\ q$).
* `vtParityTarget`, `vtSystematicEncode`: systematic VT encoder for $n = 2^q - 1$ (Section 3.4,
  lines 226–238).
* `vtSystematicEncode_systematic`, `vtSystematicEncode_parity`, `vtSystematicEncode_mem_vtCode`:
  verification that `vtSystematicEncode` preserves all $m$ data bits and satisfies the $VT_a(n)$
  syndrome congruence.
* `card_vtCode_two_pow_sub_one`, `vtSystematicEquiv`: uniform code size
  $|VT_a(2^q - 1)| = 2^{2^q - q - 1}$ (Section 3.2, item 3, line 197) and bijection onto
  $VT_a(2^q - 1)$.

## Source correspondence

* `main.tex`:
  * Section 3.2, item 3 (line 197): `card_vtCode_two_pow_sub_one`.
  * Section 3.4 (lines 223–240): `parityPos`, `dataPos`, `vtParityTarget`, `vtSystematicEncode`,
    `vtSystematicEncode_systematic`, `vtSystematicEncode_parity`, `vtSystematicEncode_mem_vtCode`,
    `vtSystematicEquiv`.
-/

public section

namespace Papers.arxiv_1906_07887

/-- The $j$-th power-of-two parity coordinate $2^j - 1$ (1-indexed $2^j$) in
$\mathrm{Fin}(2^q - 1)$ for $j \in \mathrm{Fin}\ q$. -/
def parityPos (q : ℕ) (j : Fin q) : Fin (2 ^ q - 1) :=
  ⟨2 ^ j.val - 1, by
    have hlt : 2 ^ j.val < 2 ^ q := Nat.pow_lt_pow_right (by omega) j.isLt
    have h1 : 1 ≤ 2 ^ j.val := Nat.one_le_two_pow
    omega⟩

theorem parityPos_injective (q : ℕ) : Function.Injective (parityPos q) := by
  intro j₁ j₂ h
  have hval : 2 ^ j₁.val - 1 = 2 ^ j₂.val - 1 := congrArg Fin.val h
  have h1 : 1 ≤ 2 ^ j₁.val := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ j₂.val := Nat.one_le_two_pow
  have hpow : 2 ^ j₁.val = 2 ^ j₂.val := by omega
  exact Fin.ext (Nat.pow_right_injective (by omega) hpow)

private lemma card_compl_parityPos (q : ℕ) :
    (Finset.univ \ Finset.univ.image (parityPos q)).card = 2 ^ q - q - 1 := by
  rw [Finset.card_sdiff]
  have hinter : Finset.univ.image (parityPos q) ∩ Finset.univ = Finset.univ.image (parityPos q) :=
    Finset.inter_univ _
  rw [hinter, Finset.card_univ, Fintype.card_fin,
    Finset.card_image_of_injective _ (parityPos_injective q), Finset.card_univ, Fintype.card_fin]
  omega

/-- The $m = 2^q - q - 1$ ordered data coordinates in $\mathrm{Fin}(2^q - 1)$, i.e. all indices
other than the power-of-two parity coordinates $2^j - 1$. -/
def dataPos (q : ℕ) : Fin (2 ^ q - q - 1) ↪o Fin (2 ^ q - 1) :=
  (Finset.univ \ Finset.univ.image (parityPos q)).orderEmbOfFin (card_compl_parityPos q)

theorem dataPos_ne_parityPos (q : ℕ) (k : Fin (2 ^ q - q - 1)) (j : Fin q) :
    dataPos q k ≠ parityPos q j := by
  have hmem : dataPos q k ∈ Finset.univ \ Finset.univ.image (parityPos q) :=
    Finset.orderEmbOfFin_mem _ (card_compl_parityPos q) k
  rw [Finset.mem_sdiff, Finset.mem_image] at hmem
  intro heq
  exact hmem.2 ⟨j, Finset.mem_univ j, heq.symm⟩

/-- Equivalence decomposing $\mathrm{Fin}(2^q - 1)$ into the $m = 2^q - q - 1$ data coordinates
and the $q$ power-of-two parity coordinates for $q \ge 1$. -/
noncomputable def posEquiv (q : ℕ) (hq : 1 ≤ q) :
    Fin (2 ^ q - q - 1) ⊕ Fin q ≃ Fin (2 ^ q - 1) := by
  refine Equiv.ofBijective (Sum.elim (dataPos q) (parityPos q)) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · intro u v huv
    rcases u with k₁ | j₁ <;> rcases v with k₂ | j₂
    · exact congrArg Sum.inl ((dataPos q).injective huv)
    · exact absurd huv (dataPos_ne_parityPos q k₁ j₂)
    · exact absurd huv.symm (dataPos_ne_parityPos q k₂ j₁)
    · exact congrArg Sum.inr (parityPos_injective q huv)
  · simp only [Fintype.card_sum, Fintype.card_fin]
    have hq_lt : q < 2 ^ q := Nat.lt_two_pow_self
    omega

/-- The $q$-bit target residue $\hat{a} = a - \sum_{k} (\mathrm{dataPos}(k) + 1) b_k \pmod{2^q}$
whose binary expansion determines the $q$ parity bits in Section 3.4 (`main.tex:234–238`). -/
def vtParityTarget (q : ℕ) (a : ZMod ((2 ^ q - 1) + 1))
    (b : Fin (2 ^ q - q - 1) → ZMod 2) : ZMod (2 ^ q) :=
  (a.val : ZMod (2 ^ q)) - ∑ k : Fin (2 ^ q - q - 1),
    (((dataPos q k).val + 1 : ℕ) : ZMod (2 ^ q)) * (if b k = 0 then 0 else 1)

/-- **Section 3.4 (Abdel-Ghaffar–Ferreira systematic encoding, `main.tex:226–238`)**:
Encodes $m = 2^q - q - 1$ data bits $b$ into $VT_a(2^q - 1)$ by placing $b$ in the
non-power-of-two positions and placing the $q$-bit binary expansion of $\hat{a}$ in positions
$1, 2, \dots, 2^{q-1}$. -/
noncomputable def vtSystematicEncode (q : ℕ) (hq : 1 ≤ q)
    (a : ZMod ((2 ^ q - 1) + 1)) (b : Fin (2 ^ q - q - 1) → ZMod 2) :
    Fin (2 ^ q - 1) → ZMod 2 :=
  fun i ↦ match (posEquiv q hq).symm i with
  | Sum.inl k => b k
  | Sum.inr j =>
      if (vtParityTarget q a b).val.testBit j.val then 1 else 0

theorem vtSystematicEncode_systematic (q : ℕ) (hq : 1 ≤ q) (a : ZMod ((2 ^ q - 1) + 1))
    (b : Fin (2 ^ q - q - 1) → ZMod 2) (k : Fin (2 ^ q - q - 1)) :
    vtSystematicEncode q hq a b (dataPos q k) = b k := by
  have hsymm : (posEquiv q hq).symm (dataPos q k) = Sum.inl k :=
    (posEquiv q hq).symm_apply_apply (Sum.inl k)
  simp [vtSystematicEncode, hsymm]

theorem vtSystematicEncode_parity (q : ℕ) (hq : 1 ≤ q) (a : ZMod ((2 ^ q - 1) + 1))
    (b : Fin (2 ^ q - q - 1) → ZMod 2) (j : Fin q) :
    vtSystematicEncode q hq a b (parityPos q j) =
      if (vtParityTarget q a b).val.testBit j.val then 1 else 0 := by
  have hsymm : (posEquiv q hq).symm (parityPos q j) = Sum.inr j :=
    (posEquiv q hq).symm_apply_apply (Sum.inr j)
  simp [vtSystematicEncode, hsymm]

private lemma sum_two_pow_testBit (q x : ℕ) (hx : x < 2 ^ q) :
    ∑ j : Fin q, 2 ^ j.val * (if x.testBit j.val then 1 else 0) = x := by
  induction q generalizing x with
  | zero =>
    simp at hx
    simp [hx]
  | succ q ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Nat.testBit_zero, Fin.val_succ, pow_succ',
      Nat.testBit_succ]
    have hx2 : x / 2 < 2 ^ q := by
      rw [pow_succ'] at hx
      omega
    have hmul : ∑ i : Fin q, 2 * 2 ^ i.val * (if (x / 2).testBit i.val then 1 else 0) =
        2 * ∑ i : Fin q, 2 ^ i.val * (if (x / 2).testBit i.val then 1 else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hmul, ih (x / 2) hx2]
    rcases Nat.mod_two_eq_zero_or_one x with hmod | hmod
    · simp [hmod]
      omega
    · simp [hmod]
      omega

/-- **Section 3.4 (`main.tex:234–238`)**: Every codeword produced by `vtSystematicEncode`
belongs to $VT_a(2^q - 1)$. -/
theorem vtSystematicEncode_mem_vtCode (q : ℕ) (hq : 1 ≤ q) (a : ZMod ((2 ^ q - 1) + 1))
    (b : Fin (2 ^ q - q - 1) → ZMod 2) :
    vtSystematicEncode q hq a b ∈ vtCode (2 ^ q - 1) a := by
  rw [mem_vtCode_iff]
  have hN : (2 ^ q - 1) + 1 = 2 ^ q := by
    have : 1 ≤ 2 ^ q := Nat.one_le_two_pow
    omega
  have : NeZero (2 ^ q) := ⟨by positivity⟩
  have hmod2q : (TauCeti.vtSyndrome 1 (vtSystematicEncode q hq a b) : ZMod (2 ^ q)) =
      (a.val : ZMod (2 ^ q)) := by
    rw [TauCeti.vtSyndrome_one_eq, Nat.cast_sum, ← Equiv.sum_comp (posEquiv q hq),
      Fintype.sum_sum_type]
    push_cast
    have hdata_sum :
        (∑ k : Fin (2 ^ q - q - 1),
          ((((posEquiv q hq (Sum.inl k)).val : ZMod (2 ^ q)) + 1) *
            ((vtSystematicEncode q hq a b (posEquiv q hq (Sum.inl k))).val : ZMod (2 ^ q)))) =
        ∑ k : Fin (2 ^ q - q - 1),
          (((dataPos q k).val + 1 : ℕ) : ZMod (2 ^ q)) * (if b k = 0 then 0 else 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have heq : posEquiv q hq (Sum.inl k) = dataPos q k := rfl
      rw [heq, vtSystematicEncode_systematic]
      have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases h01 (b k) with h0 | h1
      · simp [h0]
      · simp [h1, ZMod.val_one]
    have hpar_sum :
        (∑ j : Fin q,
          ((((posEquiv q hq (Sum.inr j)).val : ZMod (2 ^ q)) + 1) *
            ((vtSystematicEncode q hq a b (posEquiv q hq (Sum.inr j))).val : ZMod (2 ^ q)))) =
        vtParityTarget q a b := by
      have hnat :
          ∑ j : Fin q,
            ((posEquiv q hq (Sum.inr j)).val + 1) *
              (vtSystematicEncode q hq a b (posEquiv q hq (Sum.inr j))).val =
          (vtParityTarget q a b).val := by
        have hterm : ∀ j : Fin q,
            ((posEquiv q hq (Sum.inr j)).val + 1) *
              (vtSystematicEncode q hq a b (posEquiv q hq (Sum.inr j))).val =
            2 ^ j.val * (if (vtParityTarget q a b).val.testBit j.val then 1 else 0) := by
          intro j
          have heq : posEquiv q hq (Sum.inr j) = parityPos q j := rfl
          rw [heq, vtSystematicEncode_parity]
          have hpos_val : (parityPos q j).val + 1 = 2 ^ j.val := by
            have h1 : 1 ≤ 2 ^ j.val := Nat.one_le_two_pow
            simp only [parityPos]
            omega
          rw [hpos_val]
          split_ifs <;> simp [ZMod.val_one]
        simp_rw [hterm]
        exact sum_two_pow_testBit q (vtParityTarget q a b).val (ZMod.val_lt _)
      have hcast :
          ((∑ j : Fin q,
            ((posEquiv q hq (Sum.inr j)).val + 1) *
              (vtSystematicEncode q hq a b (posEquiv q hq (Sum.inr j))).val : ℕ) : ZMod (2 ^ q)) =
          (((vtParityTarget q a b).val : ℕ) : ZMod (2 ^ q)) := congrArg Nat.cast hnat
      push_cast at hcast
      rwa [ZMod.natCast_zmod_val] at hcast
    rw [hdata_sum, hpar_sum]
    dsimp only [vtParityTarget]
    ring
  have hval_eq : (TauCeti.vtSyndrome 1 (vtSystematicEncode q hq a b) :
      ZMod ((2 ^ q - 1) + 1)).val = a.val := by
    have h1 := congrArg ZMod.val hmod2q
    have ha_lt : a.val < 2 ^ q := by
      have := ZMod.val_lt a
      omega
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha_lt] at h1
    rw [ZMod.val_natCast]
    conv_lhs => rw [hN]
    exact h1
  exact ZMod.val_injective _ hval_eq

theorem vtSystematicEncode_injective (q : ℕ) (hq : 1 ≤ q) (a : ZMod ((2 ^ q - 1) + 1)) :
    Function.Injective (vtSystematicEncode q hq a) := by
  intro b₁ b₂ h
  ext k
  have hk := congrFun h (dataPos q k)
  rwa [vtSystematicEncode_systematic, vtSystematicEncode_systematic] at hk

/-- **Section 3.2, item 3 (`main.tex:197`)**: For $n = 2^q - 1$, every VT code $VT_a(n)$ has the
exact same cardinality $|VT_a(2^q - 1)| = 2^{2^q - q - 1} = \frac{2^n}{n + 1}$. -/
theorem card_vtCode_two_pow_sub_one (q : ℕ) (a : ZMod ((2 ^ q - 1) + 1)) :
    (vtCodeFinset (2 ^ q - 1) a).card = 2 ^ (2 ^ q - q - 1) := by
  cases q with
  | zero =>
    have huniv : vtCodeFinset (2 ^ 0 - 1) a = Finset.univ := by
      ext x
      simp only [mem_vtCodeFinset_iff, mem_vtCode_iff, Finset.mem_univ, iff_true]
      apply ZMod.val_injective
      have ha_lt : a.val < 1 := ZMod.val_lt a
      have hx_lt : (TauCeti.vtSyndrome 1 x : ZMod ((2 ^ 0 - 1) + 1)).val < 1 := ZMod.val_lt _
      omega
    rw [huniv, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    norm_num
  | succ q' =>
    have hq : 1 ≤ q' + 1 := by omega
    have hge : ∀ c : ZMod ((2 ^ (q' + 1) - 1) + 1),
        2 ^ (2 ^ (q' + 1) - (q' + 1) - 1) ≤ (vtCodeFinset (2 ^ (q' + 1) - 1) c).card := by
      intro c
      have hsub : Finset.univ.image (vtSystematicEncode (q' + 1) hq c) ⊆
          vtCodeFinset (2 ^ (q' + 1) - 1) c := by
        intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨b, _, rfl⟩ := hx
        rw [mem_vtCodeFinset_iff]
        exact vtSystematicEncode_mem_vtCode (q' + 1) hq c b
      calc
        2 ^ (2 ^ (q' + 1) - (q' + 1) - 1)
          = (Finset.univ : Finset (Fin (2 ^ (q' + 1) - (q' + 1) - 1) → ZMod 2)).card := by simp
        _ = (Finset.univ.image (vtSystematicEncode (q' + 1) hq c)).card :=
          (Finset.card_image_of_injective _ (vtSystematicEncode_injective (q' + 1) hq c)).symm
        _ ≤ (vtCodeFinset (2 ^ (q' + 1) - 1) c).card := Finset.card_le_card hsub
    have hsum := sum_card_vtCode_eq_two_pow (2 ^ (q' + 1) - 1)
    have hN : (2 ^ (q' + 1) - 1) + 1 = 2 ^ (q' + 1) := by
      have : 1 ≤ 2 ^ (q' + 1) := Nat.one_le_two_pow
      omega
    have hq_lt : q' + 1 < 2 ^ (q' + 1) := Nat.lt_two_pow_self
    have hexp : (q' + 1) + (2 ^ (q' + 1) - (q' + 1) - 1) = 2 ^ (q' + 1) - 1 := by omega
    by_contra hne
    have hgt : 2 ^ (2 ^ (q' + 1) - (q' + 1) - 1) < (vtCodeFinset (2 ^ (q' + 1) - 1) a).card := by
      have := hge a
      omega
    have hsum_gt :
        ∑ _c : ZMod ((2 ^ (q' + 1) - 1) + 1), 2 ^ (2 ^ (q' + 1) - (q' + 1) - 1) <
          ∑ c : ZMod ((2 ^ (q' + 1) - 1) + 1), (vtCodeFinset (2 ^ (q' + 1) - 1) c).card :=
      Finset.sum_lt_sum (fun c _ ↦ hge c) ⟨a, Finset.mem_univ a, hgt⟩
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at hsum_gt
    conv_lhs at hsum_gt => rw [hN, ← pow_add, hexp]
    omega

/-- Explicit bijection between data words $\mathbb{F}_2^{2^q - q - 1}$ and the VT code
$VT_a(2^q - 1)$ given by Abdel-Ghaffar–Ferreira systematic encoding (`main.tex:226–240`). -/
noncomputable def vtSystematicEquiv (q : ℕ) (hq : 1 ≤ q) (a : ZMod ((2 ^ q - 1) + 1)) :
    (Fin (2 ^ q - q - 1) → ZMod 2) ≃ vtCodeFinset (2 ^ q - 1) a := by
  refine Equiv.ofBijective
    (fun b ↦ ⟨vtSystematicEncode q hq a b,
      (mem_vtCodeFinset_iff _ _ _).mpr (vtSystematicEncode_mem_vtCode q hq a b)⟩) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · intro b₁ b₂ h
    exact vtSystematicEncode_injective q hq a (congrArg Subtype.val h)
  · rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_coe,
      card_vtCode_two_pow_sub_one]

end Papers.arxiv_1906_07887
