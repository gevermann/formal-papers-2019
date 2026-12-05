module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Watson, "A ZPP ${ }^{\text {NP
   }[1]}$ Lifting Theorem", lipics-stacs-2019-59, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2019.59. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2019_59.Models

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Extension
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Foundations.Combinatorics.Lautemann
import CslibFrontier.Foundations.Combinatorics.MajorityVote
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Foundations.Data.List.OfFn
import Papers.lipics_stacs_2019_59.Amplification

/-!
# Theorem 1(i): `ZPP^{NP[1]} = CautiousBPP^{NP[1]}`

This module proves Theorem 1(i) of Watson (STACS 2019) in the polynomial-time Turing-machine
model (`ZPPNP1` and `CautiousBPPNP1`): for every encoding `enc : α ↪ List Bool`,
`ZPPNP1 enc = CautiousBPPNP1 enc`.

The inclusion `ZPPNP1 enc ⊆ CautiousBPPNP1 enc` converts each random branch of a `ZPP^{NP[1]}`
machine into either a query branch (when `outFalse` and `outTrue` are distinct `some` values) or
a direct branch (otherwise). The converse `CautiousBPPNP1 enc ⊆ ZPPNP1 enc` amplifies the
cautious machine via independent trials (using `Cslib.card_filter_card_filter_le_le`), extends
the amplified predicates to raw bit words via `ComputableInPolyTime.exists_pair_bool_extension`,
combines the original `NP` oracle with the shift-non-covering `NP` oracle via `Decoder.pair`
and `IsVerifier.of_padding`, and applies `shift_cover_prob_ge_three_fourths`.
-/

namespace Papers.lipics_stacs_2019_59

open Cslib Cslib.Complexity Turing.MultiTapeTM Finset

/-! ### Part 1: `ZPP^{NP[1]} ⊆ CautiousBPP^{NP[1]}` -/

/-- **Theorem 1(i), easy direction**: `ZPP^{NP[1]} ⊆ CautiousBPP^{NP[1]}`. -/
public theorem zppNP1_subset_cautiousBPPNP1 {α : Type} (enc : α ↪ List Bool) :
    ZPPNP1 enc ⊆ CautiousBPPNP1 enc := by
  rintro L ⟨p, L', q, outFalse, outTrue, hL', hq, hOF, hOT, hdec⟩
  let makesQuery : α × List Bool → Bool := fun x =>
    (outFalse x).isSome && (outTrue x).isSome &&
      ((outFalse x).getD false != (outTrue x).getD false)
  let directOut : α × List Bool → Bool := fun x =>
    if (outFalse x).isSome then (outFalse x).getD false else (outTrue x).getD false
  let flipBit : α × List Bool → Bool := fun x => (outFalse x).getD false
  have hOF_some : ComputableInPolyTime (fun x => (outFalse x).isSome)
      (encPair enc encBits) encBool :=
    ComputableInPolyTime.optionIsSome hOF
  have hOT_some : ComputableInPolyTime (fun x => (outTrue x).isSome)
      (encPair enc encBits) encBool :=
    ComputableInPolyTime.optionIsSome hOT
  have hOF_get : ComputableInPolyTime (fun x => (outFalse x).getD false)
      (encPair enc encBits) encBool :=
    ComputableInPolyTime.optionGetDWithInput hOF (.const false)
  have hOT_get : ComputableInPolyTime (fun x => (outTrue x).getD false)
      (encPair enc encBits) encBool :=
    ComputableInPolyTime.optionGetDWithInput hOT (.const false)
  have hmq : ComputableInPolyTime makesQuery (encPair enc encBits) encBool := by
    dsimp [makesQuery]
    fun_prop
  have hdo : ComputableInPolyTime directOut (encPair enc encBits) encBool := by
    dsimp [directOut]
    fun_prop
  have hfb : ComputableInPolyTime flipBit (encPair enc encBits) encBool := hOF_get
  refine ⟨p, L', makesQuery, directOut, flipBit, q, hL', hmq, hdo, hfb, hq, ?_⟩
  intro a
  classical
  obtain ⟨hzero, hprob⟩ := hdec a
  set r := p.eval (enc a).length
  refine ⟨fun s hq_s => ?_, ?_⟩
  · -- When `makesQuery = true`, `outFalse = some b0` and `outTrue = some (!b0)`.
    dsimp [makesQuery] at hq_s
    rw [Bool.and_eq_true, Bool.and_eq_true] at hq_s
    obtain ⟨⟨hs0, hs1⟩, hne⟩ := hq_s
    obtain ⟨b0, hb0⟩ := Option.isSome_iff_exists.mp hs0
    obtain ⟨b1, hb1⟩ := Option.isSome_iff_exists.mp hs1
    rw [hb0, hb1] at hne
    simp only [Option.getD_some, bne_iff_ne] at hne
    have hb1_eq : b1 = !b0 := by cases b0 <;> cases b1 <;> first | rfl | exact absurd rfl hne
    have hbne : (b0 != b1) = true := bne_iff_ne.mpr hne
    simp only [cautiousBPPNP1Eval_eq, makesQuery, flipBit, hb0, hb1, Option.isSome_some,
      Option.getD_some, Bool.true_and, hbne, ↓reduceIte]
    by_cases hmem : q (a, List.ofFn s) ∈ L'
    · have hz := hzero s b1 (by simp [zppNP1Eval_eq, hmem, hb1])
      simpa [hmem, hb1_eq] using hz
    · have hz := hzero s b0 (by simp [zppNP1Eval_eq, hmem, hb0])
      simpa [hmem] using hz
  · -- Every branch where `zppNP1Eval` is `isSome` is answered correctly.
    refine hprob.trans (Nat.mul_le_mul_left 4 (card_le_card fun s hs => ?_))
    have hisSome : (zppNP1Eval L' q outFalse outTrue a (List.ofFn s)).isSome = true :=
      (mem_filter.mp hs).2
    refine mem_filter.mpr ⟨mem_univ s, @decide_eq_true _ (Classical.propDecidable _) ?_⟩
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hisSome
    have hiff : b = true ↔ a ∈ L := hzero s b hb
    have heval : cautiousBPPNP1Eval L' makesQuery directOut flipBit q a (List.ofFn s) = b := by
      simp only [zppNP1Eval_eq] at hb
      simp only [cautiousBPPNP1Eval_eq, makesQuery, directOut, flipBit]
      cases h0 : outFalse (a, List.ofFn s) with
      | none =>
        cases h1 : outTrue (a, List.ofFn s) with
        | none => by_cases hm : q (a, List.ofFn s) ∈ L' <;> simp [hm, h0, h1] at hb
        | some b1 =>
          by_cases hm : q (a, List.ofFn s) ∈ L'
          · simp [hm, h1] at hb; simp [hb]
          · simp [hm, h0] at hb
      | some b0 =>
        cases h1 : outTrue (a, List.ofFn s) with
        | none =>
          by_cases hm : q (a, List.ofFn s) ∈ L'
          · simp [hm, h1] at hb
          · simp [hm, h0] at hb; simp [hb]
        | some b1 =>
          by_cases hne : b0 ≠ b1
          · have hb1_eq : b1 = !b0 := by
              cases b0 <;> cases b1 <;> first | rfl | exact absurd rfl hne
            have hbne : (b0 != b1) = true := bne_iff_ne.mpr hne
            by_cases hm : q (a, List.ofFn s) ∈ L'
            · simp only [hm, ↓reduceIte, h1, Option.some.injEq] at hb
              subst hb
              simp [hm, hb1_eq]
            · simp only [hm, ↓reduceIte, h0, Option.some.injEq] at hb
              subst hb
              simp [hm, hbne]
          · push Not at hne
            subst hne
            by_cases hm : q (a, List.ofFn s) ∈ L'
            · simp [hm, h1] at hb; simp [hb]
            · simp [hm, h0] at hb; simp [hb]
    rw [heval]
    exact hiff

/-! ### Part 2: Amplification and bit-row helpers for `CautiousBPP^{NP[1]} ⊆ ZPP^{NP[1]}` -/

section CautiousToZPPHelpers

/-- Row-major equivalence between flat bit strings of length `rows * cols` and `rows` blocks of
length `cols`. -/
private def rowEquiv (rows cols : ℕ) :
    (Fin (rows * cols) → Bool) ≃ (Fin rows → BitString cols) where
  toFun ω i k := ω ⟨i.1 * cols + k.1, by
    have h1 : (i.1 + 1) * cols ≤ rows * cols := Nat.mul_le_mul_right cols i.2
    have h2 : i.1 * cols + k.1 < (i.1 + 1) * cols := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left k.2 _
    exact lt_of_lt_of_le h2 h1⟩
  invFun f p :=
    have hcols : 0 < cols := by
      by_contra hc
      have : cols = 0 := by omega
      subst this; exact Nat.not_lt_zero _ p.2
    have hlt : p.1 < cols * rows := Nat.lt_of_lt_of_eq p.2 (Nat.mul_comm _ _)
    f ⟨p.1 / cols, Nat.div_lt_of_lt_mul hlt⟩
      ⟨p.1 % cols, Nat.mod_lt _ hcols⟩
  left_inv ω := by
    funext ⟨p, hp⟩
    have hcols : 0 < cols := by
      by_contra hc; have : cols = 0 := by omega
      subst this; exact Nat.not_lt_zero _ hp
    dsimp only
    congr 1
    exact Fin.ext (by
      dsimp only
      rw [Nat.mul_comm (p / cols) cols, Nat.div_add_mod])
  right_inv f := by
    funext i k
    have hcols : 0 < cols := Nat.lt_of_le_of_lt (Nat.zero_le _) k.2
    have hdiv : (i.1 * cols + k.1) / cols = i.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hcols, Nat.div_eq_of_lt k.2, Nat.add_zero]
    have hmod : (i.1 * cols + k.1) % cols = k.1 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.2]
    change f ⟨(i.1 * cols + k.1) / cols, _⟩ ⟨(i.1 * cols + k.1) % cols, _⟩ = f i k
    congr 1
    · exact Fin.ext hdiv
    · exact Fin.ext hmod

private theorem listRow_ofFn_rowEquiv {rows cols : ℕ}
    (ω : Fin (rows * cols) → Bool) (i : Fin rows) :
    BitString.listRow cols i.1 (List.ofFn ω) = List.ofFn (rowEquiv rows cols ω i) := by
  apply List.ext_getElem (by simp)
  intro k hk _
  simp only [BitString.length_listRow] at hk
  rw [BitString.getElem_listRow hk]
  have hlt : i.1 * cols + k < rows * cols := by
    have h1 : (i.1 + 1) * cols ≤ rows * cols := Nat.mul_le_mul_right cols i.2
    have h2 : i.1 * cols + k < (i.1 + 1) * cols := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hk _
    exact lt_of_lt_of_le h2 h1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hlt)]
  simp [rowEquiv]

private theorem listRow_zero_append_replicate {w k : ℕ} {u : List Bool} (hu : u.length = w) :
    BitString.listRow w 0 (u ++ List.replicate k false) = u := by
  apply List.ext_getElem (by simp [hu])
  intro j hj _
  simp only [BitString.length_listRow] at hj
  rw [BitString.getElem_listRow hj, Nat.zero_mul, Nat.zero_add,
    List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
    List.getElem?_eq_getElem (by omega)]
  rfl

private theorem listRow_zero_ofFn_of_le {m m₁ : ℕ} (hm : m ≤ m₁) (s : Fin m₁ → Bool) :
    BitString.listRow m 0 (List.ofFn s) = List.ofFn (fun i : Fin m => s ⟨i.1, by omega⟩) := by
  apply List.ext_getElem (by simp)
  intro j hj _
  simp only [BitString.length_listRow] at hj
  rw [BitString.getElem_listRow hj, Nat.zero_mul, Nat.zero_add,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]
  simp only [Option.getD_some, List.getElem_ofFn]

private theorem zipWith_xor_ofFn {r : ℕ} (u v : BitString r) :
    List.zipWith Bool.xor (List.ofFn u) (List.ofFn v) = List.ofFn (u + v) := by
  apply List.ext_getElem (by simp)
  intro j hj _
  simp only [List.length_zipWith, List.length_ofFn, min_self] at hj
  simp [Pi.add_apply, Bool.add_eq_xor]

/-- Half-runs parameter for time-complexity amplification: `6 * m₁ + 60 = 6 * (m₁ + 9) + 6`. -/
private def ampHalf (m₁ : ℕ) : ℕ := 6 * m₁ + 60

/-- Number of independent repetitions: `2 * ampHalf m₁ = 12 * m₁ + 120`. -/
private def ampRuns (m₁ : ℕ) : ℕ := 2 * ampHalf m₁

/-- Amplified seed length: `ampRuns m₁ * m₁`. -/
private def ampSeedLen (m₁ : ℕ) : ℕ := ampRuns m₁ * m₁

private theorem ampSeedLen_ge_twelve {m₁ : ℕ} (hm₁ : 1 ≤ m₁) : 12 ≤ ampSeedLen m₁ := by
  have h1 : 132 ≤ ampRuns m₁ := by unfold ampRuns ampHalf; omega
  calc 12 ≤ 132 * 1 := by norm_num
    _ ≤ ampRuns m₁ * m₁ := Nat.mul_le_mul h1 hm₁

private theorem four_mul_ampSeedLen_le_two_pow {m₁ : ℕ} (hm₁ : 1 ≤ m₁) :
    4 * ampSeedLen m₁ ≤ 2 ^ (m₁ + 9) := by
  unfold ampSeedLen ampRuns ampHalf
  rcases eq_or_lt_of_le hm₁ with rfl | hge2
  · decide
  · have hge2' : 2 ≤ m₁ := hge2
    clear hm₁ hge2
    induction m₁, hge2' using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have hstep : 4 * (2 * (6 * (k + 1) + 60) * (k + 1)) ≤
          2 * (4 * (2 * (6 * k + 60) * k)) := by nlinarith
      calc 4 * (2 * (6 * (k + 1) + 60) * (k + 1))
          ≤ 2 * (4 * (2 * (6 * k + 60) * k)) := hstep
        _ ≤ 2 * 2 ^ (k + 9) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1 + 9) := by
          have hexp : k + 1 + 9 = (k + 9) + 1 := by omega
          rw [hexp]; ring

private theorem four_mul_ampSeedLen_mul_eight_pow_lt {m₁ : ℕ} (hm₁ : 1 ≤ m₁) :
    4 * ampSeedLen m₁ * 8 ^ ampHalf m₁ < 9 ^ ampHalf m₁ := by
  have h1 := four_mul_ampSeedLen_le_two_pow hm₁
  have h2 : 2 ^ (m₁ + 9) * 8 ^ ampHalf m₁ < 9 ^ ampHalf m₁ := by
    rw [show ampHalf m₁ = 6 * (m₁ + 9) + 6 by unfold ampHalf; omega]
    exact Cslib.two_pow_mul_eight_pow_lt (m₁ + 9)
  exact (Nat.mul_le_mul_right _ h1).trans_lt h2

/-- Polynomial giving `ampRuns (p₁.eval n)` at input length `n`. -/
private noncomputable def ampRunsPoly (p₁ : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 12 * p₁ + Polynomial.C 120

/-- Polynomial giving `ampSeedLen (p₁.eval n)` at input length `n`. -/
private noncomputable def ampSeedPoly (p₁ : Polynomial ℕ) : Polynomial ℕ :=
  ampRunsPoly p₁ * p₁

/-- Polynomial giving `(1 + 4 * ampSeedLen (p₁.eval n)) * ampSeedLen (p₁.eval n)`. -/
private noncomputable def zppSeedPoly (p₁ : Polynomial ℕ) : Polynomial ℕ :=
  (Polynomial.C 1 + Polynomial.C 4 * ampSeedPoly p₁) * ampSeedPoly p₁

@[simp]
private theorem eval_ampRunsPoly (p₁ : Polynomial ℕ) (n : ℕ) :
    (ampRunsPoly p₁).eval n = ampRuns (p₁.eval n) := by
  simp [ampRunsPoly, ampRuns, ampHalf]; ring

@[simp]
private theorem eval_ampSeedPoly (p₁ : Polynomial ℕ) (n : ℕ) :
    (ampSeedPoly p₁).eval n = ampSeedLen (p₁.eval n) := by
  simp [ampSeedPoly, ampSeedLen]

@[simp]
private theorem eval_zppSeedPoly (p₁ : Polynomial ℕ) (n : ℕ) :
    (zppSeedPoly p₁).eval n =
      (1 + 4 * ampSeedLen (p₁.eval n)) * ampSeedLen (p₁.eval n) := by
  simp [zppSeedPoly]

/-- Splitting a flat ZPP seed of length `(1 + 4 * r') * r'` into `(s', shifts)`. -/
private def splitZppEquiv (r' : ℕ) :
    (Fin ((1 + 4 * r') * r') → Bool) ≃ BitString r' × (Fin (4 * r') → BitString r') :=
  (rowEquiv (1 + 4 * r') r').trans
    { toFun := fun f => (f ⟨0, by omega⟩, fun i => f ⟨i.1 + 1, by omega⟩)
      invFun := fun p j =>
        if h : j.1 = 0 then p.1 else p.2 ⟨j.1 - 1, by omega⟩
      left_inv := fun f => by
        funext j
        by_cases h : j.1 = 0
        · simp only [h, ↓reduceDIte]
          congr 1; exact Fin.ext h.symm
        · simp only [h, ↓reduceDIte]
          congr 1; exact Fin.ext (by change j.1 - 1 + 1 = j.1; omega)
      right_inv := fun ⟨s', sh⟩ => by
        ext k
        · simp
        · simp }

private theorem listRow_zero_splitZpp {r' : ℕ} (ω : Fin ((1 + 4 * r') * r') → Bool) :
    BitString.listRow r' 0 (List.ofFn ω) = List.ofFn (splitZppEquiv r' ω).1 := by
  simpa [splitZppEquiv] using
    listRow_ofFn_rowEquiv (rows := 1 + 4 * r') (cols := r') ω ⟨0, by omega⟩

private theorem listRow_succ_splitZpp {r' : ℕ} (ω : Fin ((1 + 4 * r') * r') → Bool)
    (i : Fin (4 * r')) :
    BitString.listRow r' (i.1 + 1) (List.ofFn ω) = List.ofFn ((splitZppEquiv r' ω).2 i) := by
  simpa [splitZppEquiv] using
    listRow_ofFn_rowEquiv (rows := 1 + 4 * r') (cols := r') ω ⟨i.1 + 1, by omega⟩

/-- Decoder for tagged queries `(tag, ((w, b), ω))` to the combined `NP` oracle. -/
private def combQueryDec :
    Decoder (encPair encBool (encPair (encPair encBits encBool) encBits)) :=
  Decoder.pair Decoder.bool (Decoder.pair (Decoder.pair Decoder.bits Decoder.bool) Decoder.bits)

private theorem combQueryDec_word_length_le (x : List Bool) :
    (combQueryDec.decode x).2.1.1.length ≤ x.length := by
  change (unframe (unframe (dropFrame x))).length ≤ x.length
  exact (length_unframe_le _).trans ((length_unframe_le _).trans (length_dropFrame_le x))

private theorem poly_eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    q.eval a ≤ q.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

end CautiousToZPPHelpers

/-! ### Part 3: `CautiousBPP^{NP[1]} ⊆ ZPP^{NP[1]}` -/

/-- **Theorem 1(i), main direction**: `CautiousBPP^{NP[1]} ⊆ ZPP^{NP[1]}`. -/
public theorem cautiousBPPNP1_subset_zppNP1 {α : Type} (enc : α ↪ List Bool) :
    CautiousBPPNP1 enc ⊆ ZPPNP1 enc := by
  rintro L ⟨p, L', makesQuery, directOut, flipBit, q, hL', hmq, hdo, hfb, hq, hdec⟩
  obtain ⟨qL', V', hV'_poly, hV'_ver⟩ := hL'
  -- Step 1: Pad base randomness length to `p₁ = p + 1` so `m₁ = p₁.eval (enc a).length ≥ 1`.
  let p₁ : Polynomial ℕ := p + 1
  let trunc : α × List Bool → List Bool := fun x =>
    BitString.listRow (p.eval (enc x.1).length) 0 x.2
  have htrunc : ComputableInPolyTime trunc (encPair enc encBits) encBits := by
    dsimp [trunc]
    exact ComputableInPolyTime.bitsRowWithInput (by fun_prop) (by fun_prop) (by fun_prop)
  let mq₁ : α × List Bool → Bool := fun x => makesQuery (x.1, trunc x)
  let do₁ : α × List Bool → Bool := fun x => directOut (x.1, trunc x)
  let fb₁ : α × List Bool → Bool := fun x => flipBit (x.1, trunc x)
  let q₁ : α × List Bool → List Bool := fun x => q (x.1, trunc x)
  have hpair_trunc : ComputableInPolyTime (fun x : α × List Bool => (x.1, trunc x))
      (encPair enc encBits) (encPair enc encBits) :=
    ComputableInPolyTime.pair (ComputableInPolyTime.fst enc encBits) htrunc
  have hmq₁ : ComputableInPolyTime mq₁ (encPair enc encBits) encBool := hmq.comp hpair_trunc
  have hdo₁ : ComputableInPolyTime do₁ (encPair enc encBits) encBool := hdo.comp hpair_trunc
  have hfb₁ : ComputableInPolyTime fb₁ (encPair enc encBits) encBool := hfb.comp hpair_trunc
  have hq₁ : ComputableInPolyTime q₁ (encPair enc encBits) encBits := hq.comp hpair_trunc
  -- Step 2: Amplified cautious machine on seeds `s'` of length `ampSeedLen m₁`.
  let trialRow : (α × List Bool) × ℕ → List Bool := fun y =>
    BitString.listRow (p₁.eval (enc y.1.1).length) y.2 y.1.2
  have htrialRow : ComputableInPolyTime trialRow
      (encPair (encPair enc encBits) encUnary) encBits := by
    dsimp [trialRow]
    exact ComputableInPolyTime.bitsRowWithInput (by fun_prop) (by fun_prop) (by fun_prop)
  let ampMQ : α × List Bool → Bool := fun x =>
    (List.range (ampRuns (p₁.eval (enc x.1).length))).any fun j => mq₁ (x.1, trialRow (x, j))
  let ampDirect : α × List Bool → Bool := fun x =>
    decide (ampHalf (p₁.eval (enc x.1).length) <
      (List.range (ampRuns (p₁.eval (enc x.1).length))).countP fun j =>
        do₁ (x.1, trialRow (x, j)))
  let firstQueryOpt : α × List Bool → Option ℕ := fun x =>
    (List.range (ampRuns (p₁.eval (enc x.1).length))).find? fun j =>
      mq₁ (x.1, trialRow (x, j))
  let firstQueryIdx : α × List Bool → ℕ := fun x => (firstQueryOpt x).getD 0
  let ampFlip : α × List Bool → Bool := fun x =>
    fb₁ (x.1, trialRow (x, firstQueryIdx x))
  let ampQ : α × List Bool → List Bool := fun x =>
    q₁ (x.1, trialRow (x, firstQueryIdx x))
  have hrange_runs : ComputableInPolyTime
      (fun x : α × List Bool => List.range (ampRuns (p₁.eval (enc x.1).length)))
      (encPair enc encBits) (encList encUnary) := by
    simp only [← eval_ampRunsPoly]
    fun_prop
  have hmq_step : ComputableInPolyTime
      (fun y : (α × List Bool) × ℕ => mq₁ (y.1.1, trialRow y))
      (encPair (encPair enc encBits) encUnary) encBool :=
    hmq₁.comp (ComputableInPolyTime.pair (by fun_prop) htrialRow)
  have hdo_step : ComputableInPolyTime
      (fun y : (α × List Bool) × ℕ => do₁ (y.1.1, trialRow y))
      (encPair (encPair enc encBits) encUnary) encBool :=
    hdo₁.comp (ComputableInPolyTime.pair (by fun_prop) htrialRow)
  have hampMQ : ComputableInPolyTime ampMQ (encPair enc encBits) encBool :=
    ComputableInPolyTime.anyWithInput (encA := encUnary) hrange_runs hmq_step
  have hampDirect : ComputableInPolyTime ampDirect (encPair enc encBits) encBool := by
    dsimp [ampDirect, ampHalf]
    exact ComputableInPolyTime.unary_lt' (by fun_prop)
      (ComputableInPolyTime.countPWithInput (encA := encUnary) hrange_runs hdo_step)
  have hfirstOpt : ComputableInPolyTime firstQueryOpt
      (encPair enc encBits) (encOption encUnary) :=
    ComputableInPolyTime.findWithInput (encA := encUnary) hrange_runs hmq_step
  have hfirstIdx : ComputableInPolyTime firstQueryIdx (encPair enc encBits) encUnary :=
    ComputableInPolyTime.optionGetDWithInput hfirstOpt (.const 0)
  have hselRow : ComputableInPolyTime
      (fun x : α × List Bool => (x.1, trialRow (x, firstQueryIdx x)))
      (encPair enc encBits) (encPair enc encBits) :=
    ComputableInPolyTime.pair (ComputableInPolyTime.fst enc encBits)
      (htrialRow.comp (ComputableInPolyTime.pair ComputableInPolyTime.id' hfirstIdx))
  have hampFlip : ComputableInPolyTime ampFlip (encPair enc encBits) encBool :=
    hfb₁.comp hselRow
  have hampQ : ComputableInPolyTime ampQ (encPair enc encBits) encBits :=
    hq₁.comp hselRow
  -- Step 3: Extend `ampMQ` and `ampDirect` to raw `List Bool × List Bool`.
  obtain ⟨ampMQ_ext, hampMQ_ext, hampMQ_agree⟩ := hampMQ.exists_pair_bool_extension
  obtain ⟨ampDirect_ext, hampDirect_ext, hampDirect_agree⟩ := hampDirect.exists_pair_bool_extension
  -- Step 4: Combined NP oracle `L''` on `List Bool`.
  let combOraclePred : List Bool → Prop := fun x =>
    let dec := combQueryDec.decode x
    let tag := dec.1
    let w := dec.2.1.1
    let b := dec.2.1.2
    let ω := dec.2.2
    if tag then
      w ∈ L'
    else
      let r' := (ampSeedPoly p₁).eval w.length
      ∃ u : List Bool, u.length = r' ∧
        ∀ i < 4 * r',
          ampMQ_ext (w, List.zipWith Bool.xor u (BitString.listRow r' (i + 1) ω)) = true ∨
          ampDirect_ext (w, List.zipWith Bool.xor u (BitString.listRow r' (i + 1) ω)) ≠ b
  let L'' : Set (List Bool) := {x | combOraclePred x}
  let qComb : Polynomial ℕ := qL' + ampSeedPoly p₁
  let VComb : List Bool × List Bool → Bool := fun p_in =>
    let dec := combQueryDec.decode p_in.1
    let tag := dec.1
    let w := dec.2.1.1
    let b := dec.2.1.2
    let ω := dec.2.2
    if tag then
      V' (w, BitString.listRow (qL'.eval w.length) 0 p_in.2)
    else
      let r' := (ampSeedPoly p₁).eval w.length
      let u := BitString.listRow r' 0 p_in.2
      (List.range (4 * r')).all fun i =>
        let shifted := List.zipWith Bool.xor u (BitString.listRow r' (i + 1) ω)
        ampMQ_ext (w, shifted) || (ampDirect_ext (w, shifted) != b)
  have hVComb_poly : ComputableInPolyTime VComb (encPair encBits encBits) encBool := by
    have hdec_pt : ComputableInPolyTime
        (fun p_in : List Bool × List Bool => combQueryDec.decode p_in.1)
        (encPair encBits encBits)
        (encPair encBool (encPair (encPair encBits encBool) encBits)) :=
      combQueryDec.computableInPolyTime.comp (ComputableInPolyTime.fst encBits encBits)
    have htag : ComputableInPolyTime
        (fun p_in : List Bool × List Bool => (combQueryDec.decode p_in.1).1)
        (encPair encBits encBits) encBool :=
      (ComputableInPolyTime.fst _ _).comp hdec_pt
    have hrest : ComputableInPolyTime
        (fun p_in : List Bool × List Bool => (combQueryDec.decode p_in.1).2)
        (encPair encBits encBits) (encPair (encPair encBits encBool) encBits) :=
      (ComputableInPolyTime.snd _ _).comp hdec_pt
    have hwb : ComputableInPolyTime
        (fun p_in : List Bool × List Bool => (combQueryDec.decode p_in.1).2.1)
        (encPair encBits encBits) (encPair encBits encBool) :=
      (ComputableInPolyTime.fst _ _).comp hrest
    have hw : ComputableInPolyTime
        (fun p_in : List Bool × List Bool => (combQueryDec.decode p_in.1).2.1.1)
        (encPair encBits encBits) encBits :=
      (ComputableInPolyTime.fst _ _).comp hwb
    have hb : ComputableInPolyTime
        (fun p_in : List Bool × List Bool => (combQueryDec.decode p_in.1).2.1.2)
        (encPair encBits encBits) encBool :=
      (ComputableInPolyTime.snd _ _).comp hwb
    have hω : ComputableInPolyTime
        (fun p_in : List Bool × List Bool => (combQueryDec.decode p_in.1).2.2)
        (encPair encBits encBits) encBits :=
      (ComputableInPolyTime.snd _ _).comp hrest
    have hr' : ComputableInPolyTime
        (fun p_in : List Bool × List Bool =>
          (ampSeedPoly p₁).eval (combQueryDec.decode p_in.1).2.1.1.length)
        (encPair encBits encBits) encUnary := by
      have hlen : ComputableInPolyTime
          (fun p_in : List Bool × List Bool => (combQueryDec.decode p_in.1).2.1.1.length)
          (encPair encBits encBits) encUnary :=
        (ComputableInPolyTime.encoding_length encBits).comp hw
      exact (ComputableInPolyTime.unary_eval (ampSeedPoly p₁)).comp hlen
    have hbranch1 : ComputableInPolyTime
        (fun p_in : List Bool × List Bool =>
          V' ((combQueryDec.decode p_in.1).2.1.1,
            BitString.listRow (qL'.eval (combQueryDec.decode p_in.1).2.1.1.length) 0 p_in.2))
        (encPair encBits encBits) encBool := by
      have hqlen : ComputableInPolyTime
          (fun p_in : List Bool × List Bool => qL'.eval (combQueryDec.decode p_in.1).2.1.1.length)
          (encPair encBits encBits) encUnary :=
        (ComputableInPolyTime.unary_eval qL').comp
          ((ComputableInPolyTime.encoding_length encBits).comp hw)
      have hcert : ComputableInPolyTime
          (fun p_in : List Bool × List Bool =>
            BitString.listRow (qL'.eval (combQueryDec.decode p_in.1).2.1.1.length) 0 p_in.2)
          (encPair encBits encBits) encBits :=
        ComputableInPolyTime.bitsRowWithInput hqlen (.const 0)
          (ComputableInPolyTime.snd encBits encBits)
      exact hV'_poly.comp (ComputableInPolyTime.pair hw hcert)
    have hbranch2 : ComputableInPolyTime
        (fun p_in : List Bool × List Bool =>
          let w := (combQueryDec.decode p_in.1).2.1.1
          let b := (combQueryDec.decode p_in.1).2.1.2
          let ω := (combQueryDec.decode p_in.1).2.2
          let r' := (ampSeedPoly p₁).eval w.length
          let u := BitString.listRow r' 0 p_in.2
          (List.range (4 * r')).all fun i =>
            let shifted := List.zipWith Bool.xor u (BitString.listRow r' (i + 1) ω)
            ampMQ_ext (w, shifted) || (ampDirect_ext (w, shifted) != b))
        (encPair encBits encBits) encBool := by
      have hlist : ComputableInPolyTime
          (fun p_in : List Bool × List Bool =>
            List.range (4 * (ampSeedPoly p₁).eval (combQueryDec.decode p_in.1).2.1.1.length))
          (encPair encBits encBits) (encList encUnary) := by fun_prop
      have hu : ComputableInPolyTime
          (fun p_in : List Bool × List Bool =>
            BitString.listRow ((ampSeedPoly p₁).eval (combQueryDec.decode p_in.1).2.1.1.length)
              0 p_in.2)
          (encPair encBits encBits) encBits :=
        ComputableInPolyTime.bitsRowWithInput hr' (.const 0)
          (ComputableInPolyTime.snd encBits encBits)
      have hshifted : ComputableInPolyTime
          (fun y : (List Bool × List Bool) × ℕ =>
            List.zipWith Bool.xor
              (BitString.listRow
                ((ampSeedPoly p₁).eval (combQueryDec.decode y.1.1).2.1.1.length) 0 y.1.2)
              (BitString.listRow
                ((ampSeedPoly p₁).eval (combQueryDec.decode y.1.1).2.1.1.length) (y.2 + 1)
                (combQueryDec.decode y.1.1).2.2))
          (encPair (encPair encBits encBits) encUnary) encBits := by
        have hu1 := hu.comp (ComputableInPolyTime.fst (encPair encBits encBits) encUnary)
        have hr1 := hr'.comp (ComputableInPolyTime.fst (encPair encBits encBits) encUnary)
        have hω1 := hω.comp (ComputableInPolyTime.fst (encPair encBits encBits) encUnary)
        have hrow := ComputableInPolyTime.bitsRowWithInput hr1
          (by fun_prop : ComputableInPolyTime (fun y : (List Bool × List Bool) × ℕ => y.2 + 1)
            (encPair (encPair encBits encBits) encUnary) encUnary)
          hω1
        exact ComputableInPolyTime.bitsZipWithInput Bool.xor hu1 hrow
      have hw1 := hw.comp (ComputableInPolyTime.fst (encPair encBits encBits) encUnary)
      have hb1 := hb.comp (ComputableInPolyTime.fst (encPair encBits encBits) encUnary)
      have harg := hw1.prod hshifted
      have htest : ComputableInPolyTime
          (fun y : (List Bool × List Bool) × ℕ =>
            ampMQ_ext ((combQueryDec.decode y.1.1).2.1.1,
              List.zipWith Bool.xor
                (BitString.listRow
                  ((ampSeedPoly p₁).eval (combQueryDec.decode y.1.1).2.1.1.length) 0 y.1.2)
                (BitString.listRow
                  ((ampSeedPoly p₁).eval (combQueryDec.decode y.1.1).2.1.1.length) (y.2 + 1)
                  (combQueryDec.decode y.1.1).2.2)) ||
            (ampDirect_ext ((combQueryDec.decode y.1.1).2.1.1,
              List.zipWith Bool.xor
                (BitString.listRow
                  ((ampSeedPoly p₁).eval (combQueryDec.decode y.1.1).2.1.1.length) 0 y.1.2)
                (BitString.listRow
                  ((ampSeedPoly p₁).eval (combQueryDec.decode y.1.1).2.1.1.length) (y.2 + 1)
                  (combQueryDec.decode y.1.1).2.2)) !=
              (combQueryDec.decode y.1.1).2.1.2))
          (encPair (encPair encBits encBits) encUnary) encBool := by
        have hm := hampMQ_ext.comp harg
        have hd := hampDirect_ext.comp harg
        fun_prop
      exact ComputableInPolyTime.allWithInput (encA := encUnary) hlist htest
    exact ComputableInPolyTime.ite htag hbranch1 hbranch2
  have hL''_NP : L'' ∈ NP encBits := by
    refine ⟨qComb, VComb, hVComb_poly, IsVerifier.of_padding ?_ ?_⟩
    · -- Soundness
      intro x cert _ hacc
      change combOraclePred x
      dsimp only [combOraclePred]
      dsimp only [VComb] at hacc
      by_cases htag : (combQueryDec.decode x).1 = true
      · simp only [htag, ↓reduceIte] at hacc ⊢
        exact (hV'_ver _).mpr
          ⟨BitString.listRow (qL'.eval (combQueryDec.decode x).2.1.1.length) 0 cert,
            by simp, hacc⟩
      · have htagf : (combQueryDec.decode x).1 = false := Bool.eq_false_iff.mpr htag
        simp only [htagf, Bool.false_eq_true, ↓reduceIte] at hacc ⊢
        refine ⟨BitString.listRow
            ((ampSeedPoly p₁).eval (combQueryDec.decode x).2.1.1.length) 0 cert,
          by simp, fun i hi => ?_⟩
        rw [List.all_eq_true] at hacc
        have hi' := hacc i (List.mem_range.mpr hi)
        simpa [Bool.or_eq_true, bne_iff_ne] using hi'
    · -- Completeness with `false`-padding
      intro x hx
      change combOraclePred x at hx
      dsimp only [combOraclePred] at hx
      have hwlen : (combQueryDec.decode x).2.1.1.length ≤ x.length := combQueryDec_word_length_le x
      by_cases htag : (combQueryDec.decode x).1 = true
      · simp only [htag, ↓reduceIte] at hx
        obtain ⟨u, hu, hVu⟩ := (hV'_ver _).mp hx
        refine ⟨u, ?_, fun k => ?_⟩
        · have h1 : qL'.eval (combQueryDec.decode x).2.1.1.length ≤ qL'.eval x.length :=
            poly_eval_mono qL' hwlen
          simp only [qComb, Polynomial.eval_add, encBits_apply] at hu ⊢
          omega
        · dsimp only [VComb]
          simp only [htag, ↓reduceIte]
          simp only [encBits_apply] at hu
          rw [listRow_zero_append_replicate hu, hVu]
      · have htagf : (combQueryDec.decode x).1 = false := Bool.eq_false_iff.mpr htag
        simp only [htagf, Bool.false_eq_true, ↓reduceIte] at hx
        obtain ⟨u, hu, hall⟩ := hx
        refine ⟨u, ?_, fun k => ?_⟩
        · have h1 : (ampSeedPoly p₁).eval (combQueryDec.decode x).2.1.1.length ≤
              (ampSeedPoly p₁).eval x.length := poly_eval_mono (ampSeedPoly p₁) hwlen
          simp only [qComb, Polynomial.eval_add, encBits_apply]
          omega
        · dsimp only [VComb]
          simp only [htagf, Bool.false_eq_true, ↓reduceIte]
          rw [listRow_zero_append_replicate hu, List.all_eq_true]
          intro i hi
          have hi' := hall i (List.mem_range.mp hi)
          simpa [Bool.or_eq_true, bne_iff_ne] using hi'
  -- Step 5: Construct the `ZPP^{NP[1]}` machine querying `L''`.
  let baseSeed : α × List Bool → List Bool := fun x =>
    BitString.listRow ((ampSeedPoly p₁).eval (enc x.1).length) 0 x.2
  have hbaseSeed : ComputableInPolyTime baseSeed (encPair enc encBits) encBits :=
    ComputableInPolyTime.bitsRowWithInput (by fun_prop) (.const 0) (by fun_prop)
  have hbasePair : ComputableInPolyTime (fun x : α × List Bool => (x.1, baseSeed x))
      (encPair enc encBits) (encPair enc encBits) :=
    ComputableInPolyTime.pair (ComputableInPolyTime.fst enc encBits) hbaseSeed
  let zppQ : α × List Bool → List Bool := fun x =>
    let s' := baseSeed x
    if ampMQ (x.1, s') then
      encPair encBool (encPair (encPair encBits encBool) encBits)
        (true, ((ampQ (x.1, s'), false), []))
    else
      encPair encBool (encPair (encPair encBits encBool) encBits)
        (false, ((enc x.1, ampDirect (x.1, s')), x.2))
  let zppOutFalse : α × List Bool → Option Bool := fun x =>
    let s' := baseSeed x
    if ampMQ (x.1, s') then some (ampFlip (x.1, s')) else some (ampDirect (x.1, s'))
  let zppOutTrue : α × List Bool → Option Bool := fun x =>
    let s' := baseSeed x
    if ampMQ (x.1, s') then some (!(ampFlip (x.1, s'))) else none
  have hzppQ_poly : ComputableInPolyTime zppQ (encPair enc encBits) encBits := by
    have hcond : ComputableInPolyTime (fun x : α × List Bool => ampMQ (x.1, baseSeed x))
        (encPair enc encBits) encBool := hampMQ.comp hbasePair
    have hEnc1 : ComputableInPolyTime
        (fun x : α × List Bool =>
          encPair encBool (encPair (encPair encBits encBool) encBits)
            (true, ((ampQ (x.1, baseSeed x), false), [])))
        (encPair enc encBits) encBits := by
      have haq : ComputableInPolyTime (fun x : α × List Bool => ampQ (x.1, baseSeed x))
          (encPair enc encBits) encBits := hampQ.comp hbasePair
      have htup : ComputableInPolyTime
          (fun x : α × List Bool => (true, ((ampQ (x.1, baseSeed x), false), ([] : List Bool))))
          (encPair enc encBits) (encPair encBool (encPair (encPair encBits encBool) encBits)) :=
        (ComputableInPolyTime.const (encOut := encBool) true).prod
          ((haq.prod (ComputableInPolyTime.const (encOut := encBool) false)).prod
            (ComputableInPolyTime.const (encOut := encBits) []))
      exact (ComputableInPolyTime.of_eq (encOut := encBits) fun _ => rfl).comp htup
    have hEnc2 : ComputableInPolyTime
        (fun x : α × List Bool =>
          encPair encBool (encPair (encPair encBits encBool) encBits)
            (false, ((enc x.1, ampDirect (x.1, baseSeed x)), x.2)))
        (encPair enc encBits) encBits := by
      have henca : ComputableInPolyTime (fun x : α × List Bool => enc x.1)
          (encPair enc encBits) encBits :=
        (ComputableInPolyTime.of_eq (encOut := encBits) fun _ => rfl).comp
          (ComputableInPolyTime.fst enc encBits)
      have had : ComputableInPolyTime (fun x : α × List Bool => ampDirect (x.1, baseSeed x))
          (encPair enc encBits) encBool := hampDirect.comp hbasePair
      have htup : ComputableInPolyTime
          (fun x : α × List Bool => (false, ((enc x.1, ampDirect (x.1, baseSeed x)), x.2)))
          (encPair enc encBits) (encPair encBool (encPair (encPair encBits encBool) encBits)) :=
        (ComputableInPolyTime.const (encOut := encBool) false).prod
          ((henca.prod had).prod (ComputableInPolyTime.snd enc encBits))
      exact (ComputableInPolyTime.of_eq (encOut := encBits) fun _ => rfl).comp htup
    exact ComputableInPolyTime.ite hcond hEnc1 hEnc2
  have hzppOF_poly :
      ComputableInPolyTime zppOutFalse (encPair enc encBits) (encOption encBool) := by
    have hcond := hampMQ.comp hbasePair
    have h1 := (ComputableInPolyTime.optionSome encBool).comp (hampFlip.comp hbasePair)
    have h2 := (ComputableInPolyTime.optionSome encBool).comp (hampDirect.comp hbasePair)
    exact ComputableInPolyTime.ite hcond h1 h2
  have hzppOT_poly : ComputableInPolyTime zppOutTrue (encPair enc encBits) (encOption encBool) := by
    have hcond := hampMQ.comp hbasePair
    have hnot : ComputableInPolyTime (fun x : α × List Bool => !(ampFlip (x.1, baseSeed x)))
        (encPair enc encBits) encBool := by
      have := hampFlip.comp hbasePair; fun_prop
    exact ComputableInPolyTime.ite hcond
      ((ComputableInPolyTime.optionSome encBool).comp hnot) (.const none)
  -- Step 6: Prove `DecidesZPPNP1`.
  refine ⟨zppSeedPoly p₁, L'', zppQ, zppOutFalse, zppOutTrue,
    hL''_NP, hzppQ_poly, hzppOF_poly, hzppOT_poly, ?_⟩
  intro a
  classical
  obtain ⟨hcaut, hprob⟩ := hdec a
  set m := p.eval (enc a).length
  set m₁ := p₁.eval (enc a).length
  have hm₁_eq : m₁ = m + 1 := by simp [m₁, m, p₁]
  have hm_le : m ≤ m₁ := by omega
  have hm₁_pos : 1 ≤ m₁ := by omega
  set R := ampRuns m₁
  set H := ampHalf m₁
  set r' := ampSeedLen m₁
  have hr'_eq : (ampSeedPoly p₁).eval (enc a).length = r' := by simp [r', m₁]
  have hzpp_len : (zppSeedPoly p₁).eval (enc a).length = (1 + 4 * r') * r' := by
    simp [r', m₁]
  -- True answer bit `bTrue` for `a ∈ L`.
  set bTrue : Bool := decide (a ∈ L)
  have hbTrue_iff : bTrue = true ↔ a ∈ L := decide_eq_true_iff
  -- Single-trial good set `G₁` on `BitString m₁` (with `≥ 2/3` density).
  set G₁ : Finset (BitString m₁) := univ.filter fun s : BitString m₁ =>
    cautiousBPPNP1Eval L' mq₁ do₁ fb₁ q₁ a (List.ofFn s) = bTrue
  have htrunc_eq : ∀ s : BitString m₁,
      trunc (a, List.ofFn s) = List.ofFn (fun i : Fin m => s ⟨i.1, by omega⟩) := fun s =>
    listRow_zero_ofFn_of_le hm_le s
  have hmq₁_caut : ∀ s : BitString m₁, mq₁ (a, List.ofFn s) = true →
      cautiousBPPNP1Eval L' mq₁ do₁ fb₁ q₁ a (List.ofFn s) = bTrue := by
    intro s hms
    have hs' : makesQuery (a, List.ofFn (fun i : Fin m => s ⟨i.1, by omega⟩)) = true := by
      simpa [mq₁, htrunc_eq s] using hms
    have hok := hcaut (fun i : Fin m => s ⟨i.1, by omega⟩) hs'
    have heq : cautiousBPPNP1Eval L' mq₁ do₁ fb₁ q₁ a (List.ofFn s) =
        cautiousBPPNP1Eval L' makesQuery directOut flipBit q a
          (List.ofFn (fun i : Fin m => s ⟨i.1, by omega⟩)) := by
      simp only [cautiousBPPNP1Eval_eq, mq₁, do₁, fb₁, q₁, htrunc_eq s]
    rw [heq]
    exact Bool.eq_iff_iff.mpr (hok.trans hbTrue_iff.symm)
  have hG₁_dense : 2 * 2 ^ m₁ ≤ 3 * G₁.card := by
    -- Project `BitString (m + 1) ≃ BitString m × Bool` to relate `G₁.card` to `hprob`.
    let e : BitString m₁ ≃ BitString m × Bool :=
      { toFun := fun s => (fun i : Fin m => s ⟨i.1, by omega⟩, s ⟨m, by omega⟩)
        invFun := fun p j => if h : j.1 < m then p.1 ⟨j.1, h⟩ else p.2
        left_inv := fun s => by
          funext ⟨j, hj⟩
          by_cases h : j < m
          · simp [h]
          · have hj_eq : j = m := by omega
            subst hj_eq; simp
        right_inv := fun ⟨s0, b0⟩ => by
          ext i
          · simp [i.2]
          · simp }
    have hcard_eq : G₁.card = 2 * (univ.filter fun s : Fin m → Bool =>
        decide (cautiousBPPNP1Eval L' makesQuery directOut flipBit q a (List.ofFn s) = true ↔
          a ∈ L)).card := by
      let S₀ := univ.filter fun s : Fin m → Bool =>
        decide (cautiousBPPNP1Eval L' makesQuery directOut flipBit q a (List.ofFn s) = true ↔
          a ∈ L)
      have himg : G₁.card = (S₀ ×ˢ (univ : Finset Bool)).card := by
        refine Finset.card_bij (fun s _ => e s) ?_ ?_ ?_
        · intro s hs
          have hmem := (mem_filter.mp hs).2
          have heq : cautiousBPPNP1Eval L' mq₁ do₁ fb₁ q₁ a (List.ofFn s) =
              cautiousBPPNP1Eval L' makesQuery directOut flipBit q a (List.ofFn (e s).1) := by
            simp only [cautiousBPPNP1Eval_eq, mq₁, do₁, fb₁, q₁, htrunc_eq s]; rfl
          rw [heq] at hmem
          refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, decide_eq_true ?_⟩, mem_univ _⟩
          rw [hmem]; exact hbTrue_iff
        · intro s₁ _ s₂ _ h; exact e.injective h
        · intro p hp
          refine ⟨e.symm p, mem_filter.mpr ⟨mem_univ _, ?_⟩, e.apply_symm_apply p⟩
          have hp0 := of_decide_eq_true (mem_filter.mp (mem_product.mp hp).1).2
          have heq : cautiousBPPNP1Eval L' mq₁ do₁ fb₁ q₁ a (List.ofFn (e.symm p)) =
              cautiousBPPNP1Eval L' makesQuery directOut flipBit q a (List.ofFn p.1) := by
            have h1 : (fun i : Fin m => e.symm p ⟨i.1, by omega⟩) = p.1 := by
              funext i; exact congrFun (congrArg Prod.fst (e.apply_symm_apply p)) i
            have ht : trunc (a, List.ofFn (e.symm p)) = List.ofFn p.1 :=
              (htrunc_eq (e.symm p)).trans (congrArg List.ofFn h1)
            simp only [cautiousBPPNP1Eval_eq, mq₁, do₁, fb₁, q₁, ht]
          rw [heq]
          exact Bool.eq_iff_iff.mpr (hp0.trans hbTrue_iff.symm)
      rw [himg, card_product, card_univ, Fintype.card_bool, mul_comm]
    rw [hcard_eq, hm₁_eq, pow_succ]
    have hprob' : 3 * 2 ^ m ≤ 4 * (univ.filter fun s : Fin m → Bool =>
        decide (cautiousBPPNP1Eval L' makesQuery directOut flipBit q a (List.ofFn s) = true ↔
          a ∈ L)).card := by
      convert hprob using 3; ext s; simp
    omega
  -- Amplified direct sets `Sgood` and `Sbad` on `BitString r'`.
  set Sgood : Finset (BitString r') := univ.filter fun s' =>
    ampMQ (a, List.ofFn s') = false ∧ ampDirect (a, List.ofFn s') = bTrue
  set Sbad : Finset (BitString r') := univ.filter fun s' =>
    ampMQ (a, List.ofFn s') = false ∧ ampDirect (a, List.ofFn s') = !bTrue
  have hdisj : Disjoint Sgood Sbad := by
    rw [disjoint_left]
    intro s' h1 h2
    have e1 := (mem_filter.mp h1).2.2
    have e2 := (mem_filter.mp h2).2.2
    rw [e1] at e2
    cases bTrue <;> simp at e2
  -- Show `4 * r' * Sbad.card < 2 ^ r'` via `Cslib.card_filter_card_filter_le_le`.
  have hSbad_lt : 4 * r' * Sbad.card < 2 ^ r' := by
    let eR := rowEquiv R m₁
    have hsub : Sbad.card ≤
        (univ.filter fun τ : Fin R → BitString m₁ =>
          (univ.filter fun j : Fin R => τ j ∈ G₁).card ≤ H).card := by
      refine Finset.card_le_card_of_injOn (fun s' => eR s') ?_ ?_
      · intro s' hs'
        obtain ⟨hmq_f, hdir_bad⟩ := (mem_filter.mp hs').2
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        -- No trial makes a query, so every `j` in `G₁` has `do₁ = bTrue`.
        have hnoq : ∀ j : Fin R, mq₁ (a, List.ofFn (eR s' j)) = false := by
          intro j
          have hfalse : ¬ (ampMQ (a, List.ofFn s') = true) := by simp [hmq_f]
          simp only [ampMQ, List.any_eq_true, List.mem_range, not_exists, not_and] at hfalse
          have hj := hfalse j.1 j.2
          have hrow : trialRow ((a, List.ofFn s'), j.1) = List.ofFn (eR s' j) :=
            listRow_ofFn_rowEquiv (rows := R) (cols := m₁) s' j
          rw [hrow] at hj
          cases h : mq₁ (a, List.ofFn (eR s' j))
          · rfl
          · exact False.elim (hj h)
        have hcount_eq : (List.range R).countP (fun j => do₁ (a, trialRow ((a, List.ofFn s'), j))) =
            (univ.filter fun j : Fin R => do₁ (a, List.ofFn (eR s' j)) = true).card := by
          rw [List.countP_range_eq_card_filter]
          refine congrArg Finset.card (Finset.filter_congr fun j _ => ?_)
          have hrow : trialRow ((a, List.ofFn s'), j.1) = List.ofFn (eR s' j) :=
            listRow_ofFn_rowEquiv (rows := R) (cols := m₁) s' j
          rw [hrow]
        have hG_eq : (univ.filter fun j : Fin R => eR s' j ∈ G₁) =
            univ.filter fun j : Fin R => do₁ (a, List.ofFn (eR s' j)) = bTrue := by
          ext j
          simp only [mem_filter, mem_univ, true_and, G₁]
          rw [cautiousBPPNP1Eval_eq, hnoq j]
          simp
        rw [hG_eq]
        set cntT : ℕ := (univ.filter fun j : Fin R => do₁ (a, List.ofFn (eR s' j)) = true).card
        have hdir_cnt : decide (H < cntT) = !bTrue := by
          change decide (H < (List.range R).countP
            (fun j => do₁ (a, trialRow ((a, List.ofFn s'), j)))) = !bTrue at hdir_bad
          rw [hcount_eq] at hdir_bad
          exact hdir_bad
        by_cases hb : bTrue = true
        · rw [hb] at hdir_cnt ⊢
          have hle : ¬ (H < cntT) := decide_eq_false_iff_not.mp hdir_cnt
          exact Nat.le_of_not_lt hle
        · have hbf : bTrue = false := Bool.eq_false_iff.mpr hb
          rw [hbf] at hdir_cnt ⊢
          have hgt : H < cntT := decide_eq_true_iff.mp hdir_cnt
          have hpart := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin R)))
            (fun j => do₁ (a, List.ofFn (eR s' j)) = true)
          have hnot : (univ.filter fun j : Fin R => ¬ (do₁ (a, List.ofFn (eR s' j)) = true)) =
              univ.filter fun j : Fin R => do₁ (a, List.ofFn (eR s' j)) = false := by
            ext j; simp
          rw [card_univ, Fintype.card_fin, hnot] at hpart
          have hR2 : R = 2 * H := rfl
          change cntT + (univ.filter fun j : Fin R => do₁ (a, List.ofFn (eR s' j)) = false).card =
            R at hpart
          omega
      · intro s₁ _ s₂ _ h; exact eR.injective h
    have hmaj : 9 ^ H *
        (univ.filter fun τ : Fin R → BitString m₁ =>
          (univ.filter fun j : Fin R => τ j ∈ G₁).card ≤ H).card ≤
        8 ^ H * 2 ^ r' := by
      have hcard_pow : Fintype.card (BitString m₁) ^ (2 * H) = 2 ^ r' := by
        simp [r', ampSeedLen, ampRuns, H, ← pow_mul, mul_comm]
      rw [← hcard_pow]
      exact Cslib.card_filter_card_filter_le_le G₁
        (by simpa [Fintype.card_fin, Fintype.card_bool] using hG₁_dense) H
    have h9 : 9 ^ H * Sbad.card ≤ 8 ^ H * 2 ^ r' :=
      (Nat.mul_le_mul_left _ hsub).trans hmaj
    refine Nat.lt_of_mul_lt_mul_left (a := 9 ^ H) ?_
    calc 9 ^ H * (4 * r' * Sbad.card) = 4 * r' * (9 ^ H * Sbad.card) := by ring
      _ ≤ 4 * r' * (8 ^ H * 2 ^ r') := Nat.mul_le_mul_left _ h9
      _ = (4 * r' * 8 ^ H) * 2 ^ r' := by ring
      _ < 9 ^ H * 2 ^ r' :=
        Nat.mul_lt_mul_of_pos_right (four_mul_ampSeedLen_mul_eight_pow_lt hm₁_pos) (by positivity)
  -- Apply `shift_cover_prob_ge_three_fourths` on `BitString r'`.
  obtain ⟨hbad_cover, hgood_count⟩ :=
    shift_cover_prob_ge_three_fourths (ampSeedLen_ge_twelve hm₁_pos) Sgood Sbad hdisj hSbad_lt
  -- Caution property for `ampMQ = true`: `ampQ ∈ L' ↔ (ampFlip ≠ bTrue)`.
  have hamp_caut : ∀ s' : BitString r', ampMQ (a, List.ofFn s') = true →
      (xor (decide (ampQ (a, List.ofFn s') ∈ L')) (ampFlip (a, List.ofFn s')) = true ↔ a ∈ L) := by
    intro s' hmq_t
    have hex : ∃ j ∈ List.range R, mq₁ (a, trialRow ((a, List.ofFn s'), j)) = true := by
      simpa [ampMQ, List.any_eq_true] using hmq_t
    have hsome : (firstQueryOpt (a, List.ofFn s')).isSome = true := by
      simp only [firstQueryOpt, Option.isSome_iff_exists]
      obtain ⟨j, hj_mem, hj_t⟩ := hex
      cases hfind : (List.range R).find? (fun j => mq₁ (a, trialRow ((a, List.ofFn s'), j))) with
      | none =>
        have := List.find?_eq_none.mp hfind j hj_mem
        simp [hj_t] at this
      | some j0 => exact ⟨j0, rfl⟩
    obtain ⟨j0, hj0⟩ := Option.isSome_iff_exists.mp hsome
    have hj0_mem : j0 ∈ List.range R := List.mem_of_find?_eq_some hj0
    have hj0_lt : j0 < R := List.mem_range.mp hj0_mem
    have hj0_t : mq₁ (a, trialRow ((a, List.ofFn s'), j0)) = true :=
      List.find?_some (p := fun j => mq₁ (a, trialRow ((a, List.ofFn s'), j))) hj0
    have hidx : firstQueryIdx (a, List.ofFn s') = j0 := by simp [firstQueryIdx, hj0]
    have hrow : trialRow ((a, List.ofFn s'), j0) = List.ofFn (rowEquiv R m₁ s' ⟨j0, hj0_lt⟩) :=
      listRow_ofFn_rowEquiv (rows := R) (cols := m₁) s' ⟨j0, hj0_lt⟩
    have hc := hmq₁_caut (rowEquiv R m₁ s' ⟨j0, hj0_lt⟩) (by rwa [← hrow])
    simp only [cautiousBPPNP1Eval_eq, ← hrow, hj0_t, ↓reduceIte] at hc
    have hampQ_eq : ampQ (a, List.ofFn s') = q₁ (a, trialRow ((a, List.ofFn s'), j0)) := by
      simp [ampQ, hidx]
    have hampF_eq : ampFlip (a, List.ofFn s') = fb₁ (a, trialRow ((a, List.ofFn s'), j0)) := by
      simp [ampFlip, hidx]
    rw [hampQ_eq, hampF_eq, hc]
    exact hbTrue_iff
  -- Characterize membership of branch-2 query in `L''`.
  have hbranch2_mem : ∀ (ω : Fin ((1 + 4 * r') * r') → Bool) (b : Bool),
      encPair encBool (encPair (encPair encBits encBool) encBits)
          (false, ((enc a, b), List.ofFn ω)) ∈ L'' ↔
        ∃ u : BitString r', ∀ i : Fin (4 * r'),
          ampMQ (a, List.ofFn (u + (splitZppEquiv r' ω).2 i)) = true ∨
          ampDirect (a, List.ofFn (u + (splitZppEquiv r' ω).2 i)) ≠ b := by
    intro ω b
    simp only [L'', Set.mem_ofPred_eq, combOraclePred, combQueryDec.decode_enc,
      Bool.false_eq_true, ↓reduceIte, hr'_eq]
    constructor
    · rintro ⟨u, hu, hall⟩
      refine ⟨fun k => u.getD k.1 false, fun i => ?_⟩
      have hu_eq : u = List.ofFn (fun k : Fin r' => u.getD k.1 false) := by
        apply List.ext_getElem (by simp [hu])
        intro k hk _
        rw [List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
        rfl
      have hhi := hall i.1 i.2
      rw [listRow_succ_splitZpp ω i, hu_eq, zipWith_xor_ofFn,
        hampMQ_agree, hampDirect_agree] at hhi
      exact hhi
    · rintro ⟨u, hall⟩
      refine ⟨List.ofFn u, by simp, fun i hi => ?_⟩
      have hhi := hall ⟨i, hi⟩
      rw [listRow_succ_splitZpp ω ⟨i, hi⟩, zipWith_xor_ofFn,
        hampMQ_agree, hampDirect_agree]
      exact hhi
  -- Prove zero-error soundness and `≥ 3/4` success probability on `zppSeedPoly p₁`.
  -- Transport along the equality `hzpp_len`.
  let castSeed : (Fin ((zppSeedPoly p₁).eval (enc a).length) → Bool) ≃
      (Fin ((1 + 4 * r') * r') → Bool) :=
    Equiv.arrowCongr (finCongr hzpp_len) (Equiv.refl Bool)
  have hcast_ofFn : ∀ ω, List.ofFn (castSeed ω) = List.ofFn ω := fun ω => by
    apply List.ext_getElem (by simp [hzpp_len])
    intro k hk _
    simp [castSeed]
  refine ⟨fun ω b hval => ?_, ?_⟩
  · -- Zero-error soundness
    set ω' := castSeed ω
    set s' := (splitZppEquiv r' ω').1
    have hbs : baseSeed (a, List.ofFn ω) = List.ofFn s' := by
      rw [← hcast_ofFn ω]
      simpa [baseSeed, hr'_eq] using listRow_zero_splitZpp ω'
    simp only [zppNP1Eval_eq, zppQ, zppOutFalse, zppOutTrue] at hval
    simp_rw [hbs] at hval
    by_cases hmq_t : ampMQ (a, List.ofFn s') = true
    · simp only [hmq_t, ↓reduceIte] at hval
      have hmem_iff : encPair encBool (encPair (encPair encBits encBool) encBits)
            (true, ((ampQ (a, List.ofFn s'), false), [])) ∈ L'' ↔
          ampQ (a, List.ofFn s') ∈ L' := by
        simp only [L'', Set.mem_ofPred_eq, combOraclePred, combQueryDec.decode_enc, ↓reduceIte]
      have hc := hamp_caut s' hmq_t
      by_cases hqmem : ampQ (a, List.ofFn s') ∈ L'
      · have hqL'' : encPair encBool (encPair (encPair encBits encBool) encBits)
            (true, ((ampQ (a, List.ofFn s'), false), [])) ∈ L'' := hmem_iff.mpr hqmem
        simp only [hqL'', ↓reduceIte, Option.some.injEq] at hval
        subst hval; simpa [hqmem] using hc
      · have hqL'' : encPair encBool (encPair (encPair encBits encBool) encBits)
            (true, ((ampQ (a, List.ofFn s'), false), [])) ∉ L'' := mt hmem_iff.mp hqmem
        simp only [hqL'', ↓reduceIte, Option.some.injEq] at hval
        subst hval; simpa [hqmem] using hc
    · have hmq_f : ampMQ (a, List.ofFn s') = false := Bool.eq_false_iff.mpr hmq_t
      simp only [hmq_f, Bool.false_eq_true, ↓reduceIte] at hval
      rw [← hcast_ofFn ω] at hval
      by_cases hor : encPair encBool (encPair (encPair encBits encBool) encBits)
          (false, ((enc a, ampDirect (a, List.ofFn s')), List.ofFn (castSeed ω))) ∈ L''
      · simp only [hor, ↓reduceIte] at hval
        cases hval
      · simp only [hor, ↓reduceIte, Option.some.injEq] at hval
        subst hval
        -- Since oracle returned `false`, `ampDirect (a, List.ofFn s')` cannot be `!bTrue`.
        by_contra hbad_ans
        have hdir_bad : ampDirect (a, List.ofFn s') = !bTrue := by
          cases hd : ampDirect (a, List.ofFn s') <;> cases hb : bTrue <;> simp_all
        rw [hdir_bad] at hor
        apply hor
        rw [hbranch2_mem]
        obtain ⟨u, hu⟩ := hbad_cover (splitZppEquiv r' ω').2
        refine ⟨u, fun i => ?_⟩
        have hi := hu i
        simp only [Sbad, mem_filter, mem_univ, true_and, not_and] at hi
        cases hq_i : ampMQ (a, List.ofFn (u + (splitZppEquiv r' ω').2 i))
        · exact Or.inr (hi hq_i)
        · exact Or.inl rfl
  · -- Success probability `≥ 3/4`
    set goodPairs := univ.filter fun p : BitString r' × (Fin (4 * r') → BitString r') =>
      (p.1 ∉ Sgood ∧ p.1 ∉ Sbad) ∨
      (p.1 ∈ Sgood ∧ ∀ u : BitString r', ∃ i : Fin (4 * r'), u + p.2 i ∈ Sgood)
    have hcard_le : goodPairs.card ≤
        (univ.filter fun ω : Fin ((zppSeedPoly p₁).eval (enc a).length) → Bool =>
          (zppNP1Eval L'' zppQ zppOutFalse zppOutTrue a (List.ofFn ω)).isSome).card := by
      let eAll := castSeed.trans (splitZppEquiv r')
      refine Finset.card_le_card_of_injOn (fun p => eAll.symm p) ?_ ?_
      · intro p hp
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        have hω' : splitZppEquiv r' (castSeed (eAll.symm p)) = p := eAll.apply_symm_apply p
        have hbs : baseSeed (a, List.ofFn (eAll.symm p)) = List.ofFn p.1 := by
          rw [← hcast_ofFn (eAll.symm p)]
          simpa [baseSeed, hr'_eq, hω'] using listRow_zero_splitZpp (castSeed (eAll.symm p))
        simp only [zppNP1Eval_eq, zppQ, zppOutFalse, zppOutTrue]
        simp_rw [hbs]
        rcases (mem_filter.mp hp).2 with ⟨hng, hnb⟩ | ⟨hg, hcov⟩
        · have hmq_t : ampMQ (a, List.ofFn p.1) = true := by
            by_contra h
            have hf : ampMQ (a, List.ofFn p.1) = false := Bool.eq_false_iff.mpr h
            cases hd : ampDirect (a, List.ofFn p.1) <;> cases hb : bTrue
            · exact hng (mem_filter.mpr ⟨mem_univ _, hf, by rw [hd, hb]⟩)
            · exact hnb (mem_filter.mpr ⟨mem_univ _, hf, by rw [hd, hb]; rfl⟩)
            · exact hnb (mem_filter.mpr ⟨mem_univ _, hf, by rw [hd, hb]; rfl⟩)
            · exact hng (mem_filter.mpr ⟨mem_univ _, hf, by rw [hd, hb]⟩)
          simp only [hmq_t, ↓reduceIte]
          split_ifs <;> rfl
        · obtain ⟨hmq_f, hdir_g⟩ := (mem_filter.mp hg).2
          simp only [hmq_f, Bool.false_eq_true, ↓reduceIte, hdir_g]
          rw [← hcast_ofFn (eAll.symm p)]
          have hnotmem : ¬ (encPair encBool (encPair (encPair encBits encBool) encBits)
              (false, ((enc a, bTrue), List.ofFn (castSeed (eAll.symm p)))) ∈ L'') := by
            rw [hbranch2_mem]
            rintro ⟨u, hu⟩
            obtain ⟨i, hi⟩ := hcov u
            obtain ⟨hmq_i, hdir_i⟩ := (mem_filter.mp hi).2
            have h1 := hu i
            rw [hω'] at h1
            rcases h1 with h1 | h1
            · rw [hmq_i] at h1; exact Bool.false_ne_true h1
            · exact h1 hdir_i
          simp only [hnotmem, ↓reduceIte]
          rfl
      · intro p₁ _ p₂ _ h; exact eAll.symm.injective h
    have hpow_eq : 2 ^ (zppSeedPoly p₁).eval (enc a).length = 2 ^ r' * (2 ^ r') ^ (4 * r') := by
      rw [hzpp_len, add_mul, one_mul, pow_add, mul_comm (4 * r') r', pow_mul]
    rw [hpow_eq]
    exact hgood_count.trans (Nat.mul_le_mul_left 4 hcard_le)

/-- **Theorem 1(i)**: `ZPP^{NP[1]} = CautiousBPP^{NP[1]}` for every encoding
`enc : α ↪ List Bool`. -/
public theorem theorem1_time {α : Type} (enc : α ↪ List Bool) :
    ZPPNP1 enc = CautiousBPPNP1 enc :=
  Set.Subset.antisymm (zppNP1_subset_cautiousBPPNP1 enc) (cautiousBPPNP1_subset_zppNP1 enc)

end Papers.lipics_stacs_2019_59
