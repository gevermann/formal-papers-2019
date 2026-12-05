module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stasys Jukna and Andrzej Lingas, "Lower Bounds
   for DeMorgan Circuits of Bounded Negation Width", lipics-stacs-2019-41, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2019.41. Original paper copyright (c) Stasys Jukna and
   Andrzej Lingas, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Clique
public import CslibFrontier.Computability.Circuit.Boolean.Karatsuba
public import CslibFrontier.Computability.Circuit.Boolean.Word.Rewire
public import CslibFrontier.Computability.Circuit.Synthesis
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Size Fixed-Point PGD Circuit for Tardos's Function

This module defines the two's-complement fixed-point `BitVec` operations and projected subgradient
descent (PGD) circuit computing Tardos's monotone Boolean function `tardosFunc v k`:

1. **Signed two's-complement `BitVec W` primitives** (`fxNeg`, `fxAbs`, `fxSlt`, `fxMul`, `fxShr`,
   `fxShl`, `fxClamp`) with `Cslib.Circuits.Synthesis` gate-count certificates over
   `Boolean.interpretation` using `Synthesis.word_add`, `word_sub`, `word_ult`, `word_mux`, and
   `word_mul_karatsuba`.
2. **Fixed-point matrix squaring with power-of-2 trace renormalization** (`fxMatMul`, `fxTrace`,
   `fxRenormLoop`, `fxSquaringLoop`) and **Newton reciprocal** (`fxNewtonInv`) producing an
   approximate power-method subgradient `fxSubgradRaw`.
3. **Quantized PGD loop** (`fxPgdState`, `fxPgdAvg`) and **edge-count shift** (`fxEdgeCount`,
   `tardosFunc v k`) with an explicit polynomial Boolean circuit size bound
   `exists_boolean_circuit_tardosFunc`.
-/

public section

namespace Papers.lipics_stacs_2019_41

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Clique Cslib.BitString.Graph

section FixedPointPrimitives

variable {W : ℕ}

/-- Two's-complement negation `0 - a`. -/
@[expose] def fxNeg (a : BitVec W) : BitVec W := (0 : BitVec W) - a

/-- Two's-complement magnitude `if a.msb then -a else a`. -/
@[expose] def fxAbs (a : BitVec W) : BitVec W :=
  if a.msb then fxNeg a else a

/-- Signed less-than on `BitVec W` via MSB flip and unsigned comparison. -/
@[expose] def fxSlt (a b : BitVec W) : Bool :=
  let mask : BitVec W := (1 : BitVec W) <<< (W - 1)
  (a ^^^ mask).ult (b ^^^ mask)

/-- Fixed-point signed multiplication at fractional scale `2 ^ B` (truncated toward zero). -/
@[expose] def fxMul (B : ℕ) (a b : BitVec W) : BitVec W :=
  let ua := fxAbs a
  let ub := fxAbs b
  let prod : BitVec (W + W) := ua.setWidth (W + W) * ub.setWidth (W + W)
  let mag : BitVec W := (prod >>> B).setWidth W
  if a.msb ^^ b.msb then fxNeg mag else mag

/-- Signed right shift by `k` bits (truncated toward zero). -/
@[expose] def fxShr (k : ℕ) (a : BitVec W) : BitVec W :=
  let mag : BitVec W := fxAbs a >>> k
  if a.msb then fxNeg mag else mag

/-- Signed left shift by `k` bits. -/
@[expose] def fxShl (k : ℕ) (a : BitVec W) : BitVec W :=
  a <<< k

/-- Signed clamp to `[lo, hi]`. -/
@[expose] def fxClamp (lo hi a : BitVec W) : BitVec W :=
  let hiClamped := if fxSlt hi a then hi else a
  if fxSlt hiClamped lo then lo else hiClamped

/-- `fxMul` is exactly commutative. -/
theorem fxMul_comm (B : ℕ) (a b : BitVec W) : fxMul B a b = fxMul B b a := by
  simp only [fxMul, BitVec.mul_comm, Bool.xor_comm]

theorem fxNeg_eq (a : BitVec W) : fxNeg a = (0 : BitVec W) - a := rfl
theorem fxAbs_eq (a : BitVec W) : fxAbs a = if a.msb then fxNeg a else a := rfl
theorem fxSlt_eq (a b : BitVec W) :
    fxSlt a b = (a ^^^ ((1 : BitVec W) <<< (W - 1))).ult (b ^^^ ((1 : BitVec W) <<< (W - 1))) :=
  rfl
theorem fxShr_eq (k : ℕ) (a : BitVec W) :
    fxShr k a = if a.msb then fxNeg (fxAbs a >>> k) else fxAbs a >>> k := rfl
theorem fxShl_eq (k : ℕ) (a : BitVec W) : fxShl k a = a <<< k := rfl
theorem fxClamp_eq (lo hi a : BitVec W) :
    fxClamp lo hi a =
      let hiClamped := if fxSlt hi a then hi else a
      if fxSlt hiClamped lo then lo else hiClamped := rfl

/-! ### `Synthesis` Certificates for Fixed-Point Word Primitives -/

section SynthesisPrimitives

variable {n : ℕ} {s : Set (BooleanFunction n)}

private theorem mem_of_wordWires {a : BitString n → BitVec W} (ha : wordWires a ⊆ s)
    (i : Fin W) : (fun x => (a x).getLsbD i.val) ∈ s :=
  ha ⟨i, rfl⟩

private theorem msb_mem_of_wordWires (hW : 1 ≤ W) {a : BitString n → BitVec W}
    (ha : wordWires a ⊆ s) : (fun x => (a x).msb) ∈ s := by
  have hmem : (fun x => (a x).getLsbD (W - 1)) ∈ s := ha ⟨⟨W - 1, by omega⟩, rfl⟩
  have heq : (fun x => (a x).getLsbD (W - 1)) = fun x => (a x).msb := by
    funext x
    rw [BitVec.msb_eq_getLsbD_last]
  rwa [heq] at hmem

/-- Zero word is free when `false` is available. -/
theorem wordWires_zero_subset (hz : (fun _ : BitString n => false) ∈ s) :
    wordWires (fun _ : BitString n => (0 : BitVec W)) ⊆ s := by
  rintro _ ⟨i, rfl⟩
  have heq : (fun _ : BitString n => (0 : BitVec W).getLsbD i.val) = fun _ => false :=
    funext fun _ => BitVec.getLsbD_zero
  simpa only [heq] using hz

/-- Convenient wrapper around `Synthesis.word_mux` taking `wordWires` subsets. -/
private theorem synthesis_word_mux (flag : BooleanFunction n) (a b : BitString n → BitVec W)
    (hf : flag ∈ s) (ha : wordWires a ⊆ s) (hb : wordWires b ⊆ s) :
    Synthesis interpretation s (wordWires fun x => if flag x then a x else b x) (4 * W) :=
  Synthesis.word_mux a b flag hf (mem_of_wordWires ha) (mem_of_wordWires hb)

/-- Synthesis of `fxNeg a = 0 - a` in `13 * W + 1` gates (assuming `false ∈ s`). -/
theorem synthesis_fxNeg {a : BitString n → BitVec W} (ha : wordWires a ⊆ s)
    (hz : (fun _ => false) ∈ s) :
    Synthesis interpretation s (wordWires fun x => fxNeg (a x)) (13 * W + 1) :=
  Synthesis.word_sub (fun _ => (0 : BitVec W)) a
    (mem_of_wordWires (wordWires_zero_subset hz)) (mem_of_wordWires ha)

/-- Synthesis of `fxAbs a` in `17 * W + 1` gates (`1 ≤ W`, `false ∈ s`). -/
theorem synthesis_fxAbs (hW : 1 ≤ W) {a : BitString n → BitVec W} (ha : wordWires a ⊆ s)
    (hz : (fun _ => false) ∈ s) :
    Synthesis interpretation s (wordWires fun x => fxAbs (a x)) (17 * W + 1) := by
  have h1 := synthesis_fxNeg ha hz
  have h2 := synthesis_word_mux (s := s ∪ wordWires fun x => fxNeg (a x))
    (fun x => (a x).msb) (fun x => fxNeg (a x)) a
    (Or.inl (msb_mem_of_wordWires hW ha)) Set.subset_union_right (ha.trans Set.subset_union_left)
  exact (h1.trans h2).mono Set.Subset.rfl Set.Subset.rfl (by omega)

/-- Flipping the MSB of a `BitVec W` (`a ^^^ (1 <<< (W - 1))`) costs `1` gate. -/
private theorem synthesis_flipMsb (hW : 1 ≤ W) {a : BitString n → BitVec W}
    (ha : wordWires a ⊆ s) :
    Synthesis interpretation s
      (wordWires fun x => a x ^^^ ((1 : BitVec W) <<< (W - 1))) 1 := by
  have hnot : Synthesis interpretation s {fun x => !((a x).getLsbD (W - 1))} 1 :=
    (Synthesis.of_mem (ha ⟨⟨W - 1, by omega⟩, rfl⟩)).not
  refine hnot.trans (Synthesis.of_subset ?_)
  rintro _ ⟨i, rfl⟩
  by_cases hi : i.val = W - 1
  · refine Or.inr ?_
    simp only [Set.mem_singleton_iff]
    funext x
    have hlt : W - 1 < W := by omega
    simp [hi, hlt]
  · refine Or.inl ?_
    have hmem : (fun x => (a x).getLsbD i.val) ∈ s := ha ⟨i, rfl⟩
    have heq : (fun x => (a x).getLsbD i.val) =
        fun x => (a x ^^^ ((1 : BitVec W) <<< (W - 1))).getLsbD i.val := by
      funext x
      have hlt : i.val < W - 1 := by omega
      simp [hlt]
    simpa only [← heq] using hmem

/-- Synthesis of signed comparison `fxSlt a b` in `5 * W + 4` gates (`1 ≤ W`). -/
theorem synthesis_fxSlt (hW : 1 ≤ W) {a b : BitString n → BitVec W}
    (ha : wordWires a ⊆ s) (hb : wordWires b ⊆ s) :
    Synthesis interpretation s {fun x => fxSlt (a x) (b x)} (5 * W + 4) := by
  let b0 := Synthesis.Builder.start interpretation s
  let b1 := b0.add (synthesis_flipMsb hW ha)
  let b2 := b1.add (synthesis_flipMsb hW (hb.trans Set.subset_union_left))
  let b3 := b2.add (Synthesis.word_ult
    (fun x => a x ^^^ ((1 : BitVec W) <<< (W - 1)))
    (fun x => b x ^^^ ((1 : BitVec W) <<< (W - 1)))
    (fun i => Or.inl (Or.inr ⟨i, rfl⟩))
    (fun i => Or.inr ⟨i, rfl⟩))
  refine b3.finish Set.subset_union_right ?_
  dsimp only [b3, b2, b1, b0, Synthesis.Builder.add, Synthesis.Builder.start]
  omega

/-- Synthesis of `fxShr k a` in `51 * W + 2` gates (`1 ≤ W`, `false ∈ s`). -/
theorem synthesis_fxShr (hW : 1 ≤ W) (k : ℕ) {a : BitString n → BitVec W}
    (ha : wordWires a ⊆ s) (hz : (fun _ => false) ∈ s) :
    Synthesis interpretation s (wordWires fun x => fxShr k (a x)) (51 * W + 2) := by
  let b0 := Synthesis.Builder.start interpretation s
  let b1 := b0.add (synthesis_fxAbs hW ha hz)
  have hmag : wordWires (fun x => fxAbs (a x) >>> k) ⊆ b1.wires :=
    wordWires_ushiftRight_subset Set.subset_union_right (Or.inl hz)
  let b2 := b1.add (synthesis_fxNeg hmag (Or.inl hz))
  let b3 := b2.add (synthesis_word_mux
    (fun x => (a x).msb)
    (fun x => fxNeg (fxAbs (a x) >>> k))
    (fun x => fxAbs (a x) >>> k)
    (Or.inl (Or.inl (msb_mem_of_wordWires hW ha)))
    Set.subset_union_right
    (hmag.trans Set.subset_union_left))
  refine b3.finish Set.subset_union_right ?_
  dsimp only [b3, b2, b1, b0, Synthesis.Builder.add, Synthesis.Builder.start]
  omega

/-- Synthesis of `fxShl k a` costs `0` gates (`false ∈ s`). -/
theorem wordWires_fxShl_subset (k : ℕ) {a : BitString n → BitVec W}
    (ha : wordWires a ⊆ s) (hz : (fun _ => false) ∈ s) :
    wordWires (fun x => fxShl k (a x)) ⊆ s :=
  wordWires_shiftLeft_subset ha hz

/-- Synthesis of `fxMul B a b` in `Karatsuba.gates W + 51 * W + 7` gates. -/
theorem synthesis_fxMul (hW : 1 ≤ W) (B : ℕ) {a b : BitString n → BitVec W}
    (ha : wordWires a ⊆ s) (hb : wordWires b ⊆ s) (hz : (fun _ => false) ∈ s) :
    Synthesis interpretation s (wordWires fun x => fxMul B (a x) (b x))
      (Karatsuba.gates W + 51 * W + 7) := by
  let b0 := Synthesis.Builder.start interpretation s
  let b1 := b0.add (synthesis_fxAbs hW ha hz)
  let b2 := b1.add (synthesis_fxAbs hW (hb.trans Set.subset_union_left) (Or.inl hz))
  let b3 := b2.add (Synthesis.word_mul_karatsuba
    (fun x => fxAbs (a x)) (fun x => fxAbs (b x))
    (fun i => Or.inl (Or.inr ⟨i, rfl⟩))
    (fun i => Or.inr ⟨i, rfl⟩)
    (Or.inl (Or.inl hz)))
  have hz3 : (fun _ => false) ∈ b3.wires := Or.inl (Or.inl (Or.inl hz))
  have hprod : wordWires (fun x => (fxAbs (a x)).setWidth (W + W) *
      (fxAbs (b x)).setWidth (W + W)) ⊆ b3.wires := Set.subset_union_right
  have hmag : wordWires (fun x =>
      (((fxAbs (a x)).setWidth (W + W) * (fxAbs (b x)).setWidth (W + W)) >>> B).setWidth W) ⊆
      b3.wires :=
    wordWires_setWidth_subset (wordWires_ushiftRight_subset hprod hz3) hz3
  let b4 := b3.add (synthesis_fxNeg hmag hz3)
  let b5 := b4.add ((Synthesis.of_mem (s := b4.wires)
      (Or.inl (Or.inl (Or.inl (Or.inl (msb_mem_of_wordWires hW ha)))))).xor
    (Synthesis.of_mem (s := b4.wires)
      (Or.inl (Or.inl (Or.inl (Or.inl (msb_mem_of_wordWires hW hb)))))))
  let b6 := b5.add (synthesis_word_mux
    (fun x => (a x).msb ^^ (b x).msb)
    (fun x => fxNeg ((((fxAbs (a x)).setWidth (W + W) *
      (fxAbs (b x)).setWidth (W + W)) >>> B).setWidth W))
    (fun x => (((fxAbs (a x)).setWidth (W + W) *
      (fxAbs (b x)).setWidth (W + W)) >>> B).setWidth W)
    (Or.inr rfl)
    (Set.subset_union_right.trans Set.subset_union_left)
    (hmag.trans (Set.subset_union_left.trans Set.subset_union_left)))
  refine b6.finish Set.subset_union_right ?_
  dsimp only [b6, b5, b4, b3, b2, b1, b0, Synthesis.Builder.add, Synthesis.Builder.start]
  omega

/-- Synthesis of `fxClamp lo hi a` in `18 * W + 8` gates. -/
theorem synthesis_fxClamp (hW : 1 ≤ W) {lo hi a : BitString n → BitVec W}
    (hlo : wordWires lo ⊆ s) (hhi : wordWires hi ⊆ s) (ha : wordWires a ⊆ s) :
    Synthesis interpretation s (wordWires fun x => fxClamp (lo x) (hi x) (a x)) (18 * W + 8) := by
  let b0 := Synthesis.Builder.start interpretation s
  let b1 := b0.add (synthesis_fxSlt hW hhi ha)
  let b2 := b1.add (synthesis_word_mux
    (fun x => fxSlt (hi x) (a x)) hi a (Or.inr rfl)
    (hhi.trans Set.subset_union_left) (ha.trans Set.subset_union_left))
  let b3 := b2.add (synthesis_fxSlt hW Set.subset_union_right
    (hlo.trans (Set.subset_union_left.trans Set.subset_union_left)))
  let b4 := b3.add (synthesis_word_mux
    (fun x => fxSlt (if fxSlt (hi x) (a x) then hi x else a x) (lo x))
    lo (fun x => if fxSlt (hi x) (a x) then hi x else a x) (Or.inr rfl)
    (hlo.trans (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)))
    (Set.subset_union_right.trans Set.subset_union_left))
  refine b4.finish Set.subset_union_right ?_
  dsimp only [b4, b3, b2, b1, b0, Synthesis.Builder.add, Synthesis.Builder.start]
  omega

/-- Fold-sum of a list of `BitVec W` values. -/
@[expose] def fxSumList (l : List (BitVec W)) : BitVec W :=
  l.foldr (· + ·) 0

theorem fxSumList_eq (l : List (BitVec W)) : fxSumList l = l.foldr (· + ·) 0 := rfl

/-- Synthesis of `fxSumList` on `m` available `BitVec W` words in `m * (12 * W + 1)` gates. -/
theorem synthesis_fxSumList {ι : Type*} (l : List ι) (f : ι → BitString n → BitVec W)
    (hf : ∀ i ∈ l, wordWires (f i) ⊆ s) (hz : (fun _ => false) ∈ s) :
    Synthesis interpretation s (wordWires fun x => fxSumList (l.map fun i => f i x))
      (l.length * (12 * W + 1)) := by
  induction l with
  | nil =>
    simpa [fxSumList] using
      (Synthesis.of_subset (I := interpretation) (wordWires_zero_subset (W := W) hz))
  | cons a tl ih =>
    have htl := ih (fun i hi => hf i (List.mem_cons_of_mem a hi))
    have ha := hf a List.mem_cons_self
    have hadd := Synthesis.word_add
      (s := s ∪ wordWires fun x => fxSumList (tl.map fun i => f i x))
      (f a) (fun x => fxSumList (tl.map fun i => f i x))
      (fun i => Or.inl (ha ⟨i, rfl⟩)) (fun i => Or.inr ⟨i, rfl⟩)
    have hcomb := htl.trans hadd
    simpa only [fxSumList, List.map_cons, List.foldr_cons, List.length_cons,
      Nat.add_mul, one_mul, Nat.add_comm] using hcomb

/-- Available wires of a `v × v` matrix of `BitVec W` values. -/
@[expose] def matWires {v : ℕ} (M : BitString n → Fin v → Fin v → BitVec W) :
    Set (BooleanFunction n) :=
  ⋃ i : Fin v, ⋃ j : Fin v, wordWires (fun x => M x i j)

theorem wordWires_entry_subset_matWires {v : ℕ}
    {M : BitString n → Fin v → Fin v → BitVec W} {t : Set (BooleanFunction n)}
    (hM : matWires M ⊆ t) (i j : Fin v) : wordWires (fun x => M x i j) ⊆ t :=
  (Set.subset_iUnion (fun j => wordWires (fun x => M x i j)) j).trans
    ((Set.subset_iUnion (fun i => ⋃ j, wordWires (fun x => M x i j)) i).trans hM)

end SynthesisPrimitives

end FixedPointPrimitives

/-! ### Fixed-Point Matrix Operations, Renormalization, Newton Reciprocal, and PGD -/

section TardosFixedPointAlgorithm

/-- Number of matrix squarings `R` so `2 ^ R ≥ 2000 * v ^ 5`. -/
@[expose] def tardosPExp (v : ℕ) : ℕ := Nat.clog 2 (2000 * v ^ 5)

/-- Step-size exponent `q` so `1 / (128 * v ^ 2) ≤ 2 ^ (-q) ≤ 1 / (64 * v ^ 2)`. -/
@[expose] def tardosQExp (v : ℕ) : ℕ := Nat.clog 2 (64 * v ^ 2)

/-- Iteration-count exponent `tExp` so `T = 2 ^ tExp ≥ 4096 * v ^ 8`. -/
@[expose] def tardosTExp (v : ℕ) : ℕ := Nat.clog 2 (4096 * v ^ 8)

/-- Maximum left-shift exponent `L` in trace renormalization (`2 ^ L ≥ 4 * v`). -/
@[expose] def tardosRenormMax (v : ℕ) : ℕ := Nat.clog 2 (4 * v)

/-- Number of Newton reciprocal iterations `K = 16 + 6 * Nat.clog 2 v`. -/
@[expose] def tardosNewtonSteps (v : ℕ) : ℕ := 16 + 6 * Nat.clog 2 v

/-- Number of fractional bits `B` (`2 ^ B ≥ (64 * v) ^ R * v ^ 16 * 2 ^ 64`). -/
@[expose] def tardosFracBits (v : ℕ) : ℕ :=
  (Nat.clog 2 (64 * v) + 1) * tardosPExp v + 16 * Nat.clog 2 v + 64

/-- Total two's-complement word width `W = B + 12 * Nat.clog 2 v + 64`. -/
@[expose] def tardosWidth (v : ℕ) : ℕ :=
  tardosFracBits v + 12 * Nat.clog 2 v + 64

theorem one_le_tardosWidth (v : ℕ) : 1 ≤ tardosWidth v := by
  dsimp only [tardosWidth, tardosFracBits]; omega

/-- Integer constant `z * 2 ^ B` represented in `BitVec W`. -/
@[expose] def fxInt (W B : ℕ) (z : ℤ) : BitVec W :=
  BitVec.ofInt W (z * (2 ^ B : ℕ))

/-- Fixed-point matrix multiplication `(A * B)_{i,j} = ∑_k fxMul B (A i k) (B k j)`. -/
@[expose] def fxMatMul {W v : ℕ} (B : ℕ) (A C : Fin v → Fin v → BitVec W) :
    Fin v → Fin v → BitVec W :=
  fun i j => fxSumList ((List.finRange v).map fun k => fxMul B (A i k) (C k j))

/-- Fixed-point trace `∑_i A i i`. -/
@[expose] def fxTrace {W v : ℕ} (A : Fin v → Fin v → BitVec W) : BitVec W :=
  fxSumList ((List.finRange v).map fun i => A i i)

/-- Signed power-of-2 shift indexed by `j : ℕ`, representing multiplication by `2 ^ (j - 3)`:
`j = 0, 1, 2` right-shift by `3 - j`; `j ≥ 3` left-shift by `j - 3`. -/
@[expose] def fxShiftIdx {W : ℕ} (j : ℕ) (a : BitVec W) : BitVec W :=
  if j < 3 then fxShr (3 - j) a else fxShl (j - 3) a

/-- Entrywise `fxShiftIdx` on a `v × v` matrix. -/
@[expose] def fxMatShiftIdx {W v : ℕ} (j : ℕ) (A : Fin v → Fin v → BitVec W) :
    Fin v → Fin v → BitVec W :=
  fun i₁ i₂ => fxShiftIdx j (A i₁ i₂)

/-- Threshold `15 / 8` in fixed point (`15 * 2 ^ (B - 3)`), valid for `B ≥ 3`. -/
@[expose] def fxThresh15_8 (W B : ℕ) : BitVec W :=
  BitVec.ofInt W (15 * (2 ^ (B - 3) : ℕ))

/-- Power-of-2 trace renormalization loop: starting from `j = 0`, scans `0, ..., steps` and selects
the last shift `j` with `fxShiftIdx j (fxTrace A) < 15 / 8`. Returns the shifted matrix. -/
@[expose] def fxRenormLoop {W v : ℕ} (B : ℕ) (A : Fin v → Fin v → BitVec W) :
    ℕ → (Fin v → Fin v → BitVec W)
  | 0 => fxMatShiftIdx 0 A
  | j + 1 =>
    let prev := fxRenormLoop B A j
    let cand := fxMatShiftIdx (j + 1) A
    let flag := fxSlt (fxShiftIdx (j + 1) (fxTrace A)) (fxThresh15_8 W B)
    fun i₁ i₂ => if flag then cand i₁ i₂ else prev i₁ i₂

/-- One Newton reciprocal iteration `y ↦ y * (2 - u * y)` in fixed point. -/
@[expose] def fxNewtonStep {W : ℕ} (B : ℕ) (u y : BitVec W) : BitVec W :=
  fxMul B y (fxInt W B 2 - fxMul B u y)

/-- `K` iterations of Newton reciprocal starting from `y_0 = 3 / 2` (`3 * 2 ^ (B - 1)`). -/
@[expose] def fxNewtonInv {W : ℕ} (B : ℕ) (u : BitVec W) : ℕ → BitVec W
  | 0 => BitVec.ofInt W (3 * (2 ^ (B - 1) : ℕ))
  | K + 1 => fxNewtonStep B u (fxNewtonInv B u K)

/-- `R` steps of renormalized matrix squaring starting from `B_0`. -/
@[expose] def fxSquaringLoop {W v : ℕ} (B L : ℕ) (B0 : Fin v → Fin v → BitVec W) :
    ℕ → (Fin v → Fin v → BitVec W)
  | 0 => B0
  | r + 1 =>
    let prev := fxSquaringLoop B L B0 r
    let sq := fxMatMul B prev prev
    fxRenormLoop B sq (L + 3)

/-- Fixed-point approximate subgradient `gt_raw` of `M`, before step-size quantization. -/
@[expose] def fxSubgradRaw (v : ℕ) (M : Fin v → Fin v → BitVec (tardosWidth v)) :
    Fin v → Fin v → BitVec (tardosWidth v) :=
  let W := tardosWidth v
  let B := tardosFracBits v
  let s0 := Nat.log 2 (v * (v ^ 2 + 2))
  let shiftC : BitVec W := fxInt W B ((v ^ 2 + 1 : ℕ) : ℤ)
  let B0 : Fin v → Fin v → BitVec W := fun i j =>
    fxShr s0 (if i = j then M i j + shiftC else M i j)
  let BR := fxSquaringLoop B (tardosRenormMax v) B0 (tardosPExp v)
  let u := fxShr 1 (fxTrace BR)
  let yK := fxNewtonInv B u (tardosNewtonSteps v)
  let invTr := fxShr 1 yK
  fun i j => fxMul B invTr (BR i j)

/-- Quantized step `gt_step = fxShr q (fxSubgradRaw v M)`. -/
@[expose] def fxSubgradStep (v : ℕ) (M : Fin v → Fin v → BitVec (tardosWidth v)) :
    Fin v → Fin v → BitVec (tardosWidth v) :=
  let g := fxSubgradRaw v M
  fun i j => fxShr (tardosQExp v) (g i j)

/-- Quantized subgradient `gt_quant = gt_step <<< q`, matching `2 ^ q * gt_step` exactly. -/
@[expose] def fxSubgradQuant (v : ℕ) (M : Fin v → Fin v → BitVec (tardosWidth v)) :
    Fin v → Fin v → BitVec (tardosWidth v) :=
  let gs := fxSubgradStep v M
  fun i j => fxShl (tardosQExp v) (gs i j)

/-- Fixed-point Frobenius inner product `∑_{i, j} fxMul B (A i j) (C i j)`. -/
@[expose] def fxFrobInner {W v : ℕ} (B : ℕ) (A C : Fin v → Fin v → BitVec W) : BitVec W :=
  fxSumList ((List.finRange v).map fun i =>
    fxSumList ((List.finRange v).map fun j => fxMul B (A i j) (C i j)))

/-- Fixed-point entrywise projection onto `BoxDomain G` for a symmetric matrix `X`. -/
@[expose] noncomputable def fxProjBox (v : ℕ) (G : BitString (edgeCount v))
    (X : Fin v → Fin v → BitVec (tardosWidth v)) :
    Fin v → Fin v → BitVec (tardosWidth v) :=
  let W := tardosWidth v
  let B := tardosFracBits v
  let oneW := fxInt W B 1
  let loW := fxInt W B (-(v : ℤ))
  let hiW := fxInt W B (v : ℤ)
  fun i j =>
    if h : i = j then oneW
    else
      let e := edgeEquiv v ⟨s(i, j), by simp [h]⟩
      if G e then oneW else fxClamp loW hiW (X i j)

/-- Initial matrix `M_0 = all-ones` in fixed point. -/
@[expose] def fxInitMat (v : ℕ) : Fin v → Fin v → BitVec (tardosWidth v) :=
  fun _ _ => fxInt (tardosWidth v) (tardosFracBits v) 1

/-- PGD state `(M_t, acc_t)` after `t` steps on graph `G`. -/
@[expose] noncomputable def fxPgdState (v : ℕ) (G : BitString (edgeCount v)) :
    ℕ → (Fin v → Fin v → BitVec (tardosWidth v)) × BitVec (tardosWidth v)
  | 0 => (fxInitMat v, 0)
  | t + 1 =>
    let st := fxPgdState v G t
    let M := st.1
    let acc := st.2
    let gs := fxSubgradStep v M
    let gq := fxSubgradQuant v M
    let ip := fxFrobInner (tardosFracBits v) gq M
    let Mnext := fxProjBox v G (fun i j => M i j - gs i j)
    (Mnext, acc + ip)

/-- Fixed-point Cesàro average `(1 / T) ∑_{t < T} ⟨Gt_t, M_t⟩_F` after `T = 2 ^ (tardosTExp v)`
steps. -/
@[expose] noncomputable def fxPgdAvg (v : ℕ) (G : BitString (edgeCount v)) :
    BitVec (tardosWidth v) :=
  fxShr (tardosTExp v) (fxPgdState v G (2 ^ tardosTExp v)).2

/-- Edge count `|E(G)|` as a `BitVec (tardosWidth v)`. -/
@[expose] def fxEdgeCount (v : ℕ) (G : BitString (edgeCount v)) : BitVec (tardosWidth v) :=
  fxSumList ((List.finRange (edgeCount v)).map fun e =>
    (BitVec.ofBool (G e)).setWidth (tardosWidth v))

/-- Tardos's shifted monotone Boolean function on `edgeCount v` variables at threshold `k`:
accepts iff `(2 * v ^ 2) * avg + |E(G)| * 2 ^ B ≥ (2 * k - 1) * v ^ 2 * 2 ^ B`. -/
@[expose] noncomputable def tardosFunc (v k : ℕ) : BooleanFunction (edgeCount v) :=
  fun G =>
    let W := tardosWidth v
    let B := tardosFracBits v
    let avg := fxPgdAvg v G
    let coeff : BitVec W := BitVec.ofInt W ((2 * v ^ 2 : ℕ) : ℤ)
    let term1 := fxMul 0 coeff avg
    let term2 := fxShl B (fxEdgeCount v G)
    let lhs := term1 + term2
    let rhs : BitVec W := BitVec.ofInt W (((2 * k - 1 : ℤ) * (v ^ 2 : ℕ)) * (2 ^ B : ℕ))
    !(fxSlt lhs rhs)

theorem tardosPExp_eq (v : ℕ) : tardosPExp v = Nat.clog 2 (2000 * v ^ 5) := rfl
theorem tardosQExp_eq (v : ℕ) : tardosQExp v = Nat.clog 2 (64 * v ^ 2) := rfl
theorem tardosTExp_eq (v : ℕ) : tardosTExp v = Nat.clog 2 (4096 * v ^ 8) := rfl
theorem tardosNewtonSteps_eq (v : ℕ) : tardosNewtonSteps v = 16 + 6 * Nat.clog 2 v := rfl
theorem tardosFracBits_eq (v : ℕ) :
    tardosFracBits v = (Nat.clog 2 (64 * v) + 1) * tardosPExp v + 16 * Nat.clog 2 v + 64 := rfl
theorem tardosWidth_eq (v : ℕ) :
    tardosWidth v = tardosFracBits v + 12 * Nat.clog 2 v + 64 := rfl
theorem fxInt_eq (W B : ℕ) (z : ℤ) : fxInt W B z = BitVec.ofInt W (z * (2 ^ B : ℕ)) := rfl
theorem fxMatMul_apply {W v : ℕ} (B : ℕ) (A C : Fin v → Fin v → BitVec W) (i j : Fin v) :
    fxMatMul B A C i j = fxSumList ((List.finRange v).map fun k => fxMul B (A i k) (C k j)) := rfl
theorem fxTrace_eq {W v : ℕ} (A : Fin v → Fin v → BitVec W) :
    fxTrace A = fxSumList ((List.finRange v).map fun i => A i i) := rfl
theorem fxShiftIdx_eq {W : ℕ} (j : ℕ) (a : BitVec W) :
    fxShiftIdx j a = if j < 3 then fxShr (3 - j) a else fxShl (j - 3) a := rfl
theorem fxMatShiftIdx_apply {W v : ℕ} (j : ℕ) (A : Fin v → Fin v → BitVec W) (i₁ i₂ : Fin v) :
    fxMatShiftIdx j A i₁ i₂ = fxShiftIdx j (A i₁ i₂) := rfl
theorem fxThresh15_8_eq (W B : ℕ) :
    fxThresh15_8 W B = BitVec.ofInt W (15 * (2 ^ (B - 3) : ℕ)) := rfl
theorem fxRenormLoop_zero {W v : ℕ} (B : ℕ) (A : Fin v → Fin v → BitVec W) :
    fxRenormLoop B A 0 = fxMatShiftIdx 0 A := rfl
theorem fxRenormLoop_succ {W v : ℕ} (B : ℕ) (A : Fin v → Fin v → BitVec W) (j : ℕ)
    (i₁ i₂ : Fin v) :
    fxRenormLoop B A (j + 1) i₁ i₂ =
      if fxSlt (fxShiftIdx (j + 1) (fxTrace A)) (fxThresh15_8 W B)
      then fxMatShiftIdx (j + 1) A i₁ i₂
      else fxRenormLoop B A j i₁ i₂ := rfl
theorem fxNewtonInv_zero {W : ℕ} (B : ℕ) (u : BitVec W) :
    fxNewtonInv B u 0 = BitVec.ofInt W (3 * (2 ^ (B - 1) : ℕ)) := rfl
theorem fxNewtonInv_succ {W : ℕ} (B : ℕ) (u : BitVec W) (K : ℕ) :
    fxNewtonInv B u (K + 1) = fxNewtonStep B u (fxNewtonInv B u K) := rfl
theorem fxSquaringLoop_zero {W v : ℕ} (B L : ℕ) (B0 : Fin v → Fin v → BitVec W) :
    fxSquaringLoop B L B0 0 = B0 := rfl
theorem fxSquaringLoop_succ {W v : ℕ} (B L : ℕ) (B0 : Fin v → Fin v → BitVec W) (r : ℕ) :
    fxSquaringLoop B L B0 (r + 1) =
      fxRenormLoop B (fxMatMul B (fxSquaringLoop B L B0 r) (fxSquaringLoop B L B0 r)) (L + 3) := rfl
theorem fxFrobInner_eq {W v : ℕ} (B : ℕ) (A C : Fin v → Fin v → BitVec W) :
    fxFrobInner B A C = fxSumList ((List.finRange v).map fun i =>
      fxSumList ((List.finRange v).map fun j => fxMul B (A i j) (C i j))) := rfl
theorem fxProjBox_apply (v : ℕ) (G : BitString (edgeCount v))
    (X : Fin v → Fin v → BitVec (tardosWidth v)) (i j : Fin v) :
    fxProjBox v G X i j =
      if h : i = j then fxInt (tardosWidth v) (tardosFracBits v) 1
      else if G (edgeEquiv v ⟨s(i, j), by simp [h]⟩) then
        fxInt (tardosWidth v) (tardosFracBits v) 1
      else
        fxClamp (fxInt (tardosWidth v) (tardosFracBits v) (-(v : ℤ)))
          (fxInt (tardosWidth v) (tardosFracBits v) (v : ℤ)) (X i j) := rfl
theorem fxInitMat_apply (v : ℕ) (i j : Fin v) :
    fxInitMat v i j = fxInt (tardosWidth v) (tardosFracBits v) 1 := rfl
theorem fxPgdState_zero (v : ℕ) (G : BitString (edgeCount v)) :
    fxPgdState v G 0 = (fxInitMat v, 0) := rfl
theorem fxPgdState_succ (v : ℕ) (G : BitString (edgeCount v)) (t : ℕ) :
    fxPgdState v G (t + 1) =
      (fxProjBox v G (fun i j => (fxPgdState v G t).1 i j -
          fxSubgradStep v (fxPgdState v G t).1 i j),
        (fxPgdState v G t).2 +
          fxFrobInner (tardosFracBits v) (fxSubgradQuant v (fxPgdState v G t).1)
            (fxPgdState v G t).1) := rfl
theorem fxPgdAvg_eq (v : ℕ) (G : BitString (edgeCount v)) :
    fxPgdAvg v G = fxShr (tardosTExp v) (fxPgdState v G (2 ^ tardosTExp v)).2 := rfl
theorem fxEdgeCount_eq (v : ℕ) (G : BitString (edgeCount v)) :
    fxEdgeCount v G = fxSumList ((List.finRange (edgeCount v)).map fun e =>
      (BitVec.ofBool (G e)).setWidth (tardosWidth v)) := rfl
theorem tardosFunc_eq (v k : ℕ) (G : BitString (edgeCount v)) :
    tardosFunc v k G =
      !(fxSlt
        (fxMul 0 (BitVec.ofInt (tardosWidth v) ((2 * v ^ 2 : ℕ) : ℤ)) (fxPgdAvg v G) +
          fxShl (tardosFracBits v) (fxEdgeCount v G))
        (BitVec.ofInt (tardosWidth v)
          (((2 * k - 1 : ℤ) * (v ^ 2 : ℕ)) * (2 ^ tardosFracBits v : ℕ)))) := rfl

/-! ### Polynomial Gate-Count Synthesis Bounds -/

section SynthesisBounds

private theorem synthesis_mat_entries {n W v c : ℕ} {s : Set (BooleanFunction n)}
    {M : BitString n → Fin v → Fin v → BitVec W}
    (h : ∀ i j : Fin v, Synthesis interpretation s (wordWires fun x => M x i j) c) :
    Synthesis interpretation s (matWires M) (v * v * c) := by
  have h1 := Synthesis.iUnion (I := interpretation) (s := s)
    (fun i : Fin v => ⋃ j : Fin v, wordWires fun x => M x i j)
    (fun _ => v * c)
    (fun i => by
      have hi := Synthesis.iUnion (I := interpretation) (s := s)
        (fun j : Fin v => wordWires fun x => M x i j) (fun _ => c) (h i)
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hi)
  simpa only [matWires, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← Nat.mul_assoc] using h1

private theorem synthesis_fxMatMul {n W v : ℕ} (hW : 1 ≤ W) (B : ℕ)
    {s : Set (BooleanFunction n)}
    {A C : BitString n → Fin v → Fin v → BitVec W}
    (hA : matWires A ⊆ s) (hC : matWires C ⊆ s) (hz : (fun _ => false) ∈ s) :
    Synthesis interpretation s (matWires fun x => fxMatMul B (A x) (C x))
      (v * v * (v * (Karatsuba.gates W + 63 * W + 8))) := by
  refine synthesis_mat_entries fun i j => ?_
  have hprods : Synthesis interpretation s
      (⋃ k : Fin v, wordWires fun x => fxMul B (A x i k) (C x k j))
      (v * (Karatsuba.gates W + 51 * W + 7)) := by
    have h := Synthesis.iUnion (I := interpretation) (s := s)
      (fun k : Fin v => wordWires fun x => fxMul B (A x i k) (C x k j))
      (fun _ => Karatsuba.gates W + 51 * W + 7)
      (fun k => synthesis_fxMul hW B (wordWires_entry_subset_matWires hA i k)
        (wordWires_entry_subset_matWires hC k j) hz)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using h
  have hsum := synthesis_fxSumList (s := s ∪ ⋃ k : Fin v,
      wordWires fun x => fxMul B (A x i k) (C x k j))
    (List.finRange v) (fun k x => fxMul B (A x i k) (C x k j))
    (fun k _ => (Set.subset_iUnion
      (fun k : Fin v => wordWires fun x => fxMul B (A x i k) (C x k j)) k).trans
      Set.subset_union_right)
    (Or.inl hz)
  refine (hprods.trans hsum).mono Set.Subset.rfl Set.Subset.rfl ?_
  rw [List.length_finRange]
  nlinarith

private theorem synthesis_fxTrace {n W v : ℕ} {s : Set (BooleanFunction n)}
    {A : BitString n → Fin v → Fin v → BitVec W}
    (hA : matWires A ⊆ s) (hz : (fun _ => false) ∈ s) :
    Synthesis interpretation s (wordWires fun x => fxTrace (A x)) (v * (12 * W + 1)) := by
  have h := synthesis_fxSumList (s := s) (List.finRange v) (fun i x => A x i i)
    (fun i _ => wordWires_entry_subset_matWires hA i i) hz
  simpa only [fxTrace, List.length_finRange] using h

private theorem synthesis_fxShiftIdx {n W : ℕ} (hW : 1 ≤ W) (j : ℕ)
    {s : Set (BooleanFunction n)} {a : BitString n → BitVec W}
    (ha : wordWires a ⊆ s) (hz : (fun _ => false) ∈ s) :
    Synthesis interpretation s (wordWires fun x => fxShiftIdx j (a x)) (51 * W + 2) := by
  dsimp only [fxShiftIdx]
  split_ifs
  · exact synthesis_fxShr hW (3 - j) ha hz
  · exact (Synthesis.of_subset (wordWires_fxShl_subset (j - 3) ha hz)).mono
      Set.Subset.rfl Set.Subset.rfl (Nat.zero_le _)

private theorem synthesis_fxMatShiftIdx {n W v : ℕ} (hW : 1 ≤ W) (j : ℕ)
    {s : Set (BooleanFunction n)} {A : BitString n → Fin v → Fin v → BitVec W}
    (hA : matWires A ⊆ s) (hz : (fun _ => false) ∈ s) :
    Synthesis interpretation s (matWires fun x => fxMatShiftIdx j (A x))
      (v * v * (51 * W + 2)) :=
  synthesis_mat_entries fun i j' =>
    synthesis_fxShiftIdx hW j (wordWires_entry_subset_matWires hA i j') hz

private theorem synthesis_fxRenormLoop {n W v : ℕ} (hW : 1 ≤ W) (B : ℕ)
    {s : Set (BooleanFunction n)} {A : BitString n → Fin v → Fin v → BitVec W}
    (hA : matWires A ⊆ s) (hz : (fun _ => false) ∈ s) (steps : ℕ) :
    Synthesis interpretation s (matWires fun x => fxRenormLoop B (A x) steps)
      (v * (12 * W + 1) + W + (steps + 1) * (v * v * (55 * W + 2) + 56 * W + 6)) := by
  let b0 := Synthesis.Builder.start interpretation s
  let b1 := b0.add (synthesis_fxTrace hA hz)
  let b2 := b1.add (Synthesis.word_const (s := b1.wires) (fxThresh15_8 W B))
  have hA2 : matWires A ⊆ b2.wires := hA.trans (Set.subset_union_left.trans Set.subset_union_left)
  have hz2 : (fun _ => false) ∈ b2.wires := Or.inl (Or.inl hz)
  have htr2 : wordWires (fun x => fxTrace (A x)) ⊆ b2.wires :=
    Set.subset_union_right.trans Set.subset_union_left
  have hth2 : wordWires (fun _ : BitString n => fxThresh15_8 W B) ⊆ b2.wires :=
    Set.subset_union_right
  have hloop : ∀ k : ℕ,
      Synthesis interpretation b2.wires (matWires fun x => fxRenormLoop B (A x) k)
        ((k + 1) * (v * v * (55 * W + 2) + 56 * W + 6)) := by
    intro k
    induction k with
    | zero =>
      exact (synthesis_fxMatShiftIdx hW 0 hA2 hz2).mono Set.Subset.rfl Set.Subset.rfl
        (by nlinarith)
    | succ k ih =>
      let c0 := Synthesis.Builder.start interpretation b2.wires
      let c1 := c0.add ih
      let c2 := c1.add (synthesis_fxMatShiftIdx hW (k + 1)
        (hA2.trans Set.subset_union_left) (Or.inl hz2))
      let c3 := c2.add (synthesis_fxShiftIdx hW (k + 1)
        (htr2.trans (Set.subset_union_left.trans Set.subset_union_left)) (Or.inl (Or.inl hz2)))
      let c4 := c3.add (synthesis_fxSlt hW Set.subset_union_right
        (hth2.trans (Set.subset_union_left.trans
          (Set.subset_union_left.trans Set.subset_union_left))))
      have hprev4 : matWires (fun x => fxRenormLoop B (A x) k) ⊆ c4.wires :=
        Set.subset_union_right.trans (Set.subset_union_left.trans
          (Set.subset_union_left.trans Set.subset_union_left))
      have hcand4 : matWires (fun x => fxMatShiftIdx (k + 1) (A x)) ⊆ c4.wires :=
        Set.subset_union_right.trans (Set.subset_union_left.trans Set.subset_union_left)
      let c5 := c4.add (synthesis_mat_entries fun i j' =>
        synthesis_word_mux
          (fun x => fxSlt (fxShiftIdx (k + 1) (fxTrace (A x))) (fxThresh15_8 W B))
          (fun x => fxMatShiftIdx (k + 1) (A x) i j')
          (fun x => fxRenormLoop B (A x) k i j')
          (Or.inr rfl)
          (wordWires_entry_subset_matWires hcand4 i j')
          (wordWires_entry_subset_matWires hprev4 i j'))
      refine c5.finish Set.subset_union_right ?_
      dsimp only [c5, c4, c3, c2, c1, c0, Synthesis.Builder.add, Synthesis.Builder.start]
      nlinarith
  let b3 := b2.add (hloop steps)
  refine b3.finish Set.subset_union_right ?_
  dsimp only [b3, b2, b1, b0, Synthesis.Builder.add, Synthesis.Builder.start]
  omega

private theorem synthesis_fxNewtonInv {n W : ℕ} (hW : 1 ≤ W) (B : ℕ)
    {s : Set (BooleanFunction n)} {u : BitString n → BitVec W}
    (hu : wordWires u ⊆ s) (hz : (fun _ => false) ∈ s) (K : ℕ) :
    Synthesis interpretation s (wordWires fun x => fxNewtonInv B (u x) K)
      (2 * W + K * (2 * Karatsuba.gates W + 115 * W + 15)) := by
  let b0 := Synthesis.Builder.start interpretation s
  let b1 := b0.add (Synthesis.word_const (s := b0.wires) (fxInt W B 2))
  let b2 := b1.add (Synthesis.word_const (s := b1.wires) (BitVec.ofInt W (3 * (2 ^ (B - 1) : ℕ))))
  have hu2 : wordWires u ⊆ b2.wires := hu.trans (Set.subset_union_left.trans Set.subset_union_left)
  have hz2 : (fun _ => false) ∈ b2.wires := Or.inl (Or.inl hz)
  have htwo : wordWires (fun _ : BitString n => fxInt W B 2) ⊆ b2.wires :=
    Set.subset_union_right.trans Set.subset_union_left
  have hloop : ∀ k : ℕ,
      Synthesis interpretation b2.wires (wordWires fun x => fxNewtonInv B (u x) k)
        (k * (2 * Karatsuba.gates W + 115 * W + 15)) := by
    intro k
    induction k with
    | zero =>
      simpa only [fxNewtonInv, Nat.zero_mul] using
        (Synthesis.of_subset (I := interpretation) (s := b2.wires) Set.subset_union_right)
    | succ k ih =>
      let c0 := Synthesis.Builder.start interpretation b2.wires
      let c1 := c0.add ih
      let c2 := c1.add (synthesis_fxMul hW B (hu2.trans Set.subset_union_left)
        Set.subset_union_right (Or.inl hz2))
      let c3 := c2.add (Synthesis.word_sub (fun _ => fxInt W B 2)
        (fun x => fxMul B (u x) (fxNewtonInv B (u x) k))
        (fun i => Or.inl (Or.inl (htwo ⟨i, rfl⟩)))
        (fun i => Or.inr ⟨i, rfl⟩))
      let c4 := c3.add (synthesis_fxMul hW B
        (Set.subset_union_right.trans (Set.subset_union_left.trans Set.subset_union_left))
        Set.subset_union_right (Or.inl (Or.inl (Or.inl hz2))))
      refine c4.finish Set.subset_union_right ?_
      dsimp only [c4, c3, c2, c1, c0, Synthesis.Builder.add, Synthesis.Builder.start]
      nlinarith
  let b3 := b2.add (hloop K)
  refine b3.finish Set.subset_union_right ?_
  dsimp only [b3, b2, b1, b0, Synthesis.Builder.add, Synthesis.Builder.start]
  omega

private theorem synthesis_fxSquaringLoop {n W v : ℕ} (hW : 1 ≤ W) (B L : ℕ)
    {s : Set (BooleanFunction n)} {B0 : BitString n → Fin v → Fin v → BitVec W}
    (hB0 : matWires B0 ⊆ s) (hz : (fun _ => false) ∈ s) (R : ℕ) :
    Synthesis interpretation s (matWires fun x => fxSquaringLoop B L (B0 x) R)
      (R * (v * v * (v * (Karatsuba.gates W + 63 * W + 8)) +
        v * (12 * W + 1) + W + (L + 4) * (v * v * (55 * W + 2) + 56 * W + 6))) := by
  induction R with
  | zero =>
    simpa only [fxSquaringLoop, Nat.zero_mul] using
      (Synthesis.of_subset (I := interpretation) hB0)
  | succ r ih =>
    let c0 := Synthesis.Builder.start interpretation s
    let c1 := c0.add ih
    let c2 := c1.add (synthesis_fxMatMul hW B Set.subset_union_right Set.subset_union_right
      (Or.inl hz))
    let c3 := c2.add (synthesis_fxRenormLoop hW B Set.subset_union_right (Or.inl (Or.inl hz))
      (L + 3))
    refine c3.finish Set.subset_union_right ?_
    dsimp only [c3, c2, c1, c0, Synthesis.Builder.add, Synthesis.Builder.start]
    nlinarith

/-- Cost per call to `fxSubgradStep v` and `fxSubgradQuant v`. -/
@[expose] def subgradStepCost (v : ℕ) : ℕ :=
  let W := tardosWidth v
  let L := tardosRenormMax v
  let R := tardosPExp v
  let K := tardosNewtonSteps v
  W + v * v * (63 * W + 3) +
    R * (v * v * (v * (Karatsuba.gates W + 63 * W + 8)) +
      v * (12 * W + 1) + W + (L + 4) * (v * v * (55 * W + 2) + 56 * W + 6)) +
    v * (12 * W + 1) + (51 * W + 2) +
    (2 * W + K * (2 * Karatsuba.gates W + 115 * W + 15)) +
    (51 * W + 2) +
    v * v * (Karatsuba.gates W + 51 * W + 7) +
    v * v * (51 * W + 2)

private theorem synthesis_fxSubgradStep {n v : ℕ} {s : Set (BooleanFunction n)}
    {M : BitString n → Fin v → Fin v → BitVec (tardosWidth v)}
    (hM : matWires M ⊆ s) (hz : (fun _ => false) ∈ s) :
    Synthesis interpretation s
      (matWires fun x => fxSubgradStep v (M x)) (subgradStepCost v) := by
  let W := tardosWidth v
  let B := tardosFracBits v
  let s0 := Nat.log 2 (v * (v ^ 2 + 2))
  let shiftC : BitVec W := fxInt W B ((v ^ 2 + 1 : ℕ) : ℤ)
  have hW : 1 ≤ W := one_le_tardosWidth v
  let b0 := Synthesis.Builder.start interpretation s
  let b1 := b0.add (Synthesis.word_const (s := b0.wires) shiftC)
  let B0 : BitString n → Fin v → Fin v → BitVec W := fun x i j =>
    fxShr s0 (if i = j then M x i j + shiftC else M x i j)
  let b2 := b1.add (synthesis_mat_entries (c := 63 * W + 3) (M := B0) fun i j => by
    dsimp only [B0]
    split_ifs
    · have hadd := Synthesis.word_add (s := b1.wires)
        (fun x => M x i j) (fun _ => shiftC)
        (fun bit => Or.inl (wordWires_entry_subset_matWires hM i j ⟨bit, rfl⟩))
        (fun bit => Or.inr ⟨bit, rfl⟩)
      have hsh := synthesis_fxShr hW s0 (s := b1.wires ∪ wordWires fun x => M x i j + shiftC)
        Set.subset_union_right (Or.inl (Or.inl hz))
      exact (hadd.trans hsh).mono Set.Subset.rfl Set.Subset.rfl (by omega)
    · exact (synthesis_fxShr hW s0
        (wordWires_entry_subset_matWires (hM.trans Set.subset_union_left) i j)
        (Or.inl hz)).mono Set.Subset.rfl Set.Subset.rfl (by omega))
  let b3 := b2.add (synthesis_fxSquaringLoop hW B (tardosRenormMax v)
    Set.subset_union_right (Or.inl (Or.inl hz)) (tardosPExp v))
  let b4 := b3.add (synthesis_fxTrace Set.subset_union_right (Or.inl (Or.inl (Or.inl hz))))
  let b5 := b4.add (synthesis_fxShr hW 1 Set.subset_union_right
    (Or.inl (Or.inl (Or.inl (Or.inl hz)))))
  let b6 := b5.add (synthesis_fxNewtonInv hW B Set.subset_union_right
    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hz))))) (tardosNewtonSteps v))
  let b7 := b6.add (synthesis_fxShr hW 1 Set.subset_union_right
    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hz)))))))
  have hz7 : (fun _ => false) ∈ b7.wires :=
    Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hz))))))
  have hBR7 : matWires (fun x => fxSquaringLoop B (tardosRenormMax v) (B0 x) (tardosPExp v)) ⊆
      b7.wires :=
    Set.subset_union_right.trans (Set.subset_union_left.trans (Set.subset_union_left.trans
      (Set.subset_union_left.trans Set.subset_union_left)))
  let b8 := b7.add (synthesis_mat_entries (M := fun x => fxSubgradRaw v (M x)) fun i j =>
    synthesis_fxMul hW B Set.subset_union_right (wordWires_entry_subset_matWires hBR7 i j) hz7)
  let b9 := b8.add (synthesis_mat_entries (M := fun x => fxSubgradStep v (M x)) fun i j =>
    synthesis_fxShr hW (tardosQExp v)
      (wordWires_entry_subset_matWires Set.subset_union_right i j) (Or.inl hz7))
  refine b9.finish Set.subset_union_right ?_
  dsimp only [b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, Synthesis.Builder.add,
    Synthesis.Builder.start, subgradStepCost, W]
  omega

private theorem synthesis_fxFrobInner {n W v : ℕ} (hW : 1 ≤ W) (B : ℕ)
    {s : Set (BooleanFunction n)}
    {A C : BitString n → Fin v → Fin v → BitVec W}
    (hA : matWires A ⊆ s) (hC : matWires C ⊆ s) (hz : (fun _ => false) ∈ s) :
    Synthesis interpretation s (wordWires fun x => fxFrobInner B (A x) (C x))
      (v * v * (Karatsuba.gates W + 63 * W + 8) + v * (12 * W + 1)) := by
  let rowSum (i : Fin v) (x : BitString n) : BitVec W :=
    fxSumList ((List.finRange v).map fun j => fxMul B (A x i j) (C x i j))
  let b0 := Synthesis.Builder.start interpretation s
  let b1 := b0.add (by
    have h := Synthesis.iUnion (I := interpretation) (s := b0.wires)
      (fun i : Fin v => wordWires (rowSum i))
      (fun _ => v * (Karatsuba.gates W + 63 * W + 8))
      (fun i => by
        have hprods : Synthesis interpretation b0.wires
            (⋃ j : Fin v, wordWires fun x => fxMul B (A x i j) (C x i j))
            (v * (Karatsuba.gates W + 51 * W + 7)) := by
          have hp := Synthesis.iUnion (I := interpretation) (s := b0.wires)
            (fun j : Fin v => wordWires fun x => fxMul B (A x i j) (C x i j))
            (fun _ => Karatsuba.gates W + 51 * W + 7)
            (fun j => synthesis_fxMul hW B (wordWires_entry_subset_matWires hA i j)
              (wordWires_entry_subset_matWires hC i j) hz)
          simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hp
        have hsum := synthesis_fxSumList
          (s := b0.wires ∪ ⋃ j : Fin v, wordWires fun x => fxMul B (A x i j) (C x i j))
          (List.finRange v) (fun j x => fxMul B (A x i j) (C x i j))
          (fun j _ => (Set.subset_iUnion
            (fun j : Fin v => wordWires fun x => fxMul B (A x i j) (C x i j)) j).trans
            Set.subset_union_right)
          (Or.inl hz)
        refine (hprods.trans hsum).mono Set.Subset.rfl Set.Subset.rfl ?_
        rw [List.length_finRange]; nlinarith)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      ← Nat.mul_assoc] using h)
  let b2 := b1.add (by
    have hs := synthesis_fxSumList (s := b1.wires) (List.finRange v) rowSum
      (fun i _ => (Set.subset_iUnion (fun i : Fin v => wordWires (rowSum i)) i).trans
        Set.subset_union_right)
      (Or.inl hz)
    simpa only [List.length_finRange] using hs)
  refine b2.finish Set.subset_union_right ?_
  dsimp only [b2, b1, b0, Synthesis.Builder.add, Synthesis.Builder.start]
  omega

private theorem synthesis_fxProjBox {v : ℕ} {s : Set (BooleanFunction (edgeCount v))}
    {X : BitString (edgeCount v) → Fin v → Fin v → BitVec (tardosWidth v)}
    (hin : inputs (edgeCount v) ⊆ s) (hX : matWires X ⊆ s) :
    Synthesis interpretation s (matWires fun G => fxProjBox v G (X G))
      (3 * tardosWidth v + v * v * (22 * tardosWidth v + 8)) := by
  let W := tardosWidth v
  let B := tardosFracBits v
  have hW : 1 ≤ W := one_le_tardosWidth v
  let b0 := Synthesis.Builder.start interpretation s
  let b1 := b0.add (Synthesis.word_const (s := b0.wires) (fxInt W B 1))
  let b2 := b1.add (Synthesis.word_const (s := b1.wires) (fxInt W B (-(v : ℤ))))
  let b3 := b2.add (Synthesis.word_const (s := b2.wires) (fxInt W B (v : ℤ)))
  have h1 : wordWires (fun _ : BitString (edgeCount v) => fxInt W B 1) ⊆ b3.wires :=
    Set.subset_union_right.trans (Set.subset_union_left.trans Set.subset_union_left)
  have hlo : wordWires (fun _ : BitString (edgeCount v) => fxInt W B (-(v : ℤ))) ⊆ b3.wires :=
    Set.subset_union_right.trans Set.subset_union_left
  have hhi : wordWires (fun _ : BitString (edgeCount v) => fxInt W B (v : ℤ)) ⊆ b3.wires :=
    Set.subset_union_right
  have hin3 : inputs (edgeCount v) ⊆ b3.wires :=
    hin.trans (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left))
  have hX3 : matWires X ⊆ b3.wires :=
    hX.trans (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left))
  let b4 := b3.add (synthesis_mat_entries (c := 22 * W + 8)
    (M := fun G => fxProjBox v G (X G)) fun i j => by
    dsimp only [fxProjBox]
    split_ifs with hij
    · exact (Synthesis.of_subset h1).mono Set.Subset.rfl Set.Subset.rfl (Nat.zero_le _)
    · let e := edgeEquiv v ⟨s(i, j), by simp [hij]⟩
      have hc := synthesis_fxClamp hW hlo hhi (wordWires_entry_subset_matWires hX3 i j)
      have hm := synthesis_word_mux
        (s := b3.wires ∪ wordWires fun G =>
          fxClamp (fxInt W B (-(v : ℤ))) (fxInt W B (v : ℤ)) (X G i j))
        (fun G => G e)
        (fun _ => fxInt W B 1)
        (fun G => fxClamp (fxInt W B (-(v : ℤ))) (fxInt W B (v : ℤ)) (X G i j))
        (Or.inl (hin3 ⟨e, rfl⟩))
        (h1.trans Set.subset_union_left)
        Set.subset_union_right
      exact (hc.trans hm).mono Set.Subset.rfl Set.Subset.rfl (by omega))
  refine b4.finish Set.subset_union_right ?_
  dsimp only [b4, b3, b2, b1, b0, Synthesis.Builder.add, Synthesis.Builder.start, W]
  omega

/-- Cost of a single PGD step. -/
@[expose] def pgdStepCost (v : ℕ) : ℕ :=
  let W := tardosWidth v
  subgradStepCost v +
    (v * v * (Karatsuba.gates W + 63 * W + 8) + v * (12 * W + 1)) +
    v * v * (13 * W + 1) +
    (3 * W + v * v * (22 * W + 8)) +
    (12 * W + 1)

private theorem synthesis_pgd_one_step {v : ℕ} {s : Set (BooleanFunction (edgeCount v))}
    {M : BitString (edgeCount v) → Fin v → Fin v → BitVec (tardosWidth v)}
    {acc : BitString (edgeCount v) → BitVec (tardosWidth v)}
    (hin : inputs (edgeCount v) ⊆ s) (hz : (fun _ => false) ∈ s)
    (hM : matWires M ⊆ s) (hAcc : wordWires acc ⊆ s) :
    Synthesis interpretation s
      (matWires (fun G => fxProjBox v G (fun i j => M G i j - fxSubgradStep v (M G) i j)) ∪
        wordWires (fun G => acc G +
          fxFrobInner (tardosFracBits v) (fxSubgradQuant v (M G)) (M G)))
      (pgdStepCost v) := by
  let W := tardosWidth v
  let B := tardosFracBits v
  have hW : 1 ≤ W := one_le_tardosWidth v
  let c0 := Synthesis.Builder.start interpretation s
  let c1 := c0.add (synthesis_fxSubgradStep hM hz)
  have hGq : matWires (fun G => fxSubgradQuant v (M G)) ⊆ c1.wires := by
    refine Set.iUnion_subset fun i => Set.iUnion_subset fun j => ?_
    exact wordWires_fxShl_subset (tardosQExp v)
      (wordWires_entry_subset_matWires Set.subset_union_right i j) (Or.inl hz)
  let c2 := c1.add (synthesis_fxFrobInner hW B hGq (hM.trans Set.subset_union_left) (Or.inl hz))
  let c3 := c2.add (synthesis_mat_entries
    (M := fun G i j => M G i j - fxSubgradStep v (M G) i j) fun i j =>
    Synthesis.word_sub (fun G => M G i j) (fun G => fxSubgradStep v (M G) i j)
      (fun bit => Or.inl (Or.inl (wordWires_entry_subset_matWires hM i j ⟨bit, rfl⟩)))
      (fun bit => Or.inl (Or.inr (wordWires_entry_subset_matWires Set.Subset.rfl i j
        ⟨bit, rfl⟩))))
  let c4 := c3.add (synthesis_fxProjBox
    (hin.trans (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)))
    Set.subset_union_right)
  let c5 := c4.add (Synthesis.word_add acc
    (fun G => fxFrobInner B (fxSubgradQuant v (M G)) (M G))
    (fun bit => Or.inl (Or.inl (Or.inl (Or.inl (hAcc ⟨bit, rfl⟩)))))
    (fun bit => Or.inl (Or.inl (Or.inr ⟨bit, rfl⟩))))
  refine c5.finish (Set.union_subset (Set.subset_union_right.trans Set.subset_union_left)
    Set.subset_union_right) ?_
  dsimp only [c5, c4, c3, c2, c1, c0, Synthesis.Builder.add, Synthesis.Builder.start,
    pgdStepCost, W]
  omega

private theorem synthesis_fxPgdState (v t : ℕ) :
    Synthesis interpretation (inputs (edgeCount v))
      (matWires (fun G => (fxPgdState v G t).1) ∪
        wordWires (fun G => (fxPgdState v G t).2))
      (1 + tardosWidth v + t * pgdStepCost v) := by
  let W := tardosWidth v
  let B := tardosFracBits v
  let b0 := Synthesis.Builder.start interpretation (inputs (edgeCount v))
  let b1 := b0.add (Synthesis.const false)
  let b2 := b1.add (Synthesis.word_const (s := b1.wires) (fxInt W B 1))
  have hin2 : inputs (edgeCount v) ⊆ b2.wires :=
    Set.subset_union_left.trans Set.subset_union_left
  have hz2 : (fun _ : BitString (edgeCount v) => false) ∈ b2.wires := Or.inl (Or.inr rfl)
  have hloop : ∀ k : ℕ,
      Synthesis interpretation b2.wires
        (matWires (fun G => (fxPgdState v G k).1) ∪
          wordWires (fun G => (fxPgdState v G k).2))
        (k * pgdStepCost v) := by
    intro k
    induction k with
    | zero =>
      have h0 : matWires (fun G => (fxPgdState v G 0).1) ∪
          wordWires (fun G => (fxPgdState v G 0).2) ⊆ b2.wires := by
        refine Set.union_subset ?_ (wordWires_zero_subset hz2)
        refine Set.iUnion_subset fun _ => Set.iUnion_subset fun _ => Set.subset_union_right
      simpa only [Nat.zero_mul] using (Synthesis.of_subset (I := interpretation) h0)
    | succ k ih =>
      have hstep := synthesis_pgd_one_step
        (s := b2.wires ∪ (matWires (fun G => (fxPgdState v G k).1) ∪
          wordWires (fun G => (fxPgdState v G k).2)))
        (M := fun G => (fxPgdState v G k).1)
        (acc := fun G => (fxPgdState v G k).2)
        (hin2.trans Set.subset_union_left) (Or.inl hz2)
        (Set.subset_union_left.trans Set.subset_union_right)
        (Set.subset_union_right.trans Set.subset_union_right)
      exact (ih.trans hstep).mono Set.Subset.rfl Set.Subset.rfl
        (by rw [Nat.succ_mul])
  let b3 := b2.add (hloop t)
  refine b3.finish Set.subset_union_right ?_
  dsimp only [b3, b2, b1, b0, Synthesis.Builder.add, Synthesis.Builder.start, W]
  omega

/-- Total Boolean circuit gate bound for `tardosFunc v k`. -/
@[expose] def tardosCircuitCost (v : ℕ) : ℕ :=
  let W := tardosWidth v
  let T := 2 ^ tardosTExp v
  (1 + W + T * pgdStepCost v) + 1 + (51 * W + 2) + W + (Karatsuba.gates W + 51 * W + 7) +
    edgeCount v * (12 * W + 1) + (12 * W + 1) + W + (5 * W + 4) + 1

/-- `tardosFunc v k` is synthesized from the graph input bits in `tardosCircuitCost v` Boolean
gates. -/
theorem synthesis_tardosFunc (v k : ℕ) :
    Synthesis interpretation (inputs (edgeCount v)) {tardosFunc v k} (tardosCircuitCost v) := by
  let W := tardosWidth v
  let B := tardosFracBits v
  let T := 2 ^ tardosTExp v
  have hW : 1 ≤ W := one_le_tardosWidth v
  let b0 := Synthesis.Builder.start interpretation (inputs (edgeCount v))
  let b1 := b0.add (synthesis_fxPgdState v T)
  let b2 := b1.add (Synthesis.const false)
  have hz2 : (fun _ : BitString (edgeCount v) => false) ∈ b2.wires := Or.inr rfl
  have hAcc2 : wordWires (fun G => (fxPgdState v G T).2) ⊆ b2.wires :=
    (Set.subset_union_right.trans Set.subset_union_right).trans Set.subset_union_left
  let b3 := b2.add (synthesis_fxShr hW (tardosTExp v) hAcc2 hz2)
  let coeff : BitVec W := BitVec.ofInt W ((2 * v ^ 2 : ℕ) : ℤ)
  let b4 := b3.add (Synthesis.word_const (s := b3.wires) coeff)
  let b5 := b4.add (synthesis_fxMul hW 0 Set.subset_union_right
    (Set.subset_union_right.trans Set.subset_union_left) (Or.inl (Or.inl hz2)))
  have hz5 : (fun _ => false) ∈ b5.wires := Or.inl (Or.inl (Or.inl hz2))
  have hin5 : inputs (edgeCount v) ⊆ b5.wires :=
    Set.subset_union_left.trans (Set.subset_union_left.trans (Set.subset_union_left.trans
      (Set.subset_union_left.trans Set.subset_union_left)))
  let b6 := b5.add (by
    have h := synthesis_fxSumList (s := b5.wires) (List.finRange (edgeCount v))
      (fun e G => (BitVec.ofBool (G e)).setWidth W)
      (fun e _ => wordWires_setWidth_subset (wordWires_ofBool (hin5 ⟨e, rfl⟩)) hz5) hz5
    simpa only [fxEdgeCount, List.length_finRange] using h)
  have hterm2 : wordWires (fun G => fxShl B (fxEdgeCount v G)) ⊆ b6.wires :=
    wordWires_fxShl_subset B Set.subset_union_right (Or.inl hz5)
  let b7 := b6.add (Synthesis.word_add
    (fun G => fxMul 0 coeff (fxPgdAvg v G))
    (fun G => fxShl B (fxEdgeCount v G))
    (fun bit => Or.inl (Or.inr ⟨bit, rfl⟩))
    (fun bit => hterm2 ⟨bit, rfl⟩))
  let rhs : BitVec W := BitVec.ofInt W (((2 * k - 1 : ℤ) * (v ^ 2 : ℕ)) * (2 ^ B : ℕ))
  let b8 := b7.add (Synthesis.word_const (s := b7.wires) rhs)
  let b9 := b8.add (synthesis_fxSlt hW (Set.subset_union_right.trans Set.subset_union_left)
    Set.subset_union_right)
  let b10 := b9.add ((Synthesis.of_mem (s := b9.wires) (Or.inr rfl)).not)
  refine b10.finish Set.subset_union_right ?_
  dsimp only [b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, Synthesis.Builder.add,
    Synthesis.Builder.start, tardosCircuitCost, W, T]
  omega

/-! ### Explicit Polynomial Bound on `tardosCircuitCost v` -/

private theorem clog_two_le_self (m : ℕ) : Nat.clog 2 m ≤ m :=
  Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

private theorem two_pow_clog_le_two_mul {m : ℕ} (hm : 1 ≤ m) :
    2 ^ Nat.clog 2 m ≤ 2 * m := by
  by_cases hm1 : m = 1
  · subst hm1; norm_num
  · have hlt : 2 ^ (Nat.clog 2 m - 1) < m :=
      Nat.pow_pred_clog_lt_self 2 (by omega : 1 < m)
    have hpos : 1 ≤ Nat.clog 2 m := by
      rcases Nat.eq_zero_or_pos (Nat.clog 2 m) with h0 | hpos
      · have := Nat.le_pow_clog (by norm_num : 1 < 2) m
        rw [h0, pow_zero] at this; omega
      · exact hpos
    have heq : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
      conv_lhs => rw [show Nat.clog 2 m = (Nat.clog 2 m - 1) + 1 by omega, pow_succ, mul_comm]
    omega

private theorem karatsuba_gates_le_sq {w : ℕ} (hw : 1 ≤ w) :
    Karatsuba.gates w ≤ 1676 * w ^ 2 := by
  have h1 := Karatsuba.gates_le_pow_clog w
  have h34 : 3 ^ Nat.clog 2 w ≤ 4 ^ Nat.clog 2 w := Nat.pow_le_pow_left (by norm_num) _
  have h42 : 4 ^ Nat.clog 2 w = (2 ^ Nat.clog 2 w) ^ 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
  have h2w : 2 ^ Nat.clog 2 w ≤ 2 * w := two_pow_clog_le_two_mul hw
  have hsq : (2 ^ Nat.clog 2 w) ^ 2 ≤ (2 * w) ^ 2 := Nat.pow_le_pow_left h2w 2
  calc Karatsuba.gates w ≤ 419 * 3 ^ Nat.clog 2 w := h1
    _ ≤ 419 * (2 * w) ^ 2 := Nat.mul_le_mul_left 419 (h34.trans (h42 ▸ hsq))
    _ = 1676 * w ^ 2 := by ring

private theorem tardosPExp_le (v : ℕ) : tardosPExp v ≤ 11 + 5 * v := by
  dsimp only [tardosPExp]
  refine Nat.clog_le_of_le_pow ?_
  have hv5 : v ^ 5 ≤ (2 ^ v) ^ 5 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 5
  calc 2000 * v ^ 5 ≤ 2 ^ 11 * (2 ^ v) ^ 5 := Nat.mul_le_mul (by norm_num) hv5
    _ = 2 ^ (11 + 5 * v) := by rw [← pow_mul, ← pow_add, mul_comm v 5]

private theorem tardosRenormMax_le (v : ℕ) : tardosRenormMax v ≤ 2 + v := by
  dsimp only [tardosRenormMax]
  refine Nat.clog_le_of_le_pow ?_
  calc 4 * v ≤ 2 ^ 2 * 2 ^ v := Nat.mul_le_mul (by norm_num) Nat.lt_two_pow_self.le
    _ = 2 ^ (2 + v) := by rw [← pow_add]

private theorem tardosWidth_le {v : ℕ} (hv : 1 ≤ v) : tardosWidth v ≤ 300 * v ^ 2 := by
  have hP := tardosPExp_le v
  have h64 : Nat.clog 2 (64 * v) ≤ 6 + v := by
    refine Nat.clog_le_of_le_pow ?_
    calc 64 * v ≤ 2 ^ 6 * 2 ^ v := Nat.mul_le_mul (by norm_num) Nat.lt_two_pow_self.le
      _ = 2 ^ (6 + v) := by rw [← pow_add]
  have hvlog : Nat.clog 2 v ≤ v := clog_two_le_self v
  have hv2 : v ≤ v ^ 2 := by rw [sq]; exact Nat.le_mul_self v
  have hv2_1 : 1 ≤ v ^ 2 := Nat.one_le_pow 2 v hv
  have hmul : (Nat.clog 2 (64 * v) + 1) * tardosPExp v ≤ (v + 7) * (5 * v + 11) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hexp : (v + 7) * (5 * v + 11) = 5 * v ^ 2 + 46 * v + 77 := by ring
  dsimp only [tardosWidth, tardosFracBits]
  omega

/-- Helper: `c₁ * v ^ a ≤ c₂ * v ^ b` when `1 ≤ v`, `c₁ ≤ c₂`, `a ≤ b`. -/
private theorem mul_pow_le {v c₁ c₂ a b : ℕ} (hv : 1 ≤ v) (hc : c₁ ≤ c₂) (hab : a ≤ b) :
    c₁ * v ^ a ≤ c₂ * v ^ b :=
  Nat.mul_le_mul hc (Nat.pow_le_pow_right hv hab)

/-- Explicit polynomial upper bound on `tardosCircuitCost v` (`≤ 10 ^ 20 * v ^ 17` for `v ≥ 2`). -/
theorem tardosCircuitCost_le_poly {v : ℕ} (hv : 2 ≤ v) :
    tardosCircuitCost v ≤ 10 ^ 20 * v ^ 17 := by
  have hv1 : 1 ≤ v := by omega
  have hW : tardosWidth v ≤ 300 * v ^ 2 := tardosWidth_le hv1
  have hW1 : 1 ≤ tardosWidth v := one_le_tardosWidth v
  have hK : Karatsuba.gates (tardosWidth v) ≤ 2 * 10 ^ 8 * v ^ 4 := by
    calc Karatsuba.gates (tardosWidth v)
        ≤ 1676 * (tardosWidth v) ^ 2 := karatsuba_gates_le_sq hW1
      _ ≤ 1676 * (300 * v ^ 2) ^ 2 := Nat.mul_le_mul_left 1676 (Nat.pow_le_pow_left hW 2)
      _ = 150840000 * v ^ 4 := by ring
      _ ≤ 2 * 10 ^ 8 * v ^ 4 := Nat.mul_le_mul_right _ (by norm_num)
  have hR : tardosPExp v ≤ 16 * v := by have := tardosPExp_le v; omega
  have hL : tardosRenormMax v + 4 ≤ 7 * v := by have := tardosRenormMax_le v; omega
  have hN : tardosNewtonSteps v ≤ 22 * v := by
    dsimp only [tardosNewtonSteps]; have := clog_two_le_self v; omega
  have hT : 2 ^ tardosTExp v ≤ 8192 * v ^ 8 := by
    have hpos : 1 ≤ 4096 * v ^ 8 := Nat.mul_pos (by norm_num) (Nat.one_le_pow 8 v hv1)
    have h := two_pow_clog_le_two_mul hpos
    dsimp only [tardosTExp]
    exact h.trans (le_of_eq (by ring))
  have hE : edgeCount v ≤ v ^ 2 := by
    rw [edgeCount_eq_choose, Nat.choose_two_right]
    calc v * (v - 1) / 2 ≤ v * (v - 1) := Nat.div_le_self _ _
      _ ≤ v * v := Nat.mul_le_mul_left v (Nat.sub_le v 1)
      _ = v ^ 2 := by ring
  have hK63 : Karatsuba.gates (tardosWidth v) + 63 * tardosWidth v + 8 ≤ 3 * 10 ^ 8 * v ^ 4 := by
    have h1 : 63 * tardosWidth v ≤ 18900 * v ^ 4 := by
      calc 63 * tardosWidth v ≤ 63 * (300 * v ^ 2) := Nat.mul_le_mul_left _ hW
        _ = 18900 * v ^ 2 := by ring
        _ ≤ 18900 * v ^ 4 := mul_pow_le hv1 le_rfl (by norm_num)
    have h2 : 8 ≤ 8 * v ^ 4 := by simpa using Nat.mul_le_mul_left 8 (Nat.one_le_pow 4 v hv1)
    have : 2 * 10 ^ 8 * v ^ 4 + 18900 * v ^ 4 + 8 * v ^ 4 ≤ 3 * 10 ^ 8 * v ^ 4 := by
      rw [← Nat.add_mul, ← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by norm_num)
    omega
  have hvvW : ∀ c₁ c₂ : ℕ, v * v * (c₁ * tardosWidth v + c₂) ≤
      (c₁ * 300 + c₂) * v ^ 4 := fun c₁ c₂ => by
    have h1 : c₁ * tardosWidth v + c₂ ≤ (c₁ * 300 + c₂) * v ^ 2 := by
      have ha : c₁ * tardosWidth v ≤ (c₁ * 300) * v ^ 2 := by
        calc c₁ * tardosWidth v ≤ c₁ * (300 * v ^ 2) := Nat.mul_le_mul_left _ hW
          _ = (c₁ * 300) * v ^ 2 := by ring
      have hb : c₂ ≤ c₂ * v ^ 2 := by
        simpa using Nat.mul_le_mul_left c₂ (Nat.one_le_pow 2 v hv1)
      rw [Nat.add_mul]; omega
    calc v * v * (c₁ * tardosWidth v + c₂)
        ≤ v * v * ((c₁ * 300 + c₂) * v ^ 2) := Nat.mul_le_mul_left _ h1
      _ = (c₁ * 300 + c₂) * v ^ 4 := by ring
  have hsg : subgradStepCost v ≤ 10 ^ 12 * v ^ 8 := by
    dsimp only [subgradStepCost]
    have ht1 : tardosWidth v ≤ 10 ^ 3 * v ^ 8 :=
      hW.trans (mul_pow_le hv1 (by norm_num) (by norm_num))
    have ht2 : v * v * (63 * tardosWidth v + 3) ≤ 10 ^ 5 * v ^ 8 :=
      (hvvW 63 3).trans (mul_pow_le hv1 (by norm_num) (by norm_num))
    have ht3 : tardosPExp v * (v * v * (v * (Karatsuba.gates (tardosWidth v) +
          63 * tardosWidth v + 8)) + v * (12 * tardosWidth v + 1) + tardosWidth v +
          (tardosRenormMax v + 4) * (v * v * (55 * tardosWidth v + 2) + 56 * tardosWidth v + 6)) ≤
        10 ^ 10 * v ^ 8 := by
      have ha : v * v * (v * (Karatsuba.gates (tardosWidth v) + 63 * tardosWidth v + 8)) ≤
          3 * 10 ^ 8 * v ^ 7 := by
        calc v * v * (v * (Karatsuba.gates (tardosWidth v) + 63 * tardosWidth v + 8))
            ≤ v * v * (v * (3 * 10 ^ 8 * v ^ 4)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hK63)
          _ = 3 * 10 ^ 8 * v ^ 7 := by ring
      have hb : v * (12 * tardosWidth v + 1) + tardosWidth v ≤ 10 ^ 4 * v ^ 7 := by
        have h1 : 12 * tardosWidth v + 1 ≤ 4000 * v ^ 2 := by
          have : 1 ≤ v ^ 2 := Nat.one_le_pow 2 v hv1; omega
        have h2 : v * (12 * tardosWidth v + 1) ≤ 4000 * v ^ 3 := by
          calc v * (12 * tardosWidth v + 1) ≤ v * (4000 * v ^ 2) := Nat.mul_le_mul_left _ h1
            _ = 4000 * v ^ 3 := by ring
        have h2' : v * (12 * tardosWidth v + 1) ≤ 4000 * v ^ 7 :=
          h2.trans (mul_pow_le hv1 le_rfl (by norm_num))
        have h3' : tardosWidth v ≤ 300 * v ^ 7 :=
          hW.trans (mul_pow_le hv1 le_rfl (by norm_num))
        have : 4000 * v ^ 7 + 300 * v ^ 7 ≤ 10 ^ 4 * v ^ 7 := by
          rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by norm_num)
        omega
      have hc : (tardosRenormMax v + 4) *
            (v * v * (55 * tardosWidth v + 2) + 56 * tardosWidth v + 6) ≤
          10 ^ 6 * v ^ 7 := by
        have h1 := hvvW 55 2
        have h2 : 56 * tardosWidth v + 6 ≤ 20000 * v ^ 4 := by
          have h2a : 56 * tardosWidth v ≤ 16800 * v ^ 4 := by
            calc 56 * tardosWidth v ≤ 56 * (300 * v ^ 2) := Nat.mul_le_mul_left _ hW
              _ = 16800 * v ^ 2 := by ring
              _ ≤ 16800 * v ^ 4 := mul_pow_le hv1 le_rfl (by norm_num)
          have h2b : 6 ≤ 6 * v ^ 4 := by simpa using Nat.mul_le_mul_left 6 (Nat.one_le_pow 4 v hv1)
          have : 16800 * v ^ 4 + 6 * v ^ 4 ≤ 20000 * v ^ 4 := by
            rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by norm_num)
          omega
        have hsum : v * v * (55 * tardosWidth v + 2) + 56 * tardosWidth v + 6 ≤ 40000 * v ^ 4 := by
          have : (55 * 300 + 2) * v ^ 4 + 20000 * v ^ 4 ≤ 40000 * v ^ 4 := by
            rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by norm_num)
          omega
        calc (tardosRenormMax v + 4) *
              (v * v * (55 * tardosWidth v + 2) + 56 * tardosWidth v + 6)
            ≤ (7 * v) * (40000 * v ^ 4) := Nat.mul_le_mul hL hsum
          _ = 280000 * v ^ 5 := by ring
          _ ≤ 10 ^ 6 * v ^ 7 := mul_pow_le hv1 (by norm_num) (by norm_num)
      have hall : v * v * (v * (Karatsuba.gates (tardosWidth v) + 63 * tardosWidth v + 8)) +
            v * (12 * tardosWidth v + 1) + tardosWidth v +
            (tardosRenormMax v + 4) *
              (v * v * (55 * tardosWidth v + 2) + 56 * tardosWidth v + 6) ≤
          4 * 10 ^ 8 * v ^ 7 := by
        have : 3 * 10 ^ 8 * v ^ 7 + 10 ^ 4 * v ^ 7 + 10 ^ 6 * v ^ 7 ≤ 4 * 10 ^ 8 * v ^ 7 := by
          rw [← Nat.add_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by norm_num)
        omega
      calc tardosPExp v * _ ≤ (16 * v) * (4 * 10 ^ 8 * v ^ 7) := Nat.mul_le_mul hR hall
        _ = 64 * 10 ^ 8 * v ^ 8 := by ring
        _ ≤ 10 ^ 10 * v ^ 8 := Nat.mul_le_mul_right _ (by norm_num)
    have ht4 : v * (12 * tardosWidth v + 1) + (51 * tardosWidth v + 2) +
        (2 * tardosWidth v + tardosNewtonSteps v *
          (2 * Karatsuba.gates (tardosWidth v) + 115 * tardosWidth v + 15)) +
        (51 * tardosWidth v + 2) +
        v * v * (Karatsuba.gates (tardosWidth v) + 51 * tardosWidth v + 7) +
        v * v * (51 * tardosWidth v + 2) ≤ 10 ^ 11 * v ^ 8 := by
      have ha : v * (12 * tardosWidth v + 1) ≤ 10 ^ 4 * v ^ 8 := by
        have h1 : 12 * tardosWidth v + 1 ≤ 4000 * v ^ 2 := by
          have : 1 ≤ v ^ 2 := Nat.one_le_pow 2 v hv1; omega
        calc v * (12 * tardosWidth v + 1) ≤ v * (4000 * v ^ 2) := Nat.mul_le_mul_left _ h1
          _ = 4000 * v ^ 3 := by ring
          _ ≤ 10 ^ 4 * v ^ 8 := mul_pow_le hv1 (by norm_num) (by norm_num)
      have hb : 51 * tardosWidth v + 2 + (2 * tardosWidth v) + (51 * tardosWidth v + 2) ≤
          10 ^ 5 * v ^ 8 := by
        have h1 : 104 * tardosWidth v + 4 ≤ 10 ^ 5 * v ^ 2 := by
          have : 1 ≤ v ^ 2 := Nat.one_le_pow 2 v hv1; omega
        exact (by omega : 51 * tardosWidth v + 2 + 2 * tardosWidth v + (51 * tardosWidth v + 2) ≤
          104 * tardosWidth v + 4).trans (h1.trans (mul_pow_le hv1 le_rfl (by norm_num)))
      have hc : tardosNewtonSteps v *
            (2 * Karatsuba.gates (tardosWidth v) + 115 * tardosWidth v + 15) ≤
          2 * 10 ^ 10 * v ^ 8 := by
        have h1 : 2 * Karatsuba.gates (tardosWidth v) + 115 * tardosWidth v + 15 ≤
            5 * 10 ^ 8 * v ^ 4 := by
          have h1a : 115 * tardosWidth v ≤ 34500 * v ^ 4 := by
            calc 115 * tardosWidth v ≤ 115 * (300 * v ^ 2) := Nat.mul_le_mul_left _ hW
              _ = 34500 * v ^ 2 := by ring
              _ ≤ 34500 * v ^ 4 := mul_pow_le hv1 le_rfl (by norm_num)
          have h1b : 15 ≤ 15 * v ^ 4 := by
            simpa using Nat.mul_le_mul_left 15 (Nat.one_le_pow 4 v hv1)
          have : 2 * (2 * 10 ^ 8 * v ^ 4) + 34500 * v ^ 4 + 15 * v ^ 4 ≤ 5 * 10 ^ 8 * v ^ 4 := by
            rw [← Nat.mul_assoc, ← Nat.add_mul, ← Nat.add_mul]
            exact Nat.mul_le_mul_right _ (by norm_num)
          omega
        calc tardosNewtonSteps v * _ ≤ (22 * v) * (5 * 10 ^ 8 * v ^ 4) := Nat.mul_le_mul hN h1
          _ = 110 * 10 ^ 8 * v ^ 5 := by ring
          _ ≤ 2 * 10 ^ 10 * v ^ 8 := mul_pow_le hv1 (by norm_num) (by norm_num)
      have hd : v * v * (Karatsuba.gates (tardosWidth v) + 51 * tardosWidth v + 7) ≤
          3 * 10 ^ 8 * v ^ 8 := by
        have hsub : Karatsuba.gates (tardosWidth v) + 51 * tardosWidth v + 7 ≤
            3 * 10 ^ 8 * v ^ 4 := by omega
        calc v * v * (Karatsuba.gates (tardosWidth v) + 51 * tardosWidth v + 7)
            ≤ v * v * (3 * 10 ^ 8 * v ^ 4) := Nat.mul_le_mul_left _ hsub
          _ = 3 * 10 ^ 8 * v ^ 6 := by ring
          _ ≤ 3 * 10 ^ 8 * v ^ 8 := mul_pow_le hv1 le_rfl (by norm_num)
      have he : v * v * (51 * tardosWidth v + 2) ≤ 10 ^ 5 * v ^ 8 :=
        (hvvW 51 2).trans (mul_pow_le hv1 (by norm_num) (by norm_num))
      have htot : (10 ^ 4 + 10 ^ 5 + 2 * 10 ^ 10 + 3 * 10 ^ 8 + 10 ^ 5) * v ^ 8 ≤
          10 ^ 11 * v ^ 8 := Nat.mul_le_mul_right _ (by norm_num)
      simp only [Nat.add_mul] at htot
      omega
    have htot : (10 ^ 3 + 10 ^ 5 + 10 ^ 10 + 10 ^ 11) * v ^ 8 ≤ 10 ^ 12 * v ^ 8 :=
      Nat.mul_le_mul_right _ (by norm_num)
    simp only [Nat.add_mul] at htot
    omega
  have hpgd : pgdStepCost v ≤ 2 * 10 ^ 12 * v ^ 8 := by
    dsimp only [pgdStepCost]
    have ha : v * v * (Karatsuba.gates (tardosWidth v) + 63 * tardosWidth v + 8) ≤
        3 * 10 ^ 8 * v ^ 8 := by
      calc v * v * (Karatsuba.gates (tardosWidth v) + 63 * tardosWidth v + 8)
          ≤ v * v * (3 * 10 ^ 8 * v ^ 4) := Nat.mul_le_mul_left _ hK63
        _ = 3 * 10 ^ 8 * v ^ 6 := by ring
        _ ≤ 3 * 10 ^ 8 * v ^ 8 := mul_pow_le hv1 le_rfl (by norm_num)
    have hb : v * (12 * tardosWidth v + 1) ≤ 10 ^ 4 * v ^ 8 := by
      have h1 : 12 * tardosWidth v + 1 ≤ 4000 * v ^ 2 := by
        have : 1 ≤ v ^ 2 := Nat.one_le_pow 2 v hv1; omega
      calc v * (12 * tardosWidth v + 1) ≤ v * (4000 * v ^ 2) := Nat.mul_le_mul_left _ h1
        _ = 4000 * v ^ 3 := by ring
        _ ≤ 10 ^ 4 * v ^ 8 := mul_pow_le hv1 (by norm_num) (by norm_num)
    have hc : v * v * (13 * tardosWidth v + 1) ≤ 10 ^ 4 * v ^ 8 :=
      (hvvW 13 1).trans (mul_pow_le hv1 (by norm_num) (by norm_num))
    have hd : v * v * (22 * tardosWidth v + 8) ≤ 10 ^ 4 * v ^ 8 :=
      (hvvW 22 8).trans (mul_pow_le hv1 (by norm_num) (by norm_num))
    have he : 3 * tardosWidth v + (12 * tardosWidth v + 1) ≤ 10 ^ 4 * v ^ 8 := by
      have h1 : 15 * tardosWidth v + 1 ≤ 10 ^ 4 * v ^ 2 := by
        have : 1 ≤ v ^ 2 := Nat.one_le_pow 2 v hv1; omega
      exact (by omega : 3 * tardosWidth v + (12 * tardosWidth v + 1) ≤ 15 * tardosWidth v + 1).trans
        (h1.trans (mul_pow_le hv1 le_rfl (by norm_num)))
    have htot : (10 ^ 12 + 3 * 10 ^ 8 + 10 ^ 4 + 10 ^ 4 + 10 ^ 4 + 10 ^ 4) * v ^ 8 ≤
        2 * 10 ^ 12 * v ^ 8 := Nat.mul_le_mul_right _ (by norm_num)
    simp only [Nat.add_mul] at htot
    omega
  have hTpgd : 2 ^ tardosTExp v * pgdStepCost v ≤ 2 * 10 ^ 16 * v ^ 17 := by
    calc 2 ^ tardosTExp v * pgdStepCost v
        ≤ (8192 * v ^ 8) * (2 * 10 ^ 12 * v ^ 8) := Nat.mul_le_mul hT hpgd
      _ = 16384 * 10 ^ 12 * v ^ 16 := by ring
      _ ≤ 2 * 10 ^ 16 * v ^ 17 := mul_pow_le hv1 (by norm_num) (by norm_num)
  have hEterm : edgeCount v * (12 * tardosWidth v + 1) ≤ 10 ^ 4 * v ^ 17 := by
    have h1 : 12 * tardosWidth v + 1 ≤ 4000 * v ^ 2 := by
      have : 1 ≤ v ^ 2 := Nat.one_le_pow 2 v hv1; omega
    calc edgeCount v * (12 * tardosWidth v + 1)
        ≤ v ^ 2 * (4000 * v ^ 2) := Nat.mul_le_mul hE h1
      _ = 4000 * v ^ 4 := by ring
      _ ≤ 10 ^ 4 * v ^ 17 := mul_pow_le hv1 (by norm_num) (by norm_num)
  have hRest : 1 + tardosWidth v + 1 + (51 * tardosWidth v + 2) + tardosWidth v +
      (Karatsuba.gates (tardosWidth v) + 51 * tardosWidth v + 7) +
      (12 * tardosWidth v + 1) + tardosWidth v + (5 * tardosWidth v + 4) + 1 ≤
      10 ^ 9 * v ^ 17 := by
    have h1 : Karatsuba.gates (tardosWidth v) ≤ 2 * 10 ^ 8 * v ^ 17 :=
      hK.trans (mul_pow_le hv1 le_rfl (by norm_num))
    have h2 : 122 * tardosWidth v + 17 ≤ 10 ^ 5 * v ^ 17 := by
      have h2a : 122 * tardosWidth v + 17 ≤ 10 ^ 5 * v ^ 2 := by
        have : 1 ≤ v ^ 2 := Nat.one_le_pow 2 v hv1; omega
      exact h2a.trans (mul_pow_le hv1 le_rfl (by norm_num))
    have htot : (2 * 10 ^ 8 + 10 ^ 5) * v ^ 17 ≤ 10 ^ 9 * v ^ 17 :=
      Nat.mul_le_mul_right _ (by norm_num)
    simp only [Nat.add_mul] at htot
    omega
  dsimp only [tardosCircuitCost]
  have htot : (2 * 10 ^ 16 + 10 ^ 4 + 10 ^ 9) * v ^ 17 ≤ 10 ^ 20 * v ^ 17 :=
    Nat.mul_le_mul_right _ (by norm_num)
  simp only [Nat.add_mul] at htot
  omega

/-- Polynomial-size Boolean circuit computing `tardosFunc v k` for every `v ≥ 2` and `k`. -/
theorem exists_boolean_circuit_tardosFunc {v : ℕ} (hv : 2 ≤ v) (k : ℕ) :
    ∃ B : Circuit Boolean.signature (edgeCount v) 1,
      B.Computes Boolean.interpretation (single (tardosFunc v k)) ∧
      B.size ≤ 10 ^ 20 * v ^ 17 := by
  obtain ⟨B, hBcomp, hBsz⟩ := (synthesis_tardosFunc v k).exists_circuit
  exact ⟨B, hBcomp, hBsz.trans (tardosCircuitCost_le_poly hv)⟩

end SynthesisBounds

end TardosFixedPointAlgorithm

end Papers.lipics_stacs_2019_41
