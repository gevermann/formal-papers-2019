module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Craig Gidney, "Approximate encoded
   permutations and piecewise quantum adders", arXiv:1905.08488,
   https://arxiv.org/abs/1905.08488. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1905_08488.ObliviousRunway
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_1905_08488.Subadditivity

/-!
# Efficient Piecewise Approximate Adders (Section 5) and Non-Vacuity Witnesses

This module formalizes the error-bound theorems of Section 5 from Craig Gidney,
*Approximate encoded permutations and piecewise quantum adders* (`arXiv:1905.08488`):

* Non-modular multi-runway piecewise addition (`nestedRunway`, `dev_nestedRunway_le`,
  `main.tex:789`): deviation at most `r / 2^m`.
* Iterated sequences of `K` non-modular piecewise additions (`iteratedRunwayAdd`,
  `dev_iteratedRunwayAdd_le`, `traceDistance_iteratedRunwayAdd_le`, `main.tex:790-791`):
  deviation at most `K * r / 2^m` and quantum trace distance at most `2 * √(K * r / 2^m)`.
* Iterated sequences of `K` modular piecewise additions using Zalka's coset representation
  plus `r` oblivious carry runways (`iteratedModularRunwayAdd`, `dev_iteratedModularRunwayAdd_le`,
  `traceDistance_iteratedModularRunwayAdd_le`, `main.tex:796-798`):
  deviation at most `K * (r + 1) / 2^m` and trace distance at most `2 * √(K * (r + 1) / 2^m)`.
* The concrete 4000-bit register example with 3 runways of length 40 at positions 1000, 2000,
  3000 over `10^6` additions (`example_4000bit_trace_distance_le`, `main.tex:793-794`), proving
  trace distance at most `0.34%` (`34 / 10000`).
* Joint-hypothesis non-vacuity witnesses (`nontrivial_intended_domain_witness`) on a
  non-degenerate modular system (`N = 5`, `m = 3`, `k = 3`, `ps = [1, 2]`) with genuine leakage,
  strictly positive single-step deviations, and a nontrivial superposition state.
-/

public section

namespace Papers.arxiv_1905_08488

open Cslib.Quantum

section NonModularRunways

/-- Exact (zero-deviation) unencoded addition by `k` on `ZMod (2^n)`, used as the base
for non-modular nested carry runways (`C_base = Unit`, `L_base = Empty`). -/
def exactAddPerm (n : ℕ) (k : ℤ) :
    ApproxEncodedPerm (ZMod (2 ^ n)) (ZMod (2 ^ n)) Unit Empty where
  unencodedPerm := Equiv.addRight (k : ZMod (2 ^ n))
  encodedPerm := Equiv.addRight (k : ZMod (2 ^ n))
  encoder := (Equiv.sumEmpty (ZMod (2 ^ n) × Unit) Empty).trans (Equiv.prodPUnit (ZMod (2 ^ n)))

@[simp]
theorem exactAddPerm_unencodedPerm (n : ℕ) (k : ℤ) :
    (exactAddPerm n k).unencodedPerm = Equiv.addRight (k : ZMod (2 ^ n)) := by rfl

@[simp]
theorem exactAddPerm_encodedPerm (n : ℕ) (k : ℤ) :
    (exactAddPerm n k).encodedPerm = Equiv.addRight (k : ZMod (2 ^ n)) := by rfl

@[simp]
theorem exactAddPerm_encoder (n : ℕ) (k : ℤ) :
    (exactAddPerm n k).encoder =
      (Equiv.sumEmpty (ZMod (2 ^ n) × Unit) Empty).trans (Equiv.prodPUnit (ZMod (2 ^ n))) := by rfl

/-- Exact unencoded addition has zero deviation. -/
@[simp]
theorem dev_exactAddPerm (n : ℕ) (k : ℤ) : (exactAddPerm n k).dev = 0 := by
  have hdev : ∀ g : ZMod (2 ^ n), (exactAddPerm n k).deviated g = ∅ := fun g ↦ by
    ext ⟨⟩
    simp only [ApproxEncodedPerm.mem_deviated_iff, ApproxEncodedPerm.mem_encodings_iff,
      exactAddPerm_unencodedPerm, exactAddPerm_encodedPerm, exactAddPerm_encoder,
      Set.mem_empty_iff_false, iff_false, not_not]
    exact ⟨(), rfl⟩
  have hle : (exactAddPerm n k).dev ≤ 0 := by
    have hcard : ∀ g : ZMod (2 ^ n), ((exactAddPerm n k).deviated g).ncard ≤ 0 := fun g ↦ by
      rw [hdev g, Set.ncard_empty]
    simpa only [Nat.cast_zero, zero_div] using (exactAddPerm n k).dev_le_of_ncard_le hcard
  exact le_antisymm hle (exactAddPerm n k).dev_nonneg

/-- Non-modular addition by `k` on an `n`-bit register with `ps.length` nested oblivious carry
runways of length `m` (Section 5, `main.tex:789`). -/
def nestedRunway (n m : ℕ) (k : ℤ) (ps : List ℕ) (hvalid : ValidRunwayPositions m n ps) :
    ApproxEncodedPerm (ZMod (2 ^ n)) (NestedEncodedType m n ps)
      (NestedCosetType m Unit ps) (NestedLeakageType m n Empty ps) :=
  addRunways m n k (exactAddPerm n k) (exactAddPerm_encodedPerm n k) ps hvalid

@[simp]
theorem nestedRunway_unencodedPerm (n m : ℕ) (k : ℤ) (ps : List ℕ)
    (hvalid : ValidRunwayPositions m n ps) :
    (nestedRunway n m k ps hvalid).unencodedPerm = Equiv.addRight (k : ZMod (2 ^ n)) := by
  unfold nestedRunway
  rw [addRunways_unencodedPerm, exactAddPerm_unencodedPerm]

/-- All offsets `k₁, k₂ : ℤ` share the same encoder in `nestedRunway`. -/
theorem nestedRunway_encoder_eq (n m : ℕ) (k₁ k₂ : ℤ) (ps : List ℕ)
    (hvalid : ValidRunwayPositions m n ps) :
    (nestedRunway n m k₁ ps hvalid).encoder = (nestedRunway n m k₂ ps hvalid).encoder := by
  unfold nestedRunway
  exact addRunways_encoder_eq m n k₁ k₂ (exactAddPerm n k₁) (exactAddPerm n k₂)
    (exactAddPerm_encodedPerm n k₁) (exactAddPerm_encodedPerm n k₂)
    (by simp only [exactAddPerm_encoder]) ps hvalid

/-- **Section 5 (Non-modular variant of Theorem 4.3)** (`main.tex:789`):
a single non-modular piecewise addition with `r = ps.length` oblivious carry runways of length `m`
has deviation at most `r / 2^m`. -/
theorem dev_nestedRunway_le (n m : ℕ) (k : ℤ) (ps : List ℕ)
    (hvalid : ValidRunwayPositions m n ps) :
    (nestedRunway n m k ps hvalid).dev ≤ (ps.length : ℝ) / (2 : ℝ) ^ m := by
  unfold nestedRunway
  have h := dev_addRunways_le m n k (exactAddPerm n k) (exactAddPerm_encodedPerm n k) ps hvalid
  rwa [dev_exactAddPerm, add_zero] at h

end NonModularRunways

section IteratedAdders

/-- Helper: product of `Equiv.addRight` permutations over an abelian group equals adding the sum. -/
private theorem list_prod_addRight {A : Type*} [AddCommGroup A] (ks : List A) :
    (ks.map Equiv.addRight).prod = Equiv.addRight ks.sum := by
  induction ks with
  | nil =>
      ext x
      simp
  | cons k ks ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, ih]
      ext x
      simp only [Equiv.Perm.mul_apply, Equiv.coe_addRight]
      abel

/-- A series of `ks.length` non-modular piecewise additions with offsets `ks : List ℤ` on an
`n`-bit register equipped with `ps.length` oblivious carry runways of length `m`
(Section 5, `main.tex:790-791`). -/
def iteratedRunwayAdd (n m : ℕ) (ps : List ℕ) (hvalid : ValidRunwayPositions m n ps)
    (ks : List ℤ) :
    ApproxEncodedPerm (ZMod (2 ^ n)) (NestedEncodedType m n ps)
      (NestedCosetType m Unit ps) (NestedLeakageType m n Empty ps) :=
  ApproxEncodedPerm.compList (nestedRunway n m 0 ps hvalid).encoder
    (ks.map fun k ↦ nestedRunway n m k ps hvalid)

/-- The desired unencoded permutation of `iteratedRunwayAdd` is addition by `ks.sum`
modulo `2^n`. -/
@[simp]
theorem iteratedRunwayAdd_unencodedPerm (n m : ℕ) (ps : List ℕ)
    (hvalid : ValidRunwayPositions m n ps) (ks : List ℤ) :
    (iteratedRunwayAdd n m ps hvalid ks).unencodedPerm =
      Equiv.addRight ((ks.sum : ℤ) : ZMod (2 ^ n)) := by
  unfold iteratedRunwayAdd
  rw [ApproxEncodedPerm.compList_unencodedPerm, List.map_map]
  have hcomp :
      (ApproxEncodedPerm.unencodedPerm ∘ fun k : ℤ ↦ nestedRunway n m k ps hvalid) =
        fun k : ℤ ↦ Equiv.addRight (k : ZMod (2 ^ n)) := by
    funext k
    exact nestedRunway_unencodedPerm n m k ps hvalid
  have hmap : ks.map (fun k : ℤ ↦ Equiv.addRight (k : ZMod (2 ^ n))) =
      (ks.map (fun k : ℤ ↦ (k : ZMod (2 ^ n)))).map Equiv.addRight := by
    rw [List.map_map]
    rfl
  rw [hcomp, hmap, list_prod_addRight]
  congr 1
  clear hmap
  induction ks with
  | nil => simp only [List.map_nil, List.sum_nil, Int.cast_zero]
  | cons k ks ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, ih]

/-- **Section 5 (Deviation of a series of non-modular piecewise additions)** (`main.tex:790`):
performing `K = ks.length` piecewise additions on a register with `r = ps.length` oblivious carry
runways of length `m` has deviation at most `K * r / 2^m`. -/
theorem dev_iteratedRunwayAdd_le (n m : ℕ) (ps : List ℕ)
    (hvalid : ValidRunwayPositions m n ps) (ks : List ℤ) :
    (iteratedRunwayAdd n m ps hvalid ks).dev ≤
      (ks.length : ℝ) * (ps.length : ℝ) / (2 : ℝ) ^ m := by
  have hsum : ((ks.map fun k ↦ nestedRunway n m k ps hvalid).map ApproxEncodedPerm.dev).sum ≤
      (ks.length : ℝ) * ((ps.length : ℝ) / (2 : ℝ) ^ m) := by
    induction ks with
    | nil => simp
    | cons k ks ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have hk := dev_nestedRunway_le n m k ps hvalid
        linarith
  unfold iteratedRunwayAdd
  have hcompat : ∀ P ∈ ks.map (fun k ↦ nestedRunway n m k ps hvalid),
      P.encoder = (nestedRunway n m 0 ps hvalid).encoder := by
    intro P hP
    rw [List.mem_map] at hP
    obtain ⟨k, _, rfl⟩ := hP
    exact nestedRunway_encoder_eq n m k 0 ps hvalid
  have hcomp := ApproxEncodedPerm.dev_compList_le _ _ hcompat
  have heq : (ks.length : ℝ) * ((ps.length : ℝ) / (2 : ℝ) ^ m) =
      (ks.length : ℝ) * (ps.length : ℝ) / (2 : ℝ) ^ m := by
    ring
  linarith

/-- **Section 5 (Trace-distance bound for a series of non-modular piecewise additions)**
(`main.tex:791`): after discarding the runway superposition registers via `partialTraceRight`,
the trace distance from the ideal addition by `ks.sum` is at most `2 √(K * r / 2^m)`. -/
theorem traceDistance_iteratedRunwayAdd_le (n m : ℕ) (ps : List ℕ)
    (hvalid : ValidRunwayPositions m n ps) (ks : List ℤ)
    {ψ : EuclideanSpace ℂ (ZMod (2 ^ n))} (hψ : ‖ψ‖ = 1) :
    traceDistance (pureState (applyPermState (Equiv.addRight ((ks.sum : ℤ) : ZMod (2 ^ n))) ψ))
      (partialTraceRight (pureState (restrictNonLeakage
        ((iteratedRunwayAdd n m ps hvalid ks).actualOutputState ψ)))) ≤
      2 * Real.sqrt ((ks.length : ℝ) * (ps.length : ℝ) / (2 : ℝ) ^ m) := by
  rw [← iteratedRunwayAdd_unencodedPerm n m ps hvalid ks]
  exact (iteratedRunwayAdd n m ps hvalid ks).quantum_deviation_partialTrace
    (dev_iteratedRunwayAdd_le n m ps hvalid ks) hψ

/-- A series of `ks.length` modular piecewise additions modulo `N ≥ 1` using Zalka's coset
representation with `r = ps.length` oblivious carry runways of common length `m`
(Section 5, `main.tex:796-798`). -/
def iteratedModularRunwayAdd (N m : ℕ) [NeZero N] (ps : List ℕ)
    (hvalid : ValidRunwayPositions m (cosetBitWidth N m) ps) (ks : List (ZMod N)) :
    ApproxEncodedPerm (ZMod N) (NestedEncodedType m (cosetBitWidth N m) ps)
      (NestedCosetType m (ZMod (2 ^ m)) ps)
      (NestedLeakageType m (cosetBitWidth N m) (CosetLeakage N m) ps) :=
  ApproxEncodedPerm.compList (nestedRunwayCoset N m 0 ps hvalid).encoder
    (ks.map fun k ↦ nestedRunwayCoset N m k ps hvalid)

/-- The desired unencoded permutation of `iteratedModularRunwayAdd` is modular addition by
`ks.sum` in `ZMod N`. -/
@[simp]
theorem iteratedModularRunwayAdd_unencodedPerm (N m : ℕ) [NeZero N] (ps : List ℕ)
    (hvalid : ValidRunwayPositions m (cosetBitWidth N m) ps) (ks : List (ZMod N)) :
    (iteratedModularRunwayAdd N m ps hvalid ks).unencodedPerm = Equiv.addRight ks.sum := by
  unfold iteratedModularRunwayAdd
  rw [ApproxEncodedPerm.compList_unencodedPerm, List.map_map]
  have hcomp :
      (ApproxEncodedPerm.unencodedPerm ∘ fun k : ZMod N ↦ nestedRunwayCoset N m k ps hvalid) =
        fun k : ZMod N ↦ Equiv.addRight k := by
    funext k
    exact nestedRunwayCoset_unencodedPerm N m k ps hvalid
  rw [hcomp, list_prod_addRight]

/-- **Section 5 (Deviation of a series of modular piecewise additions)** (`main.tex:796-798`):
performing `K = ks.length` modular piecewise additions with the coset representation and
`r = ps.length` runways of length `m` has deviation at most `K * (r + 1) / 2^m`. -/
theorem dev_iteratedModularRunwayAdd_le (N m : ℕ) [NeZero N] (ps : List ℕ)
    (hvalid : ValidRunwayPositions m (cosetBitWidth N m) ps) (ks : List (ZMod N)) :
    (iteratedModularRunwayAdd N m ps hvalid ks).dev ≤
      (ks.length : ℝ) * ((ps.length : ℝ) + 1) / (2 : ℝ) ^ m := by
  have hsum : ((ks.map fun k ↦ nestedRunwayCoset N m k ps hvalid).map ApproxEncodedPerm.dev).sum ≤
      (ks.length : ℝ) * (((ps.length : ℝ) + 1) / (2 : ℝ) ^ m) := by
    induction ks with
    | nil => simp
    | cons k ks ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have hk := nested_runway_deviation N m k ps hvalid
        linarith
  unfold iteratedModularRunwayAdd
  have hcompat : ∀ P ∈ ks.map (fun k ↦ nestedRunwayCoset N m k ps hvalid),
      P.encoder = (nestedRunwayCoset N m 0 ps hvalid).encoder := by
    intro P hP
    rw [List.mem_map] at hP
    obtain ⟨k, _, rfl⟩ := hP
    exact nestedRunwayCoset_encoder_eq N m k 0 ps hvalid
  have hcomp := ApproxEncodedPerm.dev_compList_le _ _ hcompat
  have heq : (ks.length : ℝ) * (((ps.length : ℝ) + 1) / (2 : ℝ) ^ m) =
      (ks.length : ℝ) * ((ps.length : ℝ) + 1) / (2 : ℝ) ^ m := by
    ring
  linarith

/-- **Section 5 (Trace-distance bound for a series of modular piecewise additions)**
(`main.tex:798`): after discarding the coset and runway superpositions, the trace distance from
the ideal modular addition by `ks.sum` is at most `2 √(K * (r + 1) / 2^m)`. -/
theorem traceDistance_iteratedModularRunwayAdd_le (N m : ℕ) [NeZero N] (ps : List ℕ)
    (hvalid : ValidRunwayPositions m (cosetBitWidth N m) ps) (ks : List (ZMod N))
    (q : NestedLeakageType m (cosetBitWidth N m) (CosetLeakage N m) ps → ZMod N)
    {ψ : EuclideanSpace ℂ (ZMod N)} (hψ : ‖ψ‖ = 1) :
    traceDistance (pureState (applyPermState (Equiv.addRight ks.sum) ψ))
      (discardCosetChannel q
        (pureState ((iteratedModularRunwayAdd N m ps hvalid ks).actualOutputState ψ))) ≤
      2 * Real.sqrt ((ks.length : ℝ) * ((ps.length : ℝ) + 1) / (2 : ℝ) ^ m) := by
  rw [← iteratedModularRunwayAdd_unencodedPerm N m ps hvalid ks]
  exact (iteratedModularRunwayAdd N m ps hvalid ks).quantum_deviation
    (dev_iteratedModularRunwayAdd_le N m ps hvalid ks) q hψ

end IteratedAdders

section ConcreteExampleAndWitnesses

/-- The Section 5 concrete runway configuration (`main.tex:793`): a 4000-bit register with
carry runways of length 40 at bit positions 1000, 2000, and 3000 is valid. -/
theorem example_4000bit_valid : ValidRunwayPositions 40 4000 [1000, 2000, 3000] :=
  ⟨by norm_num, by norm_num, by norm_num⟩

/-- **Section 5 concrete numerical bound** (`main.tex:793-794`):
performing up to `10^6` piecewise additions on a register (such as `n = 4000`, witnessed by
`example_4000bit_valid`) with carry runways of length `m ≥ 40` at bit positions 1000, 2000, and
3000 yields trace distance from the ideal output of at most `0.34%` (`34 / 10000`). -/
theorem example_4000bit_trace_distance_le {n m : ℕ} (hm : 40 ≤ m)
    (hvalid : ValidRunwayPositions m n [1000, 2000, 3000])
    (ks : List ℤ) (hks : ks.length ≤ 1000000)
    {ψ : EuclideanSpace ℂ (ZMod (2 ^ n))} (hψ : ‖ψ‖ = 1) :
    traceDistance (pureState (applyPermState (Equiv.addRight ((ks.sum : ℤ) : ZMod (2 ^ n))) ψ))
      (partialTraceRight (pureState (restrictNonLeakage
        ((iteratedRunwayAdd n m [1000, 2000, 3000] hvalid ks).actualOutputState ψ)))) ≤
      (34 : ℝ) / 10000 := by
  have hmain := traceDistance_iteratedRunwayAdd_le n m [1000, 2000, 3000] hvalid ks hψ
  have hpow : (2 : ℝ) ^ (40 : ℕ) ≤ (2 : ℝ) ^ m :=
    pow_le_pow_right₀ (by norm_num) hm
  have hks_r : (ks.length : ℝ) ≤ (1000000 : ℝ) := by exact_mod_cast hks
  have hrad : (ks.length : ℝ) * (([1000, 2000, 3000] : List ℕ).length : ℝ) / (2 : ℝ) ^ m ≤
      ((17 : ℝ) / 10000) ^ 2 := by
    calc (ks.length : ℝ) * (([1000, 2000, 3000] : List ℕ).length : ℝ) / (2 : ℝ) ^ m
        ≤ (1000000 : ℝ) * (([1000, 2000, 3000] : List ℕ).length : ℝ) / (2 : ℝ) ^ (40 : ℕ) := by
          gcongr
      _ ≤ ((17 : ℝ) / 10000) ^ 2 := by norm_num
  have hnum : 2 * Real.sqrt ((ks.length : ℝ) * (([1000, 2000, 3000] : List ℕ).length : ℝ) /
      (2 : ℝ) ^ m) ≤ (34 : ℝ) / 10000 := by
    have hsqrt : Real.sqrt ((ks.length : ℝ) * (([1000, 2000, 3000] : List ℕ).length : ℝ) /
        (2 : ℝ) ^ m) ≤ (17 : ℝ) / 10000 := by
      calc Real.sqrt _ ≤ Real.sqrt (((17 : ℝ) / 10000) ^ 2) := Real.sqrt_le_sqrt hrad
        _ = (17 : ℝ) / 10000 := Real.sqrt_sq (by norm_num)
    linarith
  exact hmain.trans hnum

/-- Joint-hypothesis non-vacuity witness on a concrete non-degenerate intended-domain modular
register (`N = 5`, `m = 3`, `k = 3`, two runways at `[1, 2]`):
exhibits (1) nonempty leakage `CosetLeakage 5 3`, (2) validity of `[1, 2]`, (3) strictly positive
single-step deviations for both `COM_{3, 5, 3}` and `RUN_{3, 1, 3, 6}` saturating `2^{-3} = 1/8`,
(4) a nontrivial superposition state `ψ = (|0⟩ + |1⟩) / √2` on `ZMod 5` with `‖ψ‖ = 1`, and
(5) the nested modular deviation bound `≤ 3 / 8` and quantum trace-distance bound `≤ 2 √(3 / 8)`. -/
theorem nontrivial_intended_domain_witness :
    Nonempty (CosetLeakage 5 3) ∧
    ∃ (hvalid : ValidRunwayPositions 3 (cosetBitWidth 5 3) [1, 2])
      (ψ : EuclideanSpace ℂ (ZMod 5)) (q : NestedLeakageType 3 (cosetBitWidth 5 3)
        (CosetLeakage 5 3) [1, 2] → ZMod 5),
      0 < (cosetMod 5 3 3).dev ∧
      (cosetMod 5 3 3).dev ≤ (2 : ℝ) ^ (-(3 : ℤ)) ∧
      0 < (runway 3 1 3 6 (by norm_num)).dev ∧
      (runway 3 1 3 6 (by norm_num)).dev ≤ (2 : ℝ) ^ (-(3 : ℤ)) ∧
      ‖ψ‖ = 1 ∧ ψ.ofLp 0 ≠ 0 ∧ ψ.ofLp 1 ≠ 0 ∧
      (nestedRunwayCoset 5 3 3 [1, 2] hvalid).dev ≤ (3 : ℝ) / 8 ∧
      traceDistance (pureState (applyPermState (Equiv.addRight (3 : ZMod 5)) ψ))
        (discardCosetChannel q
          (pureState ((nestedRunwayCoset 5 3 3 [1, 2] hvalid).actualOutputState ψ))) ≤
        2 * Real.sqrt ((3 : ℝ) / 8) := by
  have hbw : cosetBitWidth 5 3 = 6 := by
    rw [cosetBitWidth_eq]
    have hclog : Nat.clog 2 5 = 3 := by decide
    omega
  have hl : CosetLeakage 5 3 :=
    { rem := 0
      quot := 8
      rem_lt := by norm_num
      ge_mul := by norm_num
      lt_pow := by rw [hbw]; norm_num }
  have hvalid : ValidRunwayPositions 3 (cosetBitWidth 5 3) [1, 2] := by
    rw [hbw]
    exact ⟨by norm_num, by norm_num⟩
  let ψ : EuclideanSpace ℂ (ZMod 5) :=
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (0 : ZMod 5) + ket (1 : ZMod 5))
  have hψ_norm : ‖ψ‖ = 1 := by
    have hsum_sq : ‖ket (0 : ZMod 5) + ket (1 : ZMod 5)‖ ^ 2 = 2 := by
      have h01 : inner ℂ (ket (0 : ZMod 5)) (ket (1 : ZMod 5)) = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases h0 : i = 0
        · subst h0
          simp only [Pi.star_apply, ket_apply, show (0 : ZMod 5) ≠ 1 by decide, ↓reduceIte,
            zero_mul]
        · simp only [Pi.star_apply, ket_apply, h0, ↓reduceIte, star_zero, mul_zero]
      have h10 : inner ℂ (ket (1 : ZMod 5)) (ket (0 : ZMod 5)) = 0 := by
        rw [← inner_conj_symm, h01, map_zero]
      have hin : inner ℂ (ket (0 : ZMod 5) + ket (1 : ZMod 5))
          (ket (0 : ZMod 5) + ket (1 : ZMod 5)) = (2 : ℂ) := by
        rw [inner_add_left, inner_add_right, inner_add_right, h01, h10, add_zero, zero_add,
          inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, norm_ket, norm_ket]
        norm_num
      have hre := congrArg (RCLike.re (K := ℂ)) hin
      rw [← norm_sq_eq_re_inner (𝕜 := ℂ)] at hre
      simpa only [RCLike.re_to_complex, Complex.re_ofNat] using hre
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      dsimp only [ψ]
      rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
        Real.sq_sqrt (by norm_num), hsum_sq]
      norm_num
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg ψ])
  have hψ0 : ψ.ofLp 0 ≠ 0 := by
    dsimp only [ψ]
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      ket_apply, ↓reduceIte, show (0 : ZMod 5) ≠ 1 by decide, add_zero, mul_one]
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)))
  have hψ1 : ψ.ofLp 1 ≠ 0 := by
    dsimp only [ψ]
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      ket_apply, ↓reduceIte, show (1 : ZMod 5) ≠ 0 by decide, zero_add, mul_one]
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)))
  have hcom_pos : 0 < (cosetMod 5 3 3).dev := by
    have hmem : (7 : ZMod (2 ^ 3)) ∈ (cosetMod 5 3 3).deviated (4 : ZMod 5) := by
      rw [ApproxEncodedPerm.mem_deviated_iff, ApproxEncodedPerm.mem_encodings_iff]
      rintro ⟨c', hc'⟩
      simp only [cosetMod_unencodedPerm, cosetMod_encodedPerm, cosetMod_encoder,
        Equiv.coe_addRight, cosetEncoder_inl] at hc'
      have hval := congrArg ZMod.val hc'
      have hlhs : ((4 + 3 : ZMod 5).val + c'.val * 5) < 2 ^ cosetBitWidth 5 3 := by
        rw [hbw]
        have hc'lt : c'.val < 8 := c'.val_lt
        have h43 : (4 + 3 : ZMod 5).val = 2 := by decide
        omega
      have hrhs : ((4 : ZMod 5).val + (7 : ZMod (2 ^ 3)).val * 5 + (3 : ZMod 5).val) <
          2 ^ cosetBitWidth 5 3 := by
        rw [hbw]
        have h4 : (4 : ZMod 5).val = 4 := by decide
        have h7 : (7 : ZMod (2 ^ 3)).val = 7 := by decide
        have h3 : (3 : ZMod 5).val = 3 := by decide
        omega
      rw [ZMod.val_natCast_of_lt hlhs, ← Nat.cast_add, ZMod.val_natCast_of_lt hrhs] at hval
      have hc'lt : c'.val < 8 := c'.val_lt
      have h43 : (4 + 3 : ZMod 5).val = 2 := by decide
      have h4 : (4 : ZMod 5).val = 4 := by decide
      have h7 : (7 : ZMod (2 ^ 3)).val = 7 := by decide
      have h3 : (3 : ZMod 5).val = 3 := by decide
      omega
    have h1 : 0 < ((cosetMod 5 3 3).deviated (4 : ZMod 5)).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨7, hmem⟩
    have hle := (cosetMod 5 3 3).deviated_ncard_div_le_dev (4 : ZMod 5)
    have hpos : (0 : ℝ) < (((cosetMod 5 3 3).deviated (4 : ZMod 5)).ncard : ℝ) /
        (Fintype.card (ZMod (2 ^ 3)) : ℝ) := by
      have h1r : (0 : ℝ) < (((cosetMod 5 3 3).deviated (4 : ZMod 5)).ncard : ℝ) :=
        Nat.cast_pos.mpr h1
      positivity
    exact lt_of_lt_of_le hpos hle
  have hrun_pos : 0 < (runway 3 1 3 6 (by norm_num)).dev := by
    have hmem : (7 : ZMod (2 ^ 3)) ∈
        (runway 3 1 3 6 (by norm_num)).deviated (1 : ZMod (2 ^ 6)) := by
      rw [ApproxEncodedPerm.mem_deviated_iff, ApproxEncodedPerm.mem_encodings_iff]
      rintro ⟨c', hc'⟩
      simp only [runway_unencodedPerm, runway_encodedPerm, runway_encoder, Equiv.coe_addRight,
        runwayEncoder_inl, Equiv.prodCongr_apply, Prod.map_apply] at hc'
      have h1 := congrArg Prod.fst hc'
      have h2 := congrArg Prod.snd hc'
      have h1' : (((1 + (3 : ℤ) : ZMod (2 ^ 6)).val % 2 ^ 1 + 2 ^ 1 * c'.val : ℕ) :
          ZMod (2 ^ (1 + 3))) =
          (((1 : ZMod (2 ^ 6)).val % 2 ^ 1 + 2 ^ 1 * (7 : ZMod (2 ^ 3)).val : ℕ) :
            ZMod (2 ^ (1 + 3))) + (((3 : ℤ) % (2 ^ 1 : ℤ) : ℤ) : ZMod (2 ^ (1 + 3))) := h1
      have h2' : (((1 + (3 : ℤ) : ZMod (2 ^ 6)).val / 2 ^ 1 : ℕ) : ZMod (2 ^ (6 - 1))) -
          ((c'.val : ℕ) : ZMod (2 ^ (6 - 1))) =
          ((((1 : ZMod (2 ^ 6)).val / 2 ^ 1 : ℕ) : ZMod (2 ^ (6 - 1))) -
            (((7 : ZMod (2 ^ 3)).val : ℕ) : ZMod (2 ^ (6 - 1)))) +
          (((3 : ℤ) / (2 ^ 1 : ℤ) : ℤ) : ZMod (2 ^ (6 - 1))) := h2
      have hc'val : c'.val = 0 := by
        have hv := congrArg ZMod.val h1'
        have hc'lt : c'.val < 8 := c'.val_lt
        have ha : (1 + (3 : ℤ) : ZMod (2 ^ 6)).val % 2 ^ 1 = 0 := by decide
        have hb : ((((1 : ZMod (2 ^ 6)).val % 2 ^ 1 + 2 ^ 1 * (7 : ZMod (2 ^ 3)).val : ℕ) :
            ZMod (2 ^ (1 + 3))) + (((3 : ℤ) % (2 ^ 1 : ℤ) : ℤ) : ZMod (2 ^ (1 + 3)))).val = 0 := by
          decide
        rw [ha, hb, zero_add, ZMod.val_natCast_of_lt (by omega)] at hv
        omega
      rw [hc'val] at h2'
      revert h2'
      decide
    have h1 : 0 < ((runway 3 1 3 6 (by norm_num)).deviated (1 : ZMod (2 ^ 6))).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨7, hmem⟩
    have hle := (runway 3 1 3 6 (by norm_num)).deviated_ncard_div_le_dev (1 : ZMod (2 ^ 6))
    have hpos : (0 : ℝ) <
        (((runway 3 1 3 6 (by norm_num)).deviated (1 : ZMod (2 ^ 6))).ncard : ℝ) /
        (Fintype.card (ZMod (2 ^ 3)) : ℝ) := by
      have h1r : (0 : ℝ) <
          (((runway 3 1 3 6 (by norm_num)).deviated (1 : ZMod (2 ^ 6))).ncard : ℝ) :=
        Nat.cast_pos.mpr h1
      positivity
    exact lt_of_lt_of_le hpos hle
  have hnest : (nestedRunwayCoset 5 3 3 [1, 2] hvalid).dev ≤ (3 : ℝ) / 8 := by
    have h := nested_runway_deviation 5 3 3 [1, 2] hvalid
    simpa only [List.length_cons, List.length_nil] using (by norm_num at h ⊢; exact h)
  have htd := (nestedRunwayCoset 5 3 3 [1, 2] hvalid).quantum_deviation hnest
    (fun _ ↦ (0 : ZMod 5)) hψ_norm
  rw [nestedRunwayCoset_unencodedPerm] at htd
  exact ⟨⟨hl⟩, hvalid, ψ, fun _ ↦ 0, hcom_pos, modular_coset_deviation 5 3 3,
    hrun_pos, oblivious_runway_deviation 3 1 3 6 (by norm_num),
    hψ_norm, hψ0, hψ1, hnest, htd⟩

end ConcreteExampleAndWitnesses

end Papers.arxiv_1905_08488
