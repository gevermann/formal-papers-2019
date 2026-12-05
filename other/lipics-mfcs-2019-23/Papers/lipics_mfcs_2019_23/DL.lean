module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Bournez and Arnaud Durand, "Recursion
   Schemes, Discrete Differential Equations and Characterization of Polynomial Time Computations",
   lipics-mfcs-2019-23, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2019.23. Original paper copyright
   (c) the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2019_23.LengthODE
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Class `DL` and Inclusion `DL ⊆ FPTIME` (Section 6, Part 1)

Formalizes:
- Binary length `bitLen z = max 1 z.natAbs.size`, `lenZ`, exact `jumpList` characterization
  `jumpList_lenZ_eq`, and polynomial-time computability of linear length-ODEs.
- Definition 35 (`InDL`): closure of `{0, 1, π_i^p, ℓ, +, -, ×, sg}` under partial nonnegative
  composition (Remark 34) and linear length-ODE schemes.
- Basic `InDL` primitives (Example 37): `sgBar`, `ifInt`, `max`, `min`, `2^{ℓ(x)}`,
  `2^{ℓ(x)·ℓ(y)}`.
- Soundness direction of Theorem 38 (`inDL_subset_computableInPolyTime`): every function in
  `InDL` is polynomial-time computable in the binary lengths of its inputs.
-/

public section

namespace Papers.lipics_mfcs_2019_23

open Turing.MultiTapeTM ComputableInPolyTime Cslib

/-! ### Binary Length Function `ℓ` and Linear Length-ODEs -/

/-- Binary bit-length `ℓ(z) = max 1 |z|.size` (`ℓ(0) = 1`, `ℓ(n) = ⌊log₂ n⌋ + 1` for `n ≥ 1`). -/
@[expose] def bitLen (z : ℤ) : ℕ :=
  max 1 z.natAbs.size

/-- Signed binary length `ℓ(z)` as an integer. -/
@[expose] def lenZ (z : ℤ) : ℤ :=
  (bitLen z : ℤ)

theorem bitLen_eq (z : ℤ) : bitLen z = max 1 z.natAbs.size := rfl

theorem lenZ_eq (z : ℤ) : lenZ z = (bitLen z : ℤ) := rfl

@[simp]
theorem bitLen_zero : bitLen 0 = 1 := rfl

@[simp]
theorem bitLen_one : bitLen 1 = 1 := rfl

theorem bitLen_pos (z : ℤ) : 1 ≤ bitLen z :=
  le_max_left 1 z.natAbs.size

theorem bitLen_eq_size_of_ne_zero {n : ℕ} (hn : n ≠ 0) : bitLen (n : ℤ) = n.size := by
  have hpos : 1 ≤ n.size := Nat.lt_size.mpr (by omega)
  simp [bitLen, hpos]

theorem bitLen_two_pow (k : ℕ) : bitLen ((2 ^ k : ℕ) : ℤ) = k + 1 := by
  have hne : (2 ^ k : ℕ) ≠ 0 := pow_ne_zero k (by decide)
  rw [bitLen_eq_size_of_ne_zero hne, Nat.size_pow]

theorem lenZ_nonneg (z : ℤ) : 0 ≤ lenZ z :=
  Int.natCast_nonneg _

/-- `bitLen` on `encIntBin` is polynomial-time computable into `encUnary`. -/
theorem bitLen_computableInPolyTime : ComputableInPolyTime bitLen encIntBin encUnary := by
  have hsz : ComputableInPolyTime (fun z : ℤ => z.natAbs.size) encIntBin encUnary :=
    binary_size.comp intBin_natAbs
  exact unary_max.comp ((const 1).prod hsz)

/-- `lenZ` on `encIntBin` is polynomial-time computable into `encIntBin`. -/
theorem lenZ_computableInPolyTime : ComputableInPolyTime lenZ encIntBin encIntBin :=
  intBin_natCast_unary.comp bitLen_computableInPolyTime

/-- `fun n : ℕ => lenZ n` on `encNat` is polynomial-time computable into `encIntBin`. -/
theorem lenZ_nat_computableInPolyTime :
    ComputableInPolyTime (fun n : ℕ => lenZ n) encNat encIntBin :=
  lenZ_computableInPolyTime.comp intBin_natCast

private theorem eq_of_pairwise_lt_of_mem_iff {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b l₂' => exact absurd ((hmem b).mpr (by simp)) (by simp)
  | cons a l₁' ih =>
    cases l₂ with
    | nil => exact absurd ((hmem a).mp (by simp)) (by simp)
    | cons b l₂' =>
      have ha_mem : a ∈ b :: l₂' := (hmem a).mp (by simp)
      have hb_mem : b ∈ a :: l₁' := (hmem b).mpr (by simp)
      have hab : a = b := by
        rcases List.mem_cons.mp ha_mem with rfl | ha'
        · rfl
        · rcases List.mem_cons.mp hb_mem with rfl | hb'
          · rfl
          · have hlt1 : b < a := (List.pairwise_cons.mp h₂).1 a ha'
            have hlt2 : a < b := (List.pairwise_cons.mp h₁).1 b hb'
            omega
      subst hab
      congr 1
      refine ih (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2 fun z => ?_
      constructor <;> intro hz
      · have hne : a < z := (List.pairwise_cons.mp h₁).1 z hz
        rcases List.mem_cons.mp ((hmem z).mp (List.mem_cons_of_mem a hz)) with rfl | hz'
        · exact absurd hne (lt_irrefl _)
        · exact hz'
      · have hne : a < z := (List.pairwise_cons.mp h₂).1 z hz
        rcases List.mem_cons.mp ((hmem z).mpr (List.mem_cons_of_mem a hz)) with rfl | hz'
        · exact absurd hne (lt_irrefl _)
        · exact hz'

/-- Exact description of the jump indices of `t ↦ lenZ t`:
`Jump_{ℓ}(x, y) = [2^1 - 1, 2^2 - 1, ..., 2^{x.size - 1} - 1]`. -/
theorem jumpList_lenZ_eq {p : ℕ} (x : ℕ) (y : Fin p → ℕ) :
    jumpList (fun t _ => lenZ (t : ℤ)) x y =
      (List.range (x.size - 1)).map (fun j => 2 ^ (j + 1) - 1) := by
  refine eq_of_pairwise_lt_of_mem_iff (jumpList_pairwise_lt _ x y) ?_ ?_
  · refine List.Pairwise.map (fun j => 2 ^ (j + 1) - 1) (fun a b hab => ?_)
      List.pairwise_lt_range
    have hpow : 2 ^ (a + 1) < 2 ^ (b + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    have h1 : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
    omega
  · intro i
    rw [mem_jumpList, List.mem_map]
    constructor
    · rintro ⟨hix, hne⟩
      have hi_pos : 1 ≤ i := by
        by_contra h0
        have hi0 : i = 0 := by omega
        subst hi0
        exact hne (by decide)
      have hbi : bitLen (i : ℤ) = i.size := bitLen_eq_size_of_ne_zero (by omega)
      have hbi1 : bitLen ((i + 1 : ℕ) : ℤ) = (i + 1).size :=
        bitLen_eq_size_of_ne_zero (Nat.succ_ne_zero i)
      have hsz_ne : (i + 1).size ≠ i.size := by
        intro h
        apply hne
        simp only [lenZ]
        exact congrArg Nat.cast (by rw [← hbi1, ← hbi] at h; exact h)
      have hsz_le : i.size ≤ (i + 1).size := Nat.size_le_size (Nat.le_succ i)
      have hsz_lt : i.size < (i + 1).size := lt_of_le_of_ne hsz_le (Ne.symm hsz_ne)
      have hpow_le : 2 ^ i.size ≤ i + 1 := Nat.lt_size.mp hsz_lt
      have hlt_pow : i < 2 ^ i.size := Nat.lt_size_self i
      have hi_eq : i + 1 = 2 ^ i.size := by omega
      have hisz_pos : 1 ≤ i.size := Nat.lt_size.mpr (by omega)
      refine ⟨i.size - 1, ?_, ?_⟩
      · rw [List.mem_range]
        have hx_gt : 2 ^ i.size ≤ x := by omega
        have hx_sz : i.size < x.size := Nat.lt_size.mpr hx_gt
        omega
      · have heq : i.size - 1 + 1 = i.size := Nat.sub_add_cancel hisz_pos
        rw [heq]
        omega
    · rintro ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj
      have hjx : j + 1 < x.size := by
        by_cases hx0 : x = 0
        · subst hx0; simp at hj
        · have hxs : 1 ≤ x.size := Nat.lt_size.mpr (by omega)
          omega
      have h2le : 2 ^ (j + 1) ≤ x := Nat.lt_size.mp hjx
      have h2ge2 : 2 ≤ 2 ^ (j + 1) := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      refine ⟨by omega, ?_⟩
      have hsub1 : 2 ^ (j + 1) - 1 + 1 = 2 ^ (j + 1) := Nat.sub_add_cancel (by omega)
      have hne0 : 2 ^ (j + 1) - 1 ≠ 0 := by omega
      have hb1 : bitLen ((2 ^ (j + 1) - 1 : ℕ) : ℤ) = (2 ^ (j + 1) - 1).size :=
        bitLen_eq_size_of_ne_zero hne0
      have hb2 : bitLen ((2 ^ (j + 1) - 1 + 1 : ℕ) : ℤ) = (2 ^ (j + 1)).size := by
        rw [hsub1, bitLen_two_pow, Nat.size_pow]
      have hlt_sz : (2 ^ (j + 1) - 1).size ≤ j + 1 := Nat.size_le.mpr (by omega)
      have hpow_sz : (2 ^ (j + 1)).size = j + 2 := Nat.size_pow
      intro heq
      simp only [lenZ, Int.natCast_inj] at heq
      rw [hb2, hpow_sz, hb1] at heq
      omega

/-- The jump list of `t ↦ lenZ t` is computable in polynomial time. -/
theorem jumpList_lenZ_computableInPolyTime (p : ℕ) :
    ComputableInPolyTime (fun q : ℕ × (Fin p → ℕ) => jumpList (fun t _ => lenZ (t : ℤ)) q.1 q.2)
      (encPair encNat (encPi encNat)) (encList encNat) := by
  have heq :
      (fun q : ℕ × (Fin p → ℕ) => jumpList (fun t _ => lenZ (t : ℤ)) q.1 q.2) =
        fun q => (List.range (q.1.size - 1)).map (fun j => 2 ^ (j + 1) - 1) := by
    funext q
    exact jumpList_lenZ_eq q.1 q.2
  rw [heq]
  have hcnt : ComputableInPolyTime (fun q : ℕ × (Fin p → ℕ) => q.1.size - 1)
      (encPair encNat (encPi encNat)) encUnary :=
    unary_sub.comp ((binary_size.comp (fst encNat (encPi encNat))).prod (const 1))
  have hrange : ComputableInPolyTime (fun q : ℕ × (Fin p → ℕ) => List.range (q.1.size - 1))
      (encPair encNat (encPi encNat)) (encList encUnary) :=
    ComputableInPolyTime.range.comp hcnt
  have hstep : ComputableInPolyTime (fun q : Bool × ℕ => 2 ^ (q.2 + 1) - 1)
      (encPair encBool encUnary) encNat :=
    (binary_two_pow.comp (unary_add.comp ((snd encBool encUnary).prod (const 1)))).binary_sub'
      (const 1)
  exact ComputableInPolyTime.mapWith hstep (const false) hrange

/-- Specialization of Lemma 33 to linear length-ODEs (`L(t, y) = lenZ t`). -/
theorem computableInPolyTime_linearLengthODE {p d m : ℕ}
    (u : EssentiallyLinearODEData d m p)
    (g : (Fin p → ℕ) → (Fin d → ℤ)) (h : ℕ → (Fin p → ℕ) → (Fin m → ℤ))
    (f : ℕ → (Fin p → ℕ) → (Fin d → ℤ))
    (hf : IsLinearLODE (fun t _ => lenZ (t : ℤ)) u g h f)
    (hg : ComputableInPolyTime g (encPi encNat) (encPi encIntBin))
    (hh : ComputableInPolyTime (fun q : ℕ × (Fin p → ℕ) => h q.1 q.2)
      (encPair encNat (encPi encNat)) (encPi encIntBin)) :
    ComputableInPolyTime (fun q : ℕ × (Fin p → ℕ) => f q.1 q.2)
      (encPair encNat (encPi encNat)) (encPi encIntBin) :=
  computableInPolyTime_linearLODE (fun t _ => lenZ (t : ℤ)) u g h f hf hg hh
    (lenZ_nat_computableInPolyTime.comp (fst encNat (encPi encNat)))
    (jumpList_lenZ_computableInPolyTime p)

/-! ### The Class `DL` (Definition 35) -/

/-- The class `DL` (Definition 35 + Remark 34): smallest class of functions
`(Fin p → ℕ) → Fin k → ℤ` containing `0`, `1`, projections, binary length `ℓ`, `+`, `-`, `×`,
`sg`, closed under vector/coordinate projections, nonnegative composition, and linear
length-ODE schemes. -/
inductive InDL : ∀ {p k : ℕ}, ((Fin p → ℕ) → (Fin k → ℤ)) → Prop
  | zero {p k : ℕ} : InDL (fun _ : Fin p → ℕ => (0 : Fin k → ℤ))
  | one {p : ℕ} : InDL (fun _ : Fin p → ℕ => fun _ : Fin 1 => (1 : ℤ))
  | proj {p : ℕ} (i : Fin p) : InDL (fun y : Fin p → ℕ => fun _ : Fin 1 => (y i : ℤ))
  | len : InDL (fun y : Fin 1 → ℕ => fun _ : Fin 1 => lenZ (y 0 : ℤ))
  | add : InDL (fun y : Fin 2 → ℕ => fun _ : Fin 1 => (y 0 : ℤ) + (y 1 : ℤ))
  | sub : InDL (fun y : Fin 2 → ℕ => fun _ : Fin 1 => (y 0 : ℤ) - (y 1 : ℤ))
  | mul : InDL (fun y : Fin 2 → ℕ => fun _ : Fin 1 => (y 0 : ℤ) * (y 1 : ℤ))
  | sg : InDL (fun y : Fin 1 → ℕ => fun _ : Fin 1 => sgInt (y 0 : ℤ))
  | vec {p k : ℕ} {f : Fin k → (Fin p → ℕ) → ℤ} :
      (∀ i, InDL (fun y (_ : Fin 1) => f i y)) → InDL (fun y i => f i y)
  | coord {p k : ℕ} {f : (Fin p → ℕ) → (Fin k → ℤ)} (i : Fin k) :
      InDL f → InDL (fun y (_ : Fin 1) => f y i)
  | comp {p m k : ℕ} {f : (Fin m → ℕ) → (Fin k → ℤ)} {g : Fin m → (Fin p → ℕ) → ℤ} :
      InDL f → (∀ j, InDL (fun y (_ : Fin 1) => g j y)) → (∀ j y, 0 ≤ g j y) →
      InDL (fun y => f (fun j => (g j y).toNat))
  | lengthODE {p d m : ℕ} (u : EssentiallyLinearODEData d m p)
      {g : (Fin p → ℕ) → (Fin d → ℤ)} {h : (Fin (p + 1) → ℕ) → (Fin m → ℤ)} :
      InDL g → InDL h →
      InDL (fun q : Fin (p + 1) → ℕ =>
        lodeSol (fun t _ => lenZ (t : ℤ)) g
          (fun v t y => u.evalRhs v (h (Fin.cons t y)) t y)
          (q 0) (q ∘ Fin.succ))

/-- Scalar version of `InDL` for `ℤ`-valued functions. -/
@[expose] def InDL1 {p : ℕ} (f : (Fin p → ℕ) → ℤ) : Prop :=
  InDL (fun y (_ : Fin 1) => f y)

/-- Natural-number version of `InDL`: `f : (Fin p → ℕ) → ℕ` cast to `ℤ` lies in `InDL1`. -/
@[expose] def NatInDL {p : ℕ} (f : (Fin p → ℕ) → ℕ) : Prop :=
  InDL1 (fun y => (f y : ℤ))

/-! ### Closure Helpers & Example 37 -/

theorem inDL_of_eq {p k : ℕ} {f g : (Fin p → ℕ) → (Fin k → ℤ)}
    (hf : InDL f) (hfg : ∀ y, f y = g y) : InDL g := by
  have heq : f = g := funext hfg
  exact heq ▸ hf

theorem inDL_comp1 {p : ℕ} {f : (Fin 1 → ℕ) → ℤ} {g : (Fin p → ℕ) → ℤ}
    (hf : InDL1 f) (hg : InDL1 g) (hnn : ∀ y, 0 ≤ g y) :
    InDL1 (fun y => f (fun _ => (g y).toNat)) := by
  have hc := InDL.comp hf (fun _ : Fin 1 => hg) (fun _ y => hnn y)
  exact inDL_of_eq hc fun y => by funext i; fin_cases i; rfl

theorem inDL_comp2 {p : ℕ} {f : (Fin 2 → ℕ) → ℤ} {g₁ g₂ : (Fin p → ℕ) → ℤ}
    (hf : InDL1 f) (hg₁ : InDL1 g₁) (hg₂ : InDL1 g₂)
    (hnn₁ : ∀ y, 0 ≤ g₁ y) (hnn₂ : ∀ y, 0 ≤ g₂ y) :
    InDL1 (fun y => f ![((g₁ y).toNat), ((g₂ y).toNat)]) := by
  have hg : ∀ j : Fin 2, InDL (fun y (_ : Fin 1) => ![g₁ y, g₂ y] j) :=
    Fin.cases hg₁ (Fin.cases hg₂ finZeroElim)
  have hnn : ∀ j y, 0 ≤ ![g₁ y, g₂ y] j := fun j y => by
    fin_cases j
    · exact hnn₁ y
    · exact hnn₂ y
  have hc := InDL.comp hf hg hnn
  refine inDL_of_eq hc fun y => ?_
  funext i; fin_cases i
  congr 1; funext j; fin_cases j <;> rfl

/-- In `InDL`, natural-number inputs can be combined linearly or multiplicatively via `InDL1`. -/
theorem inDL_natAdd {p : ℕ} {f g : (Fin p → ℕ) → ℕ}
    (hf : NatInDL f) (hg : NatInDL g) : NatInDL (fun y => f y + g y) := by
  have h := inDL_comp2 InDL.add hf hg (fun _ => Int.natCast_nonneg _)
    (fun _ => Int.natCast_nonneg _)
  exact inDL_of_eq h fun y => by funext i; simp

theorem inDL_natMul {p : ℕ} {f g : (Fin p → ℕ) → ℕ}
    (hf : NatInDL f) (hg : NatInDL g) : NatInDL (fun y => f y * g y) := by
  have h := inDL_comp2 InDL.mul hf hg (fun _ => Int.natCast_nonneg _)
    (fun _ => Int.natCast_nonneg _)
  exact inDL_of_eq h fun y => by funext i; simp

theorem inDL_natLen {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : NatInDL f) :
    NatInDL (fun y => bitLen (f y : ℤ)) := by
  have h := inDL_comp1 InDL.len hf (fun _ => Int.natCast_nonneg _)
  exact inDL_of_eq h fun y => by funext i; simp [lenZ]

/-- Complemented sign function `sgBar(x) = 1 - sgInt x` (Example 37). -/
@[expose] def sgBar (z : ℤ) : ℤ :=
  1 - sgInt z

/-- Conditional `if(x, y, z) = if 0 < x then y else z` (Example 31 & 37). -/
@[expose] def ifInt (x y z : ℤ) : ℤ :=
  y + sgBar x * (z - y)

theorem ifInt_eq_ite (x y z : ℤ) : ifInt x y z = if 0 < x then y else z := by
  unfold ifInt sgBar; rw [sgInt_eq]
  by_cases hx : 0 < x <;> simp [hx]

private def liftSgPoly {p : ℕ} : SgPoly (Fin p) → SgPoly (LinearODEVar 1 0 p)
  | .var k => .var (.inr (.inr (.inr k)))
  | .const c => .const c
  | .add a b => .add (liftSgPoly a) (liftSgPoly b)
  | .sub a b => .sub (liftSgPoly a) (liftSgPoly b)
  | .mul a b => .mul (liftSgPoly a) (liftSgPoly b)
  | .sg a => .sg (liftSgPoly a)

private theorem liftSgPoly_degInFin {p : ℕ} (P : SgPoly (Fin p)) :
    (liftSgPoly P).degInFin = 0 := by
  induction P with
  | var _ => rfl
  | const _ => rfl
  | add _ _ iha ihb => simp [liftSgPoly, SgPoly.degInFin_add, iha, ihb]
  | sub _ _ iha ihb => simp [liftSgPoly, SgPoly.degInFin_sub, iha, ihb]
  | mul _ _ iha ihb => simp [liftSgPoly, SgPoly.degInFin_mul, iha, ihb]
  | sg _ _ => rfl

private theorem liftSgPoly_eval {p : ℕ} (P : SgPoly (Fin p))
    (v : Fin 1 → ℤ) (hv : Fin 0 → ℤ) (t : ℕ) (y : Fin p → ℕ) :
    (liftSgPoly P).eval (Sum.elim v (mkLinearAuxEnv hv t y)) =
      P.eval (fun k => (y k : ℤ)) := by
  induction P with
  | var _ => rfl
  | const _ => rfl
  | add _ _ iha ihb => simp [liftSgPoly, SgPoly.eval_add, iha, ihb]
  | sub _ _ iha ihb => simp [liftSgPoly, SgPoly.eval_sub, iha, ihb]
  | mul _ _ iha ihb => simp [liftSgPoly, SgPoly.eval_mul, iha, ihb]
  | sg _ iha => simp [liftSgPoly, SgPoly.eval_sg, iha]

/-- Every `SgPoly` over input variables `Fin p` evaluated on `y : Fin p → ℕ` lies in `InDL1`
via a one-jump linear length-ODE evaluated at `t = 2`. -/
theorem inDL_of_sgPoly {p : ℕ} (P : SgPoly (Fin p)) :
    InDL1 (fun y : Fin p → ℕ => P.eval (fun k => (y k : ℤ))) := by
  let u : EssentiallyLinearODEData 1 0 p :=
    { A := fun _ _ => .const 0
      B := fun _ => liftSgPoly P
      hA_deg := fun _ _ => rfl
      hB_deg := fun _ => liftSgPoly_degInFin P }
  let h0 : (Fin (p + 1) → ℕ) → (Fin 0 → ℤ) := fun _ => 0
  have hode : InDL (fun q : Fin (p + 1) → ℕ =>
      lodeSol (fun t _ => lenZ (t : ℤ)) (fun _ => (0 : Fin 1 → ℤ))
        (fun v t y => u.evalRhs v (h0 (Fin.cons t y)) t y)
        (q 0) (q ∘ Fin.succ)) :=
    InDL.lengthODE u (InDL.zero (p := p) (k := 1)) (InDL.zero (p := p + 1) (k := 0))
  have htwo : NatInDL (fun _ : Fin p → ℕ => (2 : ℕ)) := by
    have hc := inDL_comp2 InDL.add (InDL.one (p := p)) (InDL.one (p := p))
      (fun _ => by decide) (fun _ => by decide)
    exact inDL_of_eq hc fun _ => by funext i; norm_num
  have hgArgs : ∀ j : Fin (p + 1),
      InDL (fun y (_ : Fin 1) =>
        (Fin.cons (2 : ℤ) (fun k : Fin p => (y k : ℤ)) : Fin (p + 1) → ℤ) j) := by
    intro j
    refine Fin.cases htwo (fun k => InDL.proj (p := p) k) j
  have hnn : ∀ j (y : Fin p → ℕ),
      0 ≤ (Fin.cons (2 : ℤ) (fun k : Fin p => (y k : ℤ)) : Fin (p + 1) → ℤ) j := by
    intro j y
    revert y
    cases j using Fin.cases with
    | zero => intro _; simp
    | succ k => intro y; simp
  have hcomp := InDL.comp hode hgArgs hnn
  refine inDL_of_eq hcomp fun y => ?_
  funext i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  have harg : (fun j : Fin (p + 1) =>
      ((Fin.cons (2 : ℤ) (fun k : Fin p => (y k : ℤ)) : Fin (p + 1) → ℤ) j).toNat) =
      Fin.cons 2 y := by
    funext j
    cases j using Fin.cases <;> rfl
  rw [harg]
  have hstep1 : lodeSol (fun t _ => lenZ (t : ℤ)) (fun _ => (0 : Fin 1 → ℤ))
      (fun v t y' => u.evalRhs v (h0 (Fin.cons t y')) t y') 1 y = fun _ => 0 := by
    funext j; fin_cases j
    have h10 : lenZ (1 : ℤ) - lenZ (0 : ℤ) = 0 := by decide
    simp [lodeSol_succ, lodeSol_zero, lodeStep_eq, h10]
  have hstep2 : lodeSol (fun t _ => lenZ (t : ℤ)) (fun _ => (0 : Fin 1 → ℤ))
      (fun v t y' => u.evalRhs v (h0 (Fin.cons t y')) t y') 2 y 0 =
      P.eval (fun k => (y k : ℤ)) := by
    have h12 : lenZ ((1 + 1 : ℕ) : ℤ) - lenZ ((1 : ℕ) : ℤ) = 1 := by decide
    have hev : u.evalRhs (fun _ => 0) (fun _ => 0) 1 y 0 = P.eval (fun k => (y k : ℤ)) := by
      simp only [EssentiallyLinearODEData.evalRhs_eq, EssentiallyLinearODEData.evalA_eq,
        EssentiallyLinearODEData.evalB_eq, u, Pi.add_apply, Matrix.mulVec, dotProduct,
        SgPoly.eval_const, zero_mul, Finset.sum_const_zero]
      rw [zero_add]
      exact liftSgPoly_eval P _ _ 1 y
    rw [show (2 : ℕ) = 1 + 1 from rfl, lodeSol_succ, lodeStep_eq, hstep1]
    simp only [zero_add]
    have h0eq : h0 (Fin.cons 1 y) = fun _ => 0 := rfl
    rw [h0eq, hev, h12, one_mul]
  have hsucc : Fin.cons 2 y ∘ Fin.succ = y := by funext k; rfl
  simpa only [Fin.cons_zero, hsucc] using hstep2

/-- Example 37: `sgBar(x) ∈ InDL`. -/
theorem inDL_sgBar : NatInDL (fun y : Fin 1 → ℕ => (sgBar (y 0)).toNat) := by
  have h := inDL_of_sgPoly (p := 1) (.sub (.const 1) (.sg (.var 0)))
  refine inDL_of_eq h fun y => ?_
  funext i
  by_cases hy : 0 < y 0 <;>
    simp [SgPoly.eval_sub, SgPoly.eval_const, SgPoly.eval_sg, SgPoly.eval_var, sgBar, sgInt_eq, hy]

/-- Example 37: `ifInt(x, y, z) ∈ InDL` on nonnegative `x, y, z : ℕ`. -/
theorem inDL_ifNat :
    NatInDL (fun v : Fin 3 → ℕ => if 0 < v 0 then v 1 else v 2) := by
  have h := inDL_of_sgPoly (p := 3)
    (.add (.mul (.sg (.var 0)) (.var 1)) (.mul (.sub (.const 1) (.sg (.var 0))) (.var 2)))
  refine inDL_of_eq h fun v => ?_
  funext i
  by_cases h0 : 0 < v 0 <;>
    simp [SgPoly.eval_add, SgPoly.eval_mul, SgPoly.eval_sub, SgPoly.eval_const,
      SgPoly.eval_sg, SgPoly.eval_var, sgInt_eq, h0]

/-- Constant natural numbers lie in `NatInDL`. -/
theorem inDL_const {p : ℕ} (c : ℕ) : NatInDL (fun _ : Fin p → ℕ => c) := by
  have h := inDL_of_sgPoly (p := p) (.const (c : ℤ))
  exact inDL_of_eq h fun _ => by funext i; simp [SgPoly.eval_const]

/-- Truncated natural-number subtraction `x - y` lies in `NatInDL`. -/
theorem inDL_natSub : NatInDL (fun v : Fin 2 → ℕ => v 0 - v 1) := by
  have P_sub : InDL1 (fun v : Fin 2 → ℕ =>
      (SgPoly.mul (.sg (.sub (.var 0) (.var 1))) (.sub (.var 0) (.var 1))).eval
        (fun k => (v k : ℤ))) :=
    inDL_of_sgPoly _
  refine inDL_of_eq P_sub fun v => ?_
  funext i
  simp only [SgPoly.eval_mul, SgPoly.eval_sg, SgPoly.eval_sub, SgPoly.eval_var]
  by_cases hlt : v 1 < v 0
  · have hpos : 0 < (v 0 : ℤ) - (v 1 : ℤ) := by omega
    simp only [sgInt_eq, hpos, ↓reduceIte, one_mul]
    omega
  · have hnpos : ¬ 0 < (v 0 : ℤ) - (v 1 : ℤ) := by omega
    simp only [sgInt_eq, hnpos, ↓reduceIte, zero_mul]
    have heq : v 0 - v 1 = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hlt)
    simp [heq]

/-- Example 37: `max(x, y) ∈ NatInDL`. -/
theorem inDL_maxNat : NatInDL (fun v : Fin 2 → ℕ => max (v 0) (v 1)) := by
  have h := inDL_of_sgPoly (p := 2)
    (.add (.var 0) (.mul (.sg (.sub (.var 1) (.var 0))) (.sub (.var 1) (.var 0))))
  refine inDL_of_eq h fun v => ?_
  funext i
  simp only [SgPoly.eval_add, SgPoly.eval_mul, SgPoly.eval_sg, SgPoly.eval_sub, SgPoly.eval_var]
  by_cases hlt : v 0 < v 1
  · have hpos : 0 < (v 1 : ℤ) - (v 0 : ℤ) := by omega
    simp only [sgInt_eq, hpos, ↓reduceIte, one_mul]
    omega
  · have hnpos : ¬ 0 < (v 1 : ℤ) - (v 0 : ℤ) := by omega
    simp only [sgInt_eq, hnpos, ↓reduceIte, zero_mul]
    omega

/-- Example 37: `min(x, y) ∈ NatInDL`. -/
theorem inDL_minNat : NatInDL (fun v : Fin 2 → ℕ => min (v 0) (v 1)) := by
  have h := inDL_of_sgPoly (p := 2)
    (.add (.var 1) (.mul (.sg (.sub (.var 1) (.var 0))) (.sub (.var 0) (.var 1))))
  refine inDL_of_eq h fun v => ?_
  funext i
  simp only [SgPoly.eval_add, SgPoly.eval_mul, SgPoly.eval_sg, SgPoly.eval_sub, SgPoly.eval_var]
  by_cases hlt : v 0 < v 1
  · have hpos : 0 < (v 1 : ℤ) - (v 0 : ℤ) := by omega
    simp only [sgInt_eq, hpos, ↓reduceIte, one_mul]
    omega
  · have hnpos : ¬ 0 < (v 1 : ℤ) - (v 0 : ℤ) := by omega
    simp only [sgInt_eq, hnpos, ↓reduceIte, zero_mul]
    omega

/-- Equality test `decide (x = y)` (as `0` or `1`) lies in `NatInDL`. -/
theorem inDL_eqNat : NatInDL (fun v : Fin 2 → ℕ => if v 0 = v 1 then 1 else 0) := by
  have h := inDL_of_sgPoly (p := 2)
    (.sub (.const 1) (.add (.sg (.sub (.var 0) (.var 1))) (.sg (.sub (.var 1) (.var 0)))))
  refine inDL_of_eq h fun v => ?_
  funext i
  simp only [SgPoly.eval_sub, SgPoly.eval_const, SgPoly.eval_add, SgPoly.eval_sg, SgPoly.eval_var]
  by_cases h0 : v 0 = v 1
  · simp [h0, sgInt_eq]
  · have hcases : v 0 < v 1 ∨ v 1 < v 0 := Nat.lt_or_gt.mp h0
    rcases hcases with hlt | hgt
    · have h1 : sgInt ((v 0 : ℤ) - (v 1 : ℤ)) = 0 := by simp [sgInt_eq]; omega
      have h2 : sgInt ((v 1 : ℤ) - (v 0 : ℤ)) = 1 := by simp [sgInt_eq]; omega
      simp [h0, h1, h2]
    · have h1 : sgInt ((v 0 : ℤ) - (v 1 : ℤ)) = 1 := by simp [sgInt_eq]; omega
      have h2 : sgInt ((v 1 : ℤ) - (v 0 : ℤ)) = 0 := by simp [sgInt_eq]; omega
      simp [h0, h1, h2]

private theorem lenZ_intSucc_cases (x : ℕ) :
    (lenZ ((x + 1 : ℕ) : ℤ) - lenZ (x : ℤ) = 0 ∧
      bitLen ((x + 1 : ℕ) : ℤ) = bitLen (x : ℤ)) ∨
    (lenZ ((x + 1 : ℕ) : ℤ) - lenZ (x : ℤ) = 1 ∧
      bitLen ((x + 1 : ℕ) : ℤ) = bitLen (x : ℤ) + 1) := by
  have hdiff : bitLen ((x + 1 : ℕ) : ℤ) = bitLen (x : ℤ) ∨
      bitLen ((x + 1 : ℕ) : ℤ) = bitLen (x : ℤ) + 1 := by
    by_cases hx0 : x = 0
    · subst hx0; decide
    · have hb1 : bitLen (x : ℤ) = x.size := bitLen_eq_size_of_ne_zero hx0
      have hb2 : bitLen ((x + 1 : ℕ) : ℤ) = (x + 1).size :=
        bitLen_eq_size_of_ne_zero (Nat.succ_ne_zero x)
      rw [hb1, hb2]
      have hle1 : x.size ≤ (x + 1).size := Nat.size_le_size (Nat.le_succ x)
      have hle2 : (x + 1).size ≤ x.size + 1 := by
        have h1 : (x + 1).size ≤ max x.size 1 + 1 := Nat.size_add_le_max x 1
        have hxpos : 1 ≤ x.size := Nat.lt_size.mpr (by omega)
        omega
      omega
  rcases hdiff with heq | hsucc
  · left
    refine ⟨?_, heq⟩
    rw [lenZ, lenZ, heq, sub_self]
  · right
    refine ⟨?_, hsucc⟩
    rw [lenZ, lenZ, hsucc, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]

/-- Example 37: `x ↦ 2 ^ bitLen x` lies in `NatInDL`. -/
theorem inDL_twoPowBitLen : NatInDL (fun y : Fin 1 → ℕ => 2 ^ bitLen (y 0 : ℤ)) := by
  let u' : EssentiallyLinearODEData 1 0 0 :=
    { A := fun _ _ => .const 1
      B := fun _ => .const 0
      hA_deg := fun _ _ => rfl
      hB_deg := fun _ => rfl }
  have heval : ∀ v : Fin 1 → ℤ, ∀ h0 : Fin 0 → ℤ, ∀ x : ℕ, ∀ y : Fin 0 → ℕ,
      u'.evalRhs v h0 x y 0 = v 0 := by
    intro v h0 x y
    simp [EssentiallyLinearODEData.evalRhs_eq, EssentiallyLinearODEData.evalA_eq,
      EssentiallyLinearODEData.evalB_eq, u', Matrix.mulVec, dotProduct, SgPoly.eval_const]
  let g0 : (Fin 0 → ℕ) → (Fin 1 → ℤ) := fun _ _ => (2 : ℤ)
  let h0 : (Fin 1 → ℕ) → (Fin 0 → ℤ) := fun _ => 0
  have hg0 : InDL g0 := inDL_const (p := 0) 2
  have hh0 : InDL h0 := InDL.zero (p := 1) (k := 0)
  have hode := InDL.lengthODE u' hg0 hh0
  have hdiag : ∀ x : ℕ,
      lodeSol (fun t _ => lenZ (t : ℤ)) g0 (fun v t y => u'.evalRhs v (h0 (Fin.cons t y)) t y)
        x Fin.elim0 0 = ((2 ^ bitLen (x : ℤ) : ℕ) : ℤ) := by
    intro x
    induction x with
    | zero => decide
    | succ x ih =>
      simp only [lodeSol_succ, lodeStep_eq, heval, ih]
      rcases lenZ_intSucc_cases x with ⟨hd, hb⟩ | ⟨hd, hb⟩
      · rw [hd, hb]
        ring
      · rw [hd, hb, Nat.pow_succ, mul_two]
        push_cast
        ring
  have hf := InDL.comp hode (fun _ : Fin 1 => InDL.proj (p := 1) 0)
    (fun _ _ => Int.natCast_nonneg _)
  refine inDL_of_eq hf fun y => ?_
  funext i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  have h0arg : ((fun _ : Fin 1 => ((y 0 : ℤ)).toNat) 0) = y 0 := rfl
  have hsucc : (fun _ : Fin 1 => ((y 0 : ℤ)).toNat) ∘ Fin.succ = Fin.elim0 :=
    funext fun q => Fin.elim0 q
  change lodeSol (fun t _ => lenZ (t : ℤ)) g0
    (fun v t y' => u'.evalRhs v (h0 (Fin.cons t y')) t y')
    ((fun _ : Fin 1 => ((y 0 : ℤ)).toNat) 0)
    ((fun _ : Fin 1 => ((y 0 : ℤ)).toNat) ∘ Fin.succ) 0 =
    ((2 ^ bitLen (y 0 : ℤ) : ℕ) : ℤ)
  rw [h0arg, hsucc]
  exact hdiag (y 0)

/-- Example 37: `(x, y) ↦ 2 ^ (bitLen x * bitLen y)` lies in `NatInDL`. -/
theorem inDL_twoPowBitLenMul :
    NatInDL (fun v : Fin 2 → ℕ => 2 ^ (bitLen (v 0 : ℤ) * bitLen (v 1 : ℤ))) := by
  let u : EssentiallyLinearODEData 1 1 1 :=
    { A := fun _ _ => .sub (.var (.inr (.inl 0))) (.const 1)
      B := fun _ => .const 0
      hA_deg := fun _ _ => by simp [SgPoly.degInFin_sub, SgPoly.degInFin_var_inr,
        SgPoly.degInFin_const]
      hB_deg := fun _ => rfl }
  have heval : ∀ (v : Fin 1 → ℤ) (hv : Fin 1 → ℤ) (t : ℕ) (y : Fin 1 → ℕ),
      u.evalRhs v hv t y 0 = (hv 0 - 1) * v 0 := by
    intro v hv t y
    simp [EssentiallyLinearODEData.evalRhs_eq, EssentiallyLinearODEData.evalA_eq,
      EssentiallyLinearODEData.evalB_eq, u, Matrix.mulVec, dotProduct,
      SgPoly.eval_sub, SgPoly.eval_var, SgPoly.eval_const, mkLinearAuxEnv_inl]
  let gFun : (Fin 1 → ℕ) → (Fin 1 → ℤ) := fun y _ => ((2 ^ bitLen (y 0 : ℤ) : ℕ) : ℤ)
  let hFun : (Fin 2 → ℕ) → (Fin 1 → ℤ) := fun q _ => ((2 ^ bitLen (q 1 : ℤ) : ℕ) : ℤ)
  have hG : InDL gFun := inDL_twoPowBitLen
  have hH : InDL hFun := by
    have hc := InDL.comp (inDL_twoPowBitLen) (fun _ : Fin 1 => InDL.proj (p := 2) 1)
      (fun _ _ => Int.natCast_nonneg _)
    exact inDL_of_eq hc fun q => by funext i; rfl
  have hode := InDL.lengthODE u hG hH
  have hdiag : ∀ (x : ℕ) (y : Fin 1 → ℕ),
      lodeSol (fun t _ => lenZ (t : ℤ)) gFun
        (fun v t y' => u.evalRhs v (hFun (Fin.cons t y')) t y')
        x y 0 = ((2 ^ (bitLen (x : ℤ) * bitLen (y 0 : ℤ)) : ℕ) : ℤ) := by
    intro x y
    induction x with
    | zero => simp [gFun]
    | succ x ih =>
      simp only [lodeSol_succ, lodeStep_eq, heval, ih]
      have hcons1 : hFun (Fin.cons x y) 0 = ((2 ^ bitLen (y 0 : ℤ) : ℕ) : ℤ) := rfl
      rw [hcons1]
      rcases lenZ_intSucc_cases x with ⟨hd, hb⟩ | ⟨hd, hb⟩
      · rw [hd, hb]
        ring
      · rw [hd, hb, Nat.add_mul, Nat.one_mul, Nat.pow_add, mul_comm (2 ^ _)]
        push_cast
        ring
  refine inDL_of_eq hode fun v => ?_
  funext i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  have h1 : (v ∘ Fin.succ : Fin 1 → ℕ) 0 = v 1 := rfl
  dsimp only
  rw [← h1]
  exact hdiag (v 0) (v ∘ Fin.succ)

/-! ### Soundness Direction of Theorem 38 (`DL ⊆ FPTIME`) -/

/-- Every function in `InDL` is computable in polynomial time on binary-encoded natural inputs
and binary-encoded integer outputs (the `⊆` direction of Theorem 38). -/
theorem inDL_subset_computableInPolyTime :
    ∀ {p k : ℕ} {f : (Fin p → ℕ) → (Fin k → ℤ)},
      InDL f → ComputableInPolyTime f (encPi encNat) (encPi encIntBin) := by
  intro p k f hf
  induction hf with
  | @zero p k =>
    exact ComputableInPolyTime.pi fun _ => const 0
  | @one p =>
    exact ComputableInPolyTime.pi fun _ => const 1
  | @proj p i =>
    exact ComputableInPolyTime.pi fun _ => intBin_natCast.comp (pi_apply encNat i)
  | len =>
    exact ComputableInPolyTime.pi fun _ =>
      lenZ_nat_computableInPolyTime.comp (pi_apply encNat 0)
  | add =>
    exact ComputableInPolyTime.pi fun _ =>
      (intBin_natCast.comp (pi_apply encNat 0)).intBin_add'
        (intBin_natCast.comp (pi_apply encNat 1))
  | sub =>
    exact ComputableInPolyTime.pi fun _ =>
      (intBin_natCast.comp (pi_apply encNat 0)).intBin_sub'
        (intBin_natCast.comp (pi_apply encNat 1))
  | mul =>
    exact ComputableInPolyTime.pi fun _ =>
      (intBin_natCast.comp (pi_apply encNat 0)).intBin_mul'
        (intBin_natCast.comp (pi_apply encNat 1))
  | sg =>
    exact ComputableInPolyTime.pi fun _ =>
      intBin_sgInt.comp (intBin_natCast.comp (pi_apply encNat 0))
  | @vec p k f _ ih =>
    exact ComputableInPolyTime.pi fun i => (pi_apply encIntBin 0).comp (ih i)
  | @coord p k f i _ ih =>
    exact ComputableInPolyTime.pi fun _ => (pi_apply encIntBin i).comp ih
  | @comp p m k f g _ _ _ ihf ihg =>
    have hargs : ComputableInPolyTime (fun y : Fin p → ℕ => fun j : Fin m => (g j y).toNat)
        (encPi (Index := Fin p) encNat) (encPi (Index := Fin m) encNat) :=
      ComputableInPolyTime.pi fun j =>
        intBin_toNat.comp ((pi_apply encIntBin 0).comp (ihg j))
    exact ihf.comp hargs
  | @lengthODE p d m u g h _ _ ihg ihh =>
    have hh' : ComputableInPolyTime
        (fun q : ℕ × (Fin p → ℕ) => h (Fin.cons q.1 q.2))
        (encPair encNat (encPi (Index := Fin p) encNat)) (encPi (Index := Fin m) encIntBin) := by
      have hcons : ComputableInPolyTime
          (fun q : ℕ × (Fin p → ℕ) => Fin.cons q.1 q.2)
          (encPair encNat (encPi (Index := Fin p) encNat))
          (encPi (Index := Fin (p + 1)) encNat) := by
        refine ComputableInPolyTime.pi fun j => ?_
        refine Fin.cases (fst encNat (encPi (Index := Fin p) encNat)) (fun k => ?_) j
        exact (pi_apply encNat k).comp (snd encNat (encPi (Index := Fin p) encNat))
      exact ihh.comp hcons
    have hsol := computableInPolyTime_linearLengthODE u g
      (fun t y => h (Fin.cons t y))
      (lodeSol (fun t _ => lenZ (t : ℤ)) g (fun v t y => u.evalRhs v (h (Fin.cons t y)) t y))
      ⟨fun _ => rfl, fun _ _ => rfl⟩ ihg hh'
    have hq : ComputableInPolyTime (fun q : Fin (p + 1) → ℕ => (q 0, q ∘ Fin.succ))
        (encPi (Index := Fin (p + 1)) encNat)
        (encPair encNat (encPi (Index := Fin p) encNat)) :=
      (pi_apply encNat 0).prod
        (ComputableInPolyTime.pi fun k => pi_apply encNat k.succ)
    exact hsol.comp hq

/-- Scalar specialization of soundness: any `NatInDL` function is `ComputableInPolyTime`
from `encPi encNat` to `encNat`. -/
theorem natInDL_subset_computableInPolyTime {p : ℕ} {f : (Fin p → ℕ) → ℕ}
    (hf : NatInDL f) :
    ComputableInPolyTime f (encPi encNat) encNat :=
  intBin_toNat.comp ((pi_apply encIntBin 0).comp (inDL_subset_computableInPolyTime hf))

end Papers.lipics_mfcs_2019_23

