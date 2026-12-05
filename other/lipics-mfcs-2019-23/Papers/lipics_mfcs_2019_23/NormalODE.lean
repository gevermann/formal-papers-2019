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

public import Papers.lipics_mfcs_2019_23.Characterizations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Normal Linear `L`-ODEs, Remark 41, and Theorem 40 (Section 6, Part 3)

Formalizes the normal linear ODE fragment of Section 6 of Bournez and Durand (MFCS 2019):
- Definition 39 (`IsNormalInit`, `IsNormalLinearLODE`, `IsNormalLinearLengthODE`).
- Remark 41 (`InNormalDL`, `inNormalDL_iff_inDL`): restricting ODE schemes in `DL` to normal
  linear length-ODEs preserves the class `DL = FPTIME`.
- Repaired Theorem 40 (`fptime_iff_normalLinearLengthODE_exp`): a function `f : (Fin p → ℕ) → ℤ`
  is in `FPTIME` iff `f y = g (2 ^ ((∑ j, bitLen (y j) + 2) ^ c)) y 0` for a normal linear
  length-ODE `g`.

See `NormalODELowerBound` for the polynomial-interval lower bound refuting the literal
`ℓ(y)^c` clock phrasing of Theorem 40 (`not_fptime_iff_normalLinearLengthODE_literal`).
-/

public section

namespace Papers.lipics_mfcs_2019_23

open Turing.MultiTapeTM ComputableInPolyTime Cslib

/-! ### Normal Linear `L`-ODEs (Definition 39) -/

/-- A function `v : (Fin p → ℕ) → (Fin d → ℤ)` is a normal initial condition (Definition 39)
if each coordinate is either a constant or a projection (covering the identity when `d = p`). -/
@[expose] def IsNormalInit {p d : ℕ} (v : (Fin p → ℕ) → (Fin d → ℤ)) : Prop :=
  ∀ i : Fin d, (∃ c : ℤ, ∀ y, v y i = c) ∨ (∃ j : Fin p, ∀ y, v y i = (y j : ℤ))

/-- A function `g` is definable by a normal linear `L`-ODE (Definition 39) if it solves an
essentially linear `L`-IVP with `m = 0` auxiliary inputs and normal initial condition `v`. -/
@[expose] def IsNormalLinearLODE {p d : ℕ} (L : ℕ → (Fin p → ℕ) → ℤ)
    (g : ℕ → (Fin p → ℕ) → (Fin d → ℤ)) : Prop :=
  ∃ (u : EssentiallyLinearODEData d 0 p) (v : (Fin p → ℕ) → (Fin d → ℤ)),
    IsNormalInit v ∧ IsLinearLODE L u v (fun _ _ => 0) g

/-- Specialization of Definition 39 to `L(x, y) = lenZ x` (normal linear length-ODE). -/
@[expose] def IsNormalLinearLengthODE {p d : ℕ}
    (g : ℕ → (Fin p → ℕ) → (Fin d → ℤ)) : Prop :=
  IsNormalLinearLODE (fun t _ => lenZ (t : ℤ)) g

theorem isNormalInit_computableInPolyTime {p d : ℕ} {v : (Fin p → ℕ) → (Fin d → ℤ)}
    (hv : IsNormalInit v) :
    ComputableInPolyTime v (encPi encNat) (encPi encIntBin) := by
  refine ComputableInPolyTime.pi fun i => ?_
  rcases hv i with ⟨c, hc⟩ | ⟨j, hj⟩
  · exact (const c).of_enc_eq fun y => congrArg encIntBin (hc y)
  · exact (intBin_natCast.comp (pi_apply encNat j)).of_enc_eq fun y =>
      congrArg encIntBin (hj y)

theorem inDL_of_normalInit {p d : ℕ} {v : (Fin p → ℕ) → (Fin d → ℤ)}
    (hv : IsNormalInit v) : InDL v := by
  refine InDL.vec fun i => ?_
  rcases hv i with ⟨c, hc⟩ | ⟨j, hj⟩
  · refine inDL_of_eq (inDL_of_sgPoly (p := p) (.const c)) fun y => ?_
    funext _; simp [SgPoly.eval_const, hc y]
  · refine inDL_of_eq (InDL.proj (p := p) j) fun y => ?_
    funext _; simp [hj y]

theorem rmSimInit_isNormal (k p : ℕ) : IsNormalInit (rmSimInit k p) := by
  intro i
  by_cases hi0 : i.val = 0
  · left; refine ⟨0, fun y => by simp [rmSimInit_eq, hi0]⟩
  · by_cases hip : i.val ≤ p
    · right; refine ⟨⟨i.val - 1, by omega⟩, fun y => by simp [rmSimInit_eq, hi0, hip]⟩
    · left; refine ⟨0, fun y => by simp [rmSimInit_eq, hi0, hip]⟩

/-! ### Normal `DL` Equivalence (Remark 41) -/

/-- The class of functions definable by closing `{0, 1, π_i^p, ℓ, +, -, ×, sg}` under
nonnegative composition and *normal* linear length-ODE schemes (Remark 41). -/
inductive InNormalDL : ∀ {p k : ℕ}, ((Fin p → ℕ) → (Fin k → ℤ)) → Prop
  | zero {p k : ℕ} : InNormalDL (fun _ : Fin p → ℕ => (0 : Fin k → ℤ))
  | one {p : ℕ} : InNormalDL (fun _ : Fin p → ℕ => fun _ : Fin 1 => (1 : ℤ))
  | proj {p : ℕ} (i : Fin p) : InNormalDL (fun y : Fin p → ℕ => fun _ : Fin 1 => (y i : ℤ))
  | len : InNormalDL (fun y : Fin 1 → ℕ => fun _ : Fin 1 => lenZ (y 0 : ℤ))
  | add : InNormalDL (fun y : Fin 2 → ℕ => fun _ : Fin 1 => (y 0 : ℤ) + (y 1 : ℤ))
  | sub : InNormalDL (fun y : Fin 2 → ℕ => fun _ : Fin 1 => (y 0 : ℤ) - (y 1 : ℤ))
  | mul : InNormalDL (fun y : Fin 2 → ℕ => fun _ : Fin 1 => (y 0 : ℤ) * (y 1 : ℤ))
  | sg : InNormalDL (fun y : Fin 1 → ℕ => fun _ : Fin 1 => sgInt (y 0 : ℤ))
  | vec {p k : ℕ} {f : Fin k → (Fin p → ℕ) → ℤ} :
      (∀ i, InNormalDL (fun y (_ : Fin 1) => f i y)) → InNormalDL (fun y i => f i y)
  | coord {p k : ℕ} {f : (Fin p → ℕ) → (Fin k → ℤ)} (i : Fin k) :
      InNormalDL f → InNormalDL (fun y (_ : Fin 1) => f y i)
  | comp {p m k : ℕ} {f : (Fin m → ℕ) → (Fin k → ℤ)} {g : Fin m → (Fin p → ℕ) → ℤ} :
      InNormalDL f → (∀ j, InNormalDL (fun y (_ : Fin 1) => g j y)) → (∀ j y, 0 ≤ g j y) →
      InNormalDL (fun y => f (fun j => (g j y).toNat))
  | normalLengthODE {p d : ℕ} (u : EssentiallyLinearODEData d 0 p)
      {v : (Fin p → ℕ) → (Fin d → ℤ)} :
      IsNormalInit v →
      InNormalDL (fun q : Fin (p + 1) → ℕ =>
        lodeSol (fun t _ => lenZ (t : ℤ)) v
          (fun s t y => u.evalRhs s Fin.elim0 t y)
          (q 0) (q ∘ Fin.succ))

/-- Natural-number version of `InNormalDL`. -/
@[expose] def NatInNormalDL {p : ℕ} (f : (Fin p → ℕ) → ℕ) : Prop :=
  InNormalDL (fun y (_ : Fin 1) => (f y : ℤ))

private theorem inNormalDL_of_eq {p k : ℕ} {f g : (Fin p → ℕ) → (Fin k → ℤ)}
    (hf : InNormalDL f) (hfg : ∀ y, f y = g y) : InNormalDL g :=
  (funext hfg : f = g) ▸ hf

private theorem inNormalDL_comp1 {p : ℕ} {f : (Fin 1 → ℕ) → ℤ} {g : (Fin p → ℕ) → ℤ}
    (hf : InNormalDL (fun y (_ : Fin 1) => f y))
    (hg : InNormalDL (fun y (_ : Fin 1) => g y)) (hnn : ∀ y, 0 ≤ g y) :
    InNormalDL (fun y (_ : Fin 1) => f (fun _ => (g y).toNat)) := by
  have hc := InNormalDL.comp hf (fun _ : Fin 1 => hg) (fun _ y => hnn y)
  exact inNormalDL_of_eq hc fun y => by funext i; fin_cases i; rfl

private theorem inNormalDL_comp2 {p : ℕ} {f : (Fin 2 → ℕ) → ℤ} {g₁ g₂ : (Fin p → ℕ) → ℤ}
    (hf : InNormalDL (fun y (_ : Fin 1) => f y))
    (hg₁ : InNormalDL (fun y (_ : Fin 1) => g₁ y))
    (hg₂ : InNormalDL (fun y (_ : Fin 1) => g₂ y))
    (hnn₁ : ∀ y, 0 ≤ g₁ y) (hnn₂ : ∀ y, 0 ≤ g₂ y) :
    InNormalDL (fun y (_ : Fin 1) => f ![((g₁ y).toNat), ((g₂ y).toNat)]) := by
  have hg : ∀ j : Fin 2, InNormalDL (fun y (_ : Fin 1) => ![g₁ y, g₂ y] j) :=
    Fin.cases hg₁ (Fin.cases hg₂ finZeroElim)
  have hnn : ∀ j y, 0 ≤ ![g₁ y, g₂ y] j := fun j y => by
    fin_cases j
    · exact hnn₁ y
    · exact hnn₂ y
  have hc := InNormalDL.comp hf hg hnn
  refine inNormalDL_of_eq hc fun y => ?_
  funext i; fin_cases i
  congr 1; funext j; fin_cases j <;> rfl

private theorem inNormalDL_const {p : ℕ} (c : ℕ) :
    NatInNormalDL (fun _ : Fin p → ℕ => c) := by
  induction c with
  | zero => exact inNormalDL_of_eq (InNormalDL.zero (p := p) (k := 1)) fun _ => rfl
  | succ c ih =>
    have hc := inNormalDL_comp2 InNormalDL.add ih (InNormalDL.one (p := p))
      (fun _ => Int.natCast_nonneg _) (fun _ => by decide)
    exact inNormalDL_of_eq hc fun _ => by funext i; simp

private theorem inNormalDL_natAdd {p : ℕ} {f g : (Fin p → ℕ) → ℕ}
    (hf : NatInNormalDL f) (hg : NatInNormalDL g) : NatInNormalDL (fun y => f y + g y) := by
  have h := inNormalDL_comp2 InNormalDL.add hf hg
    (fun _ => Int.natCast_nonneg _) (fun _ => Int.natCast_nonneg _)
  exact inNormalDL_of_eq h fun y => by funext i; simp

private theorem inNormalDL_natMul {p : ℕ} {f g : (Fin p → ℕ) → ℕ}
    (hf : NatInNormalDL f) (hg : NatInNormalDL g) : NatInNormalDL (fun y => f y * g y) := by
  have h := inNormalDL_comp2 InNormalDL.mul hf hg
    (fun _ => Int.natCast_nonneg _) (fun _ => Int.natCast_nonneg _)
  exact inNormalDL_of_eq h fun y => by funext i; simp

private theorem lenZ_intSucc_cases_n (x : ℕ) :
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
    rw [lenZ_eq, lenZ_eq, heq, sub_self]
  · right
    refine ⟨?_, hsucc⟩
    rw [lenZ_eq, lenZ_eq, hsucc, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]

private theorem inNormalDL_pow_bitLenPred :
    NatInNormalDL (fun q : Fin 2 → ℕ => (q 1) ^ (bitLen (q 0 : ℤ) - 1)) := by
  let u : EssentiallyLinearODEData 1 0 1 :=
    { A := fun _ _ => .sub (.var (.inr (.inr (.inr 0)))) (.const 1)
      B := fun _ => .const 0
      hA_deg := fun _ _ => by simp [SgPoly.degInFin_var_inr, SgPoly.degInFin_const,
        SgPoly.degInFin_sub]
      hB_deg := fun _ => rfl }
  let v0 : (Fin 1 → ℕ) → (Fin 1 → ℤ) := fun _ _ => 1
  have hv0 : IsNormalInit v0 := fun _ => .inl ⟨1, fun _ => rfl⟩
  have hode := InNormalDL.normalLengthODE u hv0
  have heval : ∀ (s : Fin 1 → ℤ) (t : ℕ) (y : Fin 1 → ℕ),
      u.evalRhs s Fin.elim0 t y 0 = ((y 0 : ℤ) - 1) * s 0 := by
    intro s t y
    simp [EssentiallyLinearODEData.evalRhs_eq, EssentiallyLinearODEData.evalA_eq,
      EssentiallyLinearODEData.evalB_eq, u, Matrix.mulVec, dotProduct, SgPoly.eval_var,
        SgPoly.eval_const, SgPoly.eval_sub, mkLinearAuxEnv_inr_inr]
  have hdiag : ∀ (x : ℕ) (y : Fin 1 → ℕ),
      lodeSol (fun t _ => lenZ (t : ℤ)) v0
        (fun s t y' => u.evalRhs s Fin.elim0 t y') x y 0 =
      (((y 0) ^ (bitLen (x : ℤ) - 1) : ℕ) : ℤ) := by
    intro x y
    induction x with
    | zero => simp [v0]
    | succ x ih =>
      simp only [lodeSol_succ, lodeStep_eq, heval, ih]
      rcases lenZ_intSucc_cases_n x with ⟨hd, hb⟩ | ⟨hd, hb⟩
      · rw [hd, hb]; ring
      · have hpos : 1 ≤ bitLen (x : ℤ) := bitLen_pos _
        have hsub : bitLen ((x + 1 : ℕ) : ℤ) - 1 = (bitLen (x : ℤ) - 1) + 1 := by omega
        rw [hd, hsub, Nat.pow_succ']
        push_cast
        ring
  refine inNormalDL_of_eq hode fun q => ?_
  funext i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  have h1 : (q ∘ Fin.succ : Fin 1 → ℕ) 0 = q 1 := rfl
  dsimp only
  rw [hdiag (q 0) (q ∘ Fin.succ), h1]

private theorem inNormalDL_twoPowBitLen :
    NatInNormalDL (fun y : Fin 1 → ℕ => 2 ^ bitLen (y 0 : ℤ)) := by
  have hc := inNormalDL_comp2 inNormalDL_pow_bitLenPred
    (InNormalDL.proj (p := 1) 0) (inNormalDL_const (p := 1) 2)
    (fun _ => Int.natCast_nonneg _) (fun _ => Int.natCast_nonneg _)
  have hc' : NatInNormalDL (fun y : Fin 1 → ℕ => 2 ^ (bitLen (y 0 : ℤ) - 1)) :=
    inNormalDL_of_eq hc fun y => by
      funext i
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.toNat_natCast]
  have hmul := inNormalDL_natMul (inNormalDL_const (p := 1) 2) hc'
  refine inNormalDL_of_eq hmul fun y => ?_
  funext i
  have hpos : 1 ≤ bitLen (y 0 : ℤ) := bitLen_pos _
  have heq : 2 * 2 ^ (bitLen (y 0 : ℤ) - 1) = 2 ^ bitLen (y 0 : ℤ) := by
    rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
  simp [heq]

private theorem inNormalDL_prodTwoPow (n : ℕ) : NatInNormalDL (prodTwoPow n) := by
  induction n with
  | zero => exact inNormalDL_const 1
  | succ n ih =>
    have h1 : NatInNormalDL (fun y : Fin (n + 1) → ℕ => prodTwoPow n (fun j => y j.castSucc)) := by
      have hc := InNormalDL.comp ih (fun j : Fin n => InNormalDL.proj (p := n + 1) j.castSucc)
        (fun _ _ => Int.natCast_nonneg _)
      exact inNormalDL_of_eq hc fun y => by funext i; rfl
    have h2 : NatInNormalDL (fun y : Fin (n + 1) → ℕ => 2 ^ bitLen (y (Fin.last n) : ℤ)) := by
      have hc := inNormalDL_comp1 inNormalDL_twoPowBitLen
        (InNormalDL.proj (p := n + 1) (Fin.last n)) (fun _ => Int.natCast_nonneg _)
      exact inNormalDL_of_eq hc fun y => by funext i; rfl
    exact inNormalDL_natMul h1 h2

private theorem inNormalDL_rmTimeClock (p c : ℕ) : NatInNormalDL (rmTimeClock p c) := by
  have hbase : NatInNormalDL (fun y : Fin p → ℕ => 2 * (2 * prodTwoPow p y)) :=
    inNormalDL_natMul (inNormalDL_const 2)
      (inNormalDL_natMul (inNormalDL_const 2) (inNormalDL_prodTwoPow p))
  induction c with
  | zero => exact inNormalDL_const 2
  | succ c ih =>
    have hc := inNormalDL_comp2 inNormalDL_pow_bitLenPred ih hbase
      (fun _ => Int.natCast_nonneg _) (fun _ => Int.natCast_nonneg _)
    have hc' : NatInNormalDL
        (fun y : Fin p → ℕ => (2 * (2 * prodTwoPow p y)) ^ (bitLen (rmTimeClock p c y : ℤ) - 1)) :=
      inNormalDL_of_eq hc fun y => by
        funext i
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.toNat_natCast]
    have hpow := inNormalDL_natMul hc' hbase
    refine inNormalDL_of_eq hpow fun y => ?_
    funext i
    have h2S : 2 * (2 * prodTwoPow p y) = 2 ^ bitLen ((2 * prodTwoPow p y : ℕ) : ℤ) := by
      rw [bitLen_two_mul_prodTwoPow, prodTwoPow_eq]
      ring
    have h1 : 1 ≤ bitLen (rmTimeClock p c y : ℤ) := bitLen_pos _
    have hexp : bitLen ((2 * prodTwoPow p y : ℕ) : ℤ) * (bitLen (rmTimeClock p c y : ℤ) - 1) +
        bitLen ((2 * prodTwoPow p y : ℕ) : ℤ) =
        bitLen ((2 * prodTwoPow p y : ℕ) : ℤ) * bitLen (rmTimeClock p c y : ℤ) := by
      calc bitLen ((2 * prodTwoPow p y : ℕ) : ℤ) * (bitLen (rmTimeClock p c y : ℤ) - 1) +
            bitLen ((2 * prodTwoPow p y : ℕ) : ℤ)
          = bitLen ((2 * prodTwoPow p y : ℕ) : ℤ) *
              ((bitLen (rmTimeClock p c y : ℤ) - 1) + 1) := by ring
        _ = bitLen ((2 * prodTwoPow p y : ℕ) : ℤ) * bitLen (rmTimeClock p c y : ℤ) := by
            rw [Nat.sub_add_cancel h1]
    have hnat : (2 * (2 * prodTwoPow p y)) ^ (bitLen (rmTimeClock p c y : ℤ) - 1) *
        (2 * (2 * prodTwoPow p y)) = rmTimeClock p (c + 1) y := by
      rw [h2S, ← pow_mul, ← pow_add, hexp, rmTimeClock_succ]
    simp [hnat]

private theorem natInNormalDL_of_rmComputableInPolyTime {p : ℕ} {f : (Fin p → ℕ) → ℕ}
    (hf : RMComputableInPolyTime f) : NatInNormalDL f := by
  rcases hf with ⟨k, hp, prog, c, hcomp⟩
  have hode := InNormalDL.normalLengthODE (rmSimODE k p prog) (rmSimInit_isNormal k p)
  have hcoord := InNormalDL.coord 0 hode
  let argVec : (Fin p → ℕ) → Fin (p + 1) → ℤ :=
    fun y => Fin.cons (rmTimeClock p c y : ℤ) (fun i : Fin p => (y i : ℤ))
  have hargs : ∀ j : Fin (p + 1), InNormalDL (fun y (_ : Fin 1) => argVec y j) :=
    fun j => Fin.cases (inNormalDL_rmTimeClock p c) (fun i => InNormalDL.proj i) j
  have hnn : ∀ j y, 0 ≤ argVec y j := by
    intro j y
    cases j using Fin.cases with
    | zero => simp [argVec]
    | succ i => simp [argVec]
  have hsub := InNormalDL.comp hcoord hargs hnn
  refine inNormalDL_of_eq hsub fun y => ?_
  funext i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  have hargEq : (fun j : Fin (p + 1) => (argVec y j).toNat) = Fin.cons (rmTimeClock p c y) y := by
    funext j; cases j using Fin.cases <;> rfl
  dsimp only
  rw [hargEq]
  have h0eq : (argVec y 0).toNat = rmTimeClock p c y := rfl
  have hsuceq : (Fin.cons (rmTimeClock p c y) y ∘ Fin.succ) = y := funext fun _ => rfl
  have hrm := rmSimSol_eq hp prog (fun _ => Fin.elim0) (rmTimeClock p c y) y
  have hrm0 :
      lodeSol (fun t _ => lenZ (t : ℤ)) (rmSimInit k p)
        (fun s t y' => (rmSimODE k p prog).evalRhs s Fin.elim0 t y')
        (rmTimeClock p c y) y 0 =
      rmToVec k (rmRun prog (rmInit y) (bitLen (rmTimeClock p c y : ℤ) - 1)) 0 := by
    simpa only [Fin.elim0] using congrFun hrm 0
  rw [h0eq, hsuceq, hrm0]
  have h0_cast : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := by ext; rfl
  rw [h0_cast, rmToVec_reg]
  obtain ⟨hval, hhalt⟩ := hcomp y
  rw [rmRun_eq_of_halt prog (rmInit y) (rmTimeClock_spec p c y) hhalt, hval]

theorem inNormalDL_subset_inDL {p k : ℕ} {f : (Fin p → ℕ) → (Fin k → ℤ)}
    (hf : InNormalDL f) : InDL f := by
  induction hf with
  | zero => exact InDL.zero
  | one => exact InDL.one
  | proj i => exact InDL.proj i
  | len => exact InDL.len
  | add => exact InDL.add
  | sub => exact InDL.sub
  | mul => exact InDL.mul
  | sg => exact InDL.sg
  | vec _ ih => exact InDL.vec ih
  | coord i _ ih => exact InDL.coord i ih
  | comp _ _ hnn ihf ihg => exact InDL.comp ihf ihg hnn
  | @normalLengthODE p₀ d₀ u v hv =>
    have h0 : InDL (fun _ : Fin (p₀ + 1) → ℕ => (0 : Fin 0 → ℤ)) := InDL.zero
    have hode := InDL.lengthODE u (inDL_of_normalInit hv) h0
    refine inDL_of_eq hode fun q => ?_
    congr 1; funext s t y
    have hfe : (0 : Fin 0 → ℤ) = Fin.elim0 := funext fun j => Fin.elim0 j
    simp [hfe]

theorem inDL_subset_inNormalDL {p k : ℕ} {f : (Fin p → ℕ) → (Fin k → ℤ)}
    (hf : InDL f) : InNormalDL f := by
  have hpoly := inDL_subset_computableInPolyTime hf
  refine InNormalDL.vec fun i => ?_
  have hfi : ComputableInPolyTime (fun y => f y i) (encPi encNat) encIntBin :=
    (pi_apply encIntBin i).comp hpoly
  have hPos : NatInNormalDL (fun y => (f y i).toNat) :=
    natInNormalDL_of_rmComputableInPolyTime
      (rmComputableInPolyTime_of_computableInPolyTime (intBin_toNat.comp hfi))
  have hNeg : NatInNormalDL (fun y => (-f y i).toNat) :=
    natInNormalDL_of_rmComputableInPolyTime
      (rmComputableInPolyTime_of_computableInPolyTime (intBin_toNat.comp (intBin_neg.comp hfi)))
  have hsub := inNormalDL_comp2 InNormalDL.sub hPos hNeg
    (fun _ => Int.natCast_nonneg _) (fun _ => Int.natCast_nonneg _)
  refine inNormalDL_of_eq hsub fun y => ?_
  funext j
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

/-- Remark 41: Restricting ODE schemes in `DL` to normal linear length-ODEs yields the exact
same class of functions (`InNormalDL f ↔ InDL f`). -/
theorem inNormalDL_iff_inDL {p k : ℕ} (f : (Fin p → ℕ) → (Fin k → ℤ)) :
    InNormalDL f ↔ InDL f :=
  ⟨inNormalDL_subset_inDL, inDL_subset_inNormalDL⟩

/-! ### Repaired Theorem 40 (`FPTIME` via Exponential-Clock Normal Linear Length-ODEs) -/

private def sgMapFinVar {d₁ d₂ : ℕ} {ι : Type*} (emb : Fin d₁ → Fin d₂) :
    SgPoly (Fin d₁ ⊕ ι) → SgPoly (Fin d₂ ⊕ ι)
  | .var (.inl i) => .var (.inl (emb i))
  | .var (.inr k) => .var (.inr k)
  | .const c => .const c
  | .add a b => .add (sgMapFinVar emb a) (sgMapFinVar emb b)
  | .sub a b => .sub (sgMapFinVar emb a) (sgMapFinVar emb b)
  | .mul a b => .mul (sgMapFinVar emb a) (sgMapFinVar emb b)
  | .sg a => .sg (sgMapFinVar emb a)

private theorem sgMapFinVar_degInFin {d₁ d₂ : ℕ} {ι : Type*} (emb : Fin d₁ → Fin d₂) :
    ∀ P : SgPoly (Fin d₁ ⊕ ι), P.degInFin = 0 → (sgMapFinVar emb P).degInFin = 0
  | .var (.inl _), h => by simp [SgPoly.degInFin] at h
  | .var (.inr _), _ => rfl
  | .const _, _ => rfl
  | .add a b, h => by
    simp only [SgPoly.degInFin, Nat.max_eq_zero_iff] at h
    simp [sgMapFinVar, SgPoly.degInFin, sgMapFinVar_degInFin emb a h.1,
      sgMapFinVar_degInFin emb b h.2]
  | .sub a b, h => by
    simp only [SgPoly.degInFin, Nat.max_eq_zero_iff] at h
    simp [sgMapFinVar, SgPoly.degInFin, sgMapFinVar_degInFin emb a h.1,
      sgMapFinVar_degInFin emb b h.2]
  | .mul a b, h => by
    simp only [SgPoly.degInFin, Nat.add_eq_zero_iff] at h
    simp [sgMapFinVar, SgPoly.degInFin, sgMapFinVar_degInFin emb a h.1,
      sgMapFinVar_degInFin emb b h.2]
  | .sg a, _ => rfl

private theorem sgMapFinVar_eval {d₁ d₂ : ℕ} {ι : Type*} (emb : Fin d₁ → Fin d₂)
    (v : Fin d₂ → ℤ) (w : ι → ℤ) :
    ∀ P : SgPoly (Fin d₁ ⊕ ι),
      (sgMapFinVar emb P).eval (Sum.elim v w) = P.eval (Sum.elim (v ∘ emb) w)
  | .var (.inl _) => rfl
  | .var (.inr _) => rfl
  | .const _ => rfl
  | .add a b => by
    simp [sgMapFinVar, SgPoly.eval, sgMapFinVar_eval emb v w a, sgMapFinVar_eval emb v w b]
  | .sub a b => by
    simp [sgMapFinVar, SgPoly.eval, sgMapFinVar_eval emb v w a, sgMapFinVar_eval emb v w b]
  | .mul a b => by
    simp [sgMapFinVar, SgPoly.eval, sgMapFinVar_eval emb v w a, sgMapFinVar_eval emb v w b]
  | .sg a => by
    simp [sgMapFinVar, SgPoly.eval, sgMapFinVar_eval emb v w a]

private def embRM1 (k₁ k₂ : ℕ) (i : Fin (k₁ + 2)) : Fin (1 + (k₁ + 2) + (k₂ + 2)) :=
  ⟨1 + i.val, by omega⟩

private def embRM2 (k₁ k₂ : ℕ) (i : Fin (k₂ + 2)) : Fin (1 + (k₁ + 2) + (k₂ + 2)) :=
  ⟨1 + (k₁ + 2) + i.val, by omega⟩

private def twoRMInit (k₁ k₂ p : ℕ) (y : Fin p → ℕ) :
    Fin (1 + (k₁ + 2) + (k₂ + 2)) → ℤ :=
  fun i =>
    if h1 : 1 ≤ i.val ∧ i.val < 1 + (k₁ + 2) then
      rmSimInit k₁ p y ⟨i.val - 1, by omega⟩
    else if h2 : 1 + (k₁ + 2) ≤ i.val then
      rmSimInit k₂ p y ⟨i.val - (1 + (k₁ + 2)), by omega⟩
    else 0

private theorem twoRMInit_isNormal (k₁ k₂ p : ℕ) : IsNormalInit (twoRMInit k₁ k₂ p) := by
  intro i
  by_cases h1 : 1 ≤ i.val ∧ i.val < 1 + (k₁ + 2)
  · rcases rmSimInit_isNormal k₁ p ⟨i.val - 1, by omega⟩ with ⟨c, hc⟩ | ⟨j, hj⟩
    · left; refine ⟨c, fun y => ?_⟩; simp [twoRMInit, h1, hc y]
    · right; refine ⟨j, fun y => ?_⟩; simp [twoRMInit, h1, hj y]
  · by_cases h2 : 1 + (k₁ + 2) ≤ i.val
    · rcases rmSimInit_isNormal k₂ p ⟨i.val - (1 + (k₁ + 2)), by omega⟩ with ⟨c, hc⟩ | ⟨j, hj⟩
      · left; refine ⟨c, fun y => ?_⟩; simp [twoRMInit, h1, h2, hc y]
      · right; refine ⟨j, fun y => ?_⟩; simp [twoRMInit, h1, h2, hj y]
    · left; refine ⟨0, fun y => ?_⟩; simp [twoRMInit, h1, h2]

private theorem twoRMInit_embRM1 (k₁ k₂ p : ℕ) (y : Fin p → ℕ) (i : Fin (k₁ + 2)) :
    twoRMInit k₁ k₂ p y (embRM1 k₁ k₂ i) = rmSimInit k₁ p y i := by
  have h1 : 1 ≤ (embRM1 k₁ k₂ i).val ∧ (embRM1 k₁ k₂ i).val < 1 + (k₁ + 2) := by
    simp [embRM1]
  have hsub : (⟨(embRM1 k₁ k₂ i).val - 1, by omega⟩ : Fin (k₁ + 2)) = i := by
    ext; simp [embRM1]
  simp [twoRMInit, h1, hsub]

private theorem twoRMInit_embRM2 (k₁ k₂ p : ℕ) (y : Fin p → ℕ) (i : Fin (k₂ + 2)) :
    twoRMInit k₁ k₂ p y (embRM2 k₁ k₂ i) = rmSimInit k₂ p y i := by
  have h1 : ¬ (1 ≤ (embRM2 k₁ k₂ i).val ∧ (embRM2 k₁ k₂ i).val < 1 + (k₁ + 2)) := by
    simp [embRM2]
  have h2 : 1 + (k₁ + 2) ≤ (embRM2 k₁ k₂ i).val := by simp [embRM2]
  have hsub : (⟨(embRM2 k₁ k₂ i).val - (1 + (k₁ + 2)), by omega⟩ : Fin (k₂ + 2)) = i := by
    ext; simp [embRM2]
  simp [twoRMInit, h1, h2, hsub]

private theorem sum_dite_zero {ι : Type*} [Fintype ι]
    (P : ι → Prop) [DecidablePred P] (f : (x : ι) → P x → ℤ) :
    (∑ x : ι, if h : P x then f x h else 0) = ∑ x : Subtype P, f x.1 x.2 := by
  rw [← Fintype.sum_subtype_add_sum_subtype P (fun x => if h : P x then f x h else 0)]
  have h1 : (∑ x : {x // P x}, if h : P x.1 then f x.1 h else 0) =
      ∑ x : {x // P x}, f x.1 x.2 :=
    Finset.sum_congr rfl fun x _ => by simp [x.2]
  have h2 : (∑ x : {x // ¬ P x}, if h : P x.1 then f x.1 h else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => by simp [x.2]
  rw [h1, h2, add_zero]

private def twoRMODE (k₁ k₂ p : ℕ) (prog₁ : RMProgram k₁) (prog₂ : RMProgram k₂) :
    EssentiallyLinearODEData (1 + (k₁ + 2) + (k₂ + 2)) 0 p where
  A i j :=
    if i.val = 0 then
      if j.val = 0 then .const (-1)
      else if j.val = 1 then .const 1
      else if j.val = 1 + (k₁ + 2) then .const (-1)
      else .const 0
    else if h1i : 1 ≤ i.val ∧ i.val < 1 + (k₁ + 2) then
      if h1j : 1 ≤ j.val ∧ j.val < 1 + (k₁ + 2) then
        sgMapFinVar (embRM1 k₁ k₂)
          ((rmSimODE k₁ p prog₁).A ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩)
      else .const 0
    else if h2i : 1 + (k₁ + 2) ≤ i.val then
      if h2j : 1 + (k₁ + 2) ≤ j.val then
        sgMapFinVar (embRM2 k₁ k₂)
          ((rmSimODE k₂ p prog₂).A ⟨i.val - (1 + (k₁ + 2)), by omega⟩
            ⟨j.val - (1 + (k₁ + 2)), by omega⟩)
      else .const 0
    else .const 0
  B i :=
    if i.val = 0 then .const 0
    else if h1i : 1 ≤ i.val ∧ i.val < 1 + (k₁ + 2) then
      sgMapFinVar (embRM1 k₁ k₂) ((rmSimODE k₁ p prog₁).B ⟨i.val - 1, by omega⟩)
    else if h2i : 1 + (k₁ + 2) ≤ i.val then
      sgMapFinVar (embRM2 k₁ k₂) ((rmSimODE k₂ p prog₂).B ⟨i.val - (1 + (k₁ + 2)), by omega⟩)
    else .const 0
  hA_deg i j := by
    split_ifs
    all_goals first | rfl | exact sgMapFinVar_degInFin _ _ ((rmSimODE _ p _).hA_deg _ _)
  hB_deg i := by
    split_ifs
    all_goals first | rfl | exact sgMapFinVar_degInFin _ _ ((rmSimODE _ p _).hB_deg _)

private theorem twoRMODE_evalRhs_0 {k₁ k₂ p : ℕ} (prog₁ : RMProgram k₁) (prog₂ : RMProgram k₂)
    (v : Fin (1 + (k₁ + 2) + (k₂ + 2)) → ℤ) (t : ℕ) (y : Fin p → ℕ) :
    (twoRMODE k₁ k₂ p prog₁ prog₂).evalRhs v Fin.elim0 t y 0 =
      -v 0 + v ⟨1, by omega⟩ - v ⟨1 + (k₁ + 2), by omega⟩ := by
  have hsum : ∑ j : Fin (1 + (k₁ + 2) + (k₂ + 2)),
      (if j.val = 0 then (-1 : ℤ)
       else if j.val = 1 then 1
       else if j.val = 1 + (k₁ + 2) then -1
       else 0) * v j =
      -v 0 + v ⟨1, by omega⟩ - v ⟨1 + (k₁ + 2), by omega⟩ := by
    let j0 : Fin (1 + (k₁ + 2) + (k₂ + 2)) := 0
    let j1 : Fin (1 + (k₁ + 2) + (k₂ + 2)) := ⟨1, by omega⟩
    let j2 : Fin (1 + (k₁ + 2) + (k₂ + 2)) := ⟨1 + (k₁ + 2), by omega⟩
    have h01 : j0 ≠ j1 := Fin.ne_of_val_ne (by simp [j0, j1])
    have h02 : j0 ≠ j2 := Fin.ne_of_val_ne (by simp [j0, j2])
    have h12 : j1 ≠ j2 := Fin.ne_of_val_ne (by simp [j1, j2])
    have hsplit : ∀ j : Fin (1 + (k₁ + 2) + (k₂ + 2)),
        (if j.val = 0 then (-1 : ℤ)
         else if j.val = 1 then 1
         else if j.val = 1 + (k₁ + 2) then -1
         else 0) * v j =
        (if j = j0 then -v j0 else 0) +
        (if j = j1 then v j1 else 0) +
        (if j = j2 then -v j2 else 0) := by
      intro j
      by_cases hv0 : j.val = 0
      · have hj : j = j0 := Fin.ext hv0
        simp only [hv0, ↓reduceIte, neg_one_mul]
        rw [hj]
        simp [h01, h02]
      · by_cases hv1 : j.val = 1
        · have hj : j = j1 := Fin.ext hv1
          simp only [hv1, ↓reduceIte]
          rw [hj]
          simp [h01.symm, h12]
        · by_cases hv2 : j.val = 1 + (k₁ + 2)
          · have hj : j = j2 := Fin.ext hv2
            simp only [hv2, ↓reduceIte]
            rw [hj]
            simp [h02.symm, h12.symm]
          · have h0 : j ≠ j0 := fun h => hv0 (congrArg Fin.val h)
            have h1 : j ≠ j1 := fun h => hv1 (by simpa [j1] using congrArg Fin.val h)
            have h2 : j ≠ j2 := fun h => hv2 (by simpa [j2] using congrArg Fin.val h)
            simp only [hv0, hv1, hv2, h0, h1, h2, ↓reduceIte, zero_mul, add_zero]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hB : ((twoRMODE k₁ k₂ p prog₁ prog₂).B 0).eval
      (Sum.elim v (mkLinearAuxEnv Fin.elim0 t y)) = 0 := rfl
  have hA : ∀ j : Fin (1 + (k₁ + 2) + (k₂ + 2)),
      ((twoRMODE k₁ k₂ p prog₁ prog₂).A 0 j).eval
        (Sum.elim v (mkLinearAuxEnv Fin.elim0 t y)) =
      (if j.val = 0 then (-1 : ℤ)
       else if j.val = 1 then 1
       else if j.val = 1 + (k₁ + 2) then -1
       else 0) := by
    intro j
    dsimp only [twoRMODE]
    have h0val : (0 : Fin (1 + (k₁ + 2) + (k₂ + 2))).val = 0 := rfl
    simp only [h0val, ↓reduceIte]
    split_ifs <;> rfl
  simp only [EssentiallyLinearODEData.evalRhs_eq, EssentiallyLinearODEData.evalA_eq,
    EssentiallyLinearODEData.evalB_eq, Pi.add_apply, Matrix.mulVec, dotProduct, hB, add_zero]
  simp_rw [hA]
  exact hsum

private theorem twoRMODE_evalRhs_1 {k₁ k₂ p : ℕ} (prog₁ : RMProgram k₁) (prog₂ : RMProgram k₂)
    (v : Fin (1 + (k₁ + 2) + (k₂ + 2)) → ℤ) (t : ℕ) (y : Fin p → ℕ) (i : Fin (k₁ + 2)) :
    (twoRMODE k₁ k₂ p prog₁ prog₂).evalRhs v Fin.elim0 t y (embRM1 k₁ k₂ i) =
      (rmSimODE k₁ p prog₁).evalRhs (v ∘ embRM1 k₁ k₂) Fin.elim0 t y i := by
  have hi0 : (embRM1 k₁ k₂ i).val ≠ 0 := by simp [embRM1]
  have hi1 : 1 ≤ (embRM1 k₁ k₂ i).val ∧ (embRM1 k₁ k₂ i).val < 1 + (k₁ + 2) := by
    simp [embRM1]
  have hsub : (⟨(embRM1 k₁ k₂ i).val - 1, by omega⟩ : Fin (k₁ + 2)) = i := by
    ext; simp [embRM1]
  have hB :
      ((twoRMODE k₁ k₂ p prog₁ prog₂).B (embRM1 k₁ k₂ i)).eval
        (Sum.elim v (mkLinearAuxEnv Fin.elim0 t y)) =
      ((rmSimODE k₁ p prog₁).B i).eval
        (Sum.elim (v ∘ embRM1 k₁ k₂) (mkLinearAuxEnv Fin.elim0 t y)) := by
    dsimp only [twoRMODE]
    simp only [hi0, ↓reduceIte, hi1, hsub]
    exact sgMapFinVar_eval (embRM1 k₁ k₂) v (mkLinearAuxEnv Fin.elim0 t y) _
  have hA : ∀ j : Fin (1 + (k₁ + 2) + (k₂ + 2)),
      ((twoRMODE k₁ k₂ p prog₁ prog₂).A (embRM1 k₁ k₂ i) j).eval
        (Sum.elim v (mkLinearAuxEnv Fin.elim0 t y)) * v j =
      if h1j : 1 ≤ j.val ∧ j.val < 1 + (k₁ + 2) then
        ((rmSimODE k₁ p prog₁).A i ⟨j.val - 1, by omega⟩).eval
          (Sum.elim (v ∘ embRM1 k₁ k₂) (mkLinearAuxEnv Fin.elim0 t y)) * v j
      else 0 := by
    intro j
    by_cases h1j : 1 ≤ j.val ∧ j.val < 1 + (k₁ + 2)
    · simp only [twoRMODE, hi0, hi1, h1j, hsub, ↓reduceIte, ↓reduceDIte, and_self]
      rw [sgMapFinVar_eval]
    · simp only [twoRMODE, hi0, hi1, h1j, and_self, ↓reduceIte, ↓reduceDIte, SgPoly.eval_const,
        zero_mul]
  simp only [EssentiallyLinearODEData.evalRhs_eq, EssentiallyLinearODEData.evalA_eq,
    EssentiallyLinearODEData.evalB_eq, Pi.add_apply, Matrix.mulVec, dotProduct, hB]
  refine congrArg (· + _) ?_
  simp_rw [hA]
  rw [sum_dite_zero]
  let e : {j : Fin (1 + (k₁ + 2) + (k₂ + 2)) // 1 ≤ j.val ∧ j.val < 1 + (k₁ + 2)} ≃
      Fin (k₁ + 2) :=
    { toFun := fun j => ⟨j.1.val - 1, by have := j.2; omega⟩
      invFun := fun i' => ⟨embRM1 k₁ k₂ i', by simp [embRM1]⟩
      left_inv := fun j => Subtype.ext (Fin.ext (by have := j.2; simp [embRM1]; omega))
      right_inv := fun i' => Fin.ext (by simp [embRM1]) }
  refine Fintype.sum_equiv e _ _ fun j => ?_
  simp only [Function.comp_apply, e, Equiv.coe_fn_mk]
  have hj_eq : embRM1 k₁ k₂ ⟨j.1.val - 1, by have := j.2; omega⟩ = j.1 :=
    Fin.ext (by have := j.2; simp [embRM1]; omega)
  rw [hj_eq]

private theorem twoRMODE_evalRhs_2 {k₁ k₂ p : ℕ} (prog₁ : RMProgram k₁) (prog₂ : RMProgram k₂)
    (v : Fin (1 + (k₁ + 2) + (k₂ + 2)) → ℤ) (t : ℕ) (y : Fin p → ℕ) (i : Fin (k₂ + 2)) :
    (twoRMODE k₁ k₂ p prog₁ prog₂).evalRhs v Fin.elim0 t y (embRM2 k₁ k₂ i) =
      (rmSimODE k₂ p prog₂).evalRhs (v ∘ embRM2 k₁ k₂) Fin.elim0 t y i := by
  have hi0 : (embRM2 k₁ k₂ i).val ≠ 0 := by simp [embRM2]
  have hi1 : ¬ (1 ≤ (embRM2 k₁ k₂ i).val ∧ (embRM2 k₁ k₂ i).val < 1 + (k₁ + 2)) := by
    simp [embRM2]
  have hi2 : 1 + (k₁ + 2) ≤ (embRM2 k₁ k₂ i).val := by simp [embRM2]
  have hsub : (⟨(embRM2 k₁ k₂ i).val - (1 + (k₁ + 2)), by omega⟩ : Fin (k₂ + 2)) = i := by
    ext; simp [embRM2]
  have hB :
      ((twoRMODE k₁ k₂ p prog₁ prog₂).B (embRM2 k₁ k₂ i)).eval
        (Sum.elim v (mkLinearAuxEnv Fin.elim0 t y)) =
      ((rmSimODE k₂ p prog₂).B i).eval
        (Sum.elim (v ∘ embRM2 k₁ k₂) (mkLinearAuxEnv Fin.elim0 t y)) := by
    dsimp only [twoRMODE]
    simp only [hi0, ↓reduceIte, hi1, hi2, ↓reduceDIte, hsub]
    exact sgMapFinVar_eval (embRM2 k₁ k₂) v (mkLinearAuxEnv Fin.elim0 t y) _
  have hA : ∀ j : Fin (1 + (k₁ + 2) + (k₂ + 2)),
      ((twoRMODE k₁ k₂ p prog₁ prog₂).A (embRM2 k₁ k₂ i) j).eval
        (Sum.elim v (mkLinearAuxEnv Fin.elim0 t y)) * v j =
      if h2j : 1 + (k₁ + 2) ≤ j.val then
        ((rmSimODE k₂ p prog₂).A i ⟨j.val - (1 + (k₁ + 2)), by omega⟩).eval
          (Sum.elim (v ∘ embRM2 k₁ k₂) (mkLinearAuxEnv Fin.elim0 t y)) * v j
      else 0 := by
    intro j
    dsimp only [twoRMODE]
    simp only [hi0, ↓reduceIte, hi1, hi2, ↓reduceDIte, hsub]
    by_cases h2j : 1 + (k₁ + 2) ≤ j.val
    · simp only [h2j, ↓reduceDIte]
      rw [sgMapFinVar_eval]
    · simp [h2j, SgPoly.eval_const]
  simp only [EssentiallyLinearODEData.evalRhs_eq, EssentiallyLinearODEData.evalA_eq,
    EssentiallyLinearODEData.evalB_eq, Pi.add_apply, Matrix.mulVec, dotProduct, hB]
  refine congrArg (· + _) ?_
  simp_rw [hA]
  rw [sum_dite_zero]
  let e : {j : Fin (1 + (k₁ + 2) + (k₂ + 2)) // 1 + (k₁ + 2) ≤ j.val} ≃ Fin (k₂ + 2) :=
    { toFun := fun j => ⟨j.1.val - (1 + (k₁ + 2)), by have := j.2; omega⟩
      invFun := fun i' => ⟨embRM2 k₁ k₂ i', by simp [embRM2]⟩
      left_inv := fun j => Subtype.ext (Fin.ext (by have := j.2; simp [embRM2]; omega))
      right_inv := fun i' => Fin.ext (by simp [embRM2]) }
  refine Fintype.sum_equiv e _ _ fun j => ?_
  simp only [Function.comp_apply, e, Equiv.coe_fn_mk]
  have hj_eq : embRM2 k₁ k₂ ⟨j.1.val - (1 + (k₁ + 2)), by have := j.2; omega⟩ = j.1 :=
    Fin.ext (by have := j.2; simp [embRM2]; omega)
  rw [hj_eq]

private theorem unary_pow_computableInPolyTime {p : ℕ} (c : ℕ) :
    ComputableInPolyTime
      (fun y : Fin p → ℕ => (∑ j : Fin p, bitLen (y j : ℤ) + 2) ^ c)
      (encPi encNat) encUnary := by
  have hsum : ComputableInPolyTime (fun y : Fin p → ℕ => ∑ j : Fin p, bitLen (y j : ℤ) + 2)
      (encPi encNat) encUnary := by
    have hterms : ∀ j : Fin p, ComputableInPolyTime (fun y : Fin p → ℕ => bitLen (y j : ℤ))
        (encPi encNat) encUnary :=
      fun j => bitLen_computableInPolyTime.comp (intBin_natCast.comp (pi_apply encNat j))
    have hfin : ComputableInPolyTime (fun y : Fin p → ℕ => ∑ j : Fin p, bitLen (y j : ℤ))
        (encPi encNat) encUnary := by
      clear c
      induction (Finset.univ : Finset (Fin p)) using Finset.induction with
      | empty => simpa using const (encOut := encUnary) (0 : ℕ)
      | @insert a s has ih =>
        have hadd := unary_add.comp ((hterms a).prod ih)
        exact hadd.of_enc_eq fun y =>
          congrArg encUnary (Finset.sum_insert (f := fun j => bitLen (y j : ℤ)) has)
    exact unary_add.comp (hfin.prod (const 2))
  induction c with
  | zero => exact (const (encOut := encUnary) (1 : ℕ)).of_enc_eq fun _ => by simp
  | succ c ih =>
    have hmul := unary_mul.comp (hsum.prod ih)
    exact hmul.of_enc_eq fun y =>
      congrArg encUnary (pow_succ' (∑ j : Fin p, bitLen (y j : ℤ) + 2) c)

/-- Repaired Theorem 40: `f : (Fin p → ℕ) → ℤ` is computable in polynomial time iff
`f y = g (2 ^ ((∑ j, bitLen (y j) + 2) ^ c)) y 0` for some normal linear length-ODE `g`. -/
theorem fptime_iff_normalLinearLengthODE_exp {p : ℕ} (f : (Fin p → ℕ) → ℤ) :
    ComputableInPolyTime f (encPi encNat) encIntBin ↔
    ∃ (d c : ℕ) (g : ℕ → (Fin p → ℕ) → (Fin d → ℤ)) (h0 : 0 < d),
      IsNormalLinearLengthODE g ∧
      ∀ y, f y = g (2 ^ ((∑ j : Fin p, bitLen (y j : ℤ) + 2) ^ c)) y ⟨0, h0⟩ := by
  constructor
  · intro hf
    have hPos : RMComputableInPolyTime (fun y => (f y).toNat) :=
      rmComputableInPolyTime_of_computableInPolyTime (intBin_toNat.comp hf)
    have hNeg : RMComputableInPolyTime (fun y => (-f y).toNat) :=
      rmComputableInPolyTime_of_computableInPolyTime (intBin_toNat.comp (intBin_neg.comp hf))
    rcases hPos with ⟨k₁, hp₁, prog₁, c₁, hcomp₁⟩
    rcases hNeg with ⟨k₂, hp₂, prog₂, c₂, hcomp₂⟩
    let d := 1 + (k₁ + 2) + (k₂ + 2)
    let u := twoRMODE k₁ k₂ p prog₁ prog₂
    let v₀ := twoRMInit k₁ k₂ p
    let g := lodeSol (fun t _ => lenZ (t : ℤ)) v₀ (fun s t y => u.evalRhs s Fin.elim0 t y)
    have h0 : 0 < d := by omega
    refine ⟨d, max c₁ c₂ + 1, g, h0, ⟨u, v₀, twoRMInit_isNormal k₁ k₂ p, fun _ => rfl, ?_⟩, ?_⟩
    · intro x y
      simp only [g, lodeSol_succ]
      congr 2; funext s t y' i
      have hfe : (0 : Fin 0 → ℤ) = Fin.elim0 := funext fun j => Fin.elim0 j
      simp [hfe]
    · have hinv : ∀ x (y : Fin p → ℕ),
          (g x y ∘ embRM1 k₁ k₂ = rmToVec k₁ (rmRun prog₁ (rmInit y) (bitLen (x : ℤ) - 1))) ∧
          (g x y ∘ embRM2 k₁ k₂ = rmToVec k₂ (rmRun prog₂ (rmInit y) (bitLen (x : ℤ) - 1))) ∧
          (2 ≤ x → g x y ⟨0, h0⟩ =
            ((rmRun prog₁ (rmInit y) (bitLen (x : ℤ) - 2)).regs 0 : ℤ) -
            ((rmRun prog₂ (rmInit y) (bitLen (x : ℤ) - 2)).regs 0 : ℤ)) := by
        intro x y
        induction x with
        | zero =>
          refine ⟨?_, ?_, fun h => by omega⟩
          · funext i
            have hz : bitLen ((0 : ℕ) : ℤ) - 1 = 0 := by decide
            dsimp only [Function.comp_apply, g, v₀]
            rw [lodeSol_zero, twoRMInit_embRM1, hz, rmRun_zero]
            exact congrFun (rmSimInit_eq_rmToVec hp₁ y) i
          · funext i
            have hz : bitLen ((0 : ℕ) : ℤ) - 1 = 0 := by decide
            dsimp only [Function.comp_apply, g, v₀]
            rw [lodeSol_zero, twoRMInit_embRM2, hz, rmRun_zero]
            exact congrFun (rmSimInit_eq_rmToVec hp₂ y) i
        | succ x ih =>
          rcases ih with ⟨ih1, ih2, ih0⟩
          rcases lenZ_intSucc_cases_n x with ⟨hd, hb⟩ | ⟨hd, hb⟩
          · refine ⟨?_, ?_, ?_⟩
            · funext i
              simp only [Function.comp_apply, g, lodeSol_succ, lodeStep_eq, hd, zero_mul, add_zero,
                hb]
              exact congrFun ih1 i
            · funext i
              simp only [Function.comp_apply, g, lodeSol_succ, lodeStep_eq, hd, zero_mul, add_zero,
                hb]
              exact congrFun ih2 i
            · intro h2
              have hx1 : x ≠ 1 := by
                rintro rfl
                exact absurd hd (by decide)
              have hx2 : 2 ≤ x := by omega
              simp only [g, lodeSol_succ, lodeStep_eq, hd, zero_mul, add_zero, hb]
              exact ih0 hx2
          · have hpos : 1 ≤ bitLen (x : ℤ) := bitLen_pos _
            have hsub : bitLen ((x + 1 : ℕ) : ℤ) - 1 = (bitLen (x : ℤ) - 1) + 1 := by omega
            refine ⟨?_, ?_, ?_⟩
            · funext i
              have hterm := congrFun ih1 i
              dsimp only [Function.comp_apply, g] at hterm ⊢
              rw [lodeSol_succ, lodeStep_eq, hd]
              dsimp only
              rw [one_mul, twoRMODE_evalRhs_1, ih1, hterm, hsub, rmRun_succ]
              exact congrFun (rmSimODE_step_eq prog₁ _ Fin.elim0 x y) i
            · funext i
              have hterm := congrFun ih2 i
              dsimp only [Function.comp_apply, g] at hterm ⊢
              rw [lodeSol_succ, lodeStep_eq, hd]
              dsimp only
              rw [one_mul, twoRMODE_evalRhs_2, ih2, hterm, hsub, rmRun_succ]
              exact congrFun (rmSimODE_step_eq prog₂ _ Fin.elim0 x y) i
            · intro _
              have h0fin : (⟨0, h0⟩ : Fin d) = 0 := rfl
              rw [h0fin]
              dsimp only [g]
              rw [lodeSol_succ, lodeStep_eq, hd]
              dsimp only
              rw [one_mul, twoRMODE_evalRhs_0]
              have h1x : lodeSol (fun t _ => lenZ (t : ℤ)) v₀
                  (fun s t y => u.evalRhs s Fin.elim0 t y) x y ⟨1, by omega⟩ =
                  ((rmRun prog₁ (rmInit y) (bitLen (x : ℤ) - 1)).regs 0 : ℤ) := by
                have h := congrFun ih1 0
                dsimp only [g] at h
                simp only [Function.comp_apply, embRM1, Fin.val_zero, add_zero] at h
                have hc : (0 : Fin (k₁ + 2)) = (0 : Fin (k₁ + 1)).castSucc := by ext; rfl
                rw [h, hc, rmToVec_reg]
              have h2x : lodeSol (fun t _ => lenZ (t : ℤ)) v₀
                  (fun s t y => u.evalRhs s Fin.elim0 t y) x y ⟨1 + (k₁ + 2), by omega⟩ =
                  ((rmRun prog₂ (rmInit y) (bitLen (x : ℤ) - 1)).regs 0 : ℤ) := by
                have h := congrFun ih2 0
                dsimp only [g] at h
                simp only [Function.comp_apply, embRM2, Fin.val_zero, add_zero] at h
                have hc : (0 : Fin (k₂ + 2)) = (0 : Fin (k₂ + 1)).castSucc := by ext; rfl
                rw [h, hc, rmToVec_reg]
              have hsub2 : bitLen ((x + 1 : ℕ) : ℤ) - 2 = bitLen (x : ℤ) - 1 := by omega
              rw [h1x, h2x, hsub2]
              ring
      intro y
      let S := ∑ j : Fin p, bitLen (y j : ℤ) + 2
      have hS2 : 2 ≤ S := by omega
      let T := 2 ^ (S ^ (max c₁ c₂ + 1))
      have hT2 : 2 ≤ T := by
        have hp1 : 1 ≤ S ^ (max c₁ c₂ + 1) := Nat.one_le_pow _ _ (by omega)
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (S ^ (max c₁ c₂ + 1)) := Nat.pow_le_pow_right (by decide) hp1
      have hinvT := (hinv T y).2.2 hT2
      have hblT : bitLen (T : ℤ) = S ^ (max c₁ c₂ + 1) + 1 := bitLen_two_pow _
      have hsubT : bitLen (T : ℤ) - 2 = S ^ (max c₁ c₂ + 1) - 1 := by omega
      have hge1 : S ^ c₁ ≤ bitLen (T : ℤ) - 2 := by
        have hm := Nat.pow_le_pow_right (by omega : 1 ≤ S) (le_max_left c₁ c₂)
        have hm2 : S ^ (max c₁ c₂) * 2 ≤ S ^ (max c₁ c₂) * S := Nat.mul_le_mul_left _ hS2
        have hp : S ^ (max c₁ c₂ + 1) = S ^ (max c₁ c₂) * S := pow_succ _ _
        have hpos : 1 ≤ S ^ (max c₁ c₂) := Nat.one_le_pow _ _ (by omega)
        omega
      have hge2 : S ^ c₂ ≤ bitLen (T : ℤ) - 2 := by
        have hm := Nat.pow_le_pow_right (by omega : 1 ≤ S) (le_max_right c₁ c₂)
        have hm2 : S ^ (max c₁ c₂) * 2 ≤ S ^ (max c₁ c₂) * S := Nat.mul_le_mul_left _ hS2
        have hp : S ^ (max c₁ c₂ + 1) = S ^ (max c₁ c₂) * S := pow_succ _ _
        have hpos : 1 ≤ S ^ (max c₁ c₂) := Nat.one_le_pow _ _ (by omega)
        omega
      obtain ⟨hv1, hh1⟩ := hcomp₁ y
      obtain ⟨hv2, hh2⟩ := hcomp₂ y
      rw [hinvT, rmRun_eq_of_halt prog₁ (rmInit y) hge1 hh1, hv1,
        rmRun_eq_of_halt prog₂ (rmInit y) hge2 hh2, hv2]
      dsimp only
      omega
  · rintro ⟨d, c, g, h0, ⟨u, v, hv, hlin⟩, hfeq⟩
    have hg_poly : ComputableInPolyTime (fun q : ℕ × (Fin p → ℕ) => g q.1 q.2)
        (encPair encNat (encPi encNat)) (encPi encIntBin) :=
      computableInPolyTime_linearLengthODE u v (fun _ _ => 0) g hlin
        (isNormalInit_computableInPolyTime hv) (const 0)
    have hclock : ComputableInPolyTime
        (fun y : Fin p → ℕ => 2 ^ ((∑ j : Fin p, bitLen (y j : ℤ) + 2) ^ c))
        (encPi encNat) encNat :=
      binary_two_pow.comp (unary_pow_computableInPolyTime c)
    have hcomp := (pi_apply encIntBin ⟨0, h0⟩).comp (hg_poly.comp (hclock.prod id'))
    exact hcomp.of_enc_eq fun y => congrArg encIntBin (hfeq y)

end Papers.lipics_mfcs_2019_23
