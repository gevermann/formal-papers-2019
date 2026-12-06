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

public import CslibFrontier.Computability.Complexity.Classes.TFNP
public import Papers.lipics_mfcs_2019_23.FNPCompiler
public import Mathlib.Computability.Partrec
public import Mathlib.Computability.PartrecCode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import Mathlib.Computability.Halting
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Normal Linear Length-ODEs with Parameter and Characterization of `FNP` / `NP` (Section 7)

Formalizes Section 7 of Bournez and Durand (MFCS 2019):
- Definition 42 (`IsBoundedParam`, `IsNormalLinearLODEWithParam`,
  `IsNormalLinearLengthODEWithParam`).
- Literal refutation of Theorem 43 (`every_boolFun_has_boundedParam_ode`,
  `not_fnp_iff_normalLinearLengthODEWithParam_literal`): an existential bounded parameter `w` on
  a single deterministic function can realize any `{0, 1}`-valued function, including the halting
  problem.
- Repaired Theorem 43 (`odeTraceRel`, `odeTraceRel_mem_FNP`, `mem_searchDomain_odeTraceRel`,
  `exists_odeTraceRel_of_mem_FNP`, `mem_np_iff_normalLinearLengthODEWithParam`): exact
  characterization of `Cslib.Complexity.FNP` search relations and `Cslib.Complexity.NP` decision
  domains via normal linear length-ODEs with bounded parameters at clock
  `2 ^ ((∑ j, bitLen (y j) + 2) ^ c)`.
-/

public section

namespace Papers.lipics_mfcs_2019_23

open Turing.MultiTapeTM ComputableInPolyTime Cslib Cslib.Complexity

/-! ### Definition 42: Bounded Parameters and Normal Linear `L`-ODEs with Parameter -/

/-- Bounded parameter function `w : ℕ → (Fin p → ℕ) → ℤ` in the sense of Section 7:
`|w(t, y)| ≤ max t (max_j y_j)`. -/
@[expose] def IsBoundedParam {p : ℕ} (w : ℕ → (Fin p → ℕ) → ℤ) : Prop :=
  ∀ t y, (w t y).natAbs ≤ max t (Finset.univ.sup y)

/-- Definition 42: `g` is definable by a normal linear `L`-ODE with parameter `w` if `w` is
bounded and `g` solves an essentially linear `L`-IVP with `m = 1` auxiliary input `w` and normal
initial condition `v`. -/
@[expose] def IsNormalLinearLODEWithParam {p d : ℕ} (L : ℕ → (Fin p → ℕ) → ℤ)
    (g : ℕ → (Fin p → ℕ) → (Fin d → ℤ)) (w : ℕ → (Fin p → ℕ) → ℤ) : Prop :=
  IsBoundedParam w ∧
  ∃ (u : EssentiallyLinearODEData d 1 p) (v : (Fin p → ℕ) → (Fin d → ℤ)),
    IsNormalInit v ∧ IsLinearLODE L u v (fun t y _ => w t y) g

/-- Specialization of Definition 42 to `L(x, y) = lenZ x` (normal linear length-ODE with
parameter). -/
@[expose] def IsNormalLinearLengthODEWithParam {p d : ℕ}
    (g : ℕ → (Fin p → ℕ) → (Fin d → ℤ)) (w : ℕ → (Fin p → ℕ) → ℤ) : Prop :=
  IsNormalLinearLODEWithParam (fun t _ => lenZ (t : ℤ)) g w

/-! ### Literal Refutation of Deterministic Theorem 43 -/

/-- Every `{0, 1}`-valued Boolean predicate `P : (Fin p → ℕ) → Bool` (`p > 0`, even
uncomputable) is realized by a nonnegative dimension-1 normal linear length-ODE with nonnegative
bounded parameter `w` at every literal clock `2 ^ ((∑ j, bitLen (y j)) ^ c)`. -/
theorem every_boolFun_has_boundedParam_ode {p : ℕ} (hp : 0 < p) (P : (Fin p → ℕ) → Bool)
    (c : ℕ) :
    ∃ (g : ℕ → (Fin p → ℕ) → (Fin 1 → ℤ)) (w : ℕ → (Fin p → ℕ) → ℤ),
      IsNormalLinearLengthODEWithParam g w ∧
      (∀ t y, 0 ≤ w t y) ∧
      (∀ t y i, 0 ≤ g t y i) ∧
      ∀ y, (if P y then (1 : ℤ) else 0) =
        g (2 ^ ((∑ j : Fin p, bitLen (y j : ℤ)) ^ c)) y 0 := by
  let u : EssentiallyLinearODEData 1 1 p :=
    { A := fun _ _ => .const 0
      B := fun _ => .var (.inr (.inl 0))
      hA_deg := fun _ _ => rfl
      hB_deg := fun _ => rfl }
  let v : (Fin p → ℕ) → (Fin 1 → ℤ) := fun _ _ => 0
  let w : ℕ → (Fin p → ℕ) → ℤ := fun t y => if t = 1 then (if P y then 1 else 0) else 0
  let g := lodeSol (fun t _ => lenZ (t : ℤ)) v (fun s t y => u.evalRhs s (fun _ => w t y) t y)
  have hw : IsBoundedParam w := by
    intro t y
    by_cases ht : t = 1
    · subst ht
      by_cases hP : P y <;> simp [w, hP]
    · simp [w, ht]
  have hw_nonneg : ∀ t y, 0 ≤ w t y := by
    intro t y
    dsimp only [w]
    split_ifs <;> omega
  have hv : IsNormalInit v := fun _ => .inl ⟨0, fun _ => rfl⟩
  have hlin : IsLinearLODE (fun t _ => lenZ (t : ℤ)) u v (fun t y _ => w t y) g :=
    ⟨fun _ => rfl, fun _ _ => rfl⟩
  have h01 : ∀ x y, x ≤ 1 → g x y 0 = 0 := by
    intro x y hx
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx with rfl | rfl
    · rfl
    · have h0 : lenZ ((1 : ℕ) : ℤ) - lenZ ((0 : ℕ) : ℤ) = 0 := by decide
      dsimp only [g]
      change lodeStep (fun t _ => lenZ (t : ℤ))
        (fun acc t y' => u.evalRhs acc (fun _ => w t y') t y') (v y) 0 y 0 = 0
      rw [lodeStep_eq, h0]
      dsimp only
      rw [zero_mul]
      simp [v]
  have hg : ∀ x y, 2 ≤ x → g x y 0 = if P y then 1 else 0 := by
    intro x y hx
    induction x with
    | zero => omega
    | succ x ih =>
      have hev : ∀ (s : Fin 1 → ℤ) t y',
          u.evalRhs s (fun _ => w t y') t y' 0 = w t y' := by
        intro s t y'
        simp [u, EssentiallyLinearODEData.evalRhs_eq, EssentiallyLinearODEData.evalA_eq,
          EssentiallyLinearODEData.evalB_eq, SgPoly.eval_var, SgPoly.eval_const,
            mkLinearAuxEnv_inl, Matrix.mulVec, dotProduct]
      rcases Nat.eq_or_lt_of_le hx with h2 | hgt
      · have hx1 : x = 1 := by omega
        subst hx1
        have h1 : lenZ ((2 : ℕ) : ℤ) - lenZ ((1 : ℕ) : ℤ) = 1 := by decide
        have hg1 := h01 1 y le_rfl
        dsimp only [g] at hg1 ⊢
        rw [lodeSol_succ, lodeStep_eq, h1]
        dsimp only
        rw [one_mul, hev, hg1, zero_add]
        simp [w]
      · have hx2 : 2 ≤ x := by omega
        have hxne1 : x ≠ 1 := by omega
        have hw0 : w x y = 0 := by simp [w, hxne1]
        have ihx := ih hx2
        dsimp only [g] at ihx ⊢
        rw [lodeSol_succ, lodeStep_eq]
        dsimp only
        rw [hev, hw0, mul_zero, add_zero]
        exact ihx
  have hg_nonneg : ∀ t y i, 0 ≤ g t y i := by
    intro t y i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    by_cases ht : 2 ≤ t
    · rw [hg t y ht]
      split_ifs <;> omega
    · rw [h01 t y (by omega)]
  refine ⟨g, w, ⟨hw, u, v, hv, hlin⟩, hw_nonneg, hg_nonneg, fun y => ?_⟩
  have hsum_pos : 1 ≤ ∑ j : Fin p, bitLen (y j : ℤ) := by
    let j₀ : Fin p := ⟨0, hp⟩
    have hj0 := bitLen_pos (y j₀ : ℤ)
    have hle : bitLen (y j₀ : ℤ) ≤ ∑ j : Fin p, bitLen (y j : ℤ) :=
      Finset.single_le_sum (f := fun j => bitLen (y j : ℤ))
        (fun j _ => Nat.zero_le _) (Finset.mem_univ j₀)
    omega
  have h2 : 2 ≤ 2 ^ ((∑ j : Fin p, bitLen (y j : ℤ)) ^ c) :=
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ ((∑ j : Fin p, bitLen (y j : ℤ)) ^ c) :=
          Nat.pow_le_pow_right (by decide) (Nat.one_le_pow _ _ hsum_pos)
  exact (hg _ y h2).symm

/-- Literal refutation of Theorem 43: the halting predicate
`y ↦ ((Code.ofNatCode (y 0)).eval 0).Dom` is uncomputable (in particular, not in `FPTIME` /
`NP` / `FNP`), yet even with nonnegative (`ℕ`-valued) `g` and `w` it satisfies the literal
existential bounded-parameter length-ODE condition at clock `2 ^ (bitLen (y 0) ^ c)` for every
clock exponent `c`. -/
theorem not_fnp_iff_normalLinearLengthODEWithParam_literal :
    let haltFn : (Fin 1 → ℕ) → ℕ :=
      fun y => by classical exact if ((Nat.Partrec.Code.ofNatCode (y 0)).eval 0).Dom then 1 else 0
    (¬ Computable haltFn) ∧
    (∀ c : ℕ, ∃ (d : ℕ) (g : ℕ → (Fin 1 → ℕ) → (Fin d → ℤ)) (w : ℕ → (Fin 1 → ℕ) → ℤ)
        (h0 : 0 < d), IsNormalLinearLengthODEWithParam g w ∧
      (∀ t y, 0 ≤ w t y) ∧ (∀ t y i, 0 ≤ g t y i) ∧
      ∀ y, (haltFn y : ℤ) = g (2 ^ ((bitLen (y 0 : ℤ)) ^ c)) y ⟨0, h0⟩) := by
  classical
  let haltFn : (Fin 1 → ℕ) → ℕ :=
    fun y => if ((Nat.Partrec.Code.ofNatCode (y 0)).eval 0).Dom then 1 else 0
  refine ⟨?_, fun c => ?_⟩
  · intro hcomp
    have hpred : ComputablePred fun k : Nat.Partrec.Code => (k.eval 0).Dom := by
      let enc : Nat.Partrec.Code → (Fin 1 → ℕ) := fun k _ => Nat.Partrec.Code.encodeCode k
      have henc : Computable enc := by
        have h1 : Computable Nat.Partrec.Code.encodeCode := Computable.encode
        have h2 : Primrec (fun n : ℕ => (fun (_ : Fin 1) => n)) :=
          Primrec.fin_curry.mpr (Primrec.fst : Primrec₂ fun (n : ℕ) (_ : Fin 1) => n)
        exact h2.to_comp.comp h1
      have hbeq : Computable (fun k : Nat.Partrec.Code => decide (haltFn (enc k) = 1)) :=
        (Primrec.beq.to_comp.comp (hcomp.comp henc) (Computable.const 1)).of_eq fun k => by
          apply Bool.eq_iff_iff.mpr
          simp only [beq_iff_eq, decide_eq_true_eq]
          dsimp only [haltFn]
          split_ifs <;> rfl
      refine (hbeq.of_eq fun k => ?_).computablePred
      have hdec : Nat.Partrec.Code.ofNatCode (Nat.Partrec.Code.encodeCode k) = k := by
        rw [← Nat.Partrec.Code.encodeCode_eq, ← Nat.Partrec.Code.ofNatCode_eq,
          Denumerable.ofNat_encode]
      simp only [haltFn, enc, hdec]
      split_ifs with h <;> simp [h]
    exact ComputablePred.halting_problem 0 hpred
  · let P : (Fin 1 → ℕ) → Bool :=
      fun y => decide ((Nat.Partrec.Code.ofNatCode (y 0)).eval 0).Dom
    obtain ⟨g, w, hode, hw_nn, hg_nn, heq⟩ :=
      every_boolFun_has_boundedParam_ode Nat.zero_lt_one P c
    refine ⟨1, g, w, Nat.zero_lt_one, hode, hw_nn, hg_nn, fun y => ?_⟩
    have hspec : (haltFn y : ℤ) = if P y then 1 else 0 := by
      simp only [haltFn, P, decide_eq_true_eq]
      split_ifs <;> rfl
    rw [hspec, heq y]
    simp only [Fin.sum_univ_one]
    rfl

/-! ### Repaired Theorem 43 (`FNP` Soundness of Bounded-Parameter Normal Linear Length-ODEs) -/

/-- Bounded-parameter function extracted from a list `L : List ℤ` of jump-step values:
at `t = 2 ^ (j + 1) - 1` (`j < L.length`) returns `L[j]`, and `0` elsewhere. -/
@[expose] def traceParam (L : List ℤ) (t : ℕ) : ℤ :=
  if t + 1 = 2 ^ bitLen (t : ℤ) ∧ 1 ≤ t then L.getD (bitLen (t : ℤ) - 1) 0 else 0

/-- Jump-trace search relation `odeTraceRel u v h0 c : (Fin p → ℕ) → List Bool → Prop` associated
with a normal linear length-ODE `(u, v)` and exponential clock `2 ^ ((∑ j, bitLen (y j) + 2) ^ c)`.
A string `s` witnesses acceptance of `y` iff `s = encList encIntBin L` encodes the list of
jump-time parameters `L[j]` obeying `|L[j]| ≤ max (2 ^ (j + 1) - 1) (sup y)` under which the
ODE outputs `1` in coordinate `0`. -/
@[expose] def odeTraceRel {p d : ℕ} (u : EssentiallyLinearODEData d 1 p)
    (v : (Fin p → ℕ) → (Fin d → ℤ)) (h0 : 0 < d) (c : ℕ)
    (y : Fin p → ℕ) (s : List Bool) : Prop :=
  ∃ L : List ℤ,
    s = encList encIntBin L ∧
    L.length = (∑ j : Fin p, bitLen (y j : ℤ) + 2) ^ c ∧
    (∀ j < L.length, (L.getD j 0).natAbs ≤ max (2 ^ (j + 1) - 1) (Finset.univ.sup y)) ∧
    lodeSol (fun t _ => lenZ (t : ℤ)) v
      (fun acc t y' => u.evalRhs acc (fun _ => traceParam L t) t y')
      (2 ^ ((∑ j : Fin p, bitLen (y j : ℤ) + 2) ^ c)) y ⟨0, h0⟩ = 1

private theorem traceParam_jump (L : List ℤ) (j : ℕ) :
    traceParam L (2 ^ (j + 1) - 1) = L.getD j 0 := by
  have hge2 : 2 ≤ 2 ^ (j + 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h1 : 1 ≤ 2 ^ (j + 1) - 1 := by omega
  have hsub : 2 ^ (j + 1) - 1 + 1 = 2 ^ (j + 1) := by omega
  have hb_le : bitLen ((2 ^ (j + 1) - 1 : ℕ) : ℤ) ≤ j + 1 := by
    rw [bitLen_eq_size_of_ne_zero (by omega)]
    exact Nat.size_le.mpr (by omega)
  have hb_ge : j + 1 ≤ bitLen ((2 ^ (j + 1) - 1 : ℕ) : ℤ) := by
    rw [bitLen_eq_size_of_ne_zero (by omega)]
    apply Nat.lt_size.mpr
    have hp : 2 ^ j + 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ]; ring
    have hpos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    omega
  have hb : bitLen ((2 ^ (j + 1) - 1 : ℕ) : ℤ) = j + 1 := le_antisymm hb_le hb_ge
  simp only [traceParam, hsub, hb, h1, and_self, ↓reduceIte]
  simp

private theorem lodeSol_congr_rhs {p d : ℕ} (L : ℕ → (Fin p → ℕ) → ℤ)
    (v : (Fin p → ℕ) → (Fin d → ℤ))
    (h₁ h₂ : (Fin d → ℤ) → ℕ → (Fin p → ℕ) → (Fin d → ℤ)) (x : ℕ) (y : Fin p → ℕ)
    (heq : ∀ t ∈ jumpList L x y, ∀ acc, h₁ acc t y = h₂ acc t y) :
    lodeSol L v h₁ x y = lodeSol L v h₂ x y := by
  rw [isLODE_eq_foldl (f := lodeSol L v h₁) (fun _ _ => rfl) x y,
    isLODE_eq_foldl (f := lodeSol L v h₂) (fun _ _ => rfl) x y]
  have hfold : ∀ (l : List ℕ) (init : Fin d → ℤ),
      (∀ t ∈ l, ∀ acc, h₁ acc t y = h₂ acc t y) →
      l.foldl (fun acc t => lodeStep L h₁ acc t y) init =
        l.foldl (fun acc t => lodeStep L h₂ acc t y) init := by
    intro l init hl
    induction l generalizing init with
    | nil => rfl
    | cons t l ih =>
      simp only [List.foldl_cons]
      have ht : ∀ acc, h₁ acc t y = h₂ acc t y := hl t (by simp)
      have hstep : lodeStep L h₁ init t y = lodeStep L h₂ init t y := by
        funext i
        simp [lodeStep_eq, ht init]
      rw [hstep]
      exact ih _ fun t' ht' => hl t' (by simp [ht'])
  exact hfold (jumpList L x y) (v y) heq

private theorem jumpList_lenZ_exp {p : ℕ} (e : ℕ) (y : Fin p → ℕ) :
    jumpList (fun t _ => lenZ (t : ℤ)) (2 ^ e) y =
      (List.range e).map (fun j => 2 ^ (j + 1) - 1) := by
  rw [jumpList_lenZ_eq, Nat.size_pow]
  simp

/-- Projection of `odeTraceRel u v h0 c` onto instances equals existence of a bounded
parameter `w` driving `(u, v)` to `1` at clock `2 ^ ((∑ j, bitLen (y j) + 2) ^ c)`. -/
theorem mem_searchDomain_odeTraceRel {p d : ℕ} (u : EssentiallyLinearODEData d 1 p)
    (v : (Fin p → ℕ) → (Fin d → ℤ)) (h0 : 0 < d) (c : ℕ) (y : Fin p → ℕ) :
    y ∈ searchDomain (odeTraceRel u v h0 c) ↔
      ∃ w : ℕ → (Fin p → ℕ) → ℤ, IsBoundedParam w ∧
        lodeSol (fun t _ => lenZ (t : ℤ)) v
          (fun acc t y' => u.evalRhs acc (fun _ => w t y') t y')
          (2 ^ ((∑ j : Fin p, bitLen (y j : ℤ) + 2) ^ c)) y ⟨0, h0⟩ = 1 := by
  constructor
  · rintro ⟨s, L, _, hlen, hbd, hsol⟩
    let w : ℕ → (Fin p → ℕ) → ℤ := fun t y' =>
      if t + 1 = 2 ^ bitLen (t : ℤ) ∧ 1 ≤ t ∧ bitLen (t : ℤ) - 1 < L.length then
        if (L.getD (bitLen (t : ℤ) - 1) 0).natAbs ≤ max t (Finset.univ.sup y') then
          L.getD (bitLen (t : ℤ) - 1) 0
        else 0
      else 0
    refine ⟨w, fun t y' => ?_, ?_⟩
    · dsimp only [w]
      split_ifs with h1 h2
      · exact h2
      · simp
      · simp
    · rw [← hsol]
      refine congrArg (· ⟨0, h0⟩) (lodeSol_congr_rhs _ _ _ _ _ y fun t ht acc => ?_)
      rw [jumpList_lenZ_exp, List.mem_map] at ht
      rcases ht with ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj
      have htj := traceParam_jump L j
      have hge2 : 2 ≤ 2 ^ (j + 1) := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hb_le : bitLen ((2 ^ (j + 1) - 1 : ℕ) : ℤ) ≤ j + 1 := by
        rw [bitLen_eq_size_of_ne_zero (by omega)]
        exact Nat.size_le.mpr (by omega)
      have hb_ge : j + 1 ≤ bitLen ((2 ^ (j + 1) - 1 : ℕ) : ℤ) := by
        rw [bitLen_eq_size_of_ne_zero (by omega)]
        apply Nat.lt_size.mpr
        have hp : 2 ^ j + 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ]; ring
        have hpos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        omega
      have hb : bitLen ((2 ^ (j + 1) - 1 : ℕ) : ℤ) = j + 1 := le_antisymm hb_le hb_ge
      have hsub : 2 ^ (j + 1) - 1 + 1 = 2 ^ (j + 1) := by omega
      have hbdj : (L.getD j 0).natAbs ≤ max (2 ^ (j + 1) - 1) (Finset.univ.sup y) :=
        hbd j (by omega)
      have hw_eq : w (2 ^ (j + 1) - 1) y = traceParam L (2 ^ (j + 1) - 1) := by
        rw [htj]
        dsimp only [w]
        rw [hb, hsub, Nat.add_sub_cancel]
        have hc1 : 2 ^ (j + 1) = 2 ^ (j + 1) ∧ 1 ≤ 2 ^ (j + 1) - 1 ∧ j < L.length :=
          ⟨rfl, by omega, by omega⟩
        simp only [hc1, hbdj, and_self, ↓reduceIte]
      rw [hw_eq]
  · rintro ⟨w, hw, hsol⟩
    let E := (∑ j : Fin p, bitLen (y j : ℤ) + 2) ^ c
    let L : List ℤ := (List.range E).map (fun j => w (2 ^ (j + 1) - 1) y)
    refine ⟨encList encIntBin L, L, rfl, by simp [L, E], fun j hj => ?_, ?_⟩
    · simp only [L, List.length_map, List.length_range] at hj
      have hget : L.getD j 0 = w (2 ^ (j + 1) - 1) y := by
        rw [List.getD_eq_getElem?_getD]
        dsimp only [L]
        rw [List.getElem?_map, List.getElem?_range hj]
        rfl
      rw [hget]
      exact hw (2 ^ (j + 1) - 1) y
    · rw [← hsol]
      refine congrArg (· ⟨0, h0⟩) (lodeSol_congr_rhs _ _ _ _ _ y fun t ht acc => ?_)
      rw [jumpList_lenZ_exp, List.mem_map] at ht
      rcases ht with ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj
      have hget : L.getD j 0 = w (2 ^ (j + 1) - 1) y := by
        rw [List.getD_eq_getElem?_getD]
        dsimp only [L, E]
        rw [List.getElem?_map, List.getElem?_range hj]
        rfl
      have htr : traceParam L (2 ^ (j + 1) - 1) = w (2 ^ (j + 1) - 1) y := by
        rw [traceParam_jump, hget]
      rw [htr]

private def sgMapAuxCastSucc {d m p : ℕ} :
    SgPoly (LinearODEVar d m p) → SgPoly (LinearODEVar d m (p + 1))
  | .var (.inl i) => .var (.inl i)
  | .var (.inr (.inl a)) => .var (.inr (.inl a))
  | .var (.inr (.inr (.inl u))) => .var (.inr (.inr (.inl u)))
  | .var (.inr (.inr (.inr j))) => .var (.inr (.inr (.inr j.castSucc)))
  | .const c => .const c
  | .add a b => .add (sgMapAuxCastSucc a) (sgMapAuxCastSucc b)
  | .sub a b => .sub (sgMapAuxCastSucc a) (sgMapAuxCastSucc b)
  | .mul a b => .mul (sgMapAuxCastSucc a) (sgMapAuxCastSucc b)
  | .sg a => .sg (sgMapAuxCastSucc a)

private theorem sgMapAuxCastSucc_degInFin {d m p : ℕ} :
    ∀ P : SgPoly (LinearODEVar d m p),
      P.degInFin = 0 → (sgMapAuxCastSucc P).degInFin = 0
  | .var (.inl _), h => by simp [SgPoly.degInFin] at h
  | .var (.inr (.inl _)), _ => rfl
  | .var (.inr (.inr (.inl _))), _ => rfl
  | .var (.inr (.inr (.inr _))), _ => rfl
  | .const _, _ => rfl
  | .add a b, h => by
    simp only [SgPoly.degInFin, Nat.max_eq_zero_iff] at h
    simp [sgMapAuxCastSucc, SgPoly.degInFin, sgMapAuxCastSucc_degInFin a h.1,
      sgMapAuxCastSucc_degInFin b h.2]
  | .sub a b, h => by
    simp only [SgPoly.degInFin, Nat.max_eq_zero_iff] at h
    simp [sgMapAuxCastSucc, SgPoly.degInFin, sgMapAuxCastSucc_degInFin a h.1,
      sgMapAuxCastSucc_degInFin b h.2]
  | .mul a b, h => by
    simp only [SgPoly.degInFin, Nat.add_eq_zero_iff] at h
    simp [sgMapAuxCastSucc, SgPoly.degInFin, sgMapAuxCastSucc_degInFin a h.1,
      sgMapAuxCastSucc_degInFin b h.2]
  | .sg a, _ => rfl

private theorem sgMapAuxCastSucc_eval {d m p : ℕ}
    (s : Fin d → ℤ) (hv : Fin m → ℤ) (x : ℕ) (y : Fin (p + 1) → ℕ) :
    ∀ P : SgPoly (LinearODEVar d m p),
      (sgMapAuxCastSucc P).eval (Sum.elim s (mkLinearAuxEnv hv x y)) =
        P.eval (Sum.elim s (mkLinearAuxEnv hv x (fun j => y j.castSucc)))
  | .var (.inl _) => rfl
  | .var (.inr (.inl _)) => rfl
  | .var (.inr (.inr (.inl _))) => rfl
  | .var (.inr (.inr (.inr _))) => rfl
  | .const _ => rfl
  | .add a b => by
    dsimp [sgMapAuxCastSucc, SgPoly.eval]
    rw [sgMapAuxCastSucc_eval s hv x y a, sgMapAuxCastSucc_eval s hv x y b]
  | .sub a b => by
    dsimp [sgMapAuxCastSucc, SgPoly.eval]
    rw [sgMapAuxCastSucc_eval s hv x y a, sgMapAuxCastSucc_eval s hv x y b]
  | .mul a b => by
    dsimp [sgMapAuxCastSucc, SgPoly.eval]
    rw [sgMapAuxCastSucc_eval s hv x y a, sgMapAuxCastSucc_eval s hv x y b]
  | .sg a => by
    dsimp [sgMapAuxCastSucc, SgPoly.eval]
    rw [sgMapAuxCastSucc_eval s hv x y a]

private def liftLinearODEData {d m p : ℕ} (u : EssentiallyLinearODEData d m p) :
    EssentiallyLinearODEData d m (p + 1) where
  A i j := sgMapAuxCastSucc (u.A i j)
  B i := sgMapAuxCastSucc (u.B i)
  hA_deg i j := sgMapAuxCastSucc_degInFin (u.A i j) (u.hA_deg i j)
  hB_deg i := sgMapAuxCastSucc_degInFin (u.B i) (u.hB_deg i)

private theorem liftLinearODEData_evalRhs {d m p : ℕ} (u : EssentiallyLinearODEData d m p)
    (s : Fin d → ℤ) (hv : Fin m → ℤ) (x : ℕ) (y : Fin (p + 1) → ℕ) :
    (liftLinearODEData u).evalRhs s hv x y = u.evalRhs s hv x (fun j => y j.castSucc) := by
  funext i
  simp only [liftLinearODEData, EssentiallyLinearODEData.evalRhs_eq,
    EssentiallyLinearODEData.evalA_eq, EssentiallyLinearODEData.evalB_eq, Pi.add_apply,
    Matrix.mulVec, dotProduct]
  simp_rw [sgMapAuxCastSucc_eval]

private theorem unary_pow_sum_computable {p : ℕ} (c : ℕ) :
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

private theorem sup_fin_computableInPolyTime {p : ℕ} :
    ComputableInPolyTime (fun y : Fin p → ℕ => Finset.univ.sup y) (encPi encNat) encNat := by
  induction (Finset.univ : Finset (Fin p)) using Finset.induction with
  | empty => exact (const (encOut := encNat) (0 : ℕ)).of_enc_eq fun _ => by simp
  | @insert a s _ ih =>
    have ha := pi_apply encNat a
    have hmax := ((binary_le' ha ih).ite' ih ha)
    exact hmax.of_enc_eq fun y => congrArg encNat (by
      rw [Finset.sup_insert]
      by_cases h : y a ≤ s.sup y
      · rw [sup_eq_right.mpr h]
        simp only [h, decide_true, ↓reduceIte]
      · rw [sup_eq_left.mpr (le_of_not_ge h)]
        simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte])

/-- Every search relation `odeTraceRel u v h0 c` defined by a normal linear length-ODE with
bounded parameter belongs to `Cslib.Complexity.FNP (encPi encNat)`. -/
theorem odeTraceRel_mem_FNP {p d : ℕ} (u : EssentiallyLinearODEData d 1 p)
    (v : (Fin p → ℕ) → (Fin d → ℤ)) (hv : IsNormalInit v) (h0 : 0 < d) (c : ℕ) :
    odeTraceRel u v h0 c ∈ FNP (encPi encNat) := by
  let S : (Fin p → ℕ) → ℕ := fun y => ∑ j : Fin p, bitLen (y j : ℤ) + 2
  have hS_poly : ∀ y : Fin p → ℕ, S y ≤ (p + 2) * ((encPi encNat y).length + 1) := by
    intro y
    have hterm : ∀ j : Fin p, bitLen (y j : ℤ) ≤ (encPi encNat y).length + 1 := by
      intro j
      have hj := length_le_encPi encNat y j
      rw [encNat_apply, Nat.size_eq_bits_len] at hj
      rw [bitLen_eq]
      rw [Int.natAbs_natCast]
      omega
    have hsum : ∑ j : Fin p, bitLen (y j : ℤ) ≤ ∑ _ : Fin p, ((encPi encNat y).length + 1) :=
      Finset.sum_le_sum fun j _ => hterm j
    simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hsum
    dsimp only [S]
    calc ∑ j : Fin p, bitLen (y j : ℤ) + 2
        ≤ p * ((encPi encNat y).length + 1) + 2 * ((encPi encNat y).length + 1) := by omega
      _ = (p + 2) * ((encPi encNat y).length + 1) := by ring
  let q_bal : Polynomial ℕ :=
    Polynomial.C (3 * (p + 2) ^ (2 * c) + 3 * (p + 2) ^ c) * (Polynomial.X + 1) ^ (2 * c + 1)
  have hbal : ∀ y s, odeTraceRel u v h0 c y s → s.length ≤ q_bal.eval (encPi encNat y).length := by
    rintro y s ⟨L, rfl, hlen, hbd, _⟩
    have hsup_lt : Finset.univ.sup y < 2 ^ (encPi encNat y).length := by
      refine (Finset.sup_lt_iff Nat.one_le_two_pow).mpr fun j _ => ?_
      have hj := length_le_encPi encNat y j
      rw [encNat_apply, Nat.size_eq_bits_len] at hj
      exact (Nat.lt_size_self (y j)).trans_le (Nat.pow_le_pow_right (by decide) hj)
    have hlen_elem : ∀ z ∈ L, (encIntBin z).length ≤ S y ^ c + (encPi encNat y).length + 1 := by
      intro z hz
      rw [List.mem_iff_getElem] at hz
      rcases hz with ⟨j, hj, rfl⟩
      have hbdj := hbd j hj
      have hget : L.getD j 0 = L[j] := by simp [List.getD_eq_getElem?_getD, hj]
      rw [hget] at hbdj
      have h2lt : 2 ^ (j + 1) - 1 < 2 ^ (S y ^ c) := by
        have hp : 2 ^ (j + 1) ≤ 2 ^ (S y ^ c) :=
          Nat.pow_le_pow_right (by decide) (by rw [← hlen]; omega)
        have hpos : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
        omega
      have hlt_pow : (L[j]).natAbs < 2 ^ (S y ^ c + (encPi encNat y).length) := by
        have hm : max (2 ^ (j + 1) - 1) (Finset.univ.sup y) <
            max (2 ^ (S y ^ c)) (2 ^ (encPi encNat y).length) := max_lt_max h2lt hsup_lt
        have h1 : 2 ^ (S y ^ c) ≤ 2 ^ (S y ^ c + (encPi encNat y).length) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : 2 ^ (encPi encNat y).length ≤ 2 ^ (S y ^ c + (encPi encNat y).length) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        exact hbdj.trans_lt (hm.trans_le (max_le h1 h2))
      have hsz : (L[j]).natAbs.size ≤ S y ^ c + (encPi encNat y).length := Nat.size_le.mpr hlt_pow
      rw [length_encIntBin]
      omega
    have hl_le := length_encList_le encIntBin L hlen_elem
    rw [hlen] at hl_le
    let N := (encPi encNat y).length + 1
    have hS_pow : S y ^ c ≤ (p + 2) ^ c * N ^ c := by
      calc S y ^ c ≤ ((p + 2) * N) ^ c := Nat.pow_le_pow_left (hS_poly y) c
        _ = (p + 2) ^ c * N ^ c := mul_pow _ _ c
    have h1_le_N : 1 ≤ N := by omega
    have hN_2c : N ^ (2 * c) ≤ N ^ (2 * c + 1) := Nat.pow_le_pow_right h1_le_N (by omega)
    have hlen_eq : (encPi encNat y).length + 1 = N := rfl
    have h_inner : 2 * (S y ^ c + (encPi encNat y).length + 1) + 1 ≤
        2 * S y ^ c + 3 * N := by omega
    have hl_calc : (encList encIntBin L).length ≤
        (3 * (p + 2) ^ (2 * c) + 3 * (p + 2) ^ c) * N ^ (2 * c + 1) := by
      calc (encList encIntBin L).length
          ≤ S y ^ c * (2 * (S y ^ c + (encPi encNat y).length + 1) + 1) := hl_le
        _ ≤ S y ^ c * (2 * S y ^ c + 3 * N) := Nat.mul_le_mul_left _ h_inner
        _ = 2 * (S y ^ c * S y ^ c) + 3 * (S y ^ c * N) := by ring
        _ ≤ 2 * (((p + 2) ^ c * N ^ c) * ((p + 2) ^ c * N ^ c)) +
              3 * (((p + 2) ^ c * N ^ c) * N) := by
            gcongr
        _ = 2 * (p + 2) ^ (2 * c) * N ^ (2 * c) + 3 * (p + 2) ^ c * N ^ (c + 1) := by
            rw [show 2 * c = c + c by omega, pow_add, pow_succ]
            ring
        _ ≤ 2 * (p + 2) ^ (2 * c) * N ^ (2 * c + 1) +
              3 * (p + 2) ^ c * N ^ (2 * c + 1) := by
            have hNc1 : N ^ (c + 1) ≤ N ^ (2 * c + 1) :=
              Nat.pow_le_pow_right h1_le_N (by omega)
            gcongr
        _ ≤ (3 * (p + 2) ^ (2 * c) + 3 * (p + 2) ^ c) * N ^ (2 * c + 1) := by
            calc 2 * (p + 2) ^ (2 * c) * N ^ (2 * c + 1) + 3 * (p + 2) ^ c * N ^ (2 * c + 1)
                ≤ 3 * (p + 2) ^ (2 * c) * N ^ (2 * c + 1) +
                    3 * (p + 2) ^ c * N ^ (2 * c + 1) := by gcongr; decide
              _ = (3 * (p + 2) ^ (2 * c) + 3 * (p + 2) ^ c) * N ^ (2 * c + 1) := by ring
    simpa only [q_bal, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, hlen_eq] using hl_calc
  let D := Decoder.list Decoder.intBin
  let encPairIn : ((Fin p → ℕ) × List Bool) ↪ List Bool := encPair (encPi encNat) encBits
  have hy_in : ComputableInPolyTime (fun q : (Fin p → ℕ) × List Bool => q.1)
      encPairIn (encPi encNat) := fst _ _
  have hs_in : ComputableInPolyTime (fun q : (Fin p → ℕ) × List Bool => q.2)
      encPairIn encBits := snd _ _
  have hL_dec : ComputableInPolyTime (fun q : (Fin p → ℕ) × List Bool => D.decode q.2)
      encPairIn (encList encIntBin) := D.computableInPolyTime.comp hs_in
  have hc1 : ComputableInPolyTime
      (fun q : (Fin p → ℕ) × List Bool => decide (q.2 = encList encIntBin (D.decode q.2)))
      encPairIn encBool :=
    hs_in.decide_eq' ((of_eq (f := encList encIntBin) (encOut := encBits) fun _ => rfl).comp hL_dec)
  have hc2' : ComputableInPolyTime
      (fun q : (Fin p → ℕ) × List Bool => decide ((D.decode q.2).length = S q.1 ^ c))
      encPairIn encBool :=
    ((length_list encIntBin).comp hL_dec).decide_eq' ((unary_pow_sum_computable c).comp hy_in)
  have hc3 : ComputableInPolyTime
      (fun q : (Fin p → ℕ) × List Bool =>
        (List.range (D.decode q.2).length).all fun j =>
          decide (((D.decode q.2).getD j 0).natAbs ≤ max (2 ^ (j + 1) - 1) (Finset.univ.sup q.1)))
      encPairIn encBool := by
    have htest : ComputableInPolyTime
        (fun x : ((Fin p → ℕ) × List Bool) × ℕ =>
          decide (((D.decode x.1.2).getD x.2 0).natAbs ≤
            max (2 ^ (x.2 + 1) - 1) (Finset.univ.sup x.1.1)))
        (encPair encPairIn encUnary) encBool := by
      have hxL : ComputableInPolyTime
          (fun x : ((Fin p → ℕ) × List Bool) × ℕ => D.decode x.1.2)
          (encPair encPairIn encUnary) (encList encIntBin) :=
        hL_dec.comp (fst _ _)
      have hxj := snd encPairIn encUnary
      have hLHS : ComputableInPolyTime
          (fun x : ((Fin p → ℕ) × List Bool) × ℕ => ((D.decode x.1.2).getD x.2 0).natAbs)
          (encPair encPairIn encUnary) encNat :=
        intBin_natAbs.comp (listGetDWithInput hxL hxj 0)
      have hpow : ComputableInPolyTime
          (fun x : ((Fin p → ℕ) × List Bool) × ℕ => 2 ^ (x.2 + 1) - 1)
          (encPair encPairIn encUnary) encNat :=
        (binary_two_pow.comp (unary_add.comp (hxj.prod (const 1)))).binary_sub' (const 1)
      have hsup : ComputableInPolyTime
          (fun x : ((Fin p → ℕ) × List Bool) × ℕ => Finset.univ.sup x.1.1)
          (encPair encPairIn encUnary) encNat :=
        sup_fin_computableInPolyTime.comp (hy_in.comp (fst _ _))
      have hRHS : ComputableInPolyTime
          (fun x : ((Fin p → ℕ) × List Bool) × ℕ =>
            max (2 ^ (x.2 + 1) - 1) (Finset.univ.sup x.1.1))
          (encPair encPairIn encUnary) encNat :=
        ((binary_le' hpow hsup).ite' hsup hpow).of_enc_eq fun x => congrArg encNat (by
          by_cases h : 2 ^ (x.2 + 1) - 1 ≤ Finset.univ.sup x.1.1 <;> simp [h, max_def])
      exact binary_le' hLHS hRHS
    exact allWith htest id' (range.comp ((length_list encIntBin).comp hL_dec))
  let u_ext := liftLinearODEData u
  let v_ext : (Fin (p + 1) → ℕ) → (Fin d → ℤ) := fun y' => v (fun j => y' j.castSucc)
  have hv_ext : IsNormalInit v_ext := by
    intro i
    rcases hv i with ⟨a, ha⟩ | ⟨j, hj⟩
    · exact .inl ⟨a, fun y' => ha _⟩
    · exact .inr ⟨j.castSucc, fun y' => hj _⟩
  let h_ext : ℕ → (Fin (p + 1) → ℕ) → (Fin 1 → ℤ) :=
    fun t y' _ => traceParam (D.decode (bitsOfNat1 (y' (Fin.last p)))) t
  have hh_ext : ComputableInPolyTime (fun q : ℕ × (Fin (p + 1) → ℕ) => h_ext q.1 q.2)
      (encPair encNat (encPi encNat)) (encPi encIntBin) := by
    refine ComputableInPolyTime.pi fun i => ?_
    have ht : ComputableInPolyTime (fun q : ℕ × (Fin (p + 1) → ℕ) => q.1)
        (encPair encNat (encPi encNat)) encNat := fst _ _
    have hL' : ComputableInPolyTime
        (fun q : ℕ × (Fin (p + 1) → ℕ) => D.decode (bitsOfNat1 (q.2 (Fin.last p))))
        (encPair encNat (encPi encNat)) (encList encIntBin) :=
      D.computableInPolyTime.comp
        (bitsOfNat1_computableInPolyTime.comp ((pi_apply encNat (Fin.last p)).comp (snd _ _)))
    have hbl : ComputableInPolyTime (fun q : ℕ × (Fin (p + 1) → ℕ) => bitLen (q.1 : ℤ))
        (encPair encNat (encPi encNat)) encUnary :=
      bitLen_computableInPolyTime.comp (intBin_natCast.comp ht)
    have hc_pow : ComputableInPolyTime
        (fun q : ℕ × (Fin (p + 1) → ℕ) => decide (q.1 + 1 = 2 ^ bitLen (q.1 : ℤ)))
        (encPair encNat (encPi encNat)) encBool :=
      (binary_add' ht (const 1)).decide_eq' (binary_two_pow.comp hbl)
    have hc_pos : ComputableInPolyTime
        (fun q : ℕ × (Fin (p + 1) → ℕ) => decide (1 ≤ q.1))
        (encPair encNat (encPi encNat)) encBool :=
      binary_le' (const 1) ht
    have hval := listGetDWithInput hL' (unary_sub' hbl (const 1)) 0
    have hres := ((bool_and' hc_pow hc_pos).ite' hval (const (0 : ℤ)))
    exact hres.of_enc_eq fun q => congrArg encIntBin (by simp [h_ext, traceParam])
  let f_ext := lodeSol (fun t _ => lenZ (t : ℤ)) v_ext
    (fun acc t y' => u_ext.evalRhs acc (h_ext t y') t y')
  have hf_ext : ComputableInPolyTime (fun q : ℕ × (Fin (p + 1) → ℕ) => f_ext q.1 q.2)
      (encPair encNat (encPi encNat)) (encPi encIntBin) :=
    computableInPolyTime_linearLengthODE u_ext v_ext h_ext f_ext
      ⟨fun _ => rfl, fun _ _ => rfl⟩ (isNormalInit_computableInPolyTime hv_ext) hh_ext
  have hf_eq : ∀ (x : ℕ) (y : Fin p → ℕ) (s : List Bool),
      f_ext x (Fin.snoc y (natOfBits1 s)) =
        lodeSol (fun t _ => lenZ (t : ℤ)) v
          (fun acc t y' => u.evalRhs acc (fun _ => traceParam (D.decode s) t) t y') x y := by
    intro x y s
    induction x with
    | zero =>
      simp only [f_ext, lodeSol_zero, v_ext]
      congr 1
      funext j
      exact Fin.snoc_castSucc (α := fun _ => ℕ) (natOfBits1 s) y j
    | succ x ih =>
      simp only [f_ext, lodeSol_succ] at ih ⊢
      dsimp only [u_ext]
      rw [ih]
      have hys : (fun j : Fin p => Fin.snoc (α := fun _ => ℕ) y (natOfBits1 s) j.castSucc) = y := by
        funext j; exact Fin.snoc_castSucc (α := fun _ => ℕ) (natOfBits1 s) y j
      have hlast : h_ext x (Fin.snoc y (natOfBits1 s)) = fun _ => traceParam (D.decode s) x := by
        funext _
        simp [h_ext, Fin.snoc_last]
      simp_rw [lodeStep_eq]
      rw [liftLinearODEData_evalRhs, hys, hlast]
  have hyext_poly : ComputableInPolyTime
      (fun q : (Fin p → ℕ) × List Bool => Fin.snoc q.1 (natOfBits1 q.2))
      encPairIn (encPi encNat) := by
    refine ComputableInPolyTime.pi fun i => ?_
    induction i using Fin.lastCases with
    | last =>
      exact (natOfBits1_computableInPolyTime.comp hs_in).of_enc_eq fun q =>
        congrArg encNat (Fin.snoc_last (α := fun _ => ℕ) (natOfBits1 q.2) q.1)
    | cast j =>
      exact ((pi_apply encNat j).comp hy_in).of_enc_eq fun q =>
        congrArg encNat (Fin.snoc_castSucc (α := fun _ => ℕ) (natOfBits1 q.2) q.1 j)
  have hclock : ComputableInPolyTime
      (fun q : (Fin p → ℕ) × List Bool => 2 ^ (S q.1 ^ c))
      encPairIn encNat :=
    binary_two_pow.comp ((unary_pow_sum_computable c).comp hy_in)
  have hsol_poly : ComputableInPolyTime
      (fun q : (Fin p → ℕ) × List Bool =>
        (f_ext (2 ^ (S q.1 ^ c)) (Fin.snoc q.1 (natOfBits1 q.2))) ⟨0, h0⟩)
      encPairIn encIntBin :=
    ((pi_apply (Index :=
      Fin d) encIntBin ⟨0, h0⟩).comp (hf_ext.comp (hclock.prod hyext_poly))).of_enc_eq
      fun _ => rfl
  have hc4 : ComputableInPolyTime
      (fun q : (Fin p → ℕ) × List Bool =>
        decide ((f_ext (2 ^ (S q.1 ^ c)) (Fin.snoc q.1 (natOfBits1 q.2))) ⟨0, h0⟩ = 1))
      encPairIn encBool :=
    hsol_poly.decide_eq' (const (1 : ℤ))
  refine ⟨⟨q_bal, hbal⟩, fun q =>
      decide (q.2 = encList encIntBin (D.decode q.2)) &&
      decide ((D.decode q.2).length = S q.1 ^ c) &&
      ((List.range (D.decode q.2).length).all fun j =>
        decide (((D.decode q.2).getD j 0).natAbs ≤ max (2 ^ (j + 1) - 1) (Finset.univ.sup q.1))) &&
      decide ((f_ext (2 ^ (S q.1 ^ c)) (Fin.snoc q.1 (natOfBits1 q.2))) ⟨0, h0⟩ = 1),
    ?_, fun y s => ?_⟩
  · exact bool_and' (bool_and' (bool_and' hc1 hc2') hc3) hc4
  · simp only [Bool.and_eq_true, decide_eq_true_eq, hf_eq]
    constructor
    · rintro ⟨L, rfl, hlen, hbd, hsol⟩
      have hdec : D.decode (encList encIntBin L) = L := D.decode_enc L
      refine ⟨⟨⟨by rw [hdec], by rw [hdec]; exact hlen⟩, ?_⟩, by rw [hdec]; exact hsol⟩
      rw [hdec, List.all_eq_true]
      intro j hj
      rw [List.mem_range] at hj
      simpa using hbd j hj
    · rintro ⟨⟨⟨hs, hlen⟩, hall⟩, hsol⟩
      refine ⟨D.decode s, hs, hlen, fun j hj => ?_, hsol⟩
      rw [List.all_eq_true] at hall
      simpa using hall j (List.mem_range.mpr hj)

/-! ### Repaired Theorem 43 (`FNP` Completeness and `NP` Equivalence) -/

private theorem exists_first_false (P : ℕ → Bool) (N : ℕ) (hN : P N = false) :
    ∃ r ≤ N, (∀ i < r, P i = true) ∧ P r = false := by
  induction N using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hall : ∀ i < n, P i = true
    · exact ⟨n, le_rfl, hall, hN⟩
    · push Not at hall
      rcases hall with ⟨i, hin, hi⟩
      have hif : P i = false := Bool.eq_false_iff.mpr hi
      rcases ih i hin hif with ⟨r, hr, hprev, hrP⟩
      exact ⟨r, hr.trans hin.le, hprev, hrP⟩

/-- Repaired Theorem 43 (completeness & domain equivalence for `FNP`):
every `R ∈ Cslib.Complexity.FNP (encPi encNat)` admits a normal linear length-ODE `(u, v)` with
bounded parameter such that `R` search-reduces to `odeTraceRel u v h0 c` preserving `searchDomain`
identically (`searchDomain R = searchDomain (odeTraceRel u v h0 c)`). -/
theorem exists_odeTraceRel_of_mem_FNP {p : ℕ} {R : (Fin p → ℕ) → List Bool → Prop}
    (hR : R ∈ FNP (encPi encNat)) :
    ∃ (d c : ℕ) (u : EssentiallyLinearODEData d 1 p) (v : (Fin p → ℕ) → (Fin d → ℤ))
      (h0 : 0 < d),
      IsNormalInit v ∧
      SearchReducible (encPi encNat) (encPi encNat) R (odeTraceRel u v h0 c) ∧
      searchDomain R = searchDomain (odeTraceRel u v h0 c) := by
  obtain ⟨q, V, hV, hRV⟩ := mem_FNP_iff_exists_bounded.mp hR
  let verifierNat : (Fin (p + 1) → ℕ) → ℕ := fun arg =>
    let y : Fin p → ℕ := fun j => arg j.castSucc
    let sNat := arg (Fin.last p)
    let s := bitsOfNat1 sNat
    if 1 ≤ sNat ∧ s.length ≤ q.eval (encPi encNat y).length ∧ V (y, s) = true then 1 else 0
  have hver_poly : ComputableInPolyTime verifierNat (encPi encNat) encNat := by
    let hy : (Fin (p + 1) → ℕ) → (Fin p → ℕ) := fun arg j => arg j.castSucc
    have hy_poly : ComputableInPolyTime hy (encPi encNat) (encPi encNat) :=
      ComputableInPolyTime.pi fun j => pi_apply encNat j.castSucc
    have hsNat_poly : ComputableInPolyTime (fun arg : Fin (p + 1) → ℕ => arg (Fin.last p))
        (encPi encNat) encNat := pi_apply encNat (Fin.last p)
    have hs_poly : ComputableInPolyTime (fun arg : Fin (p + 1) → ℕ => bitsOfNat1 (arg (Fin.last p)))
        (encPi encNat) encBits := bitsOfNat1_computableInPolyTime.comp hsNat_poly
    have hpos : ComputableInPolyTime (fun arg : Fin (p + 1) → ℕ => decide (1 ≤ arg (Fin.last p)))
        (encPi encNat) encBool := binary_le' (const 1) hsNat_poly
    have hlen : ComputableInPolyTime
        (fun arg : Fin (p + 1) → ℕ =>
          decide ((bitsOfNat1 (arg (Fin.last p))).length ≤ q.eval (encPi encNat (hy arg)).length))
        (encPi encNat) encBool :=
      unary_le' (length_bits.comp hs_poly)
        ((unary_eval q).comp ((encoding_length (encPi encNat)).comp hy_poly))
    have hV' : ComputableInPolyTime
        (fun arg : Fin (p + 1) → ℕ => V (hy arg, bitsOfNat1 (arg (Fin.last p))))
        (encPi encNat) encBool := hV.comp (hy_poly.prod hs_poly)
    have hcond : ComputableInPolyTime
        (fun arg : Fin (p + 1) → ℕ =>
          decide (1 ≤ arg (Fin.last p)) &&
          decide ((bitsOfNat1 (arg (Fin.last p))).length ≤
            q.eval (encPi encNat (hy arg)).length) &&
          V (hy arg, bitsOfNat1 (arg (Fin.last p))))
        (encPi encNat) encBool := bool_and' (bool_and' hpos hlen) hV'
    exact (hcond.ite' (const 1) (const 0)).of_enc_eq fun arg => congrArg encNat (by
      simp only [verifierNat, hy, Bool.and_eq_true, decide_eq_true_eq, and_assoc])
  obtain ⟨k_V, hp_V, prog_V, c_V, hcomp_V⟩ :=
    rmComputableInPolyTime_of_computableInPolyTime hver_poly
  let k := max k_V (p + 2)
  have hk_V : k_V ≤ k := le_max_left _ _
  have hpk : p + 2 ≤ k := le_max_right _ _
  let progV' := liftRMProgram hk_V prog_V
  let fullProg := readProg k p hpk ++ progV'.map (RMInstr.shift 9)
  have hset : ∀ st : RMState k, st.pc = 1 ∨ st.pc = 4 →
      (rmStep fullProg st).regs ⟨p + 2, by omega⟩ = 0 := by
    intro st hst
    have hget : fullProg.getD st.pc .halt = (readProg k p hpk).getD st.pc .halt := by
      have hlt : st.pc < (readProg k p hpk).length := by simp [readProg_eq]; omega
      simp [fullProg, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    rcases hst with h1 | h4
    · rw [rmStep_eq]; rw [hget, h1]; simp [readProg_eq]
    · rw [rmStep_eq]; rw [hget, h4]; simp [readProg_eq]
  let S : (Fin p → ℕ) → ℕ := fun y => ∑ j : Fin p, bitLen (y j : ℤ) + 2
  have hS2 : ∀ y, 2 ≤ S y := fun y => by dsimp only [S]; omega
  have hlen_y : ∀ y : Fin p → ℕ, (encPi encNat y).length ≤ p * (2 * S y + 1) := by
    intro y
    refine (length_encPi_le encNat y (bound := S y) fun j => ?_).trans (by simp)
    rw [encNat_apply, Nat.size_eq_bits_len]
    have hle : (y j).size ≤ bitLen (y j : ℤ) := le_max_right 1 _
    have hterm := Finset.single_le_sum (f := fun i : Fin p => bitLen (y i : ℤ))
      (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
    dsimp only [S]
    omega
  obtain ⟨Cq, Dq, hq_poly⟩ : ∃ Cq Dq : ℕ, ∀ n, q.eval n ≤ Cq * (n + 1) ^ Dq := by
    have hpb : Cslib.PolynomiallyBounded q.eval := by fun_prop
    exact Cslib.polynomiallyBounded_iff_le.mp hpb
  let Cs := Cq * (3 * p + 2) ^ Dq + 1
  have hs_bound : ∀ y (s : List Bool), s.length ≤ q.eval (encPi encNat y).length →
      s.length + 1 ≤ Cs * S y ^ Dq := by
    intro y s hs
    have hy := hlen_y y
    have h1 : (encPi encNat y).length + 1 ≤ (3 * p + 2) * S y := by
      have h1S : 1 ≤ S y := by have := hS2 y; omega
      have hp1 : p + 1 ≤ (p + 1) * S y := Nat.le_mul_of_pos_right (p + 1) h1S
      calc (encPi encNat y).length + 1 ≤ p * (2 * S y + 1) + 1 := by omega
        _ = 2 * p * S y + (p + 1) := by ring
        _ ≤ 2 * p * S y + (p + 1) * S y := Nat.add_le_add_left hp1 _
        _ = (3 * p + 1) * S y := by ring
        _ ≤ (3 * p + 2) * S y := Nat.mul_le_mul_right (S y) (by omega)
    have hpow := Nat.pow_le_pow_left h1 Dq
    have hqe := (hq_poly _).trans (Nat.mul_le_mul_left Cq hpow)
    rw [mul_pow] at hqe
    calc s.length + 1 ≤ Cq * ((3 * p + 2) ^ Dq * S y ^ Dq) + 1 := by omega
      _ = Cq * (3 * p + 2) ^ Dq * S y ^ Dq + 1 := by ring
      _ ≤ Cq * (3 * p + 2) ^ Dq * S y ^ Dq + 1 * S y ^ Dq := by
          have : 1 ≤ S y ^ Dq := Nat.one_le_pow _ _ (by have := hS2 y; omega)
          omega
      _ = Cs * S y ^ Dq := by ring
  let M_base := 1 + Cs
  let D_tot := max Dq (max 1 Dq * c_V) + 1
  let C_tot := 7 * Cs + 4 + M_base ^ c_V + 1
  let c := C_tot + D_tot
  let d := 1 + (k + 2)
  let u := fnpSimODE hpk fullProg
  let v₀ := fnpInit k p
  have h0 : 0 < d := by omega
  have htime_bound : ∀ y s, s.length ≤ q.eval (encPi encNat y).length →
      7 * s.length + 4 +
        (∑ j : Fin (p + 1), bitLen ((Fin.snoc (α := fun _ => ℕ) y (natOfBits1 s) j : ℕ) : ℤ) +
          2) ^ c_V + 1 ≤ S y ^ c := by
    intro y s hs
    have hsb := hs_bound y s hs
    let yExt : Fin (p + 1) → ℕ := Fin.snoc y (natOfBits1 s)
    have hS' : ∑ j : Fin (p + 1), bitLen (yExt j : ℤ) + 2 ≤
        M_base * S y ^ max 1 Dq := by
      rw [Fin.sum_univ_castSucc]
      have hsum_y : ∑ i : Fin p, bitLen (yExt i.castSucc : ℤ) =
          ∑ i : Fin p, bitLen (y i : ℤ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [yExt]
        rw [Fin.snoc_castSucc (α := fun _ => ℕ) (natOfBits1 s) y i]
      have hlast : yExt (Fin.last p) = natOfBits1 s :=
        Fin.snoc_last (α := fun _ => ℕ) (natOfBits1 s) y
      rw [hsum_y, hlast, natOfBits1_bitLen]
      have h1 : S y ≤ S y ^ max 1 Dq :=
        le_self_pow₀ (by have := hS2 y; omega) (by omega)
      have h2 : S y ^ Dq ≤ S y ^ max 1 Dq :=
        Nat.pow_le_pow_right (by have := hS2 y; omega) (le_max_right 1 Dq)
      calc (∑ i : Fin p, bitLen (y i : ℤ)) + (s.length + 1) + 2
          = S y + (s.length + 1) := by dsimp only [S]; omega
        _ ≤ S y ^ max 1 Dq + Cs * S y ^ max 1 Dq := by
            have := Nat.mul_le_mul_left Cs h2
            omega
        _ = M_base * S y ^ max 1 Dq := by dsimp only [M_base]; ring
    have hpow' : (∑ j : Fin (p + 1), bitLen (yExt j : ℤ) + 2) ^ c_V ≤
        M_base ^ c_V * S y ^ (max 1 Dq * c_V) := by
      calc _ ≤ (M_base * S y ^ max 1 Dq) ^ c_V := Nat.pow_le_pow_left hS' c_V
        _ = M_base ^ c_V * (S y ^ max 1 Dq) ^ c_V := mul_pow _ _ c_V
        _ = M_base ^ c_V * S y ^ (max 1 Dq * c_V) := by rw [← pow_mul]
    have hS_pow1 : S y ^ Dq ≤ S y ^ D_tot :=
      Nat.pow_le_pow_right (by have := hS2 y; omega) (by dsimp only [D_tot]; omega)
    have hS_pow2 : S y ^ (max 1 Dq * c_V) ≤ S y ^ D_tot :=
      Nat.pow_le_pow_right (by have := hS2 y; omega) (by dsimp only [D_tot]; omega)
    have h1_pow : 1 ≤ S y ^ D_tot := Nat.one_le_pow _ _ (by have := hS2 y; omega)
    have hC_pow : C_tot ≤ S y ^ C_tot :=
      (Nat.lt_two_pow_self (n := C_tot)).le.trans (Nat.pow_le_pow_left (hS2 y) C_tot)
    change 7 * s.length + 4 + (∑ j : Fin (p + 1), bitLen (yExt j : ℤ) + 2) ^ c_V + 1 ≤ S y ^ c
    calc 7 * s.length + 4 + (∑ j : Fin (p + 1), bitLen (yExt j : ℤ) + 2) ^ c_V + 1
        ≤ 7 * (Cs * S y ^ Dq) + 4 + M_base ^ c_V * S y ^ (max 1 Dq * c_V) + 1 := by
          have : 7 * s.length ≤ 7 * (Cs * S y ^ Dq) := by omega
          omega
      _ ≤ (7 * Cs + 4 + M_base ^ c_V + 1) * S y ^ D_tot := by
          have ha : 7 * (Cs * S y ^ Dq) ≤ 7 * Cs * S y ^ D_tot := by
            calc 7 * (Cs * S y ^ Dq) = 7 * Cs * S y ^ Dq := by ring
              _ ≤ 7 * Cs * S y ^ D_tot := Nat.mul_le_mul_left _ hS_pow1
          have hb : M_base ^ c_V * S y ^ (max 1 Dq * c_V) ≤ M_base ^ c_V * S y ^ D_tot :=
            Nat.mul_le_mul_left _ hS_pow2
          calc 7 * (Cs * S y ^ Dq) + 4 + M_base ^ c_V * S y ^ (max 1 Dq * c_V) + 1
              ≤ 7 * Cs * S y ^ D_tot + 4 * S y ^ D_tot +
                  M_base ^ c_V * S y ^ D_tot + 1 * S y ^ D_tot := by
                omega
            _ = (7 * Cs + 4 + M_base ^ c_V + 1) * S y ^ D_tot := by ring
      _ ≤ S y ^ C_tot * S y ^ D_tot := Nat.mul_le_mul_right _ hC_pow
      _ = S y ^ c := (pow_add _ _ _).symm
  have hcomp_full : ∀ y s, R y s →
      odeTraceRel u v₀ h0 c y
        (encList encIntBin
          ((List.range (S y ^ c)).map fun j => witnessParam s (2 ^ (j + 1) - 1) y)) := by
    intro y s hys
    have hRV_y := (hRV y s).mp hys
    let L := (List.range (S y ^ c)).map fun j => witnessParam s (2 ^ (j + 1) - 1) y
    refine ⟨L, rfl, by dsimp only [L, S]; simp, fun j hj => ?_, ?_⟩
    · simp only [L, List.length_map, List.length_range] at hj
      have hget : L.getD j 0 = witnessParam s (2 ^ (j + 1) - 1) y := by
        rw [List.getD_eq_getElem?_getD]
        dsimp only [L]
        rw [List.getElem?_map, List.getElem?_range hj]
        rfl
      rw [hget]
      have hge2 : 2 ≤ 2 ^ (j + 1) := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h1 : 1 ≤ 2 ^ (j + 1) - 1 := by omega
      rw [witnessParam_eq]
      dsimp only
      split_ifs <;> omega
    · have hw_eq : ∀ t ∈ jumpList (fun t _ => lenZ (t : ℤ)) (2 ^ (S y ^ c)) y, ∀ acc,
          u.evalRhs acc (fun _ => traceParam L t) t y =
          u.evalRhs acc (fun _ => witnessParam s t y) t y := by
        intro t ht acc
        rw [jumpList_lenZ_exp, List.mem_map] at ht
        rcases ht with ⟨j, hj, rfl⟩
        rw [List.mem_range] at hj
        have hget : L.getD j 0 = witnessParam s (2 ^ (j + 1) - 1) y := by
          rw [List.getD_eq_getElem?_getD]
          dsimp only [L, S]
          rw [List.getElem?_map, List.getElem?_range hj]
          rfl
        rw [traceParam_jump, hget]
      have hcongr := lodeSol_congr_rhs (fun t _ => lenZ (t : ℤ)) v₀
        (fun acc t y' => u.evalRhs acc (fun _ => traceParam L t) t y')
        (fun acc t y' => u.evalRhs acc (fun _ => witnessParam s t y') t y')
        (2 ^ (S y ^ c)) y hw_eq
      rw [congrArg (· ⟨0, h0⟩) hcongr]
      have hT2 : 2 ≤ 2 ^ (S y ^ c) :=
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (S y ^ c) :=
              Nat.pow_le_pow_right (by decide) (Nat.one_le_pow _ _ (by have := hS2 y; omega))
      have hsol := (fnpSol_eq hpk fullProg hset (witnessParam s) (2 ^ (S y ^ c)) y).2 hT2
      have h0fin : (⟨0, h0⟩ : Fin d) = 0 := rfl
      dsimp only [v₀, u]
      rw [h0fin, hsol, bitLen_two_pow]
      have htb := htime_bound y s hRV_y.1
      let T_V :=
        (∑ j : Fin (p + 1), bitLen ((Fin.snoc (α := fun _ => ℕ) y (natOfBits1 s) j : ℕ) : ℤ) +
          2) ^ c_V
      have hle_TV : T_V ≤ (S y ^ c + 1 - 2) - (7 * s.length + 4) := by dsimp only [T_V]; omega
      have hm_eq := rmTrace_witnessParam_run hpk progV' s y (S y ^ c + 1 - 2) (by omega)
      rw [hm_eq]
      obtain ⟨hvV, hhV⟩ := hcomp_V (Fin.snoc y (natOfBits1 s))
      have hv_ok : verifierNat (Fin.snoc y (natOfBits1 s)) = 1 := by
        simp only [verifierNat, Fin.snoc_last]
        have heq_y :
            (fun j : Fin p => Fin.snoc (α := fun _ => ℕ) y (natOfBits1 s) j.castSucc) = y := by
          funext j; exact Fin.snoc_castSucc (α := fun _ => ℕ) (natOfBits1 s) y j
        rw [heq_y, bitsOfNat1_natOfBits1]
        have hc : 1 ≤ natOfBits1 s ∧
            s.length ≤ Polynomial.eval ((encPi encNat) y).length q ∧ V (y, s) = true :=
          ⟨natOfBits1_pos s, hRV_y.1, hRV_y.2⟩
        simp only [hc, and_self, ↓reduceIte]
      have hrun_lift : rmRun progV' (rmInit (Fin.snoc y (natOfBits1 s)))
          ((S y ^ c + 1 - 2) - (7 * s.length + 4)) =
          ⟨(rmRun prog_V (rmInit (Fin.snoc y (natOfBits1 s)))
              ((S y ^ c + 1 - 2) - (7 * s.length + 4))).pc,
            liftRMRegs hk_V (rmRun prog_V (rmInit (Fin.snoc y (natOfBits1 s)))
              ((S y ^ c + 1 - 2) - (7 * s.length + 4))).regs⟩ := by
        have hinit : (rmInit (k := k) (Fin.snoc y (natOfBits1 s))) =
            ⟨(rmInit (k := k_V) (Fin.snoc y (natOfBits1 s))).pc,
              liftRMRegs hk_V (rmInit (k := k_V) (Fin.snoc y (natOfBits1 s))).regs⟩ :=
          RMState.ext rfl (liftRMRegs_rmInit hk_V hp_V _).symm
        rw [hinit]
        exact rmRun_liftRMProgram hk_V prog_V _ _
      rw [hrun_lift, rmRun_eq_of_halt prog_V _ hle_TV hhV]
      have hhalt_full :
          fullProg.getD ((rmRun prog_V (rmInit (Fin.snoc y (natOfBits1 s))) T_V).pc + 9) .halt =
            .halt := by
        by_cases hlt : (rmRun prog_V (rmInit (Fin.snoc y (natOfBits1 s))) T_V).pc < prog_V.length
        · have hget_l : fullProg.getD
              ((rmRun prog_V (rmInit (Fin.snoc y (natOfBits1 s))) T_V).pc + 9) .halt =
              (progV'.getD (rmRun prog_V (rmInit (Fin.snoc y (natOfBits1 s))) T_V).pc .halt).shift
                9 := by
            have hlen9 : (readProg k p hpk).length = 9 := rfl
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
            dsimp only [fullProg, progV']; simp only [liftRMProgram_eq]
            rw [List.getElem?_append_right (by rw [hlen9]; omega), hlen9, Nat.add_sub_cancel,
              List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hlt]
            rfl
          rw [hget_l, liftRMProgram_getD, hhV]
          rfl
        · have hge : prog_V.length ≤ (rmRun prog_V (rmInit (Fin.snoc y (natOfBits1 s))) T_V).pc :=
            Nat.le_of_not_lt hlt
          rw [List.getD_eq_getElem?_getD]
          dsimp only [fullProg]
          have hlen_full : (readProg k p hpk ++ List.map (RMInstr.shift 9) progV').length =
              9 + prog_V.length := by
            simp [readProg_eq, progV', liftRMProgram_eq]
            omega
          rw [List.getElem?_eq_none (by omega)]
          rfl
      simp only [hhalt_full, ↓reduceIte]
      have hreg0 : liftRMRegs hk_V
          (rmRun prog_V (rmInit (Fin.snoc y (natOfBits1 s))) T_V).regs 0 =
          verifierNat (Fin.snoc y (natOfBits1 s)) := by
        have h0_le : (0 : Fin (k + 1)).val ≤ k_V := Nat.zero_le _
        simpa [liftRMRegs_eq, h0_le] using hvV
      rw [hreg0, hv_ok]
      rfl
  have hsound_full : ∀ y w_str, odeTraceRel u v₀ h0 c y w_str →
      R y (extractBitsFromTrace ((Decoder.list Decoder.intBin).decode w_str)) := by
    rintro y w_str ⟨L, rfl, _, _, hsol⟩
    rw [(Decoder.list Decoder.intBin).decode_enc L]
    have hT2 : 2 ≤ 2 ^ (S y ^ c) :=
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (S y ^ c) :=
            Nat.pow_le_pow_right (by decide) (Nat.one_le_pow _ _ (by have := hS2 y; omega))
    have hsol' := (fnpSol_eq hpk fullProg hset (fun t _ => traceParam L t) (2 ^ (S y ^ c)) y).2 hT2
    have h0fin : (⟨0, h0⟩ : Fin d) = 0 := rfl
    dsimp only [v₀, u] at hsol
    rw [h0fin] at hsol
    rw [hsol, bitLen_two_pow] at hsol'
    have hhalt_and_reg : fullProg.getD
        (rmTrace hpk fullProg (fun t _ => traceParam L t) y (S y ^ c + 1 - 2)).pc .halt = .halt ∧
        (rmTrace hpk fullProg (fun t _ => traceParam L t) y (S y ^ c + 1 - 2)).regs 0 = 1 := by
      split_ifs at hsol' with hh
      · exact ⟨hh, by omega⟩
      · omega
    let wL : ℕ → (Fin p → ℕ) → ℤ := fun t _ => traceParam L t
    have hL_stop : readCtrlBit wL y L.length = false := by
      simp only [readCtrlBit_eq, wL, traceParam_jump]
      have hget : L.getD (7 * L.length + 1) 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : L.length ≤
          7 * L.length + 1)]
      rw [hget]
      rfl
    obtain ⟨r, hr_le, hctrl, hstop⟩ := exists_first_false (readCtrlBit wL y) L.length hL_stop
    let sK := readPrefixBits wL y r
    obtain ⟨hpc_lt, hrun_ge⟩ := rmTrace_readProg_exit hpk progV' wL y r hctrl hstop
    have hT_ge : 7 * r + 4 ≤ S y ^ c + 1 - 2 := by
      by_contra hlt
      have hlt' : S y ^ c + 1 - 2 < 7 * r + 4 := by omega
      have hpc9 := hpc_lt (S y ^ c + 1 - 2) hlt'
      have hget : fullProg.getD
          (rmTrace hpk fullProg wL y (S y ^ c + 1 - 2)).pc .halt =
          (readProg k p hpk).getD (rmTrace hpk fullProg wL y (S y ^ c + 1 - 2)).pc .halt := by
        have hlt_rp : (rmTrace hpk fullProg wL y (S y ^ c + 1 - 2)).pc <
            (readProg k p hpk).length := hpc9
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
        dsimp only [fullProg]
        rw [List.getElem?_append_left hlt_rp]
      rw [hget] at hhalt_and_reg
      have hne_halt : ∀ idx < 9, (readProg k p hpk).getD idx .halt ≠ .halt := by
        intro idx hidx
        interval_cases idx <;> simp [readProg_eq]
      exact hne_halt _ hpc9 hhalt_and_reg.1
    have hrun := hrun_ge (S y ^ c + 1 - 2) hT_ge
    rw [hrun] at hhalt_and_reg
    let m := (S y ^ c + 1 - 2) - (7 * r + 4)
    have hrun_lift : rmRun progV' (rmInit (Fin.snoc y (natOfBits1 sK))) m =
        ⟨(rmRun prog_V (rmInit (Fin.snoc y (natOfBits1 sK))) m).pc,
          liftRMRegs hk_V (rmRun prog_V (rmInit (Fin.snoc y (natOfBits1 sK))) m).regs⟩ := by
      have hinit : (rmInit (k := k) (Fin.snoc y (natOfBits1 sK))) =
          ⟨(rmInit (k := k_V) (Fin.snoc y (natOfBits1 sK))).pc,
            liftRMRegs hk_V (rmInit (k := k_V) (Fin.snoc y (natOfBits1 sK))).regs⟩ :=
        RMState.ext rfl (liftRMRegs_rmInit hk_V hp_V _).symm
      rw [hinit]
      exact rmRun_liftRMProgram hk_V prog_V _ _
    rw [hrun_lift] at hhalt_and_reg
    have hhalt_m : prog_V.getD (rmRun prog_V (rmInit (Fin.snoc y (natOfBits1 sK))) m).pc .halt =
        .halt := by
      by_cases hlt : (rmRun prog_V (rmInit (Fin.snoc y (natOfBits1 sK))) m).pc < prog_V.length
      · have hget_l : fullProg.getD
            ((rmRun prog_V (rmInit (Fin.snoc y (natOfBits1 sK))) m).pc + 9) .halt =
            (liftRMInstr hk_V
              (prog_V.getD (rmRun prog_V (rmInit (Fin.snoc y (natOfBits1 sK))) m).pc .halt)).shift
              9 := by
          have hlen9 : (readProg k p hpk).length = 9 := rfl
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
          dsimp only [fullProg, progV']; simp only [liftRMProgram_eq]
          rw [List.getElem?_append_right (by rw [hlen9]; omega), hlen9, Nat.add_sub_cancel,
            List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hlt]
          rfl
        rw [hget_l] at hhalt_and_reg
        cases hc : prog_V.getD (rmRun prog_V (rmInit (Fin.snoc y (natOfBits1 sK))) m).pc .halt with
        | halt => rfl
        | addReg _ _ | subReg _ _ | setZero _ | setOne _ | jz _ _ =>
          rw [hc] at hhalt_and_reg
          simp [liftRMInstr_addReg, liftRMInstr_subReg, liftRMInstr_setZero, liftRMInstr_setOne,
            liftRMInstr_jz, RMInstr.shift_addReg, RMInstr.shift_subReg, RMInstr.shift_setZero,
              RMInstr.shift_setOne, RMInstr.shift_jz] at hhalt_and_reg
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
    obtain ⟨hvV, hhV⟩ := hcomp_V (Fin.snoc y (natOfBits1 sK))
    let T_V :=
      (∑ j : Fin (p + 1), bitLen ((Fin.snoc (α := fun _ => ℕ) y (natOfBits1 sK) j : ℕ) : ℤ) +
        2) ^ c_V
    have hreg_m : (rmRun prog_V (rmInit (Fin.snoc y (natOfBits1 sK))) m).regs 0 =
        (rmRun prog_V (rmInit (Fin.snoc y (natOfBits1 sK))) T_V).regs 0 := by
      rcases le_total m T_V with hle | hle
      · rw [rmRun_eq_of_halt prog_V _ hle hhalt_m]
      · rw [rmRun_eq_of_halt prog_V _ hle hhV]
    have h0_val : (rmRun prog_V (rmInit (Fin.snoc y (natOfBits1 sK))) m).regs 0 = 1 := by
      have := hhalt_and_reg.2
      have h0_le : (0 : Fin (k + 1)).val ≤ k_V := Nat.zero_le _
      simpa [liftRMRegs_eq, h0_le] using this
    have hver1 : verifierNat (Fin.snoc y (natOfBits1 sK)) = 1 := by
      rw [← hvV, ← hreg_m, h0_val]
    have hR_bits : R y sK := by
      dsimp only [verifierNat] at hver1
      have heq_y : (fun j : Fin p => Fin.snoc (α :=
        fun _ => ℕ) y (natOfBits1 sK) j.castSucc) = y := by
        funext j; exact Fin.snoc_castSucc (α := fun _ => ℕ) (natOfBits1 sK) y j
      rw [heq_y, Fin.snoc_last, bitsOfNat1_natOfBits1] at hver1
      split_ifs at hver1 with hc
      · exact (hRV y sK).mpr hc.2
    have hextract : extractBitsFromTrace L = sK := by
      refine extractBitsFromTrace_eq_of_prefix L sK (fun i hi => ?_) (fun i hi => ?_) ?_ ?_
      · rw [readPrefixBits_length] at hi
        have hci := hctrl i hi
        simp only [readCtrlBit_eq, wL, traceParam_jump, decide_eq_true_eq] at hci
        exact hci
      · have hi' : i < r := by simpa [sK, readPrefixBits_length] using hi
        rw [readPrefixBits_getElem wL y hi']
        simp only [readDataBit_eq, wL, traceParam_jump]
      · dsimp only [sK]
        rw [readPrefixBits_length]
        simp only [readCtrlBit_eq, wL, traceParam_jump, decide_eq_false_iff_not] at hstop
        exact hstop
      · simpa [sK, readPrefixBits_length] using hr_le
    rwa [hextract]
  refine ⟨d, c, u, v₀, h0, fnpInit_isNormal k p, ?_, ?_⟩
  · refine ⟨id, fun q => extractBitsFromTrace ((Decoder.list Decoder.intBin).decode q.2), .id',
        extractBitsFromTrace_computableInPolyTime.comp
          ((Decoder.list Decoder.intBin).computableInPolyTime.comp (snd (encPi encNat) encBits)),
        fun y hy => ?_, fun y w_str hw => hsound_full y w_str hw⟩
    rcases hy with ⟨s, hs⟩
    exact ⟨_, hcomp_full y s hs⟩
  · ext y
    constructor
    · rintro ⟨s, hs⟩
      exact ⟨_, hcomp_full y s hs⟩
    · rintro ⟨w_str, hw⟩
      exact ⟨_, hsound_full y w_str hw⟩

/-- Repaired Theorem 43 (`NP` equivalence): a language `A ⊆ Fin p → ℕ` belongs to
`Cslib.Complexity.NP (encPi encNat)` if and only if it is accepted by some normal linear length-ODE
`(u, v)` with bounded parameter `w` at exponential clock `2 ^ ((∑ j, bitLen (y j) + 2) ^ c)`. -/
theorem mem_np_iff_normalLinearLengthODEWithParam {p : ℕ} {A : Set (Fin p → ℕ)} :
    A ∈ NP (encPi encNat) ↔
      ∃ (d c : ℕ) (u : EssentiallyLinearODEData d 1 p) (v : (Fin p → ℕ) → (Fin d → ℤ))
        (h0 : 0 < d),
        IsNormalInit v ∧
        ∀ y, y ∈ A ↔
          ∃ w : ℕ → (Fin p → ℕ) → ℤ, IsBoundedParam w ∧
            lodeSol (fun t _ => lenZ (t : ℤ)) v
              (fun acc t y' => u.evalRhs acc (fun _ => w t y') t y')
              (2 ^ ((∑ j : Fin p, bitLen (y j : ℤ) + 2) ^ c)) y ⟨0, h0⟩ = 1 := by
  constructor
  · intro hA
    obtain ⟨R, hRFNP, hdom⟩ := mem_NP_iff_exists_FNP.mp hA
    obtain ⟨d, c, u, v, h0, hv, _, hdom'⟩ := exists_odeTraceRel_of_mem_FNP hRFNP
    refine ⟨d, c, u, v, h0, hv, fun y => ?_⟩
    have hy : y ∈ A ↔ y ∈ searchDomain (odeTraceRel u v h0 c) := by
      rw [← hdom, hdom']
    exact hy.trans (mem_searchDomain_odeTraceRel u v h0 c y)
  · rintro ⟨d, c, u, v, h0, hv, hchar⟩
    have hdom : searchDomain (odeTraceRel u v h0 c) = A := by
      ext y
      exact (mem_searchDomain_odeTraceRel u v h0 c y).trans (hchar y).symm
    rw [← hdom]
    exact searchDomain_mem_NP (odeTraceRel_mem_FNP u v hv h0 c)

end Papers.lipics_mfcs_2019_23
