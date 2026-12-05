module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan V. Latkin, "The complexity of the
   first-order theory of pure equality", arXiv:1907.04521, https://arxiv.org/abs/1907.04521,
   DOI: https://doi.org/10.32523/2077-9879-2022-13-1-44-68. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1907_04521.SimulatingFormulas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boolean Tuple Arithmetic and Value-Level Step Semantics (`arXiv:1907.04521`, §§3.3, 4–5)

This module formalizes the Boolean algebra evaluation semantics of Sections 3.3 and 4–5 of
`arXiv:1907.04521` over the two-element Boolean algebra `ℬ = Bool`:

* **Binary tuple arithmetic (§3.3)**: evaluation of `baTupleEq`, `baTupleLt`, `baIncTuple`, and
  `baDecTuple` against big-endian binary values (`bitsToNat`, `natToBits`).
* **Environment and `ColorVars` evaluation (§4)**: `ColorVal`, `setVarTuple`, `setBasicColor`, and
  clean variable-avoidance lemmas.
* **Value-level step characterizations (§§4.2–5.1)**: `PsiCfgVal`, `PhiInstrVal`, `eval_psiCfg_iff`,
  `eval_phiInstr_iff`, and `eval_phiZero_iff`.
-/

public section

namespace Papers.arxiv_1907_04521

/-! ## Boolean tuple evaluation and binary arithmetic over `ℬ` -/

theorem map_eval_boolTerm (env : BAVar → Bool) (bs : List Bool) :
    (bs.map boolTerm).map (BATerm.eval env) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [ih]

theorem eval_baBigConj {fs : List BAFormula} {env : BAVar → Bool} :
    (baBigConj fs).Eval env ↔ ∀ φ ∈ fs, φ.Eval env := by
  induction fs with
  | nil => simp
  | cons φ rest ih =>
    cases rest with
    | nil => simp
    | cons ψ tail =>
      simp only [baBigConj_cons_cons, BAFormula.eval_conj, ih, List.mem_cons, forall_eq_or_imp]

theorem eval_baAlls_iff {vs : List BAVar} {φ : BAFormula} {env : BAVar → Bool} :
    (baAlls vs φ).Eval env ↔
      ∀ env' : BAVar → Bool, (∀ v, v ∉ vs → env' v = env v) → φ.Eval env' := by
  induction vs generalizing env with
  | nil =>
    simp only [baAlls_nil, List.not_mem_nil, not_false_eq_true, forall_true_left]
    exact ⟨fun h env' heq ↦ funext heq ▸ h, fun h ↦ h env fun _ ↦ rfl⟩
  | cons u vs ih =>
    simp only [baAlls_cons, BAFormula.eval_all]
    constructor
    · intro h env' heq
      refine (ih.mp (h (env' u))) env' fun v hv ↦ ?_
      rcases eq_or_ne v u with rfl | hne
      · simp
      · rw [Function.update_of_ne hne]
        exact heq v (List.not_mem_cons_of_ne_of_not_mem hne hv)
    · intro h b
      refine ih.mpr fun env' heq ↦ h env' fun v hv ↦ ?_
      have hvu : v ≠ u := fun h0 ↦ hv (h0 ▸ List.mem_cons_self ..)
      have hvvs : v ∉ vs := fun h0 ↦ hv (List.mem_cons_of_mem u h0)
      rw [heq v hvvs, Function.update_of_ne hvu]

theorem eval_baExs_iff {vs : List BAVar} {φ : BAFormula} {env : BAVar → Bool} :
    (baExs vs φ).Eval env ↔
      ∃ env' : BAVar → Bool, (∀ v, v ∉ vs → env' v = env v) ∧ φ.Eval env' := by
  induction vs generalizing env with
  | nil =>
    simp only [baExs_nil, List.not_mem_nil, not_false_eq_true, forall_true_left]
    exact ⟨fun h ↦ ⟨env, fun _ ↦ rfl, h⟩, fun ⟨env', heq, h⟩ ↦ funext heq ▸ h⟩
  | cons u vs ih =>
    simp only [baExs_cons, BAFormula.eval_ex]
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨env', heq, hφ⟩ := ih.mp hb
      refine ⟨env', fun v hv ↦ ?_, hφ⟩
      have hvu : v ≠ u := fun h0 ↦ hv (h0 ▸ List.mem_cons_self ..)
      have hvvs : v ∉ vs := fun h0 ↦ hv (List.mem_cons_of_mem u h0)
      rw [heq v hvvs, Function.update_of_ne hvu]
    · rintro ⟨env', heq, hφ⟩
      refine ⟨env' u, ih.mpr ⟨env', fun v hv ↦ ?_, hφ⟩⟩
      rcases eq_or_ne v u with rfl | hne
      · simp
      · rw [Function.update_of_ne hne]
        exact heq v (List.not_mem_cons_of_ne_of_not_mem hne hv)

theorem eval_baTupleEq {xs ys : List BATerm} {env : BAVar → Bool} (hlen : xs.length = ys.length) :
    (baTupleEq xs ys).Eval env ↔ xs.map (BATerm.eval env) = ys.map (BATerm.eval env) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      cases xs with
      | nil =>
        cases ys with
        | nil => simp
        | cons _ _ => simp at hlen
      | cons x' xs' =>
        cases ys with
        | nil => simp at hlen
        | cons y' ys' =>
          simp only [baTupleEq_cons_cons_cons, BAFormula.eval_conj, BAFormula.eval_eq, ih hlen,
            List.map_cons, List.cons.injEq]

theorem bitsToNat_lt_two_pow (bs : List Bool) : bitsToNat bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [bitsToNat_cons, List.length_cons, Nat.pow_succ]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]; omega
    · simp only [↓reduceIte, one_mul]; omega

theorem natToBits_mod_eq (len m : ℕ) : natToBits len (m % 2 ^ len) = natToBits len m := by
  induction len generalizing m with
  | zero => rfl
  | succ len ih =>
    simp only [natToBits_succ, List.cons.injEq]
    constructor
    · have hdiv : m % 2 ^ (len + 1) / 2 ^ len = (m / 2 ^ len) % 2 := by
        rw [Nat.pow_succ, ← Nat.mod_mul_right_div_self, Nat.mul_comm (2 ^ len) 2,
          Nat.mul_comm 2 (2 ^ len)]
      rw [hdiv]
      cases Nat.mod_two_eq_zero_or_one (m / 2 ^ len) with
      | inl h0 => simp [h0]
      | inr h1 => simp [h1]
    · have hmod : (m % 2 ^ (len + 1)) % 2 ^ len = m % 2 ^ len :=
        Nat.mod_mod_of_dvd m (Nat.pow_dvd_pow 2 (Nat.le_succ len))
      exact (ih (m % 2 ^ (len + 1))).symm.trans ((congrArg (natToBits len) hmod).trans (ih m))

theorem bitsToNat_natToBits (len m : ℕ) : bitsToNat (natToBits len m) = m % 2 ^ len := by
  induction len with
  | zero =>
    rw [pow_zero, Nat.mod_one]
    rfl
  | succ len ih =>
    rw [natToBits_succ, bitsToNat_cons, length_natToBits, ih]
    have hpow : 2 ^ (len + 1) = 2 ^ len * 2 := Nat.pow_succ 2 len
    have hlt1 : m % 2 ^ len < 2 ^ len := Nat.mod_lt _ (by positivity)
    have hlt2 : (m / 2 ^ len) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hm : m = ((m / 2 ^ len % 2) * 2 ^ len + m % 2 ^ len) +
        (m / 2 ^ len / 2) * (2 ^ len * 2) := by
      have h1 := Nat.div_add_mod m (2 ^ len)
      have h2 := congrArg (2 ^ len * ·) (Nat.div_add_mod (m / 2 ^ len) 2)
      calc
        m = 2 ^ len * (m / 2 ^ len) + m % 2 ^ len := h1.symm
        _ = 2 ^ len * (2 * (m / 2 ^ len / 2) + m / 2 ^ len % 2) + m % 2 ^ len := by rw [← h2]
        _ = ((m / 2 ^ len % 2) * 2 ^ len + m % 2 ^ len) +
              (m / 2 ^ len / 2) * (2 ^ len * 2) := by ring
    have hrem : (m / 2 ^ len % 2) * 2 ^ len + m % 2 ^ len < 2 ^ len * 2 := by nlinarith
    have hdecomp : m % (2 ^ len * 2) = (m / 2 ^ len % 2) * 2 ^ len + m % 2 ^ len := by
      conv_lhs => rw [hm]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem]
    rw [hpow, hdecomp]
    rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ len) with h0 | h1
    · simp [h0]
    · simp [h1]

theorem bitsToNat_natToBits_of_lt {len m : ℕ} (hm : m < 2 ^ len) :
    bitsToNat (natToBits len m) = m := by
  rw [bitsToNat_natToBits, Nat.mod_eq_of_lt hm]

theorem natToBits_bitsToNat (bs : List Bool) : natToBits bs.length (bitsToNat bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hlt := bitsToNat_lt_two_pow bs
    rw [List.length_cons, natToBits_succ, bitsToNat_cons]
    have hdiv : ((if b then 1 else 0) * 2 ^ bs.length + bitsToNat bs) / 2 ^ bs.length =
        if b then 1 else 0 := by
      cases b <;> simp [Nat.div_eq_of_lt hlt]
    have hmod : ((if b then 1 else 0) * 2 ^ bs.length + bitsToNat bs) % 2 ^ bs.length =
        bitsToNat bs := by
      cases b <;> simp [Nat.mod_eq_of_lt hlt]
    have htail :
        natToBits bs.length ((if b then 1 else 0) * 2 ^ bs.length + bitsToNat bs) = bs := by
      rw [← natToBits_mod_eq bs.length, hmod, ih]
    rw [hdiv, htail]
    cases b <;> rfl

theorem bitsToNat_injective {b₁ b₂ : List Bool} (hlen : b₁.length = b₂.length)
    (hval : bitsToNat b₁ = bitsToNat b₂) : b₁ = b₂ := by
  rw [← natToBits_bitsToNat b₁, ← natToBits_bitsToNat b₂, hlen, hval]

theorem eval_baTupleLt {xs ys : List BATerm} {env : BAVar → Bool} (hlen : xs.length = ys.length) :
    (baTupleLt xs ys).Eval env ↔
      bitsToNat (xs.map (BATerm.eval env)) < bitsToNat (ys.map (BATerm.eval env)) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      cases xs with
      | nil =>
        cases ys with
        | nil =>
          rw [baTupleLt_singleton_singleton, eval_baLt_iff]
          cases hx : x.eval env <;> cases hy : y.eval env <;> simp [hx, hy]
        | cons _ _ => simp at hlen
      | cons x' xs' =>
        cases ys with
        | nil => simp at hlen
        | cons y' ys' =>
          have hlen0 : xs'.length = ys'.length := Nat.succ.inj hlen
          have hxlt := bitsToNat_lt_two_pow ((x' :: xs').map (BATerm.eval env))
          have hylt := bitsToNat_lt_two_pow ((y' :: ys').map (BATerm.eval env))
          simp only [List.map_cons, bitsToNat_cons, List.length_cons, List.length_map, hlen0,
            Nat.pow_succ] at hxlt hylt
          simp only [baTupleLt_cons_cons_cons_cons, BAFormula.eval_disj, BAFormula.eval_conj,
            BAFormula.eval_eq, eval_baLt_iff, ih hlen, List.map_cons, bitsToNat_cons,
            List.length_cons, List.length_map, hlen0, Nat.pow_succ]
          cases x.eval env <;> cases y.eval env
          · simp
          · simp only [Bool.false_eq_true, ↓reduceIte, and_self, false_and, or_false, zero_mul,
              one_mul, zero_add, true_iff]; omega
          · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, false_and, or_self,
              one_mul, zero_mul, zero_add, false_iff]; omega
          · simp
private theorem eval_baBigInter_eq_true_iff (ts : List BATerm) (env : BAVar → Bool) :
    (baBigInter ts).eval env = true ↔
      bitsToNat (ts.map (BATerm.eval env)) = 2 ^ ts.length - 1 := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    cases ts with
    | nil =>
      cases ht : t.eval env <;> simp [ht]
    | cons t' ts' =>
      have hlt := bitsToNat_lt_two_pow ((t' :: ts').map (BATerm.eval env))
      simp only [List.length_map] at hlt
      have hpos : 1 ≤ 2 ^ (t' :: ts').length := Nat.one_le_two_pow
      have hpow : 2 ^ (t :: t' :: ts').length = 2 ^ (t' :: ts').length * 2 := by
        simp [Nat.pow_succ]
      have hstep : (baBigInter (t :: t' :: ts')).eval env =
          (t.eval env && (baBigInter (t' :: ts')).eval env) := by simp
      rw [hpow, hstep, Bool.and_eq_true, ih]
      conv_rhs => rw [List.map_cons, bitsToNat_cons, List.length_map]
      cases t.eval env
      · simp only [Bool.false_eq_true, ↓reduceIte, false_and, zero_mul, zero_add, false_iff]
        omega
      · simp only [↓reduceIte, true_and, one_mul]; omega

private theorem eval_baBigInter_compl_eq_true_iff (ts : List BATerm) (env : BAVar → Bool) :
    (baBigInter (ts.map .compl)).eval env = true ↔
      bitsToNat (ts.map (BATerm.eval env)) = 0 := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    cases ts with
    | nil =>
      cases ht : t.eval env <;> simp [ht]
    | cons t' ts' =>
      have hpos : 1 ≤ 2 ^ (t' :: ts').length := Nat.one_le_two_pow
      have hstep : (baBigInter ((t :: t' :: ts').map .compl)).eval env =
          ((!t.eval env) && (baBigInter ((t' :: ts').map .compl)).eval env) := by simp
      rw [hstep, Bool.and_eq_true, ih]
      conv_rhs => rw [List.map_cons, bitsToNat_cons, List.length_map]
      cases t.eval env
      · simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, false_and, one_mul, false_iff]
        omega

theorem bitsToNat_baIncTuple (ts : List BATerm) (env : BAVar → Bool) :
    bitsToNat ((baIncTuple ts).map (BATerm.eval env)) =
      (bitsToNat (ts.map (BATerm.eval env)) + 1) % 2 ^ ts.length := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have hlt := bitsToNat_lt_two_pow (ts.map (BATerm.eval env))
    simp only [List.length_map] at hlt
    have hpos : 1 ≤ 2 ^ ts.length := Nat.one_le_two_pow
    rw [baIncTuple_cons, List.map_cons, bitsToNat_cons, List.length_map, length_baIncTuple, ih,
      List.map_cons, bitsToNat_cons, List.length_map, List.length_cons, Nat.pow_succ]
    by_cases hall : (baBigInter ts).eval env = true
    · have hmax := (eval_baBigInter_eq_true_iff ts env).mp hall
      have hxor : (baXor t (baBigInter ts)).eval env = !(t.eval env) := by
        rw [eval_baXor, hall]; cases t.eval env <;> rfl
      rw [hxor, hmax, show 2 ^ ts.length - 1 + 1 = 2 ^ ts.length by omega, Nat.mod_self]
      cases t.eval env
      · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.one_mul, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
        omega
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero]
        have htot : 2 ^ ts.length + (2 ^ ts.length - 1) + 1 = 2 ^ ts.length * 2 := by omega
        rw [htot, Nat.mod_self]
    · have hfalse : (baBigInter ts).eval env = false := Bool.eq_false_iff.mpr hall
      have hne := mt (eval_baBigInter_eq_true_iff ts env).mpr hall
      have hxor : (baXor t (baBigInter ts)).eval env = t.eval env := by
        rw [eval_baXor, hfalse]; cases t.eval env <;> rfl
      rw [hxor, Nat.mod_eq_of_lt (by omega)]
      cases t.eval env
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Nat.zero_mul, Nat.zero_add, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      · simp only [↓reduceIte]
        rw [Nat.one_mul, Nat.mod_eq_of_lt (by omega), Nat.add_assoc]

theorem map_eval_baIncTuple {ts : List BATerm} {env : BAVar → Bool} {m : ℕ}
    (hval : ts.map (BATerm.eval env) = natToBits ts.length m) (hm : m + 1 < 2 ^ ts.length) :
    (baIncTuple ts).map (BATerm.eval env) = natToBits ts.length (m + 1) := by
  apply bitsToNat_injective (by simp)
  rw [bitsToNat_baIncTuple, hval, bitsToNat_natToBits_of_lt (by omega),
    bitsToNat_natToBits_of_lt hm, Nat.mod_eq_of_lt hm]

theorem bitsToNat_baDecTuple (ts : List BATerm) (env : BAVar → Bool) :
    bitsToNat ((baDecTuple ts).map (BATerm.eval env)) =
      (bitsToNat (ts.map (BATerm.eval env)) + (2 ^ ts.length - 1)) % 2 ^ ts.length := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have hlt := bitsToNat_lt_two_pow (ts.map (BATerm.eval env))
    simp only [List.length_map] at hlt
    have hpos : 1 ≤ 2 ^ ts.length := Nat.one_le_two_pow
    rw [baDecTuple_cons, List.map_cons, bitsToNat_cons, List.length_map, length_baDecTuple, ih,
      List.map_cons, bitsToNat_cons, List.length_map, List.length_cons, Nat.pow_succ]
    by_cases hall : (baBigInter (ts.map .compl)).eval env = true
    · have hzero := (eval_baBigInter_compl_eq_true_iff ts env).mp hall
      have hxor : (baXor t (baBigInter (ts.map .compl))).eval env = !(t.eval env) := by
        rw [eval_baXor, hall]; cases t.eval env <;> rfl
      rw [hxor, hzero, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      cases t.eval env
      · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.one_mul, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        omega
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.zero_mul, Nat.zero_add, Nat.one_mul, Nat.add_zero]
        have htot : 2 ^ ts.length + (2 ^ ts.length * 2 - 1) =
            (2 ^ ts.length - 1) + 1 * (2 ^ ts.length * 2) := by omega
        rw [htot, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    · have hfalse : (baBigInter (ts.map .compl)).eval env = false := Bool.eq_false_iff.mpr hall
      have hne := mt (eval_baBigInter_compl_eq_true_iff ts env).mpr hall
      have hxor : (baXor t (baBigInter (ts.map .compl))).eval env = t.eval env := by
        rw [eval_baXor, hfalse]; cases t.eval env <;> rfl
      have hsub :
          (bitsToNat (ts.map (BATerm.eval env)) + (2 ^ ts.length - 1)) % 2 ^ ts.length =
            bitsToNat (ts.map (BATerm.eval env)) - 1 := by
        have hsum : bitsToNat (ts.map (BATerm.eval env)) + (2 ^ ts.length - 1) =
            2 ^ ts.length + (bitsToNat (ts.map (BATerm.eval env)) - 1) := by omega
        rw [hsum, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod,
          Nat.mod_eq_of_lt (by omega)]
      rw [hxor, hsub]
      cases t.eval env
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Nat.zero_mul, Nat.zero_add, Nat.zero_add]
        have hsum : bitsToNat (ts.map (BATerm.eval env)) + (2 ^ ts.length * 2 - 1) =
            2 ^ ts.length * 2 + (bitsToNat (ts.map (BATerm.eval env)) - 1) := by omega
        rw [hsum, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod,
          Nat.mod_eq_of_lt (by omega)]
      · simp only [↓reduceIte]
        rw [Nat.one_mul]
        have hsum :
            2 ^ ts.length + bitsToNat (ts.map (BATerm.eval env)) + (2 ^ ts.length * 2 - 1) =
              2 ^ ts.length * 2 + (2 ^ ts.length + (bitsToNat (ts.map (BATerm.eval env)) - 1)) := by
          omega
        rw [hsum, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod,
          Nat.mod_eq_of_lt (by omega)]

theorem map_eval_baDecTuple {ts : List BATerm} {env : BAVar → Bool} {m : ℕ}
    (hval : ts.map (BATerm.eval env) = natToBits ts.length m) (hm1 : 1 ≤ m)
    (hm : m < 2 ^ ts.length) :
    (baDecTuple ts).map (BATerm.eval env) = natToBits ts.length (m - 1) := by
  have hpos : 1 ≤ 2 ^ ts.length := Nat.one_le_two_pow
  apply bitsToNat_injective (by simp)
  rw [bitsToNat_baDecTuple, hval, bitsToNat_natToBits_of_lt hm,
    bitsToNat_natToBits_of_lt (by omega)]
  have hsum : m + (2 ^ ts.length - 1) = 2 ^ ts.length + (m - 1) := by omega
  rw [hsum, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]

/-! ## Environment manipulation and `ColorVars` evaluation -/

/-- Values of the five tuple components of `ColorVars` under `env`. -/
@[ext]
structure ColorVal where
  /-- Cell address bits `x̂`. -/
  x : List Bool
  /-- State bits `q̂`. -/
  q : List Bool
  /-- Head address bits `ẑ`. -/
  z : List Bool
  /-- Scanned symbol bits `d̂`. -/
  d : List Bool
  /-- Cell symbol bits `f̂`. -/
  f : List Bool
  deriving DecidableEq

/-- Evaluate all five term tuples of `y : ColorVars` under `env`. -/
@[expose]
def ColorVars.evalVal (y : ColorVars) (env : BAVar → Bool) : ColorVal where
  x := y.x.map (BATerm.eval env)
  q := y.q.map (BATerm.eval env)
  z := y.z.map (BATerm.eval env)
  d := y.d.map (BATerm.eval env)
  f := y.f.map (BATerm.eval env)

@[simp] theorem ColorVars.evalVal_x (y : ColorVars) (env : BAVar → Bool) :
    (y.evalVal env).x = y.x.map (BATerm.eval env) := by rfl
@[simp] theorem ColorVars.evalVal_q (y : ColorVars) (env : BAVar → Bool) :
    (y.evalVal env).q = y.q.map (BATerm.eval env) := by rfl
@[simp] theorem ColorVars.evalVal_z (y : ColorVars) (env : BAVar → Bool) :
    (y.evalVal env).z = y.z.map (BATerm.eval env) := by rfl
@[simp] theorem ColorVars.evalVal_d (y : ColorVars) (env : BAVar → Bool) :
    (y.evalVal env).d = y.d.map (BATerm.eval env) := by rfl
@[simp] theorem ColorVars.evalVal_f (y : ColorVars) (env : BAVar → Bool) :
    (y.evalVal env).f = y.f.map (BATerm.eval env) := by rfl

/-- Well-sizedness of `y : ColorVars` for parameters `(n, r)`. -/
@[expose]
def ColorVars.Sized (n r : ℕ) (y : ColorVars) : Prop :=
  y.x.length = n + 1 ∧ y.q.length = r + 1 ∧ y.z.length = n + 1 ∧
    y.d.length = r + 1 ∧ y.f.length = r + 1

theorem ColorVars.sized_iff {n r : ℕ} {y : ColorVars} :
    y.Sized n r ↔ y.x.length = n + 1 ∧ y.q.length = r + 1 ∧ y.z.length = n + 1 ∧
      y.d.length = r + 1 ∧ y.f.length = r + 1 := by rfl

/-- Well-sizedness of `v : ColorVal` for parameters `(n, r)`. -/
@[expose]
def ColorVal.Sized (n r : ℕ) (v : ColorVal) : Prop :=
  v.x.length = n + 1 ∧ v.q.length = r + 1 ∧ v.z.length = n + 1 ∧
    v.d.length = r + 1 ∧ v.f.length = r + 1

theorem ColorVal.sized_iff {n r : ℕ} {v : ColorVal} :
    v.Sized n r ↔ v.x.length = n + 1 ∧ v.q.length = r + 1 ∧ v.z.length = n + 1 ∧
      v.d.length = r + 1 ∧ v.f.length = r + 1 := by rfl

/-- Flatten `v : ColorVal` into a `(2n + 3r + 5)`-bit list. -/
@[expose]
def ColorVal.toList (v : ColorVal) : List Bool :=
  v.x ++ v.q ++ v.z ++ v.d ++ v.f

@[simp]
theorem ColorVal.toList_mk (x q z d f : List Bool) :
    (ColorVal.mk x q z d f).toList = x ++ q ++ z ++ d ++ f := by rfl

theorem map_eval_toList_eq_evalVal_toList (y : ColorVars) (env : BAVar → Bool) :
    y.toList.map (BATerm.eval env) = (y.evalVal env).toList := by
  rw [ColorVars.map_toList]; rfl

theorem length_colorVal_toList {n r : ℕ} {v : ColorVal} (hsz : v.Sized n r) :
    v.toList.length = 2 * n + 3 * r + 5 := by
  obtain ⟨hx, hq, hz, hd, hf⟩ := hsz
  simp only [ColorVal.toList, List.length_append, hx, hq, hz, hd, hf]
  omega

theorem length_colorVars_toList {n r : ℕ} {y : ColorVars} (hsz : y.Sized n r) :
    y.toList.length = 2 * n + 3 * r + 5 := by
  obtain ⟨hx, hq, hz, hd, hf⟩ := hsz
  rw [ColorVars.length_toList, hx, hq, hz, hd, hf]
  omega

theorem basicColorVars_sized (n r t : ℕ) : (basicColorVars n r t).Sized n r := by
  simp [ColorVars.Sized]

theorem colorVarsOfFlat_sized {n r : ℕ} {ts : List BATerm} (hts : ts.length = 2 * n + 3 * r + 5) :
    (colorVarsOfFlat n r ts).Sized n r := by
  simp only [ColorVars.Sized, colorVarsOfFlat_x, colorVarsOfFlat_q, colorVarsOfFlat_z,
    colorVarsOfFlat_d, colorVarsOfFlat_f, List.length_take, List.length_drop, hts]
  omega

theorem colorVarsOfFlat_toList {n r : ℕ} {ts : List BATerm} (hts : ts.length = 2 * n + 3 * r + 5) :
    (colorVarsOfFlat n r ts).toList = ts :=
  toList_colorVarsOfFlat hts

/-- Update `env` on `varTuple kind idx1 bs.length` to hold `bs`. -/
@[expose]
def setVarTuple (env : BAVar → Bool) (kind : BAVarKind) (idx1 : ℕ) (bs : List Bool) :
    BAVar → Bool :=
  fun v ↦
    if v.kind = kind ∧ v.idx1 = idx1 ∧ v.idx2 < bs.length then bs.getD v.idx2 false else env v

@[simp]
theorem setVarTuple_apply_of_kind_ne (env : BAVar → Bool) {kind : BAVarKind} (idx1 : ℕ)
    (bs : List Bool) {v : BAVar} (h : v.kind ≠ kind) :
    setVarTuple env kind idx1 bs v = env v := by
  simp [setVarTuple, h]

@[simp]
theorem setVarTuple_apply_of_idx1_ne (env : BAVar → Bool) (kind : BAVarKind) {idx1 : ℕ}
    (bs : List Bool) {v : BAVar} (h : v.idx1 ≠ idx1) :
    setVarTuple env kind idx1 bs v = env v := by
  simp [setVarTuple, h]

@[simp]
theorem setVarTuple_mk_same (env : BAVar → Bool) (kind : BAVarKind) (idx1 j : ℕ)
    (bs : List Bool) :
    setVarTuple env kind idx1 bs ⟨kind, idx1, j⟩ =
      if j < bs.length then bs.getD j false else env ⟨kind, idx1, j⟩ := by
  simp [setVarTuple]

theorem setVarTuple_outside (env : BAVar → Bool) (kind : BAVarKind) (idx1 : ℕ) (bs : List Bool)
    {v : BAVar} (hv : v ∉ varTuple kind idx1 bs.length) :
    setVarTuple env kind idx1 bs v = env v := by
  unfold setVarTuple
  split_ifs with h
  · exact absurd (mem_varTuple_iff.mpr h) hv
  · rfl

theorem map_eval_varTuple_setVarTuple (env : BAVar → Bool) (kind : BAVarKind) (idx1 : ℕ)
    (bs : List Bool) :
    ((varTuple kind idx1 bs.length).map .var).map
      (BATerm.eval (setVarTuple env kind idx1 bs)) = bs := by
  apply List.ext_getElem
  · simp
  · intro i h1 _
    have hi : i < bs.length := by simpa using h1
    simp only [List.getElem_map, getElem_varTuple, BATerm.eval_var]
    simp [setVarTuple, hi, List.getD_eq_getElem?_getD]

theorem setVarTuple_other (env : BAVar → Bool) {k₁ k₂ : BAVarKind} {i₁ i₂ len : ℕ}
    (bs : List Bool) (hne : k₁ ≠ k₂ ∨ i₁ ≠ i₂) :
    ((varTuple k₂ i₂ len).map .var).map (BATerm.eval (setVarTuple env k₁ i₁ bs)) =
      ((varTuple k₂ i₂ len).map .var).map (BATerm.eval env) := by
  rw [map_var_varTuple]
  refine map_eval_varTermTuple_congr fun j _ ↦ ?_
  rcases hne with hk | hi
  · simp [setVarTuple, hk.symm]
  · simp [setVarTuple, hi.symm]

/-- Assign all five components of `basicColorVars n r t` to `val : ColorVal`. -/
@[expose]
def setBasicColor (env : BAVar → Bool) (t : ℕ) (val : ColorVal) : BAVar → Bool :=
  setVarTuple
    (setVarTuple
      (setVarTuple
        (setVarTuple
          (setVarTuple env .x t val.x) .q t val.q) .z t val.z) .d t val.d) .f t val.f

theorem setBasicColor_outside (env : BAVar → Bool) {n r t : ℕ} {val : ColorVal}
    (hsz : val.Sized n r) {v : BAVar} (hv : v ∉ basicVarList n r t) :
    setBasicColor env t val v = env v := by
  obtain ⟨hx, hq, hz, hd, hf⟩ := hsz
  rw [mem_basicVarList_iff] at hv
  push Not at hv
  obtain ⟨hvx, hvq, hvz, hvd, hvf⟩ := hv
  unfold setBasicColor
  rw [setVarTuple_outside _ _ _ _ (hf ▸ hvf), setVarTuple_outside _ _ _ _ (hd ▸ hvd),
    setVarTuple_outside _ _ _ _ (hz ▸ hvz), setVarTuple_outside _ _ _ _ (hq ▸ hvq),
    setVarTuple_outside _ _ _ _ (hx ▸ hvx)]

theorem evalVal_basicColorVars_setBasicColor (env : BAVar → Bool) {n r t : ℕ} {val : ColorVal}
    (hsz : val.Sized n r) :
    (basicColorVars n r t).evalVal (setBasicColor env t val) = val := by
  obtain ⟨hx, hq, hz, hd, hf⟩ := hsz
  refine ColorVal.ext ?_ ?_ ?_ ?_ ?_
  · simp only [ColorVars.evalVal_x, basicColorVars_x, ← map_var_varTuple, setBasicColor]
    rw [setVarTuple_other _ _ (Or.inl (by decide)), setVarTuple_other _ _ (Or.inl (by decide)),
      setVarTuple_other _ _ (Or.inl (by decide)), setVarTuple_other _ _ (Or.inl (by decide)),
      ← hx, map_eval_varTuple_setVarTuple]
  · simp only [ColorVars.evalVal_q, basicColorVars_q, ← map_var_varTuple, setBasicColor]
    rw [setVarTuple_other _ _ (Or.inl (by decide)), setVarTuple_other _ _ (Or.inl (by decide)),
      setVarTuple_other _ _ (Or.inl (by decide)), ← hq, map_eval_varTuple_setVarTuple]
  · simp only [ColorVars.evalVal_z, basicColorVars_z, ← map_var_varTuple, setBasicColor]
    rw [setVarTuple_other _ _ (Or.inl (by decide)), setVarTuple_other _ _ (Or.inl (by decide)),
      ← hz, map_eval_varTuple_setVarTuple]
  · simp only [ColorVars.evalVal_d, basicColorVars_d, ← map_var_varTuple, setBasicColor]
    rw [setVarTuple_other _ _ (Or.inl (by decide)), ← hd, map_eval_varTuple_setVarTuple]
  · simp only [ColorVars.evalVal_f, basicColorVars_f, ← map_var_varTuple, setBasicColor]
    rw [← hf, map_eval_varTuple_setVarTuple]

theorem evalVal_basicColorVars_setBasicColor_ne (env : BAVar → Bool) {n r t₁ t₂ : ℕ}
    (val : ColorVal) (hne : t₁ ≠ t₂) :
    (basicColorVars n r t₂).evalVal (setBasicColor env t₁ val) =
      (basicColorVars n r t₂).evalVal env := by
  refine ColorVal.ext ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [ColorVars.evalVal_x, ColorVars.evalVal_q, ColorVars.evalVal_z,
       ColorVars.evalVal_d, ColorVars.evalVal_f, basicColorVars_x, basicColorVars_q,
       basicColorVars_z, basicColorVars_d, basicColorVars_f, ← map_var_varTuple, setBasicColor];
     repeat rw [setVarTuple_other _ _ (Or.inr hne)])

theorem evalVal_colorVarsOfFlat {n r : ℕ} {ts : List BATerm} {env : BAVar → Bool}
    {val : ColorVal} (hsz : val.Sized n r) (heval : ts.map (BATerm.eval env) = val.toList) :
    (colorVarsOfFlat n r ts).evalVal env = val := by
  obtain ⟨hx, hq, hz, hd, hf⟩ := hsz
  have hx1 : (ts.map (BATerm.eval env)).take (n + 1) = val.x := by
    rw [heval, ColorVal.toList]
    simp only [List.append_assoc]
    exact List.take_left' hx
  have hdrop1 : (ts.map (BATerm.eval env)).drop (n + 1) =
      val.q ++ (val.z ++ (val.d ++ val.f)) := by
    rw [heval, ColorVal.toList]
    simp only [List.append_assoc]
    exact List.drop_left' hx
  have hq1 : ((ts.map (BATerm.eval env)).drop (n + 1)).take (r + 1) = val.q := by
    rw [hdrop1]
    exact List.take_left' hq
  have hdrop2 : (ts.map (BATerm.eval env)).drop (n + 1 + (r + 1)) =
      val.z ++ (val.d ++ val.f) := by
    rw [← List.drop_drop, hdrop1]
    exact List.drop_left' hq
  have hz1 : ((ts.map (BATerm.eval env)).drop (n + 1 + (r + 1))).take (n + 1) = val.z := by
    rw [hdrop2]
    exact List.take_left' hz
  have hdrop3 : (ts.map (BATerm.eval env)).drop (n + 1 + (r + 1) + (n + 1)) =
      val.d ++ val.f := by
    rw [← List.drop_drop, hdrop2]
    exact List.drop_left' hz
  have hd1 :
      ((ts.map (BATerm.eval env)).drop (n + 1 + (r + 1) + (n + 1))).take (r + 1) = val.d := by
    rw [hdrop3]
    exact List.take_left' hd
  have hdrop4 :
      (ts.map (BATerm.eval env)).drop (n + 1 + (r + 1) + (n + 1) + (r + 1)) = val.f := by
    rw [← List.drop_drop, hdrop3]
    exact List.drop_left' hd
  have hf1 :
      ((ts.map (BATerm.eval env)).drop (n + 1 + (r + 1) + (n + 1) + (r + 1))).take (r + 1) =
        val.f := by
    rw [hdrop4]
    exact List.take_of_length_le (by omega)
  refine ColorVal.ext ?_ ?_ ?_ ?_ ?_ <;>
    simp only [ColorVars.evalVal_x, ColorVars.evalVal_q, ColorVars.evalVal_z, ColorVars.evalVal_d,
      ColorVars.evalVal_f, colorVarsOfFlat_x, colorVarsOfFlat_q, colorVarsOfFlat_z,
      colorVarsOfFlat_d, colorVarsOfFlat_f]
  · simpa [List.map_take] using hx1
  · simpa [List.map_take, List.map_drop] using hq1
  · simpa [List.map_take, List.map_drop] using hz1
  · simpa [List.map_take, List.map_drop] using hd1
  · simpa [List.map_take, List.map_drop] using hf1

/-! ### Value-level semantics of `psiCfg` and `phiZero` -/

/-- Value-level equivalent of `psiCfg P n cfg`: `y` encodes `cfg.state`, `cfg.head`,
`cfg.tape cfg.head`, and satisfies `x = (μ)₂ → f = c(cfg.tape μ)` for every `0 ≤ μ ≤ 2^n`. -/
@[expose]
def PsiCfgVal {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (n : ℕ) (cfg : SingleTapeCfg A)
    (y : ColorVal) : Prop :=
  y.d = P.symCode (cfg.tape cfg.head) ∧
    y.q = natToBits (P.r + 1) cfg.state ∧
    y.z = natToBits (n + 1) cfg.head ∧
    ∀ mu ≤ expStep n, y.x = natToBits (n + 1) mu → y.f = P.symCode (cfg.tape mu)

theorem psiCfgVal_iff {A : Type*} [DecidableEq A] {P : SingleTapeTM A} {n : ℕ}
    {cfg : SingleTapeCfg A} {y : ColorVal} :
    PsiCfgVal P n cfg y ↔
      y.d = P.symCode (cfg.tape cfg.head) ∧
        y.q = natToBits (P.r + 1) cfg.state ∧
        y.z = natToBits (n + 1) cfg.head ∧
        ∀ mu ≤ expStep n, y.x = natToBits (n + 1) mu → y.f = P.symCode (cfg.tape mu) := by
  rfl

theorem eval_psiCfg_iff {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (n : ℕ)
    (cfg : SingleTapeCfg A) {yt : ColorVars} (hyt : yt.Sized n P.r) (env : BAVar → Bool) :
    (psiCfg P n cfg yt).Eval env ↔ PsiCfgVal P n cfg (yt.evalVal env) := by
  obtain ⟨hx, hq, hz, hd, hf⟩ := hyt
  rw [eval_psiCfg_raw_iff, eval_piTimer_iff, eval_baBigConj, PsiCfgVal]
  simp only [List.mem_map, List.mem_range]
  rw [eval_baTupleEq (by simp [hd, P.symCode_len]),
    eval_baTupleEq (by simp [hq]),
    eval_baTupleEq (by simp [hz]),
    map_eval_boolTerm, map_eval_natToTermTuple, map_eval_natToTermTuple]
  dsimp only [ColorVars.evalVal]
  simp only [and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hall mu hmu
    have hclause := hall _ ⟨mu, Nat.lt_succ_of_le hmu, rfl⟩
    rw [eval_psiClause_iff, eval_baTupleEq (by simp [hx]),
      eval_baTupleEq (by simp [hf, P.symCode_len]),
      map_eval_natToTermTuple, map_eval_boolTerm] at hclause
    exact hclause
  · rintro hall _ ⟨mu, hmu, rfl⟩
    rw [eval_psiClause_iff, eval_baTupleEq (by simp [hx]),
      eval_baTupleEq (by simp [hf, P.symCode_len]),
      map_eval_natToTermTuple, map_eval_boolTerm]
    exact hall mu (Nat.le_of_lt_succ hmu)

/-- Term-independence predicate: no variable of kinds `.u, .w, .g, .h` appears in `ts`. -/
@[expose]
def TermAvoidsStepBoundVars : BATerm → Prop
  | .var v => v.kind ≠ .u ∧ v.kind ≠ .w ∧ v.kind ≠ .g ∧ v.kind ≠ .h
  | .zero | .one => True
  | .compl t => TermAvoidsStepBoundVars t
  | .inter t₁ t₂ | .union t₁ t₂ => TermAvoidsStepBoundVars t₁ ∧ TermAvoidsStepBoundVars t₂

/-- Every term in `y` avoids `.u, .w, .g, .h` variables (holds for `basicColorVars` and for
`colorVarsOfFlat` on `.a` and `.b` tuples). -/
@[expose]
def ColorVars.Clean (y : ColorVars) : Prop :=
  ∀ t ∈ y.toList, TermAvoidsStepBoundVars t

theorem basicColorVars_clean (n r t : ℕ) : (basicColorVars n r t).Clean := by
  intro term hterm
  rw [← map_var_basicVarList, List.mem_map] at hterm
  obtain ⟨v, hv, rfl⟩ := hterm
  rw [mem_basicVarList_iff] at hv
  simp only [mem_varTuple_iff] at hv
  rcases hv with ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ <;>
    simp [TermAvoidsStepBoundVars, hk]

theorem colorVarsOfFlat_varTermTuple_a_clean (n r s len : ℕ) :
    (colorVarsOfFlat n r (varTermTuple .a s len)).Clean := by
  intro term hterm
  have hmem := mem_of_mem_toList_colorVarsOfFlat hterm
  rw [mem_varTermTuple_iff] at hmem
  obtain ⟨_, _, rfl⟩ := hmem
  simp [TermAvoidsStepBoundVars]

theorem colorVarsOfFlat_varTermTuple_b_clean (n r s len : ℕ) :
    (colorVarsOfFlat n r (varTermTuple .b s len)).Clean := by
  intro term hterm
  have hmem := mem_of_mem_toList_colorVarsOfFlat hterm
  rw [mem_varTermTuple_iff] at hmem
  obtain ⟨_, _, rfl⟩ := hmem
  simp [TermAvoidsStepBoundVars]

private theorem eval_eq_of_avoids {t : BATerm} (ht : TermAvoidsStepBoundVars t)
    {e₁ e₂ : BAVar → Bool}
    (heq : ∀ v, (v.kind ≠ .u ∧ v.kind ≠ .w ∧ v.kind ≠ .g ∧ v.kind ≠ .h) → e₁ v = e₂ v) :
    t.eval e₁ = t.eval e₂ := by
  induction t with
  | var v => exact heq v ht
  | zero | one => rfl
  | compl t ih => simp [ih ht]
  | inter t₁ t₂ ih₁ ih₂ => simp [ih₁ ht.1, ih₂ ht.2]
  | union t₁ t₂ ih₁ ih₂ => simp [ih₁ ht.1, ih₂ ht.2]

theorem evalVal_eq_of_clean {y : ColorVars} (hy : y.Clean) {e₁ e₂ : BAVar → Bool}
    (heq : ∀ v, (v.kind ≠ .u ∧ v.kind ≠ .w ∧ v.kind ≠ .g ∧ v.kind ≠ .h) → e₁ v = e₂ v) :
    y.evalVal e₁ = y.evalVal e₂ := by
  have hsub (ts : List BATerm) (hts : ∀ t ∈ ts, t ∈ y.toList) :
      ts.map (BATerm.eval e₁) = ts.map (BATerm.eval e₂) :=
    List.map_congr_left fun t ht ↦ eval_eq_of_avoids (hy t (hts t ht)) heq
  ext1
  · exact hsub y.x fun _ ht ↦ ColorVars.mem_toList_of_mem_x ht
  · exact hsub y.q fun _ ht ↦ ColorVars.mem_toList_of_mem_q ht
  · exact hsub y.z fun _ ht ↦ ColorVars.mem_toList_of_mem_z ht
  · exact hsub y.d fun _ ht ↦ ColorVars.mem_toList_of_mem_d ht
  · exact hsub y.f fun _ ht ↦ ColorVars.mem_toList_of_mem_f ht

/-- Value-level step address transform matching `stepAddrTerms`. -/
@[expose]
def stepAddrBits {A : Type*} (u : List Bool) (act : SingleAct A) : List Bool :=
  match act with
  | .write _ => u
  | .moveR => natToBits u.length (bitsToNat u + 1)
  | .moveL => natToBits u.length (bitsToNat u + (2 ^ u.length - 1))

@[simp] theorem stepAddrBits_write {A : Type*} (u : List Bool) (b : A) :
    stepAddrBits u (.write b) = u := by rfl
@[simp] theorem stepAddrBits_moveR {A : Type*} (u : List Bool) :
    stepAddrBits u (.moveR : SingleAct A) = natToBits u.length (bitsToNat u + 1) := by rfl
@[simp] theorem stepAddrBits_moveL {A : Type*} (u : List Bool) :
    stepAddrBits u (.moveL : SingleAct A) =
      natToBits u.length (bitsToNat u + (2 ^ u.length - 1)) := by rfl

@[simp]
theorem length_stepAddrBits {A : Type*} (u : List Bool) (act : SingleAct A) :
    (stepAddrBits u act).length = u.length := by
  cases act <;> simp [stepAddrBits]

private theorem map_eval_stepAddrTerms {A : Type*} (u : List BATerm) (act : SingleAct A)
    (env : BAVar → Bool) :
    (stepAddrTerms u act).map (BATerm.eval env) = stepAddrBits (u.map (BATerm.eval env)) act := by
  cases act with
  | write _ => rfl
  | moveR =>
    rw [stepAddrTerms_moveR, stepAddrBits_moveR]
    apply bitsToNat_injective (by simp)
    rw [bitsToNat_baIncTuple, bitsToNat_natToBits, List.length_map]
  | moveL =>
    rw [stepAddrTerms_moveL, stepAddrBits_moveL]
    apply bitsToNat_injective (by simp)
    rw [bitsToNat_baDecTuple, bitsToNat_natToBits, List.length_map]

/-- Pure value-level characterization of `phiInstr P n k ins yt yt1` on clean `ColorVars`. -/
@[expose]
def PhiInstrVal {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (n : ℕ) (ins : SingleInstr A)
    (yt yt1 : ColorVal) : Prop :=
  (yt.d = P.symCode ins.readSym ∧ yt.q = natToBits (P.r + 1) ins.srcState) →
    let uBeta := stepAddrBits yt.z ins.act
    (∀ w : List Bool, w.length = n + 1 → w ≠ uBeta →
      ∃ g : List Bool, g.length = P.r + 1 ∧ (yt.x = w → yt.f = g) ∧ (yt1.x = w → yt1.f = g)) ∧
    ∀ h : List Bool, h.length = P.r + 1 →
      (match ins.act with
       | .write b => h = P.symCode b
       | .moveR | .moveL => yt.x = uBeta → yt.f = h) →
      (yt1.x = uBeta → yt1.f = h) ∧
        yt1.d = h ∧ yt1.q = natToBits (P.r + 1) ins.dstState ∧ yt1.z = uBeta

theorem phiInstrVal_iff {A : Type*} [DecidableEq A] {P : SingleTapeTM A} {n : ℕ}
    {ins : SingleInstr A} {yt yt1 : ColorVal} :
    PhiInstrVal P n ins yt yt1 ↔
      ((yt.d = P.symCode ins.readSym ∧ yt.q = natToBits (P.r + 1) ins.srcState) →
        let uBeta := stepAddrBits yt.z ins.act
        (∀ w : List Bool, w.length = n + 1 → w ≠ uBeta →
          ∃ g : List Bool, g.length = P.r + 1 ∧
            (yt.x = w → yt.f = g) ∧ (yt1.x = w → yt1.f = g)) ∧
        ∀ h : List Bool, h.length = P.r + 1 →
          (match ins.act with
           | .write b => h = P.symCode b
           | .moveR | .moveL => yt.x = uBeta → yt.f = h) →
          (yt1.x = uBeta → yt1.f = h) ∧
            yt1.d = h ∧ yt1.q = natToBits (P.r + 1) ins.dstState ∧ yt1.z = uBeta) := by
  rfl

theorem eval_phiInstr_iff {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (n k : ℕ)
    (ins : SingleInstr A) {yt yt1 : ColorVars} (hyt : yt.Sized n P.r) (hyt1 : yt1.Sized n P.r)
    (hcyt : yt.Clean) (hcyt1 : yt1.Clean) (env : BAVar → Bool) :
    (phiInstr P n k ins yt yt1).Eval env ↔
      PhiInstrVal P n ins (yt.evalVal env) (yt1.evalVal env) := by
  obtain ⟨hx, hq, hz, hd, hf⟩ := hyt
  obtain ⟨hx1, hq1, hz1, hd1, hf1⟩ := hyt1
  have hxEq (y : ColorVars) (e : BAVar → Bool) : y.x.map (BATerm.eval e) = (y.evalVal e).x := rfl
  have hqEq' (y : ColorVars) (e : BAVar → Bool) : y.q.map (BATerm.eval e) = (y.evalVal e).q := rfl
  have hzEq' (y : ColorVars) (e : BAVar → Bool) : y.z.map (BATerm.eval e) = (y.evalVal e).z := rfl
  have hdEq' (y : ColorVars) (e : BAVar → Bool) : y.d.map (BATerm.eval e) = (y.evalVal e).d := rfl
  have hfEq (y : ColorVars) (e : BAVar → Bool) : y.f.map (BATerm.eval e) = (y.evalVal e).f := rfl
  have hzVal : (yt.evalVal env).z.length = n + 1 := by simp [ColorVars.evalVal, hz]
  rw [eval_phiInstr_raw_iff, PhiInstrVal]
  dsimp only
  rw [eval_baAlls_iff]
  constructor
  · intro hall ⟨hdEq, hqEq⟩
    let envU := setVarTuple env .u k (yt.evalVal env).z
    have hUout : ∀ v, v ∉ varTuple .u k (n + 1) → envU v = env v :=
      fun v hv ↦ setVarTuple_outside env .u k _ (hzVal ▸ hv)
    have hytU : yt.evalVal envU = yt.evalVal env :=
      evalVal_eq_of_clean hcyt fun v hv ↦ by simp [envU, hv.1]
    have hyt1U : yt1.evalVal envU = yt1.evalVal env :=
      evalVal_eq_of_clean hcyt1 fun v hv ↦ by simp [envU, hv.1]
    have huVal : (varTermTuple .u k (n + 1)).map (BATerm.eval envU) = (yt.evalVal env).z := by
      simpa [envU, hz] using map_eval_varTuple_setVarTuple env .u k (yt.evalVal env).z
    have hpi0 :
        (piTimer yt ((P.symCode ins.readSym).map boolTerm) (natToTermTuple (P.r + 1) ins.srcState)
          (varTermTuple .u k (n + 1))).Eval envU := by
      rw [eval_piTimer_iff, eval_baTupleEq (by simp [hd, P.symCode_len]),
        eval_baTupleEq (by simp [hq]), eval_baTupleEq (by simp [hz]),
        map_eval_boolTerm, map_eval_natToTermTuple, huVal]
      exact ⟨(congrArg ColorVal.d hytU).trans hdEq, (congrArg ColorVal.q hytU).trans hqEq,
        congrArg ColorVal.z hytU⟩
    have hbody := (hall envU hUout) hpi0
    rw [BAFormula.eval_conj] at hbody
    obtain ⟨hcop, hretAll⟩ := hbody
    refine ⟨?_, ?_⟩
    · intro w hw hwne
      rw [eval_deltaCop_raw_iff, eval_baAlls_iff] at hcop
      let envW := setVarTuple envU .w k w
      have hWout : ∀ v, v ∉ varTuple .w k (n + 1) → envW v = envU v :=
        fun v hv ↦ setVarTuple_outside envU .w k w (hw ▸ hv)
      have hwVal : (varTermTuple .w k (n + 1)).map (BATerm.eval envW) = w := by
        simpa [hw] using map_eval_varTuple_setVarTuple envU .w k w
      have huW : (varTermTuple .u k (n + 1)).map (BATerm.eval envW) =
          (yt.evalVal env).z := by
        rw [← map_var_varTuple, setVarTuple_other _ _ (Or.inl (by decide)), map_var_varTuple,
          huVal]
      have hytW : yt.evalVal envW = yt.evalVal env :=
        (evalVal_eq_of_clean hcyt fun v hv ↦ by
          simp [envW, hv.2.1]).trans hytU
      have hyt1W : yt1.evalVal envW = yt1.evalVal env :=
        (evalVal_eq_of_clean hcyt1 fun v hv ↦ by
          simp [envW, hv.2.1]).trans hyt1U
      have hcopW := hcop envW hWout
      rw [BAFormula.eval_imp, BAFormula.eval_neg, eval_baTupleEq (by simp),
        hwVal, map_eval_stepAddrTerms, huW] at hcopW
      have hex := hcopW hwne
      rw [eval_baExs_iff] at hex
      obtain ⟨envG, hGout, hclauses⟩ := hex
      have hwG : (varTermTuple .w k (n + 1)).map (BATerm.eval envG) = w :=
        (map_eval_varTermTuple_congr fun j _ ↦ hGout _ (by simp [mem_varTuple_iff])).trans hwVal
      have hytG : yt.evalVal envG = yt.evalVal env :=
        (evalVal_eq_of_clean hcyt fun v hv ↦
          hGout v fun hm ↦ hv.2.2.1 (mem_varTuple_iff.mp hm).1).trans hytW
      have hyt1G : yt1.evalVal envG = yt1.evalVal env :=
        (evalVal_eq_of_clean hcyt1 fun v hv ↦
          hGout v fun hm ↦ hv.2.2.1 (mem_varTuple_iff.mp hm).1).trans hyt1W
      let g := (varTermTuple .g k (P.r + 1)).map (BATerm.eval envG)
      refine ⟨g, by simp [g], ?_, ?_⟩
      · rw [BAFormula.eval_conj] at hclauses
        have hc1 := hclauses.1
        rw [eval_psiClause_iff, eval_baTupleEq (by simp [hx]),
          eval_baTupleEq (by simp [hf]), hwG, hxEq, hfEq, hytG] at hc1
        exact hc1
      · rw [BAFormula.eval_conj] at hclauses
        have hc2 := hclauses.2
        rw [eval_psiClause_iff, eval_baTupleEq (by simp [hx1]),
          eval_baTupleEq (by simp [hf1]), hwG, hxEq, hfEq, hyt1G] at hc2
        exact hc2
    · intro h hh hgamma
      rw [eval_baAlls_iff] at hretAll
      let envH := setVarTuple envU .h k h
      have hHout : ∀ v, v ∉ varTuple .h k (P.r + 1) → envH v = envU v :=
        fun v hv ↦ setVarTuple_outside envU .h k h (hh ▸ hv)
      have hhVal : (varTermTuple .h k (P.r + 1)).map (BATerm.eval envH) = h := by
        simpa [hh] using map_eval_varTuple_setVarTuple envU .h k h
      have huH : (varTermTuple .u k (n + 1)).map (BATerm.eval envH) =
          (yt.evalVal env).z := by
        rw [← map_var_varTuple, setVarTuple_other _ _ (Or.inl (by decide)), map_var_varTuple,
          huVal]
      have hytH : yt.evalVal envH = yt.evalVal env :=
        (evalVal_eq_of_clean hcyt fun v hv ↦ by
          simp [envH, hv.2.2.2]).trans hytU
      have hyt1H : yt1.evalVal envH = yt1.evalVal env :=
        (evalVal_eq_of_clean hcyt1 fun v hv ↦ by
          simp [envH, hv.2.2.2]).trans hyt1U
      have hgamH :
          (gammaRet P yt (stepAddrTerms (varTermTuple .u k (n + 1)) ins.act)
            (varTermTuple .h k (P.r + 1)) ins.act).Eval envH := by
        cases hact : ins.act with
        | write b =>
          simp only [hact] at hgamma
          rw [gammaRet_write, eval_baTupleEq (by simp [P.symCode_len]), hhVal, map_eval_boolTerm]
          exact hgamma
        | moveR =>
          simp only [hact] at hgamma
          rw [gammaRet_moveR, eval_psiClause_iff, eval_baTupleEq (by simp [hx]),
            eval_baTupleEq (by simp [hf]), map_eval_stepAddrTerms, huH, hhVal, hxEq, hfEq, hytH]
          exact hgamma
        | moveL =>
          simp only [hact] at hgamma
          rw [gammaRet_moveL, eval_psiClause_iff, eval_baTupleEq (by simp [hx]),
            eval_baTupleEq (by simp [hf]), map_eval_stepAddrTerms, huH, hhVal, hxEq, hfEq, hytH]
          exact hgamma
      have hconc := (hretAll envH hHout) hgamH
      rw [BAFormula.eval_conj, eval_deltaWr_iff, eval_psiClause_iff, eval_piTimer_iff,
        eval_baTupleEq (by simp [hx1]), eval_baTupleEq (by simp [hf1]),
        eval_baTupleEq (by simp [hd1]), eval_baTupleEq (by simp [hq1]),
        eval_baTupleEq (by simp [hz1]), map_eval_stepAddrTerms, huH, hhVal, map_eval_natToTermTuple,
        hxEq, hfEq, hdEq', hqEq', hzEq', hyt1H] at hconc
      exact ⟨hconc.1, hconc.2.1, hconc.2.2.1, hconc.2.2.2⟩
  · intro hVal envU hUout hpi0
    have hytU : yt.evalVal envU = yt.evalVal env :=
      evalVal_eq_of_clean hcyt fun v hv ↦
        hUout v fun hm ↦ hv.1 (mem_varTuple_iff.mp hm).1
    have hyt1U : yt1.evalVal envU = yt1.evalVal env :=
      evalVal_eq_of_clean hcyt1 fun v hv ↦
        hUout v fun hm ↦ hv.1 (mem_varTuple_iff.mp hm).1
    rw [eval_piTimer_iff, eval_baTupleEq (by simp [hd, P.symCode_len]),
      eval_baTupleEq (by simp [hq]), eval_baTupleEq (by simp [hz]),
      map_eval_boolTerm, map_eval_natToTermTuple, hdEq', hqEq', hzEq', hytU] at hpi0
    obtain ⟨hcopVal, hretVal⟩ := hVal ⟨hpi0.1, hpi0.2.1⟩
    have huEq : (varTermTuple .u k (n + 1)).map (BATerm.eval envU) =
        (yt.evalVal env).z := hpi0.2.2.symm
    rw [BAFormula.eval_conj]
    refine ⟨?_, ?_⟩
    · rw [eval_deltaCop_raw_iff, eval_baAlls_iff]
      intro envW hWout hneW
      have huW : (varTermTuple .u k (n + 1)).map (BATerm.eval envW) =
          (yt.evalVal env).z :=
        (map_eval_varTermTuple_congr fun j _ ↦ hWout _ (by simp [mem_varTuple_iff])).trans huEq
      have hytW : yt.evalVal envW = yt.evalVal env :=
        (evalVal_eq_of_clean hcyt fun v hv ↦
          hWout v fun hm ↦ hv.2.1 (mem_varTuple_iff.mp hm).1).trans hytU
      have hyt1W : yt1.evalVal envW = yt1.evalVal env :=
        (evalVal_eq_of_clean hcyt1 fun v hv ↦
          hWout v fun hm ↦ hv.2.1 (mem_varTuple_iff.mp hm).1).trans hyt1U
      let w := (varTermTuple .w k (n + 1)).map (BATerm.eval envW)
      rw [BAFormula.eval_neg, eval_baTupleEq (by simp), map_eval_stepAddrTerms, huW] at hneW
      obtain ⟨g, hgLen, hg0, hg1⟩ := hcopVal w (by simp [w]) hneW
      rw [eval_baExs_iff]
      let envG := setVarTuple envW .g k g
      refine ⟨envG, fun v hv ↦ setVarTuple_outside envW .g k g (hgLen ▸ hv), ?_⟩
      have hgVal : (varTermTuple .g k (P.r + 1)).map (BATerm.eval envG) = g := by
        simpa [hgLen] using map_eval_varTuple_setVarTuple envW .g k g
      have hwG : (varTermTuple .w k (n + 1)).map (BATerm.eval envG) = w := by
        rw [← map_var_varTuple, setVarTuple_other _ _ (Or.inl (by decide)), map_var_varTuple]
      have hytG : yt.evalVal envG = yt.evalVal env :=
        (evalVal_eq_of_clean hcyt fun v hv ↦ by
          simp [envG, hv.2.2.1]).trans hytW
      have hyt1G : yt1.evalVal envG = yt1.evalVal env :=
        (evalVal_eq_of_clean hcyt1 fun v hv ↦ by
          simp [envG, hv.2.2.1]).trans hyt1W
      rw [BAFormula.eval_conj, eval_psiClause_iff, eval_psiClause_iff,
        eval_baTupleEq (by simp [hx]), eval_baTupleEq (by simp [hf]),
        eval_baTupleEq (by simp [hx1]), eval_baTupleEq (by simp [hf1]),
        hwG, hgVal, hxEq, hfEq, hxEq, hfEq, hytG, hyt1G]
      exact ⟨hg0, hg1⟩
    · rw [eval_baAlls_iff]
      intro envH hHout hgamH
      have huH : (varTermTuple .u k (n + 1)).map (BATerm.eval envH) =
          (yt.evalVal env).z :=
        (map_eval_varTermTuple_congr fun j _ ↦ hHout _ (by simp [mem_varTuple_iff])).trans huEq
      have hytH : yt.evalVal envH = yt.evalVal env :=
        (evalVal_eq_of_clean hcyt fun v hv ↦
          hHout v fun hm ↦ hv.2.2.2 (mem_varTuple_iff.mp hm).1).trans hytU
      have hyt1H : yt1.evalVal envH = yt1.evalVal env :=
        (evalVal_eq_of_clean hcyt1 fun v hv ↦
          hHout v fun hm ↦ hv.2.2.2 (mem_varTuple_iff.mp hm).1).trans hyt1U
      let h := (varTermTuple .h k (P.r + 1)).map (BATerm.eval envH)
      have hgamVal :
          match ins.act with
          | .write b => h = P.symCode b
          | .moveR | .moveL =>
            (yt.evalVal env).x = stepAddrBits (yt.evalVal env).z ins.act → (yt.evalVal env).f = h :=
        by
        cases hact : ins.act with
        | write b =>
          rw [hact, gammaRet_write, eval_baTupleEq (by simp [P.symCode_len]),
            map_eval_boolTerm] at hgamH
          exact hgamH
        | moveR =>
          rw [hact, gammaRet_moveR, eval_psiClause_iff, eval_baTupleEq (by simp [hx]),
            eval_baTupleEq (by simp [hf]), map_eval_stepAddrTerms, huH, hxEq, hfEq, hytH] at hgamH
          simpa [hact] using hgamH
        | moveL =>
          rw [hact, gammaRet_moveL, eval_psiClause_iff, eval_baTupleEq (by simp [hx]),
            eval_baTupleEq (by simp [hf]), map_eval_stepAddrTerms, huH, hxEq, hfEq, hytH] at hgamH
          simpa [hact] using hgamH
      obtain ⟨hwr, hd1Eq, hq1Eq, hz1Eq⟩ := hretVal h (by simp [h]) hgamVal
      rw [BAFormula.eval_conj, eval_deltaWr_iff, eval_psiClause_iff, eval_piTimer_iff,
        eval_baTupleEq (by simp [hx1]), eval_baTupleEq (by simp [hf1]),
        eval_baTupleEq (by simp [hd1]), eval_baTupleEq (by simp [hq1]),
        eval_baTupleEq (by simp [hz1]), map_eval_stepAddrTerms, huH, map_eval_natToTermTuple,
        hxEq, hfEq, hdEq', hqEq', hzEq', hyt1H]
      exact ⟨hwr, hd1Eq, hq1Eq, hz1Eq⟩

theorem eval_phiZero_iff {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (n : ℕ)
    {yt yt1 : ColorVars} (hyt : yt.Sized n P.r) (hyt1 : yt1.Sized n P.r)
    (hcyt : yt.Clean) (hcyt1 : yt1.Clean) (env : BAVar → Bool) :
    (phiZero P n yt yt1).Eval env ↔
      ∀ ins ∈ P.fullInstrs, PhiInstrVal P n ins (yt.evalVal env) (yt1.evalVal env) := by
  rw [eval_phiZero_raw_iff, eval_baBigConj]
  constructor
  · intro hall ins hins
    obtain ⟨idx, hlt, hget⟩ := List.mem_iff_getElem.mp hins
    have hmem :
        phiInstr P n (idx + 1) ins yt yt1 ∈
          P.fullInstrs.zipIdx.map fun ⟨i, j⟩ ↦ phiInstr P n (j + 1) i yt yt1 := by
      rw [List.mem_map]
      refine ⟨(ins, idx), ?_, rfl⟩
      rw [List.mem_iff_getElem]
      refine ⟨idx, by simpa using hlt, ?_⟩
      simp [hget]
    exact (eval_phiInstr_iff P n (idx + 1) ins hyt hyt1 hcyt hcyt1 env).mp (hall _ hmem)
  · intro hall φ hφ
    rw [List.mem_map] at hφ
    obtain ⟨⟨ins, idx⟩, hmem, rfl⟩ := hφ
    rw [List.mem_iff_getElem] at hmem
    obtain ⟨m, hm, hget⟩ := hmem
    simp only [List.getElem_zipIdx, Prod.mk.injEq] at hget
    have hins : ins ∈ P.fullInstrs := hget.1 ▸ List.getElem_mem (by simpa using hm)
    exact (eval_phiInstr_iff P n (idx + 1) ins hyt hyt1 hcyt hcyt1 env).mpr (hall ins hins)

end Papers.arxiv_1907_04521
