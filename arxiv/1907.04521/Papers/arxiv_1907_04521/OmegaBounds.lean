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

public import Papers.arxiv_1907_04521.FormulaBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Initial-Configuration Semantics and Length Bounds for `Ω(X, P)` (`arXiv:1907.04521`, §§6.2, 6.4)

This module formalizes Lemma 6, Lemma 7, and Corollary 4 in Sections 6.2 and 6.4 of
`arXiv:1907.04521`, together with their sharp boundary repairs and counterexamples:

* **Lemma 6 (, `main.tex:1261-1266`)**: `lemma_6_i_imp` (`χ(0) → Ψ K(0)`),
  `lemma_6_i_guarded_iff` (`χ_guarded(0) ↔ Ψ K(0)`), paired domain-bound counterexample
  `lemma_6_i_counterexample` (`¬(Ψ K(0) → χ(0))` for all `X ≠ []`), and `lemma_6_ii`
  (`|\chi(0)| ≤ 80 · |X| · |\psi_0(\widehat{u}_0 → \Lambda)|` for `X ≠ []`).
* **Lemma 7 & Corollary 4 (, , `main.tex:1368-1433`)**: `lemma_7`
  (`|X| ≤ |\Omega(X, P)| ≤ D · |P| · |X|^{2+ε}` with `D` independent of `P, n, ε`),
  `corollary_4_per_program`, `corollary_4_uniform_repaired`, and paired `P`-uniformity
  counterexample `corollary_4_counterexample`.
-/

public section

namespace Papers.arxiv_1907_04521

/-! ## Lemma 6 (, `main.tex:1261-1266`) -/

/-- **Lemma 6(i) forward implication (, `main.tex:1261-1262`)**: for every `P`, `X`,
and valuation `env`, `χ(0)(ŷ_0)` implies `Ψ K(0)(ŷ_0)`. -/
theorem lemma_6_i_imp {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (X : List A)
    (env : BAVar → Bool) :
    let y0 := basicColorVars X.length P.r 0
    (chiInit P X y0).Eval env →
      (psiCfg P X.length (initSingleCfg P.alph X) y0).Eval env := by
  intro y0 hchi
  rw [eval_chiInit_raw_iff] at hchi
  rw [eval_psiCfg_raw_iff]
  dsimp only at hchi
  obtain ⟨htim, hinit, htail⟩ := hchi
  have htimEq : (initSingleCfg P.alph X).tape (initSingleCfg P.alph X).head = P.alph.start ∧
      (initSingleCfg P.alph X).state = 0 ∧ (initSingleCfg P.alph X).head = 0 := by
    simp
  rw [htimEq.1, htimEq.2.1, htimEq.2.2]
  refine ⟨htim, eval_baBigConj.mpr ?_⟩
  rw [eval_baBigConj] at hinit
  rw [eval_baAlls_iff] at htail
  intro φ hφ
  rw [List.mem_map] at hφ
  obtain ⟨mu, hmu, rfl⟩ := hφ
  rw [List.mem_range] at hmu
  by_cases hle : mu ≤ X.length
  · refine hinit _ ?_
    rw [List.mem_map]
    exact ⟨mu, List.mem_range.mpr (Nat.lt_succ_of_le hle), rfl⟩
  · have hgt : X.length < mu := by omega
    have hmuLt : mu < 2 ^ (X.length + 1) := by
      have := expStep_lt_two_pow_succ X.length
      omega
    let muBits := natToBits (X.length + 1) mu
    let envU := setVarTuple env .u 0 muBits
    have hUout : ∀ v, v ∉ varTuple .u 0 (X.length + 1) → envU v = env v :=
      fun v hv ↦ setVarTuple_outside env .u 0 muBits (by simpa [muBits] using hv)
    have huVal : (varTermTuple .u 0 (X.length + 1)).map (BATerm.eval envU) = muBits := by
      simpa [envU, muBits] using map_eval_varTuple_setVarTuple env .u 0 muBits
    have hltEval :
        (baTupleLt (natToTermTuple (X.length + 1) X.length)
          (varTermTuple .u 0 (X.length + 1))).Eval envU := by
      rw [eval_baTupleLt (by simp), map_eval_natToTermTuple, huVal,
        bitsToNat_natToBits_of_lt (by omega), bitsToNat_natToBits_of_lt hmuLt]
      exact hgt
    have hpsiU := (htail envU hUout) hltEval
    have hy0x : y0.x.map (BATerm.eval envU) = y0.x.map (BATerm.eval env) := by
      dsimp only [y0]; rw [basicColorVars_x]
      exact map_eval_varTermTuple_congr fun _ _ ↦ by simp [envU]
    have hy0f : y0.f.map (BATerm.eval envU) = y0.f.map (BATerm.eval env) := by
      dsimp only [y0]; rw [basicColorVars_f]
      exact map_eval_varTermTuple_congr fun _ _ ↦ by simp [envU]
    have htape : (initSingleCfg P.alph X).tape mu = P.alph.blank := by
      simp [show mu ≠ 0 by omega, show ¬(mu - 1 < X.length) by omega]
    rw [htape]
    rw [eval_psiClause_iff, eval_baTupleEq (by simp [y0]),
      eval_baTupleEq (by simp [y0, P.symCode_len]),
      huVal, map_eval_boolTerm, hy0x, hy0f] at hpsiU
    rw [eval_psiClause_iff, eval_baTupleEq (by simp [y0]),
      eval_baTupleEq (by simp [y0, P.symCode_len]),
      map_eval_natToTermTuple, map_eval_boolTerm]
    exact hpsiU

/-- **Lemma 6(i) guarded equivalence (`main.tex:900, 1248, 1261-1262`)**: restricting the universal
blank tail to `û₀ ≤ (T)₂` (`chiInitGuarded`) yields exact equivalence with `Ψ K(0)`. -/
theorem lemma_6_i_guarded_iff {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (X : List A)
    (env : BAVar → Bool) :
    let y0 := basicColorVars X.length P.r 0
    (chiInitGuarded P X y0).Eval env ↔
      (psiCfg P X.length (initSingleCfg P.alph X) y0).Eval env := by
  intro y0
  rw [eval_chiInitGuarded_raw_iff, eval_psiCfg_raw_iff]
  dsimp only
  have htimEq : (initSingleCfg P.alph X).tape (initSingleCfg P.alph X).head = P.alph.start ∧
      (initSingleCfg P.alph X).state = 0 ∧ (initSingleCfg P.alph X).head = 0 := by
    simp
  rw [htimEq.1, htimEq.2.1, htimEq.2.2]
  refine and_congr_right fun _ ↦ ?_
  rw [eval_baBigConj, eval_baBigConj, eval_baAlls_iff]
  have hTlt : expStep X.length < 2 ^ (X.length + 1) := expStep_lt_two_pow_succ X.length
  have hnLt : X.length < 2 ^ (X.length + 1) := by
    have : X.length < 2 ^ X.length := Nat.lt_two_pow_self
    rw [Nat.pow_succ]; omega
  constructor
  · intro ⟨hinit, htail⟩ φ hφ
    rw [List.mem_map] at hφ
    obtain ⟨mu, hmu, rfl⟩ := hφ
    rw [List.mem_range] at hmu
    by_cases hle : mu ≤ X.length
    · refine hinit _ ?_
      rw [List.mem_map]
      exact ⟨mu, List.mem_range.mpr (Nat.lt_succ_of_le hle), rfl⟩
    · have hgt : X.length < mu := by omega
      have hmuLeT : mu ≤ expStep X.length := by omega
      let muBits := natToBits (X.length + 1) mu
      let envU := setVarTuple env .u 0 muBits
      have hUout : ∀ v, v ∉ varTuple .u 0 (X.length + 1) → envU v = env v :=
        fun v hv ↦ setVarTuple_outside env .u 0 muBits (by simpa [muBits] using hv)
      have huVal : (varTermTuple .u 0 (X.length + 1)).map (BATerm.eval envU) = muBits := by
        simpa [envU, muBits] using map_eval_varTuple_setVarTuple env .u 0 muBits
      have hguard :
          ((baTupleLt (natToTermTuple (X.length + 1) X.length)
              (varTermTuple .u 0 (X.length + 1))).conj
            ((baTupleLt (natToTermTuple (X.length + 1) (expStep X.length))
              (varTermTuple .u 0 (X.length + 1))).neg)).Eval envU := by
        rw [BAFormula.eval_conj, BAFormula.eval_neg,
          eval_baTupleLt (by simp), eval_baTupleLt (by simp),
          map_eval_natToTermTuple, map_eval_natToTermTuple, huVal,
          bitsToNat_natToBits_of_lt hnLt, bitsToNat_natToBits_of_lt hTlt,
          bitsToNat_natToBits_of_lt (by omega)]
        omega
      have hpsiU := (htail envU hUout) hguard
      have hy0x : y0.x.map (BATerm.eval envU) = y0.x.map (BATerm.eval env) := by
        dsimp only [y0]; rw [basicColorVars_x]
        exact map_eval_varTermTuple_congr fun _ _ ↦ by simp [envU]
      have hy0f : y0.f.map (BATerm.eval envU) = y0.f.map (BATerm.eval env) := by
        dsimp only [y0]; rw [basicColorVars_f]
        exact map_eval_varTermTuple_congr fun _ _ ↦ by simp [envU]
      have htape : (initSingleCfg P.alph X).tape mu = P.alph.blank := by
        simp [show mu ≠ 0 by omega, show ¬(mu - 1 < X.length) by omega]
      rw [htape]
      rw [eval_psiClause_iff, eval_baTupleEq (by simp [y0]),
        eval_baTupleEq (by simp [y0, P.symCode_len]),
        huVal, map_eval_boolTerm, hy0x, hy0f] at hpsiU
      rw [eval_psiClause_iff, eval_baTupleEq (by simp [y0]),
        eval_baTupleEq (by simp [y0, P.symCode_len]),
        map_eval_natToTermTuple, map_eval_boolTerm]
      exact hpsiU
  · intro hall
    refine ⟨fun φ hφ ↦ ?_, fun envU hUout ↦ ?_⟩
    · rw [List.mem_map] at hφ
      obtain ⟨eta, heta, rfl⟩ := hφ
      rw [List.mem_range] at heta
      have hle : eta < expStep X.length + 1 := by
        have : X.length < expStep X.length := by rw [expStep_eq_pow]; exact Nat.lt_two_pow_self
        omega
      refine hall _ ?_
      rw [List.mem_map]
      exact ⟨eta, List.mem_range.mpr hle, rfl⟩
    · rw [BAFormula.eval_imp, BAFormula.eval_conj]
      intro ⟨hgt, hleT⟩
      rw [eval_baTupleLt (by simp), map_eval_natToTermTuple,
        bitsToNat_natToBits_of_lt hnLt] at hgt
      rw [BAFormula.eval_neg, eval_baTupleLt (by simp), map_eval_natToTermTuple,
        bitsToNat_natToBits_of_lt hTlt] at hleT
      let uBits := (varTermTuple .u 0 (X.length + 1)).map (BATerm.eval envU)
      let mu := bitsToNat uBits
      have hmuGt : X.length < mu := hgt
      have hmuLe : mu ≤ expStep X.length := by change ¬(expStep X.length < mu) at hleT; omega
      have huEq : natToBits (X.length + 1) mu = uBits := by
        simpa [uBits, mu] using natToBits_bitsToNat uBits
      have hcl := hall
        (psiClause y0 (natToTermTuple (X.length + 1) mu)
          ((P.symCode ((initSingleCfg P.alph X).tape mu)).map boolTerm))
        (by rw [List.mem_map]; exact ⟨mu, List.mem_range.mpr (Nat.lt_succ_of_le hmuLe), rfl⟩)
      have htape : (initSingleCfg P.alph X).tape mu = P.alph.blank := by
        simp [show mu ≠ 0 by omega, show ¬(mu - 1 < X.length) by omega]
      rw [htape] at hcl
      have hy0x : y0.x.map (BATerm.eval envU) = y0.x.map (BATerm.eval env) := by
        dsimp only [y0]; rw [basicColorVars_x]
        exact map_eval_varTermTuple_congr fun _ _ ↦ hUout _ (by simp [mem_varTuple_iff])
      have hy0f : y0.f.map (BATerm.eval envU) = y0.f.map (BATerm.eval env) := by
        dsimp only [y0]; rw [basicColorVars_f]
        exact map_eval_varTermTuple_congr fun _ _ ↦ hUout _ (by simp [mem_varTuple_iff])
      rw [eval_psiClause_iff, eval_baTupleEq (by simp [y0]),
        eval_baTupleEq (by simp [y0, P.symCode_len]),
        map_eval_natToTermTuple, map_eval_boolTerm, huEq] at hcl
      rw [eval_psiClause_iff, eval_baTupleEq (by simp [y0]),
        eval_baTupleEq (by simp [y0, P.symCode_len]),
        map_eval_boolTerm, hy0x, hy0f]
      exact hcl

/-- **Domain-bound counterexample for Lemma 6(i) (`main.tex:1261-1262`)**: for every `P` and every
non-empty input `X ≠ []`, `Ψ K(0)` does NOT imply unguarded `χ(0)` because cell address
`T + 1 = 2^|X| + 1 < 2^(|X|+1)` lies outside `Ψ K(0)` (`0 ≤ μ ≤ T`) yet satisfies `û₀ > (|X|)₂`. -/
theorem lemma_6_i_counterexample {A : Type*} [DecidableEq A] (P : SingleTapeTM A) {X : List A}
    (hX : X ≠ []) :
    ∃ env : BAVar → Bool,
      (psiCfg P X.length (initSingleCfg P.alph X) (basicColorVars X.length P.r 0)).Eval env ∧
        ¬(chiInit P X (basicColorVars X.length P.r 0)).Eval env := by
  let n := X.length
  have hnPos : 1 ≤ n := List.length_pos_of_ne_nil hX
  have hT1lt : expStep n + 1 < 2 ^ (n + 1) := by
    have h2 : 2 ≤ expStep n := by
      rw [expStep_eq_pow]
      exact (show 2 ^ 1 ≤ 2 ^ n from Nat.pow_le_pow_right (by decide) hnPos)
    rw [expStep_eq_pow] at h2 ⊢
    rw [Nat.pow_succ]
    omega
  let cv : ColorVal :=
    { x := natToBits (n + 1) (expStep n + 1)
      q := natToBits (P.r + 1) 0
      z := natToBits (n + 1) 0
      d := P.symCode P.alph.start
      f := P.symCode P.alph.start }
  let env := setBasicColor (fun _ ↦ false) 0 cv
  have hcv : cv.Sized n P.r :=
    ⟨by simp [cv], by simp [cv], by simp [cv], P.symCode_len _, P.symCode_len _⟩
  have heval : (basicColorVars n P.r 0).evalVal env = cv :=
    evalVal_basicColorVars_setBasicColor _ hcv
  refine ⟨env, ?_, ?_⟩
  · rw [eval_psiCfg_raw_iff]
    have htimEq : (initSingleCfg P.alph X).tape (initSingleCfg P.alph X).head = P.alph.start ∧
        (initSingleCfg P.alph X).state = 0 ∧ (initSingleCfg P.alph X).head = 0 := by
      simp
    rw [htimEq.1, htimEq.2.1, htimEq.2.2]
    refine ⟨?_, eval_baBigConj.mpr fun φ hφ ↦ ?_⟩
    · rw [eval_piTimer_iff,
        eval_baTupleEq (by simp [P.symCode_len]),
        eval_baTupleEq (by simp),
        eval_baTupleEq (by simp),
        map_eval_boolTerm, map_eval_natToTermTuple, map_eval_natToTermTuple]
      exact ⟨congrArg ColorVal.d heval, congrArg ColorVal.q heval, congrArg ColorVal.z heval⟩
    · rw [List.mem_map] at hφ
      obtain ⟨mu, hmu, rfl⟩ := hφ
      rw [List.mem_range] at hmu
      apply lemma_5_i (by simp)
      have hxEv : (basicColorVars X.length P.r 0).x.map (BATerm.eval env) = cv.x :=
        congrArg ColorVal.x heval
      rw [hxEv, map_eval_natToTermTuple]
      intro heq
      have hv := congrArg bitsToNat heq
      dsimp only [n] at hT1lt
      rw [bitsToNat_natToBits_of_lt hT1lt, bitsToNat_natToBits_of_lt (by omega)] at hv
      omega
  · intro hchi
    rw [eval_chiInit_raw_iff] at hchi
    have htail := hchi.2.2
    rw [eval_baAlls_iff] at htail
    let envU := setVarTuple env .u 0 cv.x
    have hUout : ∀ v, v ∉ varTuple .u 0 (n + 1) → envU v = env v :=
      fun v hv ↦ setVarTuple_outside env .u 0 cv.x (by simpa [cv] using hv)
    have huVal : (varTermTuple .u 0 (n + 1)).map (BATerm.eval envU) = cv.x := by
      simpa [envU, cv] using map_eval_varTuple_setVarTuple env .u 0 cv.x
    have hnLt : n < 2 ^ (n + 1) := by
      have : n < 2 ^ n := Nat.lt_two_pow_self
      rw [Nat.pow_succ]; omega
    have hnLtT : n < expStep n + 1 := by
      have : n < expStep n := by rw [expStep_eq_pow]; exact Nat.lt_two_pow_self
      omega
    have hgt :
        (baTupleLt (natToTermTuple (n + 1) n) (varTermTuple .u 0 (n + 1))).Eval envU := by
      rw [eval_baTupleLt (by simp), map_eval_natToTermTuple, huVal,
        bitsToNat_natToBits_of_lt hnLt, bitsToNat_natToBits_of_lt hT1lt]
      exact hnLtT
    have hpsi := (htail envU hUout) hgt
    have hy0x : (basicColorVars n P.r 0).x.map (BATerm.eval envU) = cv.x := by
      rw [← congrArg ColorVal.x heval, ColorVars.evalVal_x, basicColorVars_x]
      exact map_eval_varTermTuple_congr fun _ _ ↦ by simp [envU]
    have hy0f : (basicColorVars n P.r 0).f.map (BATerm.eval envU) = cv.f := by
      rw [← congrArg ColorVal.f heval, ColorVars.evalVal_f, basicColorVars_f]
      exact map_eval_varTermTuple_congr fun _ _ ↦ by simp [envU]
    rw [eval_psiClause_iff, eval_baTupleEq (by simp),
      eval_baTupleEq (by simp [P.symCode_len]),
      hy0x, huVal, hy0f, map_eval_boolTerm] at hpsi
    exact P.alph.blank_ne_start (P.symCode_injective (hpsi rfl).symm)

/-- **Lemma 6(ii) (, `main.tex:1264-1266`)**: for `X ≠ []`,
`|\chi(0)(\widehat{y}_0)| ≤ 40 · |X| · |\psi_0(\widehat{u}_0 → \Lambda)|` (and for all `X`,
`≤ 40 · (|X| + 1) · |\psi_0(\widehat{u}_0 → \Lambda)|`). -/
theorem lemma_6_ii {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (X : List A) :
    let y0 := basicColorVars X.length P.r 0
    let u0Terms := varTermTuple .u 0 (X.length + 1)
    let blankTerms := (P.symCode P.alph.blank).map boolTerm
    let refLen := (psiClause y0 u0Terms blankTerms).symLen
    (chiInit P X y0).symLen ≤ 40 * (X.length + 1) * refLen ∧
      (X ≠ [] → (chiInit P X y0).symLen ≤ 80 * X.length * refLen) := by
  dsimp only
  let n := X.length
  let X0 := tupleSymLen (varTermTuple .x 0 (n + 1))
  let F0 := tupleSymLen (varTermTuple .f 0 (P.r + 1))
  have hu0 : tupleSymLen (varTermTuple .u 0 (n + 1)) = X0 :=
    tupleSymLen_varTermTuple_eq .u .x 0 (n + 1)
  have hz0 : tupleSymLen (varTermTuple .z 0 (n + 1)) = X0 :=
    tupleSymLen_varTermTuple_eq .z .x 0 (n + 1)
  have hq0 : tupleSymLen (varTermTuple .q 0 (P.r + 1)) = F0 :=
    tupleSymLen_varTermTuple_eq .q .f 0 (P.r + 1)
  have hd0 : tupleSymLen (varTermTuple .d 0 (P.r + 1)) = F0 :=
    tupleSymLen_varTermTuple_eq .d .f 0 (P.r + 1)
  have hX0ge : 4 * (n + 1) ≤ X0 := four_mul_le_tupleSymLen_varTermTuple .x 0 (n + 1)
  have hF0ge : 4 * (P.r + 1) ≤ F0 := four_mul_le_tupleSymLen_varTermTuple .f 0 (P.r + 1)
  have href :
      (psiClause (basicColorVars n P.r 0) (varTermTuple .u 0 (n + 1))
        ((P.symCode P.alph.blank).map boolTerm)).symLen =
        2 * X0 + F0 + 4 * n + 5 * P.r + 6 := by
    simp only [symLen_psiClause, basicColorVars_x, basicColorVars_f]
    rw [symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .x 0 n),
      symLen_baTupleEq (by simp [P.symCode_len]) (varTermTuple_succ_ne_nil .f 0 P.r),
      tupleSymLen_map_boolTerm, P.symCode_len, length_varTermTuple, length_varTermTuple, hu0]
    dsimp only [X0, F0]
    omega
  have htim0 :
      (piTimer (basicColorVars n P.r 0) ((P.symCode P.alph.start).map boolTerm)
        (natToTermTuple (P.r + 1) 0) (natToTermTuple (n + 1) 0)).symLen ≤
        2 * F0 + X0 + 5 * n + 10 * P.r + 12 := by
    simp only [symLen_piTimer, basicColorVars_d, basicColorVars_q, basicColorVars_z]
    rw [symLen_baTupleEq (by simp [P.symCode_len]) (varTermTuple_succ_ne_nil .d 0 P.r),
      symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .q 0 P.r),
      symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .z 0 n),
      tupleSymLen_map_boolTerm, P.symCode_len, tupleSymLen_natToTermTuple,
      tupleSymLen_natToTermTuple, length_varTermTuple, length_varTermTuple, length_varTermTuple,
      hd0, hq0, hz0]
    omega
  have hinitEach (eta : ℕ) :
      (psiClause (basicColorVars n P.r 0) (natToTermTuple (n + 1) eta)
        ((P.symCode ((initSingleCfg P.alph X).tape eta)).map boolTerm)).symLen =
        X0 + F0 + 5 * n + 5 * P.r + 7 := by
    simp only [symLen_psiClause, basicColorVars_x, basicColorVars_f]
    rw [symLen_baTupleEq (by simp) (varTermTuple_succ_ne_nil .x 0 n),
      symLen_baTupleEq (by simp [P.symCode_len]) (varTermTuple_succ_ne_nil .f 0 P.r),
      tupleSymLen_natToTermTuple, tupleSymLen_map_boolTerm, P.symCode_len,
      length_varTermTuple, length_varTermTuple]
    dsimp only [X0, F0]
    omega
  have hinitConj :
      (baBigConj ((List.range (n + 1)).map fun eta ↦
        psiClause (basicColorVars n P.r 0) (natToTermTuple (n + 1) eta)
          ((P.symCode ((initSingleCfg P.alph X).tape eta)).map boolTerm))).symLen ≤
        (n + 1) * (X0 + F0 + 5 * n + 5 * P.r + 10) + 3 := by
    have hconj := symLen_baBigConj_le ((List.range (n + 1)).map fun eta ↦
      psiClause (basicColorVars n P.r 0) (natToTermTuple (n + 1) eta)
        ((P.symCode ((initSingleCfg P.alph X).tape eta)).map boolTerm))
    have hsum : (((List.range (n + 1)).map fun eta ↦
        psiClause (basicColorVars n P.r 0) (natToTermTuple (n + 1) eta)
          ((P.symCode ((initSingleCfg P.alph X).tape eta)).map boolTerm)).map
            BAFormula.symLen).sum =
        (n + 1) * (X0 + F0 + 5 * n + 5 * P.r + 7) := by
      have haux : ∀ l : List ℕ,
          ((l.map fun eta ↦
            psiClause (basicColorVars n P.r 0) (natToTermTuple (n + 1) eta)
              ((P.symCode ((initSingleCfg P.alph X).tape eta)).map boolTerm)).map
                BAFormula.symLen).sum =
            l.length * (X0 + F0 + 5 * n + 5 * P.r + 7) := by
        intro l
        induction l with
        | nil => simp
        | cons a l ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, hinitEach a, ih]
          ring
      simpa using haux (List.range (n + 1))
    simp only [List.length_map, List.length_range] at hconj
    rw [hsum] at hconj
    nlinarith
  have htail :
      (baAlls (varTuple .u 0 (n + 1))
        (.imp (baTupleLt (natToTermTuple (n + 1) n) (varTermTuple .u 0 (n + 1)))
          (psiClause (basicColorVars n P.r 0) (varTermTuple .u 0 (n + 1))
            ((P.symCode P.alph.blank).map boolTerm)))).symLen ≤
        21 * X0 + F0 + 7 * n + 5 * P.r + 15 := by
    rw [symLen_baAlls, BAFormula.symLen_imp, map_var_varTuple, length_varTuple]
    have hlt := lemma_2_i (xs := natToTermTuple (n + 1) n) (ys := varTermTuple .u 0 (n + 1))
      (by simp)
    rw [tupleSymLen_natToTermTuple, hu0, max_eq_right (by omega)] at hlt
    rw [hu0, href]
    omega
  have htot : (chiInit P X (basicColorVars n P.r 0)).symLen ≤
      40 * (n + 1) * (psiClause (basicColorVars n P.r 0) (varTermTuple .u 0 (n + 1))
        ((P.symCode P.alph.blank).map boolTerm)).symLen := by
    rw [symLen_chiInit]
    rw [href] at *
    nlinarith
  refine ⟨htot, fun hX ↦ ?_⟩
  have hn1 : n + 1 ≤ 2 * n := by
    have : 1 ≤ n := List.length_pos_of_ne_nil hX
    omega
  nlinarith

/-! ## Lemma 7 (, `main.tex:1368-1372`) & Corollary 4 (, `1424-1433`) -/

private theorem tupleSymLen_varTermTuple_upper (kd : BAVarKind) (idx1 len : ℕ) :
    tupleSymLen (varTermTuple kd idx1 len) ≤
      len * (2 + decDigitsLen idx1 + decDigitsLen len) := by
  rw [tupleSymLen_varTermTuple_eq_sum]
  have h : ∀ j ∈ List.range len,
      2 + decDigitsLen idx1 + decDigitsLen j ≤ 2 + decDigitsLen idx1 + decDigitsLen len := by
    intro j hj
    have hjle : j ≤ len := by rw [List.mem_range] at hj; omega
    have hdj := decDigitsLen_mono hjle
    omega
  have hsum := List.sum_le_length_nsmul
    ((List.range len).map fun j ↦ 2 + decDigitsLen idx1 + decDigitsLen j)
    (2 + decDigitsLen idx1 + decDigitsLen len)
    (by intro x hx; rw [List.mem_map] at hx; obtain ⟨j, hj, rfl⟩ := hx; exact h j hj)
  simpa using hsum

private theorem symLen_baTupleEq_le {xs ys : List BATerm} (hlen : xs.length = ys.length) :
    (baTupleEq xs ys).symLen ≤ tupleSymLen xs + tupleSymLen ys + 4 * xs.length + 3 := by
  by_cases hne : xs = []
  · subst hne; simp
  · rw [symLen_baTupleEq hlen hne]; omega

private theorem tupleSymLen_varTermTuple_le_two_mul (kd : BAVarKind) {id1 l D_var : ℕ}
    (hid : 2 + decDigitsLen id1 ≤ D_var) (hl : 2 + decDigitsLen l ≤ D_var) :
    tupleSymLen (varTermTuple kd id1 l) ≤ 2 * (l * D_var) := by
  have h := tupleSymLen_varTermTuple_upper kd id1 l
  have hsum : 2 + decDigitsLen id1 + decDigitsLen l ≤ 2 * D_var := by omega
  exact h.trans ((Nat.mul_le_mul_left l hsum).trans_eq (by ring))

private theorem symLen_phiInstr_flat_le {A : Type*} [DecidableEq A] (P : SingleTapeTM A)
    {n D_var : ℕ} (hnPos : 1 ≤ n) (hDge3 : 3 ≤ D_var)
    (hdecN : 2 + decDigitsLen (n + 1) ≤ D_var)
    (hdecR : 2 + decDigitsLen (P.r + 1) ≤ D_var)
    {a1Col b1Col : ColorVars}
    (haxL : a1Col.x.length = n + 1) (haqL : a1Col.q.length = P.r + 1)
    (hazL : a1Col.z.length = n + 1) (hadL : a1Col.d.length = P.r + 1)
    (hafL : a1Col.f.length = P.r + 1)
    (haxS : tupleSymLen a1Col.x ≤ (n + 1) * (D_var + 1))
    (haqS : tupleSymLen a1Col.q ≤ (P.r + 1) * (D_var + 1))
    (hazS : tupleSymLen a1Col.z ≤ (n + 1) * (D_var + 1))
    (hadS : tupleSymLen a1Col.d ≤ (P.r + 1) * (D_var + 1))
    (hafS : tupleSymLen a1Col.f ≤ (P.r + 1) * (D_var + 1))
    (hbxL : b1Col.x.length = n + 1) (hbqL : b1Col.q.length = P.r + 1)
    (hbzL : b1Col.z.length = n + 1) (hbdL : b1Col.d.length = P.r + 1)
    (hbfL : b1Col.f.length = P.r + 1)
    (hbxS : tupleSymLen b1Col.x ≤ (n + 1) * (D_var + 1))
    (hbqS : tupleSymLen b1Col.q ≤ (P.r + 1) * (D_var + 1))
    (hbzS : tupleSymLen b1Col.z ≤ (n + 1) * (D_var + 1))
    (hbdS : tupleSymLen b1Col.d ≤ (P.r + 1) * (D_var + 1))
    (hbfS : tupleSymLen b1Col.f ≤ (P.r + 1) * (D_var + 1))
    {idx : ℕ} (hkLe : 2 + decDigitsLen (idx + 1) ≤ D_var) (ins : SingleInstr A) :
    (phiInstr P n (idx + 1) ins a1Col b1Col).symLen ≤
      600 * (n + P.r + 1) ^ 2 * D_var := by
  let S := n + P.r + 2
  have hSdef : n + P.r + 2 = S := rfl
  set QD := (n + 1) ^ 2 * D_var
  set SD := S * D_var
  have hToR2 : 408 * QD + 95 * SD ≤ 600 * (n + P.r + 1) ^ 2 * D_var := by
    have hQuadr : 408 * (n + 1) ^ 2 + 95 * S ≤ 600 * (n + P.r + 1) ^ 2 := by
      dsimp only [S]; nlinarith only [hnPos]
    calc
      408 * QD + 95 * SD = (408 * (n + 1) ^ 2 + 95 * S) * D_var := by dsimp only [QD, SD]; ring
      _ ≤ 600 * (n + P.r + 1) ^ 2 * D_var := Nat.mul_le_mul_right D_var hQuadr
  have hCol {m : ℕ} (hm : m ≤ S) {t : List BATerm} (ht : tupleSymLen t ≤ m * (D_var + 1)) :
      tupleSymLen t ≤ SD + S :=
    ht.trans ((Nat.mul_le_mul_right _ hm).trans_eq (by dsimp only [SD]; ring))
  have haxS' := hCol (by omega) haxS
  have haqS' := hCol (by omega) haqS
  have hazS' := hCol (by omega) hazS
  have hadS' := hCol (by omega) hadS
  have hafS' := hCol (by omega) hafS
  have hbxS' := hCol (by omega) hbxS
  have hbqS' := hCol (by omega) hbqS
  have hbzS' := hCol (by omega) hbzS
  have hbdS' := hCol (by omega) hbdS
  have hbfS' := hCol (by omega) hbfS
  have hTerm {l : ℕ} (hl : l ≤ S) (hd : 2 + decDigitsLen l ≤ D_var) (kd : BAVarKind) :
      tupleSymLen (varTermTuple kd (idx + 1) l) ≤ 2 * SD :=
    (tupleSymLen_varTermTuple_le_two_mul kd hkLe hd).trans
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right D_var hl))
  have huS := hTerm (by omega) hdecN .u
  have hwS := hTerm (by omega) hdecN .w
  have hgS := hTerm (by omega) hdecR .g
  have hhS := hTerm (by omega) hdecR .h
  have huBetaL : (stepAddrTerms (varTermTuple .u (idx + 1) (n + 1)) ins.act).length = n + 1 := by
    simp
  have huBetaS :
      tupleSymLen (stepAddrTerms (varTermTuple .u (idx + 1) (n + 1)) ins.act) ≤ 102 * QD := by
    have huS0 := tupleSymLen_varTermTuple_le_two_mul .u hkLe hdecN
    obtain ⟨hInc, hDec⟩ := tupleSymLen_baIncDec_le_length_mul (varTermTuple .u (idx + 1) (n + 1))
    rw [length_varTermTuple] at hInc hDec
    have h102 : (32 * (n + 1) + 19) * (2 * ((n + 1) * D_var)) ≤ 102 * QD := by
      calc
        (32 * (n + 1) + 19) * (2 * ((n + 1) * D_var))
            ≤ (51 * (n + 1)) * (2 * ((n + 1) * D_var)) := Nat.mul_le_mul_right _ (by omega)
        _ = 102 * QD := by dsimp only [QD]; ring
    cases ins.act <;> simp only [stepAddrTerms_write, stepAddrTerms_moveR, stepAddrTerms_moveL]
    · exact huS0.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans h102)
    · exact hInc.trans ((Nat.mul_le_mul (by omega) huS0).trans h102)
    · exact hDec.trans ((Nat.mul_le_mul le_rfl huS0).trans h102)
  have h3SD : 3 * S ≤ SD := by
    dsimp only [SD]; rw [Nat.mul_comm 3]; exact Nat.mul_le_mul_left S hDge3
  clear_value QD SD
  have hgamS : (gammaRet P a1Col
      (stepAddrTerms (varTermTuple .u (idx + 1) (n + 1)) ins.act)
      (varTermTuple .h (idx + 1) (P.r + 1)) ins.act).symLen ≤ 102 * QD + 10 * SD := by
    have hpsi0S : (psiClause a1Col
        (stepAddrTerms (varTermTuple .u (idx + 1) (n + 1)) ins.act)
        (varTermTuple .h (idx + 1) (P.r + 1))).symLen ≤ 102 * QD + 10 * SD := by
      rw [symLen_psiClause]
      have he1 := symLen_baTupleEq_le (xs := a1Col.x)
        (ys := stepAddrTerms (varTermTuple .u (idx + 1) (n + 1)) ins.act) (haxL.trans huBetaL.symm)
      have he2 := symLen_baTupleEq_le (xs := a1Col.f)
        (ys := varTermTuple .h (idx + 1) (P.r + 1)) (by simp [hafL])
      rw [haxL] at he1; rw [hafL] at he2
      omega
    cases hact : ins.act with
    | write b =>
      rw [gammaRet_write]
      have he := symLen_baTupleEq_le (xs := varTermTuple .h (idx + 1) (P.r + 1))
        (ys := (P.symCode b).map boolTerm) (by simp [P.symCode_len])
      rw [tupleSymLen_map_boolTerm, P.symCode_len, length_varTermTuple] at he
      omega
    | moveR => rw [gammaRet_moveR]; simpa [hact] using hpsi0S
    | moveL => rw [gammaRet_moveL]; simpa [hact] using hpsi0S
  have hwrS : (deltaWr b1Col
      (stepAddrTerms (varTermTuple .u (idx + 1) (n + 1)) ins.act)
      (varTermTuple .h (idx + 1) (P.r + 1))).symLen ≤ 102 * QD + 10 * SD := by
    simp only [symLen_deltaWr, symLen_psiClause]
    have he1 := symLen_baTupleEq_le (xs := b1Col.x)
      (ys := stepAddrTerms (varTermTuple .u (idx + 1) (n + 1)) ins.act)
      (hbxL.trans huBetaL.symm)
    have he2 := symLen_baTupleEq_le (xs := b1Col.f)
      (ys := varTermTuple .h (idx + 1) (P.r + 1)) (by simp [hbfL])
    rw [hbxL] at he1; rw [hbfL] at he2
    omega
  have hpi1S : (piTimer b1Col (varTermTuple .h (idx + 1) (P.r + 1))
      (natToTermTuple (P.r + 1) ins.dstState)
      (stepAddrTerms (varTermTuple .u (idx + 1) (n + 1)) ins.act)).symLen ≤
      102 * QD + 15 * SD := by
    rw [symLen_piTimer]
    have he1 := symLen_baTupleEq_le (xs := b1Col.d)
      (ys := varTermTuple .h (idx + 1) (P.r + 1)) (by simp [hbdL])
    have he2 := symLen_baTupleEq_le (xs := b1Col.q)
      (ys := natToTermTuple (P.r + 1) ins.dstState) (by simp [hbqL])
    have he3 := symLen_baTupleEq_le (xs := b1Col.z)
      (ys := stepAddrTerms (varTermTuple .u (idx + 1) (n + 1)) ins.act)
      (hbzL.trans huBetaL.symm)
    rw [hbdL] at he1
    rw [tupleSymLen_natToTermTuple, hbqL] at he2
    rw [hbzL] at he3
    omega
  have hpi0S : (piTimer a1Col ((P.symCode ins.readSym).map boolTerm)
      (natToTermTuple (P.r + 1) ins.srcState)
      (varTermTuple .u (idx + 1) (n + 1))).symLen ≤ 15 * SD := by
    rw [symLen_piTimer]
    have he1 := symLen_baTupleEq_le (xs := a1Col.d)
      (ys := (P.symCode ins.readSym).map boolTerm) (by simp [hadL, P.symCode_len])
    have he2 := symLen_baTupleEq_le (xs := a1Col.q)
      (ys := natToTermTuple (P.r + 1) ins.srcState) (by simp [haqL])
    have he3 := symLen_baTupleEq_le (xs := a1Col.z)
      (ys := varTermTuple .u (idx + 1) (n + 1)) (by simp [hazL])
    rw [tupleSymLen_map_boolTerm, P.symCode_len, hadL] at he1
    rw [tupleSymLen_natToTermTuple, haqL] at he2
    rw [hazL] at he3
    omega
  have hcopS : (deltaCop n P.r (idx + 1) a1Col b1Col
      (stepAddrTerms (varTermTuple .u (idx + 1) (n + 1)) ins.act)).symLen ≤
      102 * QD + 35 * SD := by
    rw [symLen_deltaCop]
    simp only [symLen_psiClause]
    have he1 := symLen_baTupleEq_le (xs := varTermTuple .w (idx + 1) (n + 1))
      (ys := stepAddrTerms (varTermTuple .u (idx + 1) (n + 1)) ins.act) (by simp [huBetaL])
    have he2 := symLen_baTupleEq_le (xs := a1Col.x)
      (ys := varTermTuple .w (idx + 1) (n + 1)) (by simp [haxL])
    have he3 := symLen_baTupleEq_le (xs := a1Col.f)
      (ys := varTermTuple .g (idx + 1) (P.r + 1)) (by simp [hafL])
    have he4 := symLen_baTupleEq_le (xs := b1Col.x)
      (ys := varTermTuple .w (idx + 1) (n + 1)) (by simp [hbxL])
    have he5 := symLen_baTupleEq_le (xs := b1Col.f)
      (ys := varTermTuple .g (idx + 1) (P.r + 1)) (by simp [hbfL])
    rw [length_varTermTuple] at he1
    rw [haxL] at he2; rw [hafL] at he3; rw [hbxL] at he4; rw [hbfL] at he5
    omega
  have hTotal : (phiInstr P n (idx + 1) ins a1Col b1Col).symLen ≤ 408 * QD + 95 * SD := by
    rw [symLen_phiInstr]
    omega
  exact hTotal.trans hToR2

/-- Explicit non-asymptotic upper bound on `(omegaSentence P X).symLen` for all `P` and `X ≠ []`,
used to establish both Lemma 7 and the repaired forms of Corollary 4. -/
theorem symLen_omegaSentence_explicit_upper {A : Type*} [DecidableEq A] (P : SingleTapeTM A)
    {X : List A} (hX : X ≠ []) :
    let n := X.length
    let len := 2 * n + 3 * P.r + 5
    let D_var := decDigitsLen (max len P.fullInstrs.length) + 2
    (omegaSentence P X).symLen ≤
      4000 * progSymLen P.instrs * (n + P.r + 1) ^ 2 * D_var := by
  dsimp only
  let n := X.length
  have hnPos : 1 ≤ n := List.length_pos_of_ne_nil hX
  let len := 2 * n + 3 * P.r + 5
  let N := P.fullInstrs.length
  rw [symLen_omegaSentence_of_ne_nil P hX]
  set D_var := decDigitsLen (max len N) + 2
  have hDge3 : 3 ≤ D_var := by have := one_le_decDigitsLen (max len N); omega
  have hNleP : N ≤ progSymLen P.instrs := fullInstrs_length_le_progSymLen P
  have hfull : P.instrs.length ≤ N := P.length_instrs_le_fullInstrs
  have hPge1 : 1 ≤ progSymLen P.instrs :=
    (List.length_pos_of_ne_nil P.instrs_nonempty).trans_le (hfull.trans hNleP)
  have hdecLen : 2 + decDigitsLen len ≤ D_var := by
    have := decDigitsLen_mono (le_max_left len N); omega
  have hdecN : 2 + decDigitsLen (n + 1) ≤ D_var := by
    have := decDigitsLen_mono (show n + 1 ≤ len by dsimp only [len]; omega); omega
  have hdecR : 2 + decDigitsLen (P.r + 1) ≤ D_var := by
    have := decDigitsLen_mono (show P.r + 1 ≤ len by dsimp only [len]; omega); omega
  have hdecFull : 2 + decDigitsLen N ≤ D_var := by
    have := decDigitsLen_mono (le_max_right len N); omega
  clear_value D_var
  have hdecT : decDigitsLen (expStep n) ≤ n + 1 := decDigitsLen_two_pow_le n
  generalize expStep n = T at hdecT ⊢
  -- Bound on `y0Vars` and `yTVars`
  have hy0Tuple : tupleSymLen ((basicVarList n P.r 0).map .var) ≤ len * (D_var + 1) := by
    rw [tupleSymLen_basicVarList]
    have hx := tupleSymLen_varTermTuple_upper .x 0 (n + 1)
    have hq := tupleSymLen_varTermTuple_upper .q 0 (P.r + 1)
    have hz := tupleSymLen_varTermTuple_upper .z 0 (n + 1)
    have hd := tupleSymLen_varTermTuple_upper .d 0 (P.r + 1)
    have hf := tupleSymLen_varTermTuple_upper .f 0 (P.r + 1)
    rw [decDigitsLen_zero] at hx hq hz hd hf
    have hlenEq : 2 * (n + 1) + 3 * (P.r + 1) = len := by dsimp only [len]; omega
    nlinarith only [hx, hq, hz, hd, hf, hdecN, hdecR, hlenEq]
  have hyTTuple : tupleSymLen ((basicVarList n P.r T).map .var) ≤ len * (n + D_var + 2) := by
    rw [tupleSymLen_basicVarList]
    have hx := tupleSymLen_varTermTuple_upper .x T (n + 1)
    have hq := tupleSymLen_varTermTuple_upper .q T (P.r + 1)
    have hz := tupleSymLen_varTermTuple_upper .z T (n + 1)
    have hd := tupleSymLen_varTermTuple_upper .d T (P.r + 1)
    have hf := tupleSymLen_varTermTuple_upper .f T (P.r + 1)
    have hlenEq : 2 * (n + 1) + 3 * (P.r + 1) = len := by dsimp only [len]; omega
    nlinarith only [hx, hq, hz, hd, hf, hdecT, hdecN, hdecR, hlenEq]
  -- Bound on `chiInit P X y0` via `lemma_6_ii`
  have hchi0 : (chiInit P X (basicColorVars n P.r 0)).symLen ≤
      200 * (n + 1) * (n + P.r + 2) * D_var := by
    have h6 := (lemma_6_ii P X).1
    have href : (psiClause (basicColorVars n P.r 0) (varTermTuple .u 0 (n + 1))
        ((P.symCode P.alph.blank).map boolTerm)).symLen ≤ 5 * (n + P.r + 2) * D_var := by
      simp only [symLen_psiClause, basicColorVars_x, basicColorVars_f]
      have he1 := symLen_baTupleEq_le (xs := varTermTuple .x 0 (n + 1))
        (ys := varTermTuple .u 0 (n + 1)) (by simp)
      have he2 := symLen_baTupleEq_le (xs := varTermTuple .f 0 (P.r + 1))
        (ys := (P.symCode P.alph.blank).map boolTerm) (by simp [P.symCode_len])
      rw [length_varTermTuple] at he1
      rw [tupleSymLen_map_boolTerm, P.symCode_len, length_varTermTuple] at he2
      have hx := tupleSymLen_varTermTuple_upper .x 0 (n + 1)
      have hu := tupleSymLen_varTermTuple_upper .u 0 (n + 1)
      have hf := tupleSymLen_varTermTuple_upper .f 0 (P.r + 1)
      rw [decDigitsLen_zero] at hx hu hf
      nlinarith only [he1, he2, hx, hu, hf, hdecN, hdecR, hDge3]
    calc
      (chiInit P X (basicColorVars n P.r 0)).symLen
          ≤ 40 * (n + 1) * _ := h6
      _ ≤ 40 * (n + 1) * (5 * (n + P.r + 2) * D_var) := Nat.mul_le_mul_left _ href
      _ = 200 * (n + 1) * (n + P.r + 2) * D_var := by ring
  -- Bound on `chiAccept P.r yT`
  have hacc : (chiAccept P.r (basicColorVars n P.r T)).symLen ≤
      (P.r + 1) * (n + D_var + 9) := by
    rw [symLen_chiAccept, basicColorVars_q]
    have he := symLen_baTupleEq_le (xs := varTermTuple .q T (P.r + 1))
      (ys := natToTermTuple (P.r + 1) 1) (by simp)
    rw [tupleSymLen_natToTermTuple, length_varTermTuple] at he
    have hq := tupleSymLen_varTermTuple_upper .q T (P.r + 1)
    nlinarith only [he, hq, hdecT, hdecR]
  -- Bound on `wrapSpringQuantifiers len n body` overhead
  have hwrap (m : ℕ) (hm : m ≤ n) (body : BAFormula) :
      (wrapSpringQuantifiers len m body).symLen ≤
        body.symLen + 3 * m * len * (2 * D_var + 3) := by
    induction m with
    | zero => simp
    | succ m ihm =>
      have ihm' := ihm (Nat.le_of_succ_le hm)
      have hdm : 2 + decDigitsLen (m + 1) ≤ D_var :=
        (Nat.add_le_add_left (decDigitsLen_mono (by omega)) 2).trans hdecN
      have hv := tupleSymLen_varTermTuple_le_two_mul .v hdm hdecLen
      have ha := tupleSymLen_varTermTuple_le_two_mul .a hdm hdecLen
      have hb := tupleSymLen_varTermTuple_le_two_mul .b hdm hdecLen
      simp only [wrapSpringQuantifiers_succ, symLen_baExs, symLen_baAlls, map_var_varTuple,
        length_varTuple]
      rw [show 3 * (m + 1) * len * (2 * D_var + 3) =
        3 * m * len * (2 * D_var + 3) + 6 * (len * D_var) + 9 * len by ring]
      omega
  -- Bound on `thetas`
  have hthetaEach (i : ℕ) (hi : i < n) :
      (thetaSpring len n (basicColorVars n P.r 0) (basicColorVars n P.r T) (i + 1)).symLen ≤
        if i + 1 = n then 8 * len * (n + 2 * D_var + 6)
        else 8 * len * (2 * D_var + 6) := by
    have hds : 2 + decDigitsLen (i + 1) ≤ D_var :=
      (Nat.add_le_add_left (decDigitsLen_mono (by omega)) 2).trans hdecN
    have hv := tupleSymLen_varTermTuple_le_two_mul .v hds hdecLen
    have ha := tupleSymLen_varTermTuple_le_two_mul .a hds hdecLen
    have hb := tupleSymLen_varTermTuple_le_two_mul .b hds hdecLen
    split_ifs with heq
    · rw [symLen_thetaSpring_of_eq heq, ← map_var_basicVarList, ← map_var_basicVarList]
      have hy0MapL : ((basicVarList n P.r 0).map BATerm.var).length = len := by
        rw [List.length_map, length_basicVarList]
      have hyTMapL : ((basicVarList n P.r T).map BATerm.var).length = len := by
        rw [List.length_map, length_basicVarList]
      have he1 := symLen_baTupleEq_le (xs := (basicVarList n P.r 0).map .var)
        (ys := varTermTuple .a (i + 1) len)
        (hy0MapL.trans (length_varTermTuple .a (i + 1) len).symm)
      have he2 := symLen_baTupleEq_le (xs := varTermTuple .v (i + 1) len)
        (ys := varTermTuple .b (i + 1) len) (by simp)
      have he3 := symLen_baTupleEq_le (xs := varTermTuple .v (i + 1) len)
        (ys := varTermTuple .a (i + 1) len) (by simp)
      have he4 := symLen_baTupleEq_le (xs := varTermTuple .b (i + 1) len)
        (ys := (basicVarList n P.r T).map .var)
        ((length_varTermTuple .b (i + 1) len).trans hyTMapL.symm)
      rw [hy0MapL] at he1
      rw [length_varTermTuple] at he2 he3 he4
      have hy0' : tupleSymLen ((basicVarList n P.r 0).map .var) ≤ len * D_var + len :=
        hy0Tuple.trans_eq (by ring)
      have hyT' : tupleSymLen ((basicVarList n P.r T).map .var) ≤
        len * n + (len * D_var) + 2 * len :=
        hyTTuple.trans_eq (by ring)
      rw [show 8 * len * (n + 2 * D_var + 6) = 8 * (len * n) + 16 * (len * D_var) + 48 * len by
        ring]
      omega
    · rw [symLen_thetaSpring_of_ne heq]
      have hds1 : 2 + decDigitsLen (i + 1 + 1) ≤ D_var :=
        (Nat.add_le_add_left (decDigitsLen_mono (by omega)) 2).trans hdecN
      have ha1 := tupleSymLen_varTermTuple_le_two_mul .a hds1 hdecLen
      have hb1 := tupleSymLen_varTermTuple_le_two_mul .b hds1 hdecLen
      have he1 := symLen_baTupleEq_le (xs := varTermTuple .a (i + 1 + 1) len)
        (ys := varTermTuple .a (i + 1) len) (by simp)
      have he2 := symLen_baTupleEq_le (xs := varTermTuple .v (i + 1) len)
        (ys := varTermTuple .b (i + 1) len) (by simp)
      have he3 := symLen_baTupleEq_le (xs := varTermTuple .v (i + 1) len)
        (ys := varTermTuple .a (i + 1) len) (by simp)
      have he4 := symLen_baTupleEq_le (xs := varTermTuple .b (i + 1) len)
        (ys := varTermTuple .b (i + 1 + 1) len) (by simp)
      rw [length_varTermTuple] at he1 he2 he3 he4
      rw [show 8 * len * (2 * D_var + 6) = 16 * (len * D_var) + 48 * len by ring]
      omega
  have hthetasConj :
      (baBigConj ((List.range n).map fun i ↦
        thetaSpring len n (basicColorVars n P.r 0) (basicColorVars n P.r T) (i + 1))).symLen ≤
        40 * (n * len) * D_var + 10 * len * n := by
    have hconj := symLen_baBigConj_le ((List.range n).map fun i ↦
      thetaSpring len n (basicColorVars n P.r 0) (basicColorVars n P.r T) (i + 1))
    have hsumLe : ∀ m : ℕ, m ≤ n →
        (((List.range m).map fun i ↦
          thetaSpring len n (basicColorVars n P.r 0) (basicColorVars n P.r T) (i + 1)).map
            BAFormula.symLen).sum ≤
          m * (8 * len * (2 * D_var + 6)) + (if m = n then 8 * len * n else 0) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ihm =>
        have ihm' := ihm (Nat.le_of_succ_le hm)
        have hmne : m ≠ n := by omega
        simp only [hmne, ↓reduceIte, Nat.add_zero] at ihm'
        have hth := hthetaEach m hm
        rw [List.range_succ, List.map_append, List.map_append, List.sum_append]
        simp only [List.map_singleton, List.sum_singleton]
        rw [show (m + 1) * (8 * len * (2 * D_var + 6)) =
          m * (8 * len * (2 * D_var + 6)) + 8 * len * (2 * D_var + 6) by ring]
        split_ifs at hth ⊢ with heq
        · rw [show 8 * len * (n + 2 * D_var + 6) =
            8 * len * (2 * D_var + 6) + 8 * len * n by ring] at hth
          omega
        · omega
    have hsumN := hsumLe n le_rfl
    simp only [↓reduceIte] at hsumN
    simp only [List.length_map, List.length_range] at hconj
    have hlen1 : 1 ≤ len := by dsimp only [len]; omega
    have hnLeNL : n ≤ n * len := Nat.le_mul_of_pos_right n hlen1
    have h1NL : 1 ≤ n * len := hnPos.trans hnLeNL
    have hNL_D : 3 * (n * len) ≤ (n * len) * D_var := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left (n * len) hDge3
    rw [show n * (8 * len * (2 * D_var + 6)) = 16 * ((n * len) * D_var) + 48 * (n * len) by ring,
      show 8 * len * n = 8 * (n * len) by ring] at hsumN
    rw [show 40 * (n * len) * D_var + 10 * len * n =
      40 * ((n * len) * D_var) + 10 * (n * len) by ring]
    omega
  -- Bound on `phiZero P n a1Col b1Col`
  let a1Col := colorVarsOfFlat n P.r (varTermTuple .a 1 len)
  let b1Col := colorVarsOfFlat n P.r (varTermTuple .b 1 len)
  have hFlatCol (kd : BAVarKind) :
      let col := colorVarsOfFlat n P.r (varTermTuple kd 1 len)
      col.x.length = n + 1 ∧ col.q.length = P.r + 1 ∧ col.z.length = n + 1 ∧
        col.d.length = P.r + 1 ∧ col.f.length = P.r + 1 ∧
        tupleSymLen col.x ≤ (n + 1) * (D_var + 1) ∧
        tupleSymLen col.q ≤ (P.r + 1) * (D_var + 1) ∧
        tupleSymLen col.z ≤ (n + 1) * (D_var + 1) ∧
        tupleSymLen col.d ≤ (P.r + 1) * (D_var + 1) ∧
        tupleSymLen col.f ≤ (P.r + 1) * (D_var + 1) := by
    dsimp only
    have hfullLen : (varTermTuple kd 1 len).length = len := length_varTermTuple kd 1 len
    have hEach : ∀ t ∈ varTermTuple kd 1 len, t.symLen ≤ D_var + 1 := by
      intro t ht
      rw [mem_varTermTuple_iff] at ht
      obtain ⟨j, hjr, rfl⟩ := ht
      have hdj : 2 + decDigitsLen j ≤ D_var :=
        (Nat.add_le_add_left (decDigitsLen_mono (by omega)) 2).trans hdecLen
      simp only [BATerm.symLen_var, BAVar.symLen_mk, decDigitsLen_one]
      omega
    have hSub {l : List BATerm} (hsub : ∀ t ∈ l, t ∈ varTermTuple kd 1 len) :
        tupleSymLen l ≤ l.length * (D_var + 1) := by
      have hsum := List.sum_le_length_nsmul (l.map BATerm.symLen) (D_var + 1) (by
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨t, ht, rfl⟩ := hx
        exact hEach t (hsub t ht))
      simp only [smul_eq_mul, List.length_map] at hsum
      exact hsum
    have hlenDef : len = 2 * n + 3 * P.r + 5 := rfl
    let col := colorVarsOfFlat n P.r (varTermTuple kd 1 len)
    have hxL : col.x.length = n + 1 := by
      dsimp only [col]; rw [colorVarsOfFlat_x, List.length_take, hfullLen]; omega
    have hqL : col.q.length = P.r + 1 := by
      dsimp only [col]; rw [colorVarsOfFlat_q, List.length_take, List.length_drop, hfullLen]; omega
    have hzL : col.z.length = n + 1 := by
      dsimp only [col]; rw [colorVarsOfFlat_z, List.length_take, List.length_drop, hfullLen]; omega
    have hdL : col.d.length = P.r + 1 := by
      dsimp only [col]; rw [colorVarsOfFlat_d, List.length_take, List.length_drop, hfullLen]; omega
    have hfL : col.f.length = P.r + 1 := by
      dsimp only [col]; rw [colorVarsOfFlat_f, List.length_take, List.length_drop, hfullLen]; omega
    refine ⟨hxL, hqL, hzL, hdL, hfL, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hSub (l := col.x) fun _ ht ↦
        mem_of_mem_toList_colorVarsOfFlat (ColorVars.mem_toList_of_mem_x ht)).trans_eq
        (congrArg (· * (D_var + 1)) hxL)
    · exact (hSub (l := col.q) fun _ ht ↦
        mem_of_mem_toList_colorVarsOfFlat (ColorVars.mem_toList_of_mem_q ht)).trans_eq
        (congrArg (· * (D_var + 1)) hqL)
    · exact (hSub (l := col.z) fun _ ht ↦
        mem_of_mem_toList_colorVarsOfFlat (ColorVars.mem_toList_of_mem_z ht)).trans_eq
        (congrArg (· * (D_var + 1)) hzL)
    · exact (hSub (l := col.d) fun _ ht ↦
        mem_of_mem_toList_colorVarsOfFlat (ColorVars.mem_toList_of_mem_d ht)).trans_eq
        (congrArg (· * (D_var + 1)) hdL)
    · exact (hSub (l := col.f) fun _ ht ↦
        mem_of_mem_toList_colorVarsOfFlat (ColorVars.mem_toList_of_mem_f ht)).trans_eq
        (congrArg (· * (D_var + 1)) hfL)
  obtain ⟨haxL, haqL, hazL, hadL, hafL, haxS, haqS, hazS, hadS, hafS⟩ := hFlatCol .a
  obtain ⟨hbxL, hbqL, hbzL, hbdL, hbfL, hbxS, hbqS, hbzS, hbdS, hbfS⟩ := hFlatCol .b
  have hphiEach (ins : SingleInstr A) (idx : ℕ) (hidx : idx < N) :
      (phiInstr P n (idx + 1) ins a1Col b1Col).symLen ≤
        600 * (n + P.r + 1) ^ 2 * D_var :=
    symLen_phiInstr_flat_le P hnPos hDge3 hdecN hdecR
      haxL haqL hazL hadL hafL haxS haqS hazS hadS hafS
      hbxL hbqL hbzL hbdL hbfL hbxS hbqS hbzS hbdS hbfS
      ((Nat.add_le_add_left (decDigitsLen_mono (by omega)) 2).trans hdecFull) ins
  have hphiZeroS : (phiZero P n a1Col b1Col).symLen ≤
      progSymLen P.instrs * (600 * (n + P.r + 1) ^ 2 * D_var + 6) := by
    rw [symLen_phiZero]
    let fs := P.fullInstrs.zipIdx.map fun ⟨ins, idx⟩ ↦ phiInstr P n (idx + 1) ins a1Col b1Col
    have hconj := symLen_baBigConj_le fs
    have hsum : (fs.map BAFormula.symLen).sum ≤
        N * (600 * (n + P.r + 1) ^ 2 * D_var) := by
      have hcard := List.sum_le_length_nsmul (fs.map BAFormula.symLen)
        (600 * (n + P.r + 1) ^ 2 * D_var) (by
          intro x hx
          rw [List.mem_map] at hx
          obtain ⟨φ, hφ, rfl⟩ := hx
          rw [List.mem_map] at hφ
          obtain ⟨⟨ins, idx⟩, hmem, rfl⟩ := hφ
          have hlt : idx < N := by
            rw [List.mem_iff_getElem] at hmem
            obtain ⟨m, hm, hget⟩ := hmem
            simp only [List.getElem_zipIdx, Prod.mk.injEq] at hget
            simp only [List.length_zipIdx] at hm
            dsimp only [N]
            omega
          exact hphiEach ins idx hlt)
      simp only [smul_eq_mul, List.length_map] at hcard
      simpa only [fs, List.length_map, List.length_zipIdx] using hcard
    have hfsL : fs.length = N := by simp [fs, N]
    change (baBigConj fs).symLen ≤ _
    rw [hfsL] at hconj
    set B_phi := 600 * (n + P.r + 1) ^ 2 * D_var
    have h1 : (baBigConj fs).symLen ≤ N * B_phi + 3 * N + 3 := by omega
    clear_value B_phi
    have h2 : N * B_phi + 3 * N + 3 ≤ progSymLen P.instrs * (B_phi + 6) := by
      calc
        N * B_phi + 3 * N + 3 = N * (B_phi + 3) + 3 * 1 := by ring
        _ ≤ progSymLen P.instrs * (B_phi + 3) + 3 * progSymLen P.instrs :=
              Nat.add_le_add (Nat.mul_le_mul_right _ hNleP) (Nat.mul_le_mul_left 3 hPge1)
        _ = progSymLen P.instrs * (B_phi + 6) := by ring
    exact h1.trans h2
  -- Assemble `omegaSentence P X` (`n ≠ 0`)
  have hwrapN := hwrap n le_rfl
    (.imp (baBigConj ((List.range n).map fun i ↦
        thetaSpring len n (basicColorVars n P.r 0) (basicColorVars n P.r T) (i + 1)))
      (phiZero P n a1Col b1Col))
  rw [BAFormula.symLen_imp] at hwrapN
  have hwrapEq :
      (wrapSpringQuantifiers (2 * n + 3 * P.r + 5) n
        (.imp (baBigConj ((List.range n).map fun i ↦
            thetaSpring (2 * n + 3 * P.r + 5) n (basicColorVars n P.r 0)
              (basicColorVars n P.r T) (i + 1)))
          (phiZero P n (colorVarsOfFlat n P.r (varTermTuple .a 1 (2 * n + 3 * P.r + 5)))
            (colorVarsOfFlat n P.r (varTermTuple .b 1 (2 * n + 3 * P.r + 5)))))).symLen =
      (wrapSpringQuantifiers len n
        (.imp (baBigConj ((List.range n).map fun i ↦
            thetaSpring len n (basicColorVars n P.r 0) (basicColorVars n P.r T) (i + 1)))
          (phiZero P n a1Col b1Col))).symLen := rfl
  rw [hwrapEq]
  change (chiInit P X (basicColorVars n P.r 0)).symLen +
      (wrapSpringQuantifiers len n
        (.imp (baBigConj ((List.range n).map fun i ↦
            thetaSpring len n (basicColorVars n P.r 0) (basicColorVars n P.r T) (i + 1)))
          (phiZero P n a1Col b1Col))).symLen +
      3 + (chiAccept P.r (basicColorVars n P.r T)).symLen + 3 +
      tupleSymLen ((basicVarList n P.r T).map .var) + 3 * len +
      tupleSymLen ((basicVarList n P.r 0).map .var) + 3 * len ≤ _
  set R2 := (n + P.r + 1) ^ 2
  have hlenR : len ≤ 5 * (n + P.r + 1) := by dsimp only [len]; omega
  have hnlenR2 : n * len ≤ 5 * R2 := by dsimp only [R2]; nlinarith only [hlenR]
  have hlenR2 : len ≤ 5 * R2 := by dsimp only [R2]; nlinarith only [hlenR, hnPos]
  have hprod8 : (n + 1) * (n + P.r + 2) ≤ 8 * R2 := by
    dsimp only [R2]; nlinarith only [hnPos]
  have hPr_n : (P.r + 1) * (n + 9) ≤ 9 * R2 := by
    dsimp only [R2]; nlinarith only [hnPos]
  have hPr_1 : P.r + 1 ≤ R2 := by
    dsimp only [R2]; nlinarith only [hnPos]
  have hR2ge1 : 1 ≤ R2 := Nat.one_le_pow 2 (n + P.r + 1) (by omega)
  clear_value R2
  have hchiR2 : (chiInit P X (basicColorVars n P.r 0)).symLen ≤ 1600 * (R2 * D_var) := by
    calc
      (chiInit P X (basicColorVars n P.r 0)).symLen
          ≤ 200 * ((n + 1) * (n + P.r + 2)) * D_var := by
            simpa only [Nat.mul_assoc] using hchi0
      _ ≤ 200 * (8 * R2) * D_var :=
            Nat.mul_le_mul_right D_var (Nat.mul_le_mul_left 200 hprod8)
      _ = 1600 * (R2 * D_var) := by ring
  have haccR2 : (chiAccept P.r (basicColorVars n P.r T)).symLen ≤ 10 * (R2 * D_var) := by
    have : (P.r + 1) * (n + D_var + 9) ≤ 10 * (R2 * D_var) := by
      nlinarith only [hPr_n, hPr_1, hDge3]
    exact hacc.trans this
  have hy0R2 : tupleSymLen ((basicVarList n P.r 0).map .var) ≤ 10 * (R2 * D_var) := by
    have : len * (D_var + 1) ≤ 10 * (R2 * D_var) := by nlinarith only [hlenR2, hDge3]
    exact hy0Tuple.trans this
  have hyTR2 : tupleSymLen ((basicVarList n P.r T).map .var) ≤ 20 * (R2 * D_var) := by
    have : len * (n + D_var + 2) ≤ 20 * (R2 * D_var) := by
      nlinarith only [hnlenR2, hlenR2, hDge3]
    exact hyTTuple.trans this
  have hwrapTermR2 : 3 * n * len * (2 * D_var + 3) ≤ 45 * (R2 * D_var) := by
    rw [show 3 * n * len * (2 * D_var + 3) = 3 * (n * len) * (2 * D_var + 3) by ring]
    nlinarith only [hnlenR2, hDge3]
  have hthetaR2 :
      (baBigConj ((List.range n).map fun i ↦
        thetaSpring len n (basicColorVars n P.r 0) (basicColorVars n P.r T) (i + 1))).symLen ≤
        250 * (R2 * D_var) := by
    rw [show 10 * len * n = 10 * (n * len) by ring] at hthetasConj
    nlinarith only [hthetasConj, hnlenR2, hDge3]
  have hlenRD : len ≤ 5 * (R2 * D_var) := by nlinarith only [hlenR2, hDge3]
  have hRD1 : 1 ≤ R2 * D_var := by nlinarith only [hR2ge1, hDge3]
  let P_len := progSymLen P.instrs
  change _ ≤ 4000 * P_len * R2 * D_var
  rw [show 600 * R2 * D_var = 600 * (R2 * D_var) by ring] at hphiZeroS
  rw [show 4000 * P_len * R2 * D_var = 4000 * (P_len * (R2 * D_var)) by ring]
  set RD := R2 * D_var
  clear_value RD
  have hphiZeroR2 : (phiZero P n a1Col b1Col).symLen ≤ 606 * (P_len * RD) := by
    have h6 : P_len * (600 * RD + 6) ≤ 606 * (P_len * RD) := by
      calc
        P_len * (600 * RD + 6) = 600 * (P_len * RD) + P_len * 6 := by ring
        _ ≤ 600 * (P_len * RD) + P_len * (6 * RD) :=
              Nat.add_le_add_left (Nat.mul_le_mul_left P_len (by omega)) _
        _ = 606 * (P_len * RD) := by ring
    exact hphiZeroS.trans h6
  have hP_RD : RD ≤ P_len * RD := Nat.le_mul_of_pos_left RD hPge1
  omega

/-- **Lemma 7 (, `main.tex:1368-1372`)**: there exists an absolute constant `D > 0`
(independent of `P`, `n`, and `ε`) such that for every `P : SingleTapeTM A` and every `ε > 0`,
`|X| ≤ |Ω(X, P)| ≤ D · |P| · |X|^{2 + ε}` holds for all sufficiently long inputs `X`. -/
theorem lemma_7 :
    ∃ D : ℝ, 0 < D ∧
      ∀ {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (ε : ℝ), 0 < ε →
        ∃ N₀ : ℕ, ∀ X : List A, N₀ ≤ X.length →
          (X.length : ℝ) ≤ ((omegaSentence P X).symLen : ℝ) ∧
            ((omegaSentence P X).symLen : ℝ) ≤
              D * (progSymLen P.instrs : ℝ) * (X.length : ℝ) ^ (2 + ε) := by
  refine ⟨36000, by norm_num, fun {A} _ P ε hε ↦ ?_⟩
  obtain ⟨N_eps, h16, hEps⟩ := decDigitsLen_sq_eventually_le_rpow hε
  refine ⟨max N_eps (max (P.r + 1) P.fullInstrs.length), fun X hXlen ↦ ?_⟩
  let n := X.length
  have hnEps : N_eps ≤ n := (le_max_left _ _).trans hXlen
  have hn16 : 16 ≤ n := h16.trans hnEps
  have hXne : X ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hrLe : P.r + 1 ≤ n :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hXlen
  have hNle : P.fullInstrs.length ≤ n :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hXlen
  have hLow : n ≤ (omegaSentence P X).symLen := by
    have := le_symLen_omegaSentence_y0 P X
    dsimp only [n]; omega
  -- Upper bound via `symLen_omegaSentence_explicit_upper`
  have hExp := symLen_omegaSentence_explicit_upper P hXne
  have hmaxLe : max (2 * n + 3 * P.r + 5) P.fullInstrs.length ≤ 6 * n + 5 := by omega
  have hDle : decDigitsLen (max (2 * n + 3 * P.r + 5) P.fullInstrs.length) + 2 ≤
      decDigitsLen (6 * n + 5) + 2 := Nat.add_le_add_right (decDigitsLen_mono hmaxLe) 2
  have hnrSq : (n + P.r + 1) ^ 2 ≤ 9 * n ^ 2 := by nlinarith
  have hNatBound : (omegaSentence P X).symLen ≤
      36000 * progSymLen P.instrs * n ^ 2 * (decDigitsLen (6 * n + 5) + 2) := by
    calc
      (omegaSentence P X).symLen
          ≤ 4000 * progSymLen P.instrs * (n + P.r + 1) ^ 2 *
              (decDigitsLen (max (2 * n + 3 * P.r + 5) P.fullInstrs.length) + 2) := hExp
      _ ≤ 4000 * progSymLen P.instrs * (9 * n ^ 2) * (decDigitsLen (6 * n + 5) + 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hnrSq) hDle
      _ = 36000 * progSymLen P.instrs * n ^ 2 * (decDigitsLen (6 * n + 5) + 2) := by ring
  have hDecRpow : ((decDigitsLen (6 * n + 5) + 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ ε := by
    have hsq := hEps n hnEps
    have h1 : (1 : ℝ) ≤ ((decDigitsLen (6 * n + 5) + 2 : ℕ) : ℝ) := by
      have := one_le_decDigitsLen (6 * n + 5)
      exact_mod_cast (by omega : 1 ≤ decDigitsLen (6 * n + 5) + 2)
    have hlin : ((decDigitsLen (6 * n + 5) + 2 : ℕ) : ℝ) ≤
        ((decDigitsLen (6 * n + 5) + 2 : ℕ) : ℝ) ^ 2 := by nlinarith
    exact hlin.trans hsq
  have hrpowAdd : (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ ε = (n : ℝ) ^ (2 + ε) :=
    (Real.rpow_add (by exact_mod_cast (by omega : 0 < n)) 2 ε).symm
  refine ⟨by exact_mod_cast hLow, ?_⟩
  calc
    ((omegaSentence P X).symLen : ℝ)
        ≤ 36000 * (progSymLen P.instrs : ℝ) * (n : ℝ) ^ 2 *
            ((decDigitsLen (6 * n + 5) + 2 : ℕ) : ℝ) := by exact_mod_cast hNatBound
    _ ≤ 36000 * (progSymLen P.instrs : ℝ) * (n : ℝ) ^ 2 * (n : ℝ) ^ ε := by
      gcongr
    _ = 36000 * (progSymLen P.instrs : ℝ) * ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ ε) := by
      rw [Real.rpow_two]; ring
    _ = 36000 * (progSymLen P.instrs : ℝ) * (n : ℝ) ^ (2 + ε) := by rw [hrpowAdd]

/-- **Corollary 4 (per-program form, , `main.tex:1424-1433`)**: for every fixed
program `P` and `ε > 0`, there exists `D_{P, ε} > 0` such that
`|Ω(X, P)| ≤ D_{P, ε} · |P| · |X|^{2 + ε}` holds for all non-empty inputs `X ≠ []`. -/
theorem corollary_4_per_program {A : Type*} [DecidableEq A] (P : SingleTapeTM A) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ D_P : ℝ, 0 < D_P ∧
      ∀ X : List A, X ≠ [] →
        ((omegaSentence P X).symLen : ℝ) ≤
          D_P * (progSymLen P.instrs : ℝ) * (X.length : ℝ) ^ (2 + ε) := by
  obtain ⟨D, hD, hLem7⟩ := lemma_7
  obtain ⟨N₀, hLarge⟩ := hLem7 P ε hε
  let B_small : ℕ :=
    4000 * (N₀ + P.r + 1) ^ 2 *
      (decDigitsLen (max (2 * N₀ + 3 * P.r + 5) P.fullInstrs.length) + 2)
  refine ⟨max D (B_small + 1 : ℝ), lt_of_lt_of_le hD (le_max_left _ _), fun X hX ↦ ?_⟩
  by_cases hge : N₀ ≤ X.length
  · have h := (hLarge X hge).2
    have hDle : D ≤ max D (B_small + 1 : ℝ) := le_max_left _ _
    have hnonneg : 0 ≤ (progSymLen P.instrs : ℝ) * (X.length : ℝ) ^ (2 + ε) := by positivity
    nlinarith
  · have hlt : X.length ≤ N₀ := by omega
    have hExp := symLen_omegaSentence_explicit_upper P hX
    have h1 : (X.length + P.r + 1) ^ 2 ≤ (N₀ + P.r + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : decDigitsLen (max (2 * X.length + 3 * P.r + 5) P.fullInstrs.length) + 2 ≤
        decDigitsLen (max (2 * N₀ + 3 * P.r + 5) P.fullInstrs.length) + 2 :=
      Nat.add_le_add_right (decDigitsLen_mono (by omega)) 2
    have hNat : (omegaSentence P X).symLen ≤ B_small * progSymLen P.instrs := by
      calc
        (omegaSentence P X).symLen
            ≤ 4000 * progSymLen P.instrs * (X.length + P.r + 1) ^ 2 *
                (decDigitsLen (max (2 * X.length + 3 * P.r + 5) P.fullInstrs.length) + 2) := hExp
        _ ≤ 4000 * progSymLen P.instrs * (N₀ + P.r + 1) ^ 2 *
              (decDigitsLen (max (2 * N₀ + 3 * P.r + 5) P.fullInstrs.length) + 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
        _ = B_small * progSymLen P.instrs := by dsimp only [B_small]; ring
    have hX1 : (1 : ℝ) ≤ (X.length : ℝ) := by
      exact_mod_cast List.length_pos_of_ne_nil hX
    have hXrpow : (1 : ℝ) ≤ (X.length : ℝ) ^ (2 + ε) :=
      Real.one_le_rpow hX1 (by linarith)
    have hBle : (B_small : ℝ) ≤ max D (B_small + 1 : ℝ) := by
      exact (by linarith : (B_small : ℝ) ≤ B_small + 1).trans (le_max_right _ _)
    calc
      ((omegaSentence P X).symLen : ℝ)
          ≤ (B_small : ℝ) * (progSymLen P.instrs : ℝ) * 1 := by
            rw [mul_one]; exact_mod_cast hNat
      _ ≤ max D (B_small + 1 : ℝ) * (progSymLen P.instrs : ℝ) * (X.length : ℝ) ^ (2 + ε) := by
            gcongr

/-- **Corollary 4 (`P`-uniform repaired form)**: across all machines `P` with non-redundant bit
width `P.r ≤ progSymLen P.instrs` (such as `r = ⌈log₂(|A| + U + 1)⌉`) and all `X ≠ []`, there exists
a `P`-independent constant `D_ε > 0` such that `|Ω(X, P)| ≤ D_ε · |P|^{4} · |X|^{2 + ε}`. -/
theorem corollary_4_uniform_repaired {ε : ℝ} (hε : 0 < ε) :
    ∃ D_eps : ℝ, 0 < D_eps ∧
      ∀ {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (X : List A),
        P.r ≤ progSymLen P.instrs → X ≠ [] →
          ((omegaSentence P X).symLen : ℝ) ≤
            D_eps * (progSymLen P.instrs : ℝ) ^ 4 * (X.length : ℝ) ^ (2 + ε) := by
  obtain ⟨N_eps, h16, hEps⟩ := decDigitsLen_sq_eventually_le_rpow hε
  let C_small : ℕ := decDigitsLen (6 * N_eps + 5) + 2
  refine ⟨72000 * (C_small : ℝ), by have := one_le_decDigitsLen (6 * N_eps + 5); positivity,
    fun {A} _ P X hrP hX ↦ ?_⟩
  let n := X.length
  let p := progSymLen P.instrs
  have hn1 : 1 ≤ n := List.length_pos_of_ne_nil hX
  have hNle : P.fullInstrs.length ≤ p := fullInstrs_length_le_progSymLen P
  have hfull : P.instrs.length ≤ P.fullInstrs.length := P.length_instrs_le_fullInstrs
  have hp1 : 1 ≤ p :=
    (List.length_pos_of_ne_nil P.instrs_nonempty).trans_le (hfull.trans hNle)
  have hExp := symLen_omegaSentence_explicit_upper P hX
  have hnrSq : (n + P.r + 1) ^ 2 ≤ 9 * n ^ 2 * p ^ 2 := by
    have : n + P.r + 1 ≤ 3 * n * p := by nlinarith
    nlinarith
  have hmulPow : ∀ (a k : ℕ), 0 < a → decDigitsLen (a * 10 ^ k) = decDigitsLen a + k := by
    intro a k ha
    induction k with
    | zero => simp
    | succ k ih =>
      have hpos : 0 < a * 10 ^ k := by positivity
      have heq : a * 10 ^ (k + 1) = 10 * (a * 10 ^ k) := by rw [Nat.pow_succ]; ring
      rw [heq, decDigitsLen_ten_mul hpos, ih]
      omega
  have hDle : decDigitsLen (max (2 * n + 3 * P.r + 5) P.fullInstrs.length) + 2 ≤
      2 * p * (decDigitsLen (6 * n + 5) + 2) := by
    have hpPow : p ≤ 10 ^ p := by
      induction p with
      | zero => simp
      | succ k ih =>
        have h1 : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by decide)
        rw [Nat.pow_succ]
        omega
    have hmaxLe : max (2 * n + 3 * P.r + 5) P.fullInstrs.length ≤ (6 * n + 5) * 10 ^ p := by
      have : max (2 * n + 3 * P.r + 5) P.fullInstrs.length ≤ (6 * n + 5) * p :=
        max_le (by nlinarith) (by nlinarith)
      exact this.trans (Nat.mul_le_mul_left _ hpPow)
    have hd1 := (decDigitsLen_mono hmaxLe).trans (hmulPow (6 * n + 5) p (by omega)).le
    have hd6 := one_le_decDigitsLen (6 * n + 5)
    nlinarith
  have hNatBound : (omegaSentence P X).symLen ≤
      72000 * p ^ 4 * n ^ 2 * (decDigitsLen (6 * n + 5) + 2) := by
    calc
      (omegaSentence P X).symLen
          ≤ 4000 * p * (n + P.r + 1) ^ 2 *
              (decDigitsLen (max (2 * n + 3 * P.r + 5) P.fullInstrs.length) + 2) := hExp
      _ ≤ 4000 * p * (9 * n ^ 2 * p ^ 2) * (2 * p * (decDigitsLen (6 * n + 5) + 2)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hnrSq) hDle
      _ = 72000 * p ^ 4 * n ^ 2 * (decDigitsLen (6 * n + 5) + 2) := by ring
  have hC1 : (1 : ℝ) ≤ (C_small : ℝ) := by
    have := one_le_decDigitsLen (6 * N_eps + 5)
    dsimp only [C_small]
    exact_mod_cast (by omega : 1 ≤ decDigitsLen (6 * N_eps + 5) + 2)
  have hrpowAdd : (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ ε = (n : ℝ) ^ (2 + ε) :=
    (Real.rpow_add (by exact_mod_cast hn1) 2 ε).symm
  by_cases hge : N_eps ≤ n
  · have hDecRpow : ((decDigitsLen (6 * n + 5) + 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ ε := by
      have hsq := hEps n hge
      have h1 : (1 : ℝ) ≤ ((decDigitsLen (6 * n + 5) + 2 : ℕ) : ℝ) := by
        have := one_le_decDigitsLen (6 * n + 5)
        exact_mod_cast (by omega : 1 ≤ decDigitsLen (6 * n + 5) + 2)
      nlinarith
    calc
      ((omegaSentence P X).symLen : ℝ)
          ≤ 72000 * 1 * (p : ℝ) ^ 4 * (n : ℝ) ^ 2 *
              ((decDigitsLen (6 * n + 5) + 2 : ℕ) : ℝ) := by
            rw [mul_one]; exact_mod_cast hNatBound
      _ ≤ 72000 * (C_small : ℝ) * (p : ℝ) ^ 4 * (n : ℝ) ^ 2 * (n : ℝ) ^ ε := by gcongr
      _ = 72000 * (C_small : ℝ) * (p : ℝ) ^ 4 * ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ ε) := by
            rw [Real.rpow_two]; ring
      _ = 72000 * (C_small : ℝ) * (p : ℝ) ^ 4 * (n : ℝ) ^ (2 + ε) := by rw [hrpowAdd]
  · have hlt : 6 * n + 5 ≤ 6 * N_eps + 5 := by omega
    have hDecLe : ((decDigitsLen (6 * n + 5) + 2 : ℕ) : ℝ) ≤ (C_small : ℝ) := by
      exact_mod_cast Nat.add_le_add_right (decDigitsLen_mono hlt) 2
    have hnR1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hnEps1 : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow hnR1 hε.le
    calc
      ((omegaSentence P X).symLen : ℝ)
          ≤ 72000 * ((decDigitsLen (6 * n + 5) + 2 : ℕ) : ℝ) * (p : ℝ) ^ 4 * (n : ℝ) ^ 2 * 1 := by
            have hcast : ((omegaSentence P X).symLen : ℝ) ≤
                72000 * (p : ℝ) ^ 4 * (n : ℝ) ^ 2 *
                  ((decDigitsLen (6 * n + 5) + 2 : ℕ) : ℝ) := by exact_mod_cast hNatBound
            linarith
      _ ≤ 72000 * (C_small : ℝ) * (p : ℝ) ^ 4 * (n : ℝ) ^ 2 * (n : ℝ) ^ ε := by gcongr
      _ = 72000 * (C_small : ℝ) * (p : ℝ) ^ 4 * ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ ε) := by
            rw [Real.rpow_two]; ring
      _ = 72000 * (C_small : ℝ) * (p : ℝ) ^ 4 * (n : ℝ) ^ (2 + ε) := by rw [hrpowAdd]

private def omegaCeAlphabet : TapeAlphabet (Fin 4) where
  blank := 0
  start := 1
  zeroSym := 2
  oneSym := 3
  blank_ne_start := by decide
  blank_ne_zero := by decide
  blank_ne_one := by decide
  start_ne_zero := by decide
  start_ne_one := by decide
  zero_ne_one := by decide

private def stateJumpMachine (k : ℕ) : SingleTapeTM (Fin 4) :=
  let m := 10 ^ (k + 1)
  let U := 2 ^ m
  { alph := omegaCeAlphabet
    syms := [0, 1, 2, 3]
    mem_syms a := by fin_cases a <;> simp
    nodup_syms := by decide
    instrs :=
      [⟨0, 0, 1, .write 0⟩, ⟨0, 1, U, .write 1⟩, ⟨0, 2, 1, .write 2⟩, ⟨0, 3, 1, .write 3⟩,
       ⟨U, 0, 1, .write 0⟩, ⟨U, 1, 1, .write 1⟩, ⟨U, 2, 1, .write 2⟩, ⟨U, 3, 1, .write 3⟩]
    instrs_nonempty := by simp
    deterministic := by
      have hm10 : 10 ≤ m :=
        (show 10 ^ 1 ≤ 10 ^ (k + 1) from Nat.pow_le_pow_right (by decide) (Nat.succ_pos k))
      have hU0 : 2 ^ 10 ≤ U := Nat.pow_le_pow_right (by decide) hm10
      have hne0 : U ≠ 0 := by omega
      have hne1 : U ≠ 1 := by omega
      have hne2 : U ≠ 2 := by omega
      refine ⟨?_, ?_⟩
      · intro ins hins
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
        rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨by dsimp only; omega, by dsimp only; omega⟩
      · intro i₁ h₁ i₂ h₂ hs hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
        rcases h₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases h₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first
          | rfl
          | exact absurd hs hne0
          | exact absurd hs.symm hne0
          | (exfalso; dsimp only at hr; revert hr; decide)
    start_safe := by
      intro ins hins
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
      rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [omegaCeAlphabet]
    no_hanging q hq h1 h2 a := by
      rcases hq with rfl | ⟨ins, hins, rfl⟩
      · fin_cases a <;> simp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
        rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl h1
        · fin_cases a <;> simp
        · exact absurd rfl h1
        · exact absurd rfl h1
        · exact absurd rfl h1
        · exact absurd rfl h1
        · exact absurd rfl h1
        · exact absurd rfl h1
    r := m + 1
    capacity := by
      have hU2 : 2 ≤ U := by
        have hm1 : 1 ≤ m := Nat.one_le_pow (k + 1) 10 (by decide)
        exact (show 2 ^ 1 ≤ 2 ^ m from Nat.pow_le_pow_right (by decide) hm1)
      have hmax : maxStateIndex
          ([⟨0, 0, 1, .write 0⟩, ⟨0, 1, U, .write 1⟩, ⟨0, 2, 1, .write 2⟩, ⟨0, 3, 1, .write 3⟩,
            ⟨U, 0, 1, .write 0⟩, ⟨U, 1, 1, .write 1⟩, ⟨U, 2, 1, .write 2⟩,
            ⟨U, 3, 1, .write 3⟩] : List (SingleInstr (Fin 4))) = U := by
        simp only [maxStateIndex_cons, maxStateIndex_nil]
        omega
      rw [hmax]
      have hpow : 2 ^ (m + 1 + 1) = 4 * U := by
        dsimp only [U]; rw [Nat.pow_succ, Nat.pow_succ]; ring
      rw [hpow]
      simp only [List.length_cons, List.length_nil]
      omega
    symCode a := natToBits (m + 2) a.val
    symCode_len a := by simp
    symCode_injective a₁ a₂ h := Fin.ext <| by
      have hpow : 4 ≤ 2 ^ (m + 2) :=
        (show 2 ^ 2 ≤ 2 ^ (m + 2) from Nat.pow_le_pow_right (by decide) (Nat.le_add_left 2 m))
      have h1 := bitsToNat_natToBits_of_lt (len := m + 2) (m := a₁.val) (by omega)
      have h2 := bitsToNat_natToBits_of_lt (len := m + 2) (m := a₂.val) (by omega)
      rw [← h1, ← h2]
      exact congrArg bitsToNat h }

/-- **Uniformity counterexample for Corollary 4 (, `main.tex:1424-1426`)**: even on
non-empty inputs (`|X| = 1`) and minimal bit width `r = ⌈log₂(|A| + U + 1)⌉`, there is NO
`P`-independent constant `D_ε` satisfying `|Ω(X, P)| ≤ D_ε · |P| · |X|^{2 + ε}` for all `P` and
`X`, because `|Ω([0], P)| = Ω(r log r)` while `|P| = O(r)` when `U = 2^r` uses decimal state
indices. -/
theorem corollary_4_counterexample (ε : ℝ) :
    ∀ D_eps : ℝ, ∃ (P : SingleTapeTM (Fin 4)) (X : List (Fin 4)),
      X ≠ [] ∧
        D_eps * (progSymLen P.instrs : ℝ) * (X.length : ℝ) ^ (2 + ε) <
          ((omegaSentence P X).symLen : ℝ) := by
  intro D_eps
  let k : ℕ := Nat.ceil (max 0 D_eps) * 100 + 2
  let P := stateJumpMachine k
  let X : List (Fin 4) := [2]
  refine ⟨P, X, by simp [X], ?_⟩
  have hXlen : X.length = 1 := rfl
  have hdecU : decDigitsLen (2 ^ (10 ^ (k + 1))) ≤ 10 ^ (k + 1) + 1 :=
    decDigitsLen_two_pow_le (10 ^ (k + 1))
  have hprogLe : progSymLen P.instrs ≤ 800 * 10 ^ k := by
    have h10k : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by decide)
    have hpow : 10 ^ (k + 1) = 10 * 10 ^ k := by rw [Nat.pow_succ]; ring
    simp only [P, stateJumpMachine, progSymLen_cons, progSymLen_nil, SingleInstr.symLen_mk,
      decDigitsLen_zero, decDigitsLen_one]
    rw [hpow] at hdecU ⊢
    omega
  have hLowerQ : 9 * 10 ^ k * (k + 4) ≤ tupleSymLen (varTermTuple .q 0 (P.r + 1)) := by
    rw [tupleSymLen_varTermTuple_eq_sum]
    let f : ℕ → ℕ := fun j ↦ 2 + decDigitsLen 0 + decDigitsLen j
    have hrSplit : P.r + 1 = 10 ^ k + (9 * 10 ^ k + 2) := by
      change 10 ^ (k + 1) + 1 + 1 = 10 ^ k + (9 * 10 ^ k + 2)
      rw [Nat.pow_succ]
      ring
    have hsliceLe :
        (((List.range (9 * 10 ^ k)).map (10 ^ k + ·)).map f).sum ≤
          ((List.range (P.r + 1)).map f).sum := by
      rw [hrSplit, List.range_add, List.range_add, List.map_append, List.map_append,
        List.map_append, List.sum_append, List.sum_append]
      omega
    have hEachGe : ∀ x ∈ ((List.range (9 * 10 ^ k)).map (10 ^ k + ·)).map f, k + 4 ≤ x := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      rw [List.mem_map] at hj
      obtain ⟨i, _, rfl⟩ := hj
      have hjGe : 10 ^ k ≤ 10 ^ k + i := Nat.le_add_right _ _
      have hltPow : 10 ^ k < 10 ^ (Nat.digits 10 (10 ^ k + i)).length :=
        hjGe.trans_lt (lt_ten_pow_digits10_length _)
      have hkLt : k < (Nat.digits 10 (10 ^ k + i)).length :=
        (Nat.pow_lt_pow_iff_right (by decide)).mp hltPow
      have hdec := decDigitsLen_of_digits_pos (by omega : 1 ≤ (Nat.digits 10 (10 ^ k + i)).length)
      dsimp only [f]
      rw [decDigitsLen_zero, hdec]
      omega
    have hgeSum : 9 * 10 ^ k * (k + 4) ≤
        (((List.range (9 * 10 ^ k)).map (10 ^ k + ·)).map f).sum := by
      have hlenL : (((List.range (9 * 10 ^ k)).map (10 ^ k + ·)).map f).length = 9 * 10 ^ k := by
        simp
      have hbound : ∀ l : List ℕ, (∀ x ∈ l, k + 4 ≤ x) → l.length * (k + 4) ≤ l.sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons a l ih =>
          have ha := hl a (List.mem_cons_self ..)
          have ihl := ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
          simp only [List.length_cons, List.sum_cons]
          nlinarith
      have hb := hbound _ hEachGe
      rwa [hlenL] at hb
    exact hgeSum.trans hsliceLe
  have hOmegaGe : 9 * 10 ^ k * (k + 4) ≤ (omegaSentence P X).symLen := by
    have h1 := le_symLen_omegaSentence_y0 P X
    rw [tupleSymLen_basicVarList] at h1
    omega
  have hDle : D_eps ≤ (Nat.ceil (max 0 D_eps) : ℝ) :=
    (le_max_right 0 D_eps).trans (Nat.le_ceil _)
  have hkDef : (k : ℝ) = (Nat.ceil (max 0 D_eps) : ℝ) * 100 + 2 := by
    dsimp only [k]; push_cast; ring
  have h10pos : (0 : ℝ) < (10 : ℝ) ^ k := by positivity
  have hprogR : (progSymLen P.instrs : ℝ) ≤ 800 * (10 : ℝ) ^ k := by exact_mod_cast hprogLe
  have hOmegaR : 9 * (10 : ℝ) ^ k * ((k : ℝ) + 4) ≤ ((omegaSentence P X).symLen : ℝ) := by
    exact_mod_cast hOmegaGe
  rw [hXlen, Nat.cast_one, Real.one_rpow, mul_one]
  have hNonnegP : 0 ≤ (progSymLen P.instrs : ℝ) := by positivity
  have hMul1 : D_eps * (progSymLen P.instrs : ℝ) ≤
      (Nat.ceil (max 0 D_eps) : ℝ) * (800 * (10 : ℝ) ^ k) := by
    have hceil0 : (0 : ℝ) ≤ (Nat.ceil (max 0 D_eps) : ℝ) := by positivity
    nlinarith
  nlinarith

end Papers.arxiv_1907_04521
