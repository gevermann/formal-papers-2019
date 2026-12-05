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

public import Papers.arxiv_1907_04521.BooleanEval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Refutation of Propositions 3, 4(ii), and 5 (`arXiv:1907.04521`, §§5.3, 6.1, 6.3)

This module constructs the concrete deterministic single-tape Turing machine
`ceMachine : SingleTapeTM (Fin 4)` and non-empty binary input `ceInput = [3, 3]` satisfying all
standing agreements of Sections 3.1 and 4.1 (`nonvacuity_standing_hypotheses`), and proves explicit
`0`-`sorry` disproofs under standard Lean axioms of the three refuted completeness claims:

* **Proposition 3 (, `main.tex:1063-1067`)**: `not_proposition_3`.
* **Proposition 4(ii) (, `main.tex:1139-1143`)**: `not_proposition_4_ii`.
* **Proposition 5 (, `main.tex:1312-1315`) / Theorem 1(ii) (,
  `main.tex:557-560`)**: `not_proposition_5`.
-/

public section

namespace Papers.arxiv_1907_04521

/-- Standard 4-symbol tape alphabet on `Fin 4`: `0 = Λ`, `1 = ⊳`, `2 = '0'`, `3 = '1'`. -/
@[expose]
def ceAlphabet : TapeAlphabet (Fin 4) where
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

/-- Instructions of `ceMachine`: scans cells `1` and `2` and enters accepting state `1` iff both
cells contain `'1'` (`3 : Fin 4`), otherwise enters rejecting state `2`. -/
@[expose]
def ceInstrs : List (SingleInstr (Fin 4)) :=
  [ ⟨0, 1, 3, .moveR⟩,
    ⟨0, 0, 2, .write 0⟩,
    ⟨0, 2, 2, .write 2⟩,
    ⟨0, 3, 2, .write 3⟩,
    ⟨3, 3, 4, .moveR⟩,
    ⟨3, 1, 2, .write 1⟩,
    ⟨3, 0, 2, .write 0⟩,
    ⟨3, 2, 2, .write 2⟩,
    ⟨4, 3, 1, .write 3⟩,
    ⟨4, 1, 2, .write 1⟩,
    ⟨4, 0, 2, .write 0⟩,
    ⟨4, 2, 2, .write 2⟩ ]

/-- Concrete deterministic single-tape Turing machine satisfying all standing agreements of
Sections 3.1 and 4.1 (`SingleTapeTM (Fin 4)`). -/
@[expose]
def ceMachine : SingleTapeTM (Fin 4) where
  alph := ceAlphabet
  syms := [0, 1, 2, 3]
  mem_syms a := by fin_cases a <;> decide
  nodup_syms := by decide
  instrs := ceInstrs
  instrs_nonempty := by simp [ceInstrs]
  deterministic := by
    refine ⟨?_, ?_⟩
    · intro ins hins
      simp only [ceInstrs, List.mem_cons, List.not_mem_nil, or_false] at hins
      rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        decide
    · intro i₁ h₁ i₂ h₂ hs hr
      simp only [ceInstrs, List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
      rcases h₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases h₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | (exfalso; revert hs hr; decide)
  start_safe := by
    intro ins hins
    simp only [ceInstrs, List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [ceAlphabet]
  no_hanging := by
    intro q hq _ _ a
    have hqset : q = 0 ∨ q = 3 ∨ q = 4 := by
      rcases hq with rfl | ⟨ins, hins, rfl⟩
      · exact Or.inl rfl
      · simp only [ceInstrs, List.mem_cons, List.not_mem_nil, or_false] at hins
        rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp_all
    rcases hqset with rfl | rfl | rfl <;> fin_cases a <;> simp [ceInstrs]
  r := 3
  capacity := by decide
  symCode a := natToBits 4 a.val
  symCode_len a := length_natToBits 4 a.val
  symCode_injective a b hab := by
    apply Fin.ext
    have ha := bitsToNat_natToBits_of_lt (len := 4) (m := a.val) (by omega)
    have hb := bitsToNat_natToBits_of_lt (len := 4) (m := b.val) (by omega)
    rw [← ha, ← hb]
    exact congrArg bitsToNat hab

/-- Non-empty input word `X = "11"` (`[3, 3]`) over `{0, 1}` (`{zeroSym, oneSym}`). -/
@[expose]
def ceInput : List (Fin 4) := [3, 3]

/-- **Joint standing-hypothesis non-vacuity witness**: `ceMachine` is a well-formed deterministic
`SingleTapeTM (Fin 4)` and `ceInput = [3, 3]` is a non-empty binary input word (`|X| = 2 ≥ 1`, all
symbols in `{zeroSym, oneSym}`) that `ceMachine` accepts within `T = 2^|X| = 4` steps. -/
theorem nonvacuity_standing_hypotheses :
    ceInput ≠ [] ∧
      (∀ a ∈ ceInput, a = ceMachine.alph.zeroSym ∨ a = ceMachine.alph.oneSym) ∧
      singleAcceptsWithin ceMachine ceInput (expStep ceInput.length) := by
  refine ⟨by decide, by decide, ?_⟩
  rw [singleAcceptsWithin_iff]
  decide

private def ceSpoofVal : ℕ → ColorVal
  | 0 =>
    { x := natToBits 3 1
      q := natToBits 4 0
      z := natToBits 3 0
      d := ceMachine.symCode 1
      f := ceMachine.symCode 3 }
  | 1 =>
    { x := natToBits 3 2
      q := natToBits 4 3
      z := natToBits 3 1
      d := ceMachine.symCode 3
      f := ceMachine.symCode 2 }
  | 2 =>
    { x := natToBits 3 2
      q := natToBits 4 4
      z := natToBits 3 2
      d := ceMachine.symCode 2
      f := ceMachine.symCode 2 }
  | _ =>
    { x := natToBits 3 2
      q := natToBits 4 2
      z := natToBits 3 2
      d := ceMachine.symCode 2
      f := ceMachine.symCode 2 }

private theorem ceSpoofVal_sized (t : ℕ) : (ceSpoofVal t).Sized 2 3 := by
  match t with
  | 0 | 1 | 2 | _ + 3 => exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private def ceFullList : List (SingleInstr (Fin 4)) :=
  [ ⟨1, 0, 1, .write 0⟩, ⟨1, 1, 1, .write 1⟩, ⟨1, 2, 1, .write 2⟩, ⟨1, 3, 1, .write 3⟩,
    ⟨2, 0, 2, .write 0⟩, ⟨2, 1, 2, .write 1⟩, ⟨2, 2, 2, .write 2⟩, ⟨2, 3, 2, .write 3⟩ ] ++
    ceInstrs

private theorem mem_ceFullList_of_mem_fullInstrs {ins : SingleInstr (Fin 4)}
    (h : ins ∈ ceMachine.fullInstrs) : ins ∈ ceFullList := by
  rw [SingleTapeTM.mem_fullInstrs_iff] at h
  rcases h with ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩ | h
  · fin_cases a <;> simp [ceFullList]
  · fin_cases a <;> simp [ceFullList]
  · exact List.mem_append_right _ h

private theorem ceSpoof_step (i : Fin 4) :
    ∀ ins ∈ ceMachine.fullInstrs,
      PhiInstrVal ceMachine ceInput.length ins (ceSpoofVal i.val) (ceSpoofVal (i.val + 1)) := by
  have hfin : ∀ k : Fin 20,
      PhiInstrVal ceMachine ceInput.length
        (ceFullList[k.val]'(by change k.val < 20; exact k.isLt))
        (ceSpoofVal i.val) (ceSpoofVal (i.val + 1)) := by
    intro k
    rw [phiInstrVal_iff]
    intro hprem
    fin_cases i <;> fin_cases k <;>
      first
      | (exfalso; revert hprem; decide)
      | (simp only [ceFullList, ceInstrs, ceMachine, List.cons_append, List.nil_append,
           List.getElem_cons_zero, List.getElem_cons_succ] at hprem ⊢
         refine ⟨?_, ?_⟩
         · intro w hw hwne
           change w.length = 3 at hw
           rcases w with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | _⟩⟩⟩ <;> simp at hw
           refine ⟨(ceSpoofVal _).f, (ceSpoofVal_sized _).2.2.2.2, ?_, fun _ ↦ rfl⟩
           revert hprem hwne
           cases b₀ <;> cases b₁ <;> cases b₂ <;> decide
         · intro h hh
           change h.length = 4 at hh
           rcases h with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, _ | _⟩⟩⟩⟩ <;> simp at hh
           revert hprem
           cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> decide)
  intro ins hins
  have hmem := mem_ceFullList_of_mem_fullInstrs hins
  rw [List.mem_iff_getElem] at hmem
  obtain ⟨idx, hidx, rfl⟩ := hmem
  exact hfin ⟨idx, hidx⟩

private theorem ceSpoof0_psiCfg :
    PsiCfgVal ceMachine ceInput.length (runSingleCfg ceMachine ceInput 0) (ceSpoofVal 0) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro mu hmu
  have hcases : mu = 0 ∨ mu = 1 ∨ mu = 2 ∨ mu = 3 ∨ mu = 4 := by
    change mu ≤ 4 at hmu
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem not_ceSpoof1_psiCfg :
    ¬PsiCfgVal ceMachine ceInput.length (runSingleCfg ceMachine ceInput 1) (ceSpoofVal 1) := by
  intro h
  have h2 := h.2.2.2 2 (by decide) (by decide)
  revert h2
  decide

private theorem not_ceSpoof2_psiCfg :
    ¬PsiCfgVal ceMachine ceInput.length (runSingleCfg ceMachine ceInput 2) (ceSpoofVal 2) := by
  intro h
  have hd := h.1
  revert hd
  decide

/-- **Refutation of Proposition 3 (, `main.tex:1063-1067`)**: there exist a well-formed
deterministic single-tape Turing machine `P : SingleTapeTM (Fin 4)`, a non-empty binary input word
`X` over `{0, 1}`, and a step `t < T = 2^|X|` such that `K(t+1)` arises from `K(t)` in one step of
`P`, yet `Ω^(0)(X, P)(ŷ_t, ŷ_{t+1})` is **not** identically true over `ℬ`. -/
theorem not_proposition_3 :
    ¬(∀ (P : SingleTapeTM (Fin 4)) (X : List (Fin 4)) (t : ℕ),
        X ≠ [] →
        (∀ a ∈ X, a = P.alph.zeroSym ∨ a = P.alph.oneSym) →
        t < expStep X.length →
        (omegaZero P X t).Valid) := by
  intro hall
  have hval := hall ceMachine ceInput 0 (by decide) (by decide) (by decide)
  let env :=
    setBasicColor (setBasicColor (fun _ ↦ false) 0 (ceSpoofVal 0)) 1 (ceSpoofVal 1)
  have hy0 : (basicColorVars 2 3 0).evalVal env = ceSpoofVal 0 := by
    dsimp only [env]
    rw [evalVal_basicColorVars_setBasicColor_ne _ _ (by decide : 1 ≠ 0),
      evalVal_basicColorVars_setBasicColor _ (ceSpoofVal_sized 0)]
  have hy1 : (basicColorVars 2 3 1).evalVal env = ceSpoofVal 1 :=
    evalVal_basicColorVars_setBasicColor _ (ceSpoofVal_sized 1)
  have hpsi0 :
      (psiCfg ceMachine 2 (runSingleCfg ceMachine ceInput 0) (basicColorVars 2 3 0)).Eval env := by
    rw [eval_psiCfg_iff ceMachine 2 _ (basicColorVars_sized 2 3 0), hy0]
    exact ceSpoof0_psiCfg
  have hphi0 :
      (phiZero ceMachine 2 (basicColorVars 2 3 0) (basicColorVars 2 3 1)).Eval env := by
    rw [eval_phiZero_iff ceMachine 2 (basicColorVars_sized 2 3 0) (basicColorVars_sized 2 3 1)
      (basicColorVars_clean 2 3 0) (basicColorVars_clean 2 3 1), hy0, hy1]
    exact ceSpoof_step 0
  have hpsi1 :
      (psiCfg ceMachine 2 (runSingleCfg ceMachine ceInput 1) (basicColorVars 2 3 1)).Eval env :=
    hval env ⟨hpsi0, hphi0⟩
  rw [eval_psiCfg_iff ceMachine 2 _ (basicColorVars_sized 2 3 1), hy1] at hpsi1
  exact not_ceSpoof1_psiCfg hpsi1

/-- **Refutation of Proposition 4(ii) (, `main.tex:1139-1143`)**: even at recursion
levels `s ≥ 1` (specifically `s = 1`, `t = 0`), `K(t + e(s))` arises from `K(t)` in `e(s)` steps of
`ceMachine`, yet `Ω^(s)(X, P)(ŷ_t, ŷ_{t+e(s)})` is **not** identically true over `ℬ`. -/
theorem not_proposition_4_ii :
    ¬(∀ (P : SingleTapeTM (Fin 4)) (X : List (Fin 4)) (s t : ℕ),
        X ≠ [] →
        (∀ a ∈ X, a = P.alph.zeroSym ∨ a = P.alph.oneSym) →
        1 ≤ s →
        t + expStep s ≤ expStep X.length →
        (omegaIter P X s t).Valid) := by
  intro hall
  have hval := hall ceMachine ceInput 1 0 (by decide) (by decide) (by decide) (by decide)
  let env :=
    setBasicColor (setBasicColor (fun _ ↦ false) 0 (ceSpoofVal 0)) 2 (ceSpoofVal 2)
  have hy0 : (basicColorVars 2 3 0).evalVal env = ceSpoofVal 0 := by
    dsimp only [env]
    rw [evalVal_basicColorVars_setBasicColor_ne _ _ (by decide : 2 ≠ 0),
      evalVal_basicColorVars_setBasicColor _ (ceSpoofVal_sized 0)]
  have hy2 : (basicColorVars 2 3 2).evalVal env = ceSpoofVal 2 :=
    evalVal_basicColorVars_setBasicColor _ (ceSpoofVal_sized 2)
  have hpsi0 :
      (psiCfg ceMachine 2 (runSingleCfg ceMachine ceInput 0) (basicColorVars 2 3 0)).Eval env := by
    rw [eval_psiCfg_iff ceMachine 2 _ (basicColorVars_sized 2 3 0), hy0]
    exact ceSpoof0_psiCfg
  have hphi1 :
      (phiIter ceMachine 2 1 (basicColorVars 2 3 0) (basicColorVars 2 3 2)).Eval env := by
    have hr : ceMachine.r = 3 := rfl
    rw [phiIter_succ]
    simp only [hr]
    rw [eval_baExs_iff]
    let len := 2 * 2 + 3 * 3 + 5
    have hv1Len : (ceSpoofVal 1).toList.length = len := length_colorVal_toList (ceSpoofVal_sized 1)
    let envV := setVarTuple env .v 1 (ceSpoofVal 1).toList
    refine ⟨envV, fun v hv ↦ setVarTuple_outside env .v 1 _ (hv1Len ▸ hv), ?_⟩
    rw [eval_baAlls_iff]
    intro envA hAout
    rw [eval_baAlls_iff]
    intro envB hBout
    rw [BAFormula.eval_imp]
    intro hspring
    have heq_basic (k : BAVarKind) (hk : k ≠ .v ∧ k ≠ .a ∧ k ≠ .b) (idx l : ℕ) :
        (varTermTuple k idx l).map (BATerm.eval envB) =
          (varTermTuple k idx l).map (BATerm.eval env) :=
      map_eval_varTermTuple_congr fun j _ ↦ by
        rw [hBout _ (by simp [mem_varTuple_iff, hk.2.2]),
          hAout _ (by simp [mem_varTuple_iff, hk.2.1])]
        simp [envV, hk.1]
    have hy0B : (basicColorVars 2 3 0).evalVal envB = ceSpoofVal 0 := by
      rw [← hy0]
      refine ColorVal.ext ?_ ?_ ?_ ?_ ?_ <;> exact heq_basic _ (by decide) _ _
    have hy2B : (basicColorVars 2 3 2).evalVal envB = ceSpoofVal 2 := by
      rw [← hy2]
      refine ColorVal.ext ?_ ?_ ?_ ?_ ?_ <;> exact heq_basic _ (by decide) _ _
    have hv1B : (varTermTuple .v 1 len).map (BATerm.eval envB) = (ceSpoofVal 1).toList := by
      have h1 : (varTermTuple .v 1 len).map (BATerm.eval envB) =
          (varTermTuple .v 1 len).map (BATerm.eval envA) :=
        map_eval_varTermTuple_congr fun _ _ ↦ hBout _ (by simp [mem_varTuple_iff])
      have h2 : (varTermTuple .v 1 len).map (BATerm.eval envA) =
          (varTermTuple .v 1 len).map (BATerm.eval envV) :=
        map_eval_varTermTuple_congr fun _ _ ↦ hAout _ (by simp [mem_varTuple_iff])
      rw [h1, h2, ← map_var_varTuple]
      simpa [hv1Len] using map_eval_varTuple_setVarTuple env .v 1 (ceSpoofVal 1).toList
    have hphiiff := eval_phiZero_iff ceMachine 2
      (colorVarsOfFlat_sized (ts := varTermTuple .a 1 len) (r := ceMachine.r) (by simp [len, hr]))
      (colorVarsOfFlat_sized (ts := varTermTuple .b 1 len) (r := ceMachine.r) (by simp [len, hr]))
      (colorVarsOfFlat_varTermTuple_a_clean 2 ceMachine.r 1 len)
      (colorVarsOfFlat_varTermTuple_b_clean 2 ceMachine.r 1 len) envB
    rw [hr] at hphiiff
    change (phiZero ceMachine 2 (colorVarsOfFlat 2 3 (varTermTuple .a 1 len))
      (colorVarsOfFlat 2 3 (varTermTuple .b 1 len))).Eval envB
    rw [hphiiff]
    simp only [BAFormula.eval_disj, BAFormula.eval_conj] at hspring
    rcases hspring with ⟨hl1, hl2⟩ | ⟨hr1, hr2⟩
    · rw [eval_baTupleEq (by simp [length_colorVars_toList (basicColorVars_sized 2 3 0)]),
        map_eval_toList_eq_evalVal_toList, hy0B] at hl1
      rw [eval_baTupleEq (by simp), hv1B] at hl2
      have ha1 : (colorVarsOfFlat 2 3 (varTermTuple .a 1 len)).evalVal envB = ceSpoofVal 0 :=
        evalVal_colorVarsOfFlat (ceSpoofVal_sized 0) hl1.symm
      have hb1 : (colorVarsOfFlat 2 3 (varTermTuple .b 1 len)).evalVal envB = ceSpoofVal 1 :=
        evalVal_colorVarsOfFlat (ceSpoofVal_sized 1) hl2.symm
      rw [ha1, hb1]
      exact ceSpoof_step 0
    · rw [eval_baTupleEq (by simp), hv1B] at hr1
      rw [eval_baTupleEq (by simp [length_colorVars_toList (basicColorVars_sized 2 3 2)]),
        map_eval_toList_eq_evalVal_toList, hy2B] at hr2
      have ha1 : (colorVarsOfFlat 2 3 (varTermTuple .a 1 len)).evalVal envB = ceSpoofVal 1 :=
        evalVal_colorVarsOfFlat (ceSpoofVal_sized 1) hr1.symm
      have hb1 : (colorVarsOfFlat 2 3 (varTermTuple .b 1 len)).evalVal envB = ceSpoofVal 2 :=
        evalVal_colorVarsOfFlat (ceSpoofVal_sized 2) hr2
      rw [ha1, hb1]
      exact ceSpoof_step 1
  have hpsi2 :
      (psiCfg ceMachine 2 (runSingleCfg ceMachine ceInput 2) (basicColorVars 2 3 2)).Eval env :=
    hval env ⟨hpsi0, hphi1⟩
  rw [eval_psiCfg_iff ceMachine 2 _ (basicColorVars_sized 2 3 2), hy2] at hpsi2
  exact not_ceSpoof2_psiCfg hpsi2

/-- **Refutation of Proposition 5 (, `main.tex:1312-1315`) and Theorem 1(ii) for
`Ω(X, P)` (, `main.tex:557-560`)**: `ceMachine` accepts `ceInput` within
`T = 2^|ceInput| = 4` steps, yet `Ω(ceInput, ceMachine)` is **false** over `ℬ`. -/
theorem not_proposition_5 :
    singleAcceptsWithin ceMachine ceInput (expStep ceInput.length) ∧
      ¬(omegaSentence ceMachine ceInput).Valid := by
  refine ⟨nonvacuity_standing_hypotheses.2.2, fun hvalid ↦ ?_⟩
  let len := 2 * 2 + 3 * 3 + 5
  let env₀ :=
    setBasicColor (setBasicColor (fun _ ↦ false) 0 (ceSpoofVal 0)) 4 (ceSpoofVal 4)
  have hy0 : (basicColorVars 2 3 0).evalVal env₀ = ceSpoofVal 0 := by
    dsimp only [env₀]
    rw [evalVal_basicColorVars_setBasicColor_ne _ _ (by decide : 4 ≠ 0),
      evalVal_basicColorVars_setBasicColor _ (ceSpoofVal_sized 0)]
  have hy4 : (basicColorVars 2 3 4).evalVal env₀ = ceSpoofVal 4 :=
    evalVal_basicColorVars_setBasicColor _ (ceSpoofVal_sized 4)
  have hchi0 : (chiInit ceMachine ceInput (basicColorVars 2 3 0)).Eval env₀ := by
    have hr : ceMachine.r = 3 := rfl
    rw [eval_chiInit_raw_iff]
    dsimp only
    simp only [show ceInput.length = 2 from rfl, hr]
    refine ⟨?_, ?_, ?_⟩
    · rw [eval_piTimer_iff,
        eval_baTupleEq (by simp [ceMachine.symCode_len, hr]),
        eval_baTupleEq (by simp),
        eval_baTupleEq (by simp),
        map_eval_boolTerm, map_eval_natToTermTuple, map_eval_natToTermTuple]
      exact ⟨(congrArg ColorVal.d hy0).trans (by decide),
        (congrArg ColorVal.q hy0).trans (by decide),
        (congrArg ColorVal.z hy0).trans (by decide)⟩
    · rw [eval_baBigConj]
      simp only [List.mem_map, List.mem_range]
      rintro _ ⟨eta, heta, rfl⟩
      rw [eval_psiClause_iff, eval_baTupleEq (by simp),
        eval_baTupleEq (by simp [ceMachine.symCode_len, hr]),
        map_eval_natToTermTuple, map_eval_boolTerm]
      have hxEq : (basicColorVars 2 3 0).x.map (BATerm.eval env₀) = (ceSpoofVal 0).x :=
        congrArg ColorVal.x hy0
      have hfEq : (basicColorVars 2 3 0).f.map (BATerm.eval env₀) = (ceSpoofVal 0).f :=
        congrArg ColorVal.f hy0
      rw [hxEq, hfEq]
      have hcases : eta = 0 ∨ eta = 1 ∨ eta = 2 := by omega
      rcases hcases with rfl | rfl | rfl <;> decide
    · rw [eval_baAlls_iff]
      intro envU hUout hlt
      have hy0U : (basicColorVars 2 3 0).evalVal envU = ceSpoofVal 0 :=
        (evalVal_eq_of_clean (basicColorVars_clean 2 3 0) fun v hv ↦
          hUout v fun hm ↦ hv.1 (mem_varTuple_iff.mp hm).1).trans hy0
      rw [eval_baTupleLt (by simp), map_eval_natToTermTuple] at hlt
      rw [eval_psiClause_iff, eval_baTupleEq (by simp),
        eval_baTupleEq (by simp [ceMachine.symCode_len, hr]), map_eval_boolTerm]
      intro hxEq
      have huEq : (varTermTuple .u 0 3).map (BATerm.eval envU) = natToBits 3 1 :=
        hxEq.symm.trans (congrArg ColorVal.x hy0U)
      rw [huEq] at hlt
      exact absurd hlt (by decide)
  have hsim :
      (wrapSpringQuantifiers len 2
        (.imp (baBigConj [thetaSpring len 2 (basicColorVars 2 3 0) (basicColorVars 2 3 4) 1,
            thetaSpring len 2 (basicColorVars 2 3 0) (basicColorVars 2 3 4) 2])
          (phiZero ceMachine 2 (colorVarsOfFlat 2 3 (varTermTuple .a 1 len))
            (colorVarsOfFlat 2 3 (varTermTuple .b 1 len))))).Eval env₀ := by
    rw [wrapSpringQuantifiers_succ, wrapSpringQuantifiers_succ, wrapSpringQuantifiers_zero,
      eval_baExs_iff]
    have hv2Len : (ceSpoofVal 2).toList.length = len := length_colorVal_toList (ceSpoofVal_sized 2)
    let envV2 := setVarTuple env₀ .v 2 (ceSpoofVal 2).toList
    refine ⟨envV2, fun v hv ↦ setVarTuple_outside env₀ .v 2 _ (hv2Len ▸ hv), ?_⟩
    rw [eval_baAlls_iff]
    intro envA2 hA2out
    rw [eval_baAlls_iff]
    intro envB2 hB2out
    rw [eval_baExs_iff]
    let a2Now := (varTermTuple .a 2 len).map (BATerm.eval envB2)
    let v1Choice := if a2Now = (ceSpoofVal 0).toList then ceSpoofVal 1 else ceSpoofVal 3
    have hv1Len : v1Choice.toList.length = len := by
      dsimp only [v1Choice]
      split_ifs
      · exact length_colorVal_toList (ceSpoofVal_sized 1)
      · exact length_colorVal_toList (ceSpoofVal_sized 3)
    let envV1 := setVarTuple envB2 .v 1 v1Choice.toList
    refine ⟨envV1, fun v hv ↦ setVarTuple_outside envB2 .v 1 _ (hv1Len ▸ hv), ?_⟩
    rw [eval_baAlls_iff]
    intro envA1 hA1out
    rw [eval_baAlls_iff]
    intro envB1 hB1out
    rw [BAFormula.eval_imp, eval_baBigConj]
    intro hallTh
    have hth1 := hallTh _ (List.mem_cons_self ..)
    have hth2 := hallTh _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    have heq_basic (k : BAVarKind) (hk : k ≠ .v ∧ k ≠ .a ∧ k ≠ .b) (idx l : ℕ) :
        (varTermTuple k idx l).map (BATerm.eval envB1) =
          (varTermTuple k idx l).map (BATerm.eval env₀) :=
      map_eval_varTermTuple_congr fun j _ ↦ by
        rw [hB1out _ (by simp [mem_varTuple_iff, hk.2.2]),
          hA1out _ (by simp [mem_varTuple_iff, hk.2.1])]
        rw [show envV1 ⟨k, idx, j⟩ = envB2 ⟨k, idx, j⟩ from
          setVarTuple_apply_of_kind_ne _ _ _ hk.1]
        rw [hB2out _ (by simp [mem_varTuple_iff, hk.2.2]),
          hA2out _ (by simp [mem_varTuple_iff, hk.2.1])]
        simp [envV2, hk.1]
    have hy0B1 : (basicColorVars 2 3 0).evalVal envB1 = ceSpoofVal 0 := by
      rw [← hy0]
      refine ColorVal.ext ?_ ?_ ?_ ?_ ?_ <;> exact heq_basic _ (by decide) _ _
    have hy4B1 : (basicColorVars 2 3 4).evalVal envB1 = ceSpoofVal 4 := by
      rw [← hy4]
      refine ColorVal.ext ?_ ?_ ?_ ?_ ?_ <;> exact heq_basic _ (by decide) _ _
    have ha2Eq : (varTermTuple .a 2 len).map (BATerm.eval envB1) = a2Now :=
      map_eval_varTermTuple_congr fun _ _ ↦ by
        rw [hB1out _ (by simp [mem_varTuple_iff]),
          hA1out _ (by simp [mem_varTuple_iff])]
        simp [envV1]
    have hv2Eq : (varTermTuple .v 2 len).map (BATerm.eval envB1) = (ceSpoofVal 2).toList := by
      have h1 : (varTermTuple .v 2 len).map (BATerm.eval envB1) =
          (varTermTuple .v 2 len).map (BATerm.eval envV2) :=
        map_eval_varTermTuple_congr fun j _ ↦ by
          rw [hB1out _ (by simp [mem_varTuple_iff]),
            hA1out _ (by simp [mem_varTuple_iff])]
          rw [show envV1 ⟨.v, 2, j⟩ = envB2 ⟨.v, 2, j⟩ from
            setVarTuple_apply_of_idx1_ne _ _ _ (by decide : (2 : ℕ) ≠ 1)]
          rw [hB2out _ (by simp [mem_varTuple_iff]),
            hA2out _ (by simp [mem_varTuple_iff])]
      rw [h1, ← map_var_varTuple]
      simpa [hv2Len] using map_eval_varTuple_setVarTuple env₀ .v 2 (ceSpoofVal 2).toList
    have hv1Eq : (varTermTuple .v 1 len).map (BATerm.eval envB1) = v1Choice.toList := by
      have h1 : (varTermTuple .v 1 len).map (BATerm.eval envB1) =
          (varTermTuple .v 1 len).map (BATerm.eval envV1) :=
        map_eval_varTermTuple_congr fun _ _ ↦ by
          rw [hB1out _ (by simp [mem_varTuple_iff]),
            hA1out _ (by simp [mem_varTuple_iff])]
      rw [h1, ← map_var_varTuple]
      simpa [hv1Len] using map_eval_varTuple_setVarTuple envB2 .v 1 v1Choice.toList
    rw [eval_thetaSpring_iff] at hth2
    rw [eval_thetaSpring_iff] at hth1
    dsimp only at hth2 hth1
    simp only [↓reduceIte, show ¬((1 : ℕ) = 2) by decide] at hth2 hth1
    rw [eval_baTupleEq (by simp [length_colorVars_toList (basicColorVars_sized 2 3 0), len]),
      map_eval_toList_eq_evalVal_toList, hy0B1, ha2Eq,
      eval_baTupleEq (by simp), hv2Eq,
      eval_baTupleEq (by simp), hv2Eq, ha2Eq,
      eval_baTupleEq (by simp [length_colorVars_toList (basicColorVars_sized 2 3 4), len]),
      map_eval_toList_eq_evalVal_toList, hy4B1] at hth2
    rw [eval_baTupleEq (by simp), ha2Eq,
      eval_baTupleEq (by simp), hv1Eq,
      eval_baTupleEq (by simp), hv1Eq,
      eval_baTupleEq (by simp)] at hth1
    have hr3 : ceMachine.r = 3 := rfl
    have hphiiff := eval_phiZero_iff ceMachine 2
      (colorVarsOfFlat_sized (ts := varTermTuple .a 1 len) (r := ceMachine.r) (by simp [len, hr3]))
      (colorVarsOfFlat_sized (ts := varTermTuple .b 1 len) (r := ceMachine.r) (by simp [len, hr3]))
      (colorVarsOfFlat_varTermTuple_a_clean 2 ceMachine.r 1 len)
      (colorVarsOfFlat_varTermTuple_b_clean 2 ceMachine.r 1 len) envB1
    rw [hr3] at hphiiff
    change (phiZero ceMachine 2 (colorVarsOfFlat 2 3 (varTermTuple .a 1 len))
      (colorVarsOfFlat 2 3 (varTermTuple .b 1 len))).Eval envB1
    rw [hphiiff]
    have hne02 : (ceSpoofVal 0).toList ≠ (ceSpoofVal 2).toList := by decide
    rcases hth2 with ⟨ha2_0, hb2_2⟩ | ⟨ha2_2, hb2_4⟩
    · have hv1_eq : v1Choice = ceSpoofVal 1 := by simp [v1Choice, ha2_0.symm]
      rw [← ha2_0, ← hb2_2, hv1_eq] at hth1
      rcases hth1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
      · rw [evalVal_colorVarsOfFlat (ceSpoofVal_sized 0) ha1.symm,
          evalVal_colorVarsOfFlat (ceSpoofVal_sized 1) hb1.symm]
        exact ceSpoof_step 0
      · rw [evalVal_colorVarsOfFlat (ceSpoofVal_sized 1) ha1.symm,
          evalVal_colorVarsOfFlat (ceSpoofVal_sized 2) hb1]
        exact ceSpoof_step 1
    · have hv1_eq : v1Choice = ceSpoofVal 3 := by
        simp [v1Choice, ← ha2_2, hne02.symm]
      rw [← ha2_2, hb2_4, hv1_eq] at hth1
      rcases hth1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
      · rw [evalVal_colorVarsOfFlat (ceSpoofVal_sized 2) ha1.symm,
          evalVal_colorVarsOfFlat (ceSpoofVal_sized 3) hb1.symm]
        exact ceSpoof_step 2
      · rw [evalVal_colorVarsOfFlat (ceSpoofVal_sized 3) ha1.symm,
          evalVal_colorVarsOfFlat (ceSpoofVal_sized 4) hb1]
        exact ceSpoof_step 3
  have hsentence := hvalid env₀
  rw [eval_omegaSentence_iff] at hsentence
  dsimp only at hsentence
  simp only [show ceInput.length = 2 from rfl, show expStep 2 = 4 from rfl,
    show ¬((2 : ℕ) = 0) by decide, ↓reduceIte, List.range_succ, List.range_zero, List.map_append,
    List.map_singleton, List.nil_append] at hsentence
  rw [eval_baAlls_iff] at hsentence
  have h1 := hsentence env₀ fun _ _ ↦ rfl
  rw [eval_baAlls_iff] at h1
  have hacc := h1 env₀ (fun _ _ ↦ rfl) ⟨hchi0, hsim⟩
  rw [eval_chiAccept_iff, eval_baTupleEq (by simp), map_eval_natToTermTuple] at hacc
  have hq4 : (ceSpoofVal 4).q = natToBits 4 1 :=
    (congrArg ColorVal.q hy4).symm.trans hacc
  revert hq4
  decide

end Papers.arxiv_1907_04521
