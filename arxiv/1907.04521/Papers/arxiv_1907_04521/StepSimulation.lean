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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Step Simulation Soundness (`arXiv:1907.04521`, §§5.2, 6.1, 6.3)

This module proves the reachable invariants of `SingleTapeTM` and all sound forward simulation
results of Sections 5 and 6 of `arXiv:1907.04521`:

* **Proposition 2 (, `main.tex:950-959`)**: both Part `(i)` (`proposition_2_i`) and
  Part `(ii)` (`proposition_2_ii`).
* **Proposition 4(i) (, `main.tex:1132-1137`)**: recursive Stockmeyer–Meyer forward
  soundness (`proposition_4_i`), together with the soundness directions of Proposition 4(ii)
  (`proposition_4_ii_soundness`) and Proposition 5 (`proposition_5_soundness`).
-/

public section

namespace Papers.arxiv_1907_04521

/-! ## Reachable configuration invariants of `SingleTapeTM` -/

private theorem maxStateIndex_lt_capacity {A : Type*} [DecidableEq A] (P : SingleTapeTM A) :
    maxStateIndex P.instrs < 2 ^ (P.r + 1) := by
  have := P.capacity
  omega

/-- Every reachable configuration `runSingleCfg P X t` keeps `⊳` at cell `0`, `head ≤ t`, and
`state < 2^(r+1)`. -/
theorem runSingleCfg_invariants {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (X : List A)
    (t : ℕ) :
    let cfg := runSingleCfg P X t
    cfg.tape 0 = P.alph.start ∧
      cfg.head ≤ t ∧
      (cfg.state = 0 ∨ cfg.state = 1 ∨ cfg.state = 2 ∨
        ∃ ins ∈ P.instrs, ins.dstState = cfg.state) ∧
      cfg.state < 2 ^ (P.r + 1) := by
  dsimp only
  induction t with
  | zero =>
    have h2 := two_le_maxStateIndex P.instrs
    have hcap := maxStateIndex_lt_capacity P
    simp only [runSingleCfg_zero, initSingleCfg_tape, initSingleCfg_head, initSingleCfg_state,
      ↓reduceIte, le_rfl, true_and, true_or]
    omega
  | succ t ih =>
    obtain ⟨htape0, hhead, hreach, hstlt⟩ := ih
    set cfg := runSingleCfg P X t
    rw [runSingleCfg_succ]
    change (stepSingleCfg P cfg).tape 0 = P.alph.start ∧ _
    cases hfind : P.fullInstrs.find?
        (fun ins ↦ ins.srcState == cfg.state && ins.readSym == cfg.tape cfg.head) with
    | none =>
      rw [stepSingleCfg_of_find?_none hfind]
      exact ⟨htape0, by omega, hreach, hstlt⟩
    | some ins =>
      rw [stepSingleCfg_of_find?_some hfind]
      have hmem := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      obtain ⟨_, hread⟩ := hpred
      have hreach' :
          ins.dstState = 0 ∨ ins.dstState = 1 ∨ ins.dstState = 2 ∨
            ∃ i ∈ P.instrs, i.dstState = ins.dstState := by
        rw [SingleTapeTM.mem_fullInstrs_iff] at hmem
        rcases hmem with ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩ | hinsP
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr ⟨ins, hinsP, rfl⟩))
      have hdstlt : ins.dstState < 2 ^ (P.r + 1) := by
        have h2 := two_le_maxStateIndex P.instrs
        have hcap := maxStateIndex_lt_capacity P
        rcases hreach' with h0 | h1 | h2' | ⟨i, hi, heq⟩
        · omega
        · omega
        · omega
        · have := (le_maxStateIndex_of_mem hi).2
          omega
      have hsafe0 : cfg.head = 0 →
          ins.act ≠ .moveL ∧ ∀ b, ins.act = .write b → b = P.alph.start := by
        intro hh0
        have hr0 : ins.readSym = P.alph.start := by rw [hread, hh0, htape0]
        rw [SingleTapeTM.mem_fullInstrs_iff] at hmem
        rcases hmem with ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩ | hinsP
        · simp only [ne_eq, reduceCtorEq, not_false_eq_true, SingleAct.write.injEq, true_and]
          rintro _ rfl
          exact hr0
        · simp only [ne_eq, reduceCtorEq, not_false_eq_true, SingleAct.write.injEq, true_and]
          rintro _ rfl
          exact hr0
        · exact (P.start_safe ins hinsP).1 hr0
      cases hact : ins.act with
      | write b =>
        dsimp only
        refine ⟨?_, by omega, hreach', hdstlt⟩
        rcases eq_or_ne cfg.head 0 with hh0 | hhne
        · rw [hh0, Function.update_self]
          exact (hsafe0 hh0).2 b hact
        · rw [Function.update_of_ne hhne.symm, htape0]
      | moveR =>
        dsimp only
        exact ⟨htape0, by omega, hreach', hdstlt⟩
      | moveL =>
        dsimp only
        exact ⟨htape0, by omega, hreach', hdstlt⟩

/-- At every step `t`, `P.fullInstrs` contains a unique instruction matching
`(K(t).state, K(t).tape K(t).head)`. -/
theorem exists_unique_matching_instr {A : Type*} [DecidableEq A] (P : SingleTapeTM A)
    (X : List A) (t : ℕ) :
    let cfg := runSingleCfg P X t
    ∃ ins ∈ P.fullInstrs,
      P.fullInstrs.find?
          (fun i ↦ i.srcState == cfg.state && i.readSym == cfg.tape cfg.head) = some ins ∧
        ins.srcState = cfg.state ∧ ins.readSym = cfg.tape cfg.head ∧
        (∀ j ∈ P.fullInstrs, j.srcState = cfg.state → j.readSym = cfg.tape cfg.head → j = ins) ∧
        (cfg.head = 0 → ins.act ≠ .moveL) := by
  obtain ⟨htape0, _, hreach, _⟩ := runSingleCfg_invariants P X t
  set cfg := runSingleCfg P X t
  have hexists :
      ∃ ins ∈ P.fullInstrs, ins.srcState = cfg.state ∧ ins.readSym = cfg.tape cfg.head := by
    by_cases h1 : cfg.state = 1
    · refine ⟨⟨1, cfg.tape cfg.head, 1, .write (cfg.tape cfg.head)⟩,
        SingleTapeTM.mem_fullInstrs_iff.mpr (Or.inl ⟨_, P.mem_syms _, rfl⟩), h1.symm, rfl⟩
    · by_cases h2 : cfg.state = 2
      · refine ⟨⟨2, cfg.tape cfg.head, 2, .write (cfg.tape cfg.head)⟩,
          SingleTapeTM.mem_fullInstrs_iff.mpr (Or.inr (Or.inl ⟨_, P.mem_syms _, rfl⟩)),
          h2.symm, rfl⟩
      · have hnh : cfg.state = 0 ∨ ∃ i ∈ P.instrs, i.dstState = cfg.state := by
          rcases hreach with h0 | h1' | h2' | hex
          · exact Or.inl h0
          · exact absurd h1' h1
          · exact absurd h2' h2
          · exact Or.inr hex
        obtain ⟨ins, hins, hsrc, hread⟩ := P.no_hanging cfg.state hnh h1 h2 (cfg.tape cfg.head)
        exact ⟨ins, SingleTapeTM.mem_fullInstrs_iff.mpr (Or.inr (Or.inr hins)), hsrc, hread⟩
  have hunique :
      ∀ i₁ ∈ P.fullInstrs, ∀ i₂ ∈ P.fullInstrs,
        i₁.srcState = cfg.state → i₁.readSym = cfg.tape cfg.head →
        i₂.srcState = cfg.state → i₂.readSym = cfg.tape cfg.head → i₁ = i₂ := by
    intro i₁ h₁ i₂ h₂ hs₁ hr₁ hs₂ hr₂
    rw [SingleTapeTM.mem_fullInstrs_iff] at h₁ h₂
    rcases h₁ with ⟨a₁, _, rfl⟩ | ⟨a₁, _, rfl⟩ | h₁P
    · rcases h₂ with ⟨a₂, _, rfl⟩ | ⟨a₂, _, rfl⟩ | h₂P
      · simp_all
      · dsimp only at hs₁ hs₂; omega
      · exact absurd (hs₂.trans hs₁.symm) (P.deterministic.1 i₂ h₂P).1
    · rcases h₂ with ⟨a₂, _, rfl⟩ | ⟨a₂, _, rfl⟩ | h₂P
      · dsimp only at hs₁ hs₂; omega
      · simp_all
      · exact absurd (hs₂.trans hs₁.symm) (P.deterministic.1 i₂ h₂P).2
    · rcases h₂ with ⟨a₂, _, rfl⟩ | ⟨a₂, _, rfl⟩ | h₂P
      · exact absurd (hs₁.trans hs₂.symm) (P.deterministic.1 i₁ h₁P).1
      · exact absurd (hs₁.trans hs₂.symm) (P.deterministic.1 i₁ h₁P).2
      · exact P.deterministic.2 i₁ h₁P i₂ h₂P (hs₁.trans hs₂.symm) (hr₁.trans hr₂.symm)
  obtain ⟨ins₀, hmem₀, hsrc₀, hread₀⟩ := hexists
  have hfindSome :
      ∃ ins, P.fullInstrs.find?
          (fun i ↦ i.srcState == cfg.state && i.readSym == cfg.tape cfg.head) = some ins := by
    by_contra hnone
    push Not at hnone
    have hallFalse := List.find?_eq_none.mp (Option.eq_none_iff_forall_not_mem.mpr hnone)
    have hf := hallFalse ins₀ hmem₀
    simp [hsrc₀, hread₀] at hf
  obtain ⟨ins, hfind⟩ := hfindSome
  have hmem := List.mem_of_find?_eq_some hfind
  have hpred := List.find?_some hfind
  simp only [Bool.and_eq_true, beq_iff_eq] at hpred
  refine ⟨ins, hmem, hfind, hpred.1, hpred.2,
    fun j hj hs hr ↦ hunique j hj ins hmem hs hr hpred.1 hpred.2, ?_⟩
  intro hh0
  have hr0 : ins.readSym = P.alph.start := by rw [hpred.2, hh0, htape0]
  rw [SingleTapeTM.mem_fullInstrs_iff] at hmem
  rcases hmem with ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩ | hinsP
  · simp
  · simp
  · exact ((P.start_safe ins hinsP).1 hr0).1

/-! ## Section 5.2: Proposition 2 (, `main.tex:950-959`) -/

/-- The special `ColorVal` at step `t` constructed in the proof of Proposition 2(i)
(`main.tex:977-978, 1009, 1019-1020`): `x̂_t = (K(t+1).head)₂` and
`f̂_t = c(K(t).tape K(t+1).head)`. -/
def specialColorVal {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (X : List A) (t : ℕ) :
    ColorVal :=
  let n := X.length
  let kt := runSingleCfg P X t
  let kt1 := runSingleCfg P X (t + 1)
  { x := natToBits (n + 1) kt1.head
    q := natToBits (P.r + 1) kt.state
    z := natToBits (n + 1) kt.head
    d := P.symCode (kt.tape kt.head)
    f := P.symCode (kt.tape kt1.head) }

theorem specialColorVal_sized {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (X : List A)
    (t : ℕ) : (specialColorVal P X t).Sized X.length P.r := by
  rw [ColorVal.sized_iff]
  simp [specialColorVal, P.symCode_len]

theorem specialColorVal_psiCfg {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (X : List A)
    {t : ℕ} (ht : t < expStep X.length) :
    PsiCfgVal P X.length (runSingleCfg P X t) (specialColorVal P X t) := by
  have h1 := (runSingleCfg_invariants P X (t + 1)).2.1
  have hpow := expStep_lt_two_pow_succ X.length
  refine ⟨rfl, rfl, rfl, fun mu hmu hxeq ↦ ?_⟩
  have hmuEq : (runSingleCfg P X (t + 1)).head = mu := by
    have hb1 := bitsToNat_natToBits_of_lt
      (len := X.length + 1) (m := (runSingleCfg P X (t + 1)).head) (by omega)
    have hb2 := bitsToNat_natToBits_of_lt (len := X.length + 1) (m := mu) (by omega)
    rw [← hb1, ← hb2]
    exact congrArg bitsToNat hxeq
  simp [specialColorVal, hmuEq]

theorem specialColorVal_phiZero_of_psiCfg {A : Type*} [DecidableEq A] (P : SingleTapeTM A)
    (X : List A) {t : ℕ} (ht : t < expStep X.length) {y1 : ColorVal}
    (hy1sz : y1.Sized X.length P.r)
    (hy1 : PsiCfgVal P X.length (runSingleCfg P X (t + 1)) y1) :
    ∀ ins ∈ P.fullInstrs, PhiInstrVal P X.length ins (specialColorVal P X t) y1 := by
  obtain ⟨_, hhead_t, _, hst_t⟩ := runSingleCfg_invariants P X t
  obtain ⟨_, hhead_t1, _, _⟩ := runSingleCfg_invariants P X (t + 1)
  obtain ⟨ins₀, _, hfind₀, _, _, hunique₀, hnoL₀⟩ := exists_unique_matching_instr P X t
  set n := X.length
  set kt := runSingleCfg P X t
  set kt1 := runSingleCfg P X (t + 1)
  have hpow := expStep_lt_two_pow_succ n
  have hstep : kt1 = stepSingleCfg P kt := runSingleCfg_succ P X t
  intro ins hins
  rw [phiInstrVal_iff]
  rintro ⟨hdEq, hqEq⟩
  have hreadEq : ins.readSym = kt.tape kt.head := P.symCode_injective hdEq.symm
  have hsrcEq : ins.srcState = kt.state := by
    have hins_lt : ins.srcState < 2 ^ (P.r + 1) := by
      rw [SingleTapeTM.mem_fullInstrs_iff] at hins
      have hcap := maxStateIndex_lt_capacity P
      have h2 := two_le_maxStateIndex P.instrs
      rcases hins with ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩ | hinsP
      · dsimp only; omega
      · dsimp only; omega
      · have := (le_maxStateIndex_of_mem hinsP).1
        omega
    have hb1 := bitsToNat_natToBits_of_lt hst_t
    have hb2 := bitsToNat_natToBits_of_lt hins_lt
    rw [← hb2, ← hb1]
    exact congrArg bitsToNat hqEq.symm
  have hinsEq : ins = ins₀ := hunique₀ ins hins hsrcEq hreadEq
  subst hinsEq
  have hkt1_def : kt1 = match ins.act with
      | .write b => { state := ins.dstState, head := kt.head, tape :=
        Function.update kt.tape kt.head b }
      | .moveR => { state := ins.dstState, head := kt.head + 1, tape := kt.tape }
      | .moveL => { state := ins.dstState, head := kt.head - 1, tape := kt.tape } := by
    rw [hstep, stepSingleCfg_of_find?_some hfind₀]
    cases ins.act <;> rfl
  have huBetaEq : stepAddrBits (specialColorVal P X t).z ins.act = natToBits (n + 1) kt1.head := by
    have hz : (specialColorVal P X t).z = natToBits (n + 1) kt.head := rfl
    rw [hz]
    cases hact : ins.act with
    | write b =>
      have hh : kt1.head = kt.head := by rw [hkt1_def, hact]
      simp [hh]
    | moveR =>
      have hh : kt1.head = kt.head + 1 := by rw [hkt1_def, hact]
      rw [stepAddrBits_moveR, length_natToBits,
        bitsToNat_natToBits_of_lt (by omega : kt.head < 2 ^ (n + 1)), hh]
    | moveL =>
      have hpos : 1 ≤ kt.head := by
        by_contra h0
        exact hnoL₀ (by omega) hact
      have hh : kt1.head = kt.head - 1 := by rw [hkt1_def, hact]
      rw [stepAddrBits_moveL, length_natToBits,
        bitsToNat_natToBits_of_lt (by omega : kt.head < 2 ^ (n + 1)), hh]
      have hmod :
          (kt.head + (2 ^ (n + 1) - 1)) % 2 ^ (n + 1) = (kt.head - 1) % 2 ^ (n + 1) := by
        have hp : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
        have hsum : kt.head + (2 ^ (n + 1) - 1) = 2 ^ (n + 1) + (kt.head - 1) := by omega
        rw [hsum, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
      rw [← natToBits_mod_eq (n + 1), hmod, natToBits_mod_eq]
  dsimp only
  rw [huBetaEq]
  have hkt1_state : kt1.state = ins.dstState := by
    rw [hkt1_def]
    cases ins.act <;> rfl
  refine ⟨?_, ?_⟩
  · intro w _ hwne
    refine ⟨y1.f, hy1sz.2.2.2.2,
      fun hxw ↦ absurd (hxw.symm.trans (rfl : (specialColorVal P X t).x = _)) hwne,
      fun _ ↦ rfl⟩
  · intro h _ hgam
    have hhEq : h = P.symCode (kt1.tape kt1.head) := by
      cases hact : ins.act with
      | write b =>
        simp only [hact] at hgam
        have htb : kt1.tape kt1.head = b := by
          rw [hkt1_def]
          simp [hact]
        rw [hgam, htb]
      | moveR =>
        simp only [hact] at hgam
        have htr : kt1.tape kt1.head = kt.tape kt1.head := by
          rw [hkt1_def]
          simp [hact]
        rw [← hgam rfl, htr]
        rfl
      | moveL =>
        simp only [hact] at hgam
        have htl : kt1.tape kt1.head = kt.tape kt1.head := by
          rw [hkt1_def]
          simp [hact]
        rw [← hgam rfl, htl]
        rfl
    rw [hhEq]
    exact ⟨hy1.2.2.2 kt1.head (by omega), hy1.1, hkt1_state ▸ hy1.2.1, hy1.2.2.1⟩

/-- **Proposition 2(i) (, `main.tex:951-954`)**: for every `t < T = 2^|X|`, there exist
special values of the variables `ŷ_t` such that `Ψ K(t)(ŷ_t)` is true and, for every choice of the
variables `ŷ_{t+1}`, `Ψ K(t+1)(ŷ_{t+1})` implies `Φ^(0)(P)(ŷ_t, ŷ_{t+1})`. -/
theorem proposition_2_i {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (X : List A) {t : ℕ}
    (ht : t < expStep X.length) :
    let n := X.length
    let yt := basicColorVars n P.r t
    let yt1 := basicColorVars n P.r (t + 1)
    ∃ env₀ : BAVar → Bool,
      (psiCfg P n (runSingleCfg P X t) yt).Eval env₀ ∧
        ∀ env₁ : BAVar → Bool,
          (∀ v, v ∉ basicVarList n P.r (t + 1) → env₁ v = env₀ v) →
            (psiCfg P n (runSingleCfg P X (t + 1)) yt1).Eval env₁ →
              (phiZero P n yt yt1).Eval env₁ := by
  dsimp only
  set n := X.length
  let env₀ := setBasicColor (fun _ ↦ false) t (specialColorVal P X t)
  have hsz₀ := specialColorVal_sized P X t
  have hval₀ : (basicColorVars n P.r t).evalVal env₀ = specialColorVal P X t :=
    evalVal_basicColorVars_setBasicColor (fun _ ↦ false) hsz₀
  refine ⟨env₀, ?_, ?_⟩
  · rw [eval_psiCfg_iff P n _ (basicColorVars_sized n P.r t), hval₀]
    exact specialColorVal_psiCfg P X ht
  · intro env₁ hout hpsi₁
    have hyt₁ : (basicColorVars n P.r t).evalVal env₁ = specialColorVal P X t := by
      rw [← hval₀]
      have hcongr (k : BAVarKind) (len : ℕ) :
          (varTermTuple k t len).map (BATerm.eval env₁) =
            (varTermTuple k t len).map (BATerm.eval env₀) :=
        map_eval_varTermTuple_congr fun j _ ↦
          hout ⟨k, t, j⟩ (not_mem_basicVarList_of_idx1_ne (Nat.succ_ne_self t).symm)
      exact ColorVal.ext (hcongr .x _) (hcongr .q _) (hcongr .z _) (hcongr .d _) (hcongr .f _)
    rw [eval_psiCfg_iff P n _ (basicColorVars_sized n P.r (t + 1))] at hpsi₁
    rw [eval_phiZero_iff P n (basicColorVars_sized n P.r t) (basicColorVars_sized n P.r (t + 1))
      (basicColorVars_clean n P.r t) (basicColorVars_clean n P.r (t + 1)), hyt₁]
    have hy1sz : ((basicColorVars n P.r (t + 1)).evalVal env₁).Sized n P.r := by
      rw [ColorVal.sized_iff]
      simp
    exact specialColorVal_phiZero_of_psiCfg P X ht hy1sz hpsi₁

/-- Build a `ColorVal` matching `cfg` with cell probe `mu`. -/
def probeColorVal {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (n : ℕ)
    (cfg : SingleTapeCfg A) (mu : ℕ) : ColorVal where
  x := natToBits (n + 1) mu
  q := natToBits (P.r + 1) cfg.state
  z := natToBits (n + 1) cfg.head
  d := P.symCode (cfg.tape cfg.head)
  f := P.symCode (cfg.tape mu)

theorem probeColorVal_sized {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (n : ℕ)
    (cfg : SingleTapeCfg A) (mu : ℕ) : (probeColorVal P n cfg mu).Sized n P.r := by
  rw [ColorVal.sized_iff]
  simp [probeColorVal, P.symCode_len]

theorem probeColorVal_psiCfg {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (n : ℕ)
    (cfg : SingleTapeCfg A) {mu : ℕ} (hmu : mu ≤ expStep n) :
    PsiCfgVal P n cfg (probeColorVal P n cfg mu) := by
  have hpow := expStep_lt_two_pow_succ n
  refine ⟨rfl, rfl, rfl, fun m hm hxeq ↦ ?_⟩
  have hmeq : mu = m := by
    have hb1 := bitsToNat_natToBits_of_lt (len := n + 1) (m := mu) (by omega)
    have hb2 := bitsToNat_natToBits_of_lt (len := n + 1) (m := m) (by omega)
    rw [← hb1, ← hb2]
    exact congrArg bitsToNat hxeq
  simp [probeColorVal, hmeq]

/-- **Proposition 2(ii) (, `main.tex:956-959`)**: if the step formula
`([Ψ K(t)(ŷ_t) ∧ Φ^(0)(P)(ŷ_t, ŷ_{t+1})] → Ψ L(ŷ_{t+1}))` is identically true over `ℬ`, then any
bounded configuration `L` (`L.state < 2^(r+1)`, `L.head ≤ T`) must coincide with `K(t+1)` in state,
head position, and all tape cells `0 ≤ μ ≤ T`. -/
theorem proposition_2_ii {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (X : List A) {t : ℕ}
    (ht : t < expStep X.length) (L : SingleTapeCfg A)
    (hLstate : L.state < 2 ^ (P.r + 1)) (hLhead : L.head ≤ expStep X.length)
    (hvalid :
      let n := X.length
      let yt := basicColorVars n P.r t
      let yt1 := basicColorVars n P.r (t + 1)
      (BAFormula.imp (.conj (psiCfg P n (runSingleCfg P X t) yt) (phiZero P n yt yt1))
        (psiCfg P n L yt1)).Valid) :
    let kt1 := runSingleCfg P X (t + 1)
    L.state = kt1.state ∧ L.head = kt1.head ∧
      ∀ mu ≤ expStep X.length, L.tape mu = kt1.tape mu := by
  dsimp only at hvalid ⊢
  obtain ⟨_, hhead1, _, hst1⟩ := runSingleCfg_invariants P X (t + 1)
  set n := X.length
  set kt1 := runSingleCfg P X (t + 1)
  have hpow := expStep_lt_two_pow_succ n
  obtain ⟨env₀, hpsi₀, hphi₀⟩ := proposition_2_i P X ht
  have hprobe (mu : ℕ) (hmu : mu ≤ expStep n) : PsiCfgVal P n L (probeColorVal P n kt1 mu) := by
    let val1 := probeColorVal P n kt1 mu
    let env₁ := setBasicColor env₀ (t + 1) val1
    have hsz1 := probeColorVal_sized P n kt1 mu
    have hout : ∀ v, v ∉ basicVarList n P.r (t + 1) → env₁ v = env₀ v :=
      fun v hv ↦ setBasicColor_outside env₀ hsz1 hv
    have hyt_eq : (basicColorVars n P.r t).evalVal env₁ = (basicColorVars n P.r t).evalVal env₀ :=
      evalVal_basicColorVars_setBasicColor_ne env₀ val1 (Nat.succ_ne_self t)
    have hyt1_eq : (basicColorVars n P.r (t + 1)).evalVal env₁ = val1 :=
      evalVal_basicColorVars_setBasicColor env₀ hsz1
    have hpsi_t : (psiCfg P n (runSingleCfg P X t) (basicColorVars n P.r t)).Eval env₁ := by
      rw [eval_psiCfg_iff P n _ (basicColorVars_sized n P.r t), hyt_eq,
        ← eval_psiCfg_iff P n _ (basicColorVars_sized n P.r t)]
      exact hpsi₀
    have hpsi_kt1 : (psiCfg P n kt1 (basicColorVars n P.r (t + 1))).Eval env₁ := by
      rw [eval_psiCfg_iff P n _ (basicColorVars_sized n P.r (t + 1)), hyt1_eq]
      exact probeColorVal_psiCfg P n kt1 hmu
    have hphi := hphi₀ env₁ hout hpsi_kt1
    have hpsiL := hvalid env₁ ⟨hpsi_t, hphi⟩
    rwa [eval_psiCfg_iff P n L (basicColorVars_sized n P.r (t + 1)), hyt1_eq] at hpsiL
  have hp0 := hprobe 0 (Nat.zero_le _)
  refine ⟨?_, ?_, ?_⟩
  · have hbL := bitsToNat_natToBits_of_lt hLstate
    have hbK := bitsToNat_natToBits_of_lt hst1
    rw [← hbL, ← hbK]
    exact congrArg bitsToNat hp0.2.1.symm
  · have hbL := bitsToNat_natToBits_of_lt (len := n + 1) (m := L.head) (by omega)
    have hbK := bitsToNat_natToBits_of_lt (len := n + 1) (m := kt1.head) (by omega)
    rw [← hbL, ← hbK]
    exact congrArg bitsToNat hp0.2.2.1.symm
  · intro mu hmu
    have hpm := hprobe mu hmu
    exact P.symCode_injective (hpm.2.2.2 mu hmu rfl).symm

/-! ## Section 6.1: Proposition 4(i) (, `main.tex:1132-1137`) and Soundness -/

/-- Level hygiene for `ColorVars`: avoids `.u, .w, .g, .h` and uses `.v, .a, .b` only at recursion
levels strictly above `s`. -/
def TermLevelClean (s : ℕ) : BATerm → Prop
  | .var v =>
    (v.kind ≠ .u ∧ v.kind ≠ .w ∧ v.kind ≠ .g ∧ v.kind ≠ .h) ∧
      ((v.kind = .v ∨ v.kind = .a ∨ v.kind = .b) → s < v.idx1)
  | .zero | .one => True
  | .compl t => TermLevelClean s t
  | .inter t₁ t₂ | .union t₁ t₂ => TermLevelClean s t₁ ∧ TermLevelClean s t₂

/-- Every term in `y : ColorVars` avoids step-bound variables and only uses spring variables at
recursion levels strictly above `s`. -/
def ColorVars.LevelClean (s : ℕ) (y : ColorVars) : Prop :=
  ∀ t ∈ y.toList, TermLevelClean s t

private theorem termLevelClean_to_termClean {s : ℕ} {t : BATerm} (h : TermLevelClean s t) :
    TermAvoidsStepBoundVars t := by
  induction t with
  | var _ => exact h.1
  | zero | one => trivial
  | compl _ ih => exact ih h
  | inter _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | union _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

private theorem levelClean_to_clean {s : ℕ} {y : ColorVars} (hy : y.LevelClean s) : y.Clean :=
  fun _ ht ↦ termLevelClean_to_termClean (hy _ ht)

theorem basicColorVars_levelClean (s n r t : ℕ) : (basicColorVars n r t).LevelClean s := by
  intro term hterm
  rw [← map_var_basicVarList, List.mem_map] at hterm
  obtain ⟨v, hv, rfl⟩ := hterm
  rw [mem_basicVarList_iff] at hv
  simp only [mem_varTuple_iff] at hv
  rcases hv with ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ <;>
    simp [TermLevelClean, hk]

private theorem evalVal_eq_of_levelClean {s : ℕ} {y : ColorVars} (hy : y.LevelClean s)
    {e₁ e₂ : BAVar → Bool}
    (heq : ∀ v, ((v.kind = .v ∨ v.kind = .a ∨ v.kind = .b) → s < v.idx1) →
      (v.kind ≠ .u ∧ v.kind ≠ .w ∧ v.kind ≠ .g ∧ v.kind ≠ .h) → e₁ v = e₂ v) :
    y.evalVal e₁ = y.evalVal e₂ := by
  have hterm {t : BATerm} (ht : TermLevelClean s t) : t.eval e₁ = t.eval e₂ := by
    induction t with
    | var v => exact heq v ht.2 ht.1
    | zero | one => rfl
    | compl _ ih => simp [ih ht]
    | inter _ _ ih₁ ih₂ => simp [ih₁ ht.1, ih₂ ht.2]
    | union _ _ ih₁ ih₂ => simp [ih₁ ht.1, ih₂ ht.2]
  have hsub (ts : List BATerm) (hts : ∀ t ∈ ts, t ∈ y.toList) :
      ts.map (BATerm.eval e₁) = ts.map (BATerm.eval e₂) :=
    List.map_congr_left fun t ht ↦ hterm (hy t (hts t ht))
  refine ColorVal.ext ?_ ?_ ?_ ?_ ?_
  · exact hsub y.x fun _ ht ↦ ColorVars.mem_toList_of_mem_x ht
  · exact hsub y.q fun _ ht ↦ ColorVars.mem_toList_of_mem_q ht
  · exact hsub y.z fun _ ht ↦ ColorVars.mem_toList_of_mem_z ht
  · exact hsub y.d fun _ ht ↦ ColorVars.mem_toList_of_mem_d ht
  · exact hsub y.f fun _ ht ↦ ColorVars.mem_toList_of_mem_f ht

theorem phiIter_forward_val {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (X : List A) :
    ∀ (s t : ℕ), t + expStep s ≤ expStep X.length → ∀ {yt yEnd : ColorVars},
      yt.Sized X.length P.r → yEnd.Sized X.length P.r →
      yt.LevelClean s → yEnd.LevelClean s → ∀ (env : BAVar → Bool),
      yt.evalVal env = specialColorVal P X t →
      PsiCfgVal P X.length (runSingleCfg P X (t + expStep s)) (yEnd.evalVal env) →
      (phiIter P X.length s yt yEnd).Eval env
  | 0, t, ht, yt, yEnd, hyt, hyEnd, hcyt, hcyEnd, env, hytVal, hyEndPsi => by
    set n := X.length
    rw [phiIter_zero, eval_phiZero_iff P n hyt hyEnd (levelClean_to_clean hcyt)
      (levelClean_to_clean hcyEnd), hytVal]
    have hyEndSz : (yEnd.evalVal env).Sized n P.r := by
      obtain ⟨hx, hq, hz, hd, hf⟩ := hyEnd
      rw [ColorVal.sized_iff]
      simp [hx, hq, hz, hd, hf]
    exact specialColorVal_phiZero_of_psiCfg P X (by simpa using ht) hyEndSz
      (by simpa using hyEndPsi)
  | s + 1, t, ht, yt, yEnd, hyt, hyEnd, hcyt, hcyEnd, env, hytVal, hyEndPsi => by
    let n := X.length
    rw [expStep_succ, ← Nat.add_assoc] at ht hyEndPsi
    set tMid := t + expStep s
    let len := 2 * n + 3 * P.r + 5
    let vMid := specialColorVal P X tMid
    have hvMidSz : vMid.Sized n P.r := specialColorVal_sized P X tMid
    have hvMidLen : vMid.toList.length = len := length_colorVal_toList hvMidSz
    rw [phiIter_succ]
    dsimp only
    rw [eval_baExs_iff]
    let envV := setVarTuple env .v (s + 1) vMid.toList
    refine ⟨envV, fun v hv ↦ setVarTuple_outside env .v (s + 1) vMid.toList (hvMidLen ▸ hv), ?_⟩
    rw [eval_baAlls_iff]
    intro envA hAout
    rw [eval_baAlls_iff]
    intro envB hBout
    rw [BAFormula.eval_imp]
    intro hspring
    have heq_envB_env (v : BAVar)
        (hlvl : (v.kind = .v ∨ v.kind = .a ∨ v.kind = .b) → s + 1 < v.idx1)
        (_ : v.kind ≠ .u ∧ v.kind ≠ .w ∧ v.kind ≠ .g ∧ v.kind ≠ .h) :
        envB v = env v := by
      have hnb : v ∉ varTuple .b (s + 1) len := by
        rw [mem_varTuple_iff]
        rintro ⟨hk, hi, _⟩
        exact Nat.lt_irrefl (s + 1) (hi ▸ hlvl (Or.inr (Or.inr hk)))
      have hna : v ∉ varTuple .a (s + 1) len := by
        rw [mem_varTuple_iff]
        rintro ⟨hk, hi, _⟩
        exact Nat.lt_irrefl (s + 1) (hi ▸ hlvl (Or.inr (Or.inl hk)))
      have hnv : v ∉ varTuple .v (s + 1) vMid.toList.length := by
        rw [mem_varTuple_iff]
        rintro ⟨hk, hi, _⟩
        exact Nat.lt_irrefl (s + 1) (hi ▸ hlvl (Or.inl hk))
      rw [hBout v hnb, hAout v hna]
      exact setVarTuple_outside env .v (s + 1) vMid.toList hnv
    have hytB : yt.evalVal envB = specialColorVal P X t :=
      (evalVal_eq_of_levelClean hcyt heq_envB_env).trans hytVal
    have hyEndB : yEnd.evalVal envB = yEnd.evalVal env :=
      evalVal_eq_of_levelClean hcyEnd heq_envB_env
    have hvValB : (varTermTuple .v (s + 1) len).map (BATerm.eval envB) = vMid.toList := by
      have h1 : (varTermTuple .v (s + 1) len).map (BATerm.eval envB) =
          (varTermTuple .v (s + 1) len).map (BATerm.eval envA) :=
        map_eval_varTermTuple_congr fun j _ ↦ hBout _ (by simp [mem_varTuple_iff])
      have h2 : (varTermTuple .v (s + 1) len).map (BATerm.eval envA) =
          (varTermTuple .v (s + 1) len).map (BATerm.eval envV) :=
        map_eval_varTermTuple_congr fun j _ ↦ hAout _ (by simp [mem_varTuple_iff])
      rw [h1, h2, ← map_var_varTuple]
      simpa [hvMidLen] using map_eval_varTuple_setVarTuple env .v (s + 1) vMid.toList
    let aCol := colorVarsOfFlat n P.r (varTermTuple .a (s + 1) len)
    let bCol := colorVarsOfFlat n P.r (varTermTuple .b (s + 1) len)
    have haSz : aCol.Sized n P.r := colorVarsOfFlat_sized (by simp [len])
    have hbSz : bCol.Sized n P.r := colorVarsOfFlat_sized (by simp [len])
    have haCl : aCol.LevelClean s := by
      intro term hterm
      have hmem := mem_of_mem_toList_colorVarsOfFlat hterm
      rw [mem_varTermTuple_iff] at hmem
      obtain ⟨_, _, rfl⟩ := hmem
      simp [TermLevelClean]
    have hbCl : bCol.LevelClean s := by
      intro term hterm
      have hmem := mem_of_mem_toList_colorVarsOfFlat hterm
      rw [mem_varTermTuple_iff] at hmem
      obtain ⟨_, _, rfl⟩ := hmem
      simp [TermLevelClean]
    have hexpS : 0 < expStep s := expStep_pos s
    simp only [BAFormula.eval_disj, BAFormula.eval_conj] at hspring
    rcases hspring with ⟨hleftA, hleftB⟩ | ⟨hrightA, hrightB⟩
    · rw [eval_baTupleEq (by simp [length_colorVars_toList hyt]),
        map_eval_toList_eq_evalVal_toList, hytB] at hleftA
      rw [eval_baTupleEq (by simp), hvValB] at hleftB
      have haEval : aCol.evalVal envB = specialColorVal P X t :=
        evalVal_colorVarsOfFlat (specialColorVal_sized P X t) hleftA.symm
      have hbEval : bCol.evalVal envB = vMid :=
        evalVal_colorVarsOfFlat hvMidSz hleftB.symm
      refine phiIter_forward_val P X s t (by omega) haSz hbSz haCl hbCl envB haEval ?_
      rw [hbEval]
      exact specialColorVal_psiCfg P X (by omega)
    · rw [eval_baTupleEq (by simp), hvValB] at hrightA
      rw [eval_baTupleEq (by simp [length_colorVars_toList hyEnd]),
        map_eval_toList_eq_evalVal_toList, hyEndB] at hrightB
      have haEval : aCol.evalVal envB = vMid :=
        evalVal_colorVarsOfFlat hvMidSz hrightA.symm
      have hyEndSz' : (yEnd.evalVal env).Sized n P.r := by
        obtain ⟨hx, hq, hz, hd, hf⟩ := hyEnd
        rw [ColorVal.sized_iff]
        simp [n, hx, hq, hz, hd, hf]
      have hbEval : bCol.evalVal envB = yEnd.evalVal env :=
        evalVal_colorVarsOfFlat hyEndSz' hrightB
      refine phiIter_forward_val P X s tMid ht haSz hbSz haCl hbCl envB haEval ?_
      rwa [hbEval]

/-- **Proposition 4(i) (, `main.tex:1132-1137`)**: for all `t, s ≥ 0` with
`t + e(s) ≤ T`, there exist special values of `ŷ_t` making `Ψ K(t)(ŷ_t)` true and making
`Ψ K(t + e(s))(ŷ_{t+e(s)}) → Φ^(s)(P)(ŷ_t, ŷ_{t+e(s)})` hold for all `ŷ_{t+e(s)}`. -/
theorem proposition_4_i {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (X : List A) (s t : ℕ)
    (ht : t + expStep s ≤ expStep X.length) :
    let n := X.length
    let yt := basicColorVars n P.r t
    let ytEnd := basicColorVars n P.r (t + expStep s)
    ∃ env₀ : BAVar → Bool,
      (psiCfg P n (runSingleCfg P X t) yt).Eval env₀ ∧
        ∀ env₁ : BAVar → Bool,
          (∀ v, v ∉ basicVarList n P.r (t + expStep s) → env₁ v = env₀ v) →
            (psiCfg P n (runSingleCfg P X (t + expStep s)) ytEnd).Eval env₁ →
              (phiIter P n s yt ytEnd).Eval env₁ := by
  dsimp only
  set n := X.length
  have hexpPos : 0 < expStep s := expStep_pos s
  have htlt : t < expStep n := by omega
  let env₀ := setBasicColor (fun _ ↦ false) t (specialColorVal P X t)
  have hsz₀ := specialColorVal_sized P X t
  have hval₀ : (basicColorVars n P.r t).evalVal env₀ = specialColorVal P X t :=
    evalVal_basicColorVars_setBasicColor (fun _ ↦ false) hsz₀
  refine ⟨env₀, ?_, ?_⟩
  · rw [eval_psiCfg_iff P n _ (basicColorVars_sized n P.r t), hval₀]
    exact specialColorVal_psiCfg P X htlt
  · intro env₁ hout hpsiEnd
    have hne : t ≠ t + expStep s := by omega
    have hyt₁ : (basicColorVars n P.r t).evalVal env₁ = specialColorVal P X t := by
      rw [← hval₀]
      have hcongr (k : BAVarKind) (len : ℕ) :
          (varTermTuple k t len).map (BATerm.eval env₁) =
            (varTermTuple k t len).map (BATerm.eval env₀) :=
        map_eval_varTermTuple_congr fun j _ ↦
          hout ⟨k, t, j⟩ (not_mem_basicVarList_of_idx1_ne hne)
      exact ColorVal.ext (hcongr .x _) (hcongr .q _) (hcongr .z _) (hcongr .d _) (hcongr .f _)
    rw [eval_psiCfg_iff P n _ (basicColorVars_sized n P.r (t + expStep s))] at hpsiEnd
    exact phiIter_forward_val P X s t ht (basicColorVars_sized n P.r t)
      (basicColorVars_sized n P.r (t + expStep s)) (basicColorVars_levelClean s n P.r t)
      (basicColorVars_levelClean s n P.r (t + expStep s)) env₁ hyt₁ hpsiEnd

/-- **Soundness direction of Proposition 4(ii) (, `main.tex:1139-1143`)**: if
`([Ψ K(t)(ŷ_t) ∧ Φ^(s)(P)(ŷ_t, ŷ_{t+e(s)})] → Ψ L(ŷ_{t+e(s)}))` is identically true over `ℬ`, then
`L` agrees with `K(t + e(s))` on state, head, and all cells `0 ≤ μ ≤ T`. -/
theorem proposition_4_ii_soundness {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (X : List A)
    (s t : ℕ) (ht : t + expStep s ≤ expStep X.length) (L : SingleTapeCfg A)
    (hLstate : L.state < 2 ^ (P.r + 1)) (hLhead : L.head ≤ expStep X.length)
    (hvalid :
      let n := X.length
      let yt := basicColorVars n P.r t
      let ytEnd := basicColorVars n P.r (t + expStep s)
      (BAFormula.imp (.conj (psiCfg P n (runSingleCfg P X t) yt) (phiIter P n s yt ytEnd))
        (psiCfg P n L ytEnd)).Valid) :
    let ktEnd := runSingleCfg P X (t + expStep s)
    L.state = ktEnd.state ∧ L.head = ktEnd.head ∧
      ∀ mu ≤ expStep X.length, L.tape mu = ktEnd.tape mu := by
  dsimp only at hvalid ⊢
  obtain ⟨_, hheadEnd, _, hstEnd⟩ := runSingleCfg_invariants P X (t + expStep s)
  set n := X.length
  set ktEnd := runSingleCfg P X (t + expStep s)
  have hexpPos : 0 < expStep s := expStep_pos s
  have hne : t ≠ t + expStep s := by omega
  have hpow := expStep_lt_two_pow_succ n
  obtain ⟨env₀, hpsi₀, hphi₀⟩ := proposition_4_i P X s t ht
  have hprobe (mu : ℕ) (hmu : mu ≤ expStep n) : PsiCfgVal P n L (probeColorVal P n ktEnd mu) := by
    let valEnd := probeColorVal P n ktEnd mu
    let env₁ := setBasicColor env₀ (t + expStep s) valEnd
    have hszEnd := probeColorVal_sized P n ktEnd mu
    have hout : ∀ v, v ∉ basicVarList n P.r (t + expStep s) → env₁ v = env₀ v :=
      fun v hv ↦ setBasicColor_outside env₀ hszEnd hv
    have hyt_eq : (basicColorVars n P.r t).evalVal env₁ = (basicColorVars n P.r t).evalVal env₀ :=
      evalVal_basicColorVars_setBasicColor_ne env₀ valEnd hne.symm
    have hytEnd_eq : (basicColorVars n P.r (t + expStep s)).evalVal env₁ = valEnd :=
      evalVal_basicColorVars_setBasicColor env₀ hszEnd
    have hpsi_t : (psiCfg P n (runSingleCfg P X t) (basicColorVars n P.r t)).Eval env₁ := by
      rw [eval_psiCfg_iff P n _ (basicColorVars_sized n P.r t), hyt_eq,
        ← eval_psiCfg_iff P n _ (basicColorVars_sized n P.r t)]
      exact hpsi₀
    have hpsi_ktEnd : (psiCfg P n ktEnd (basicColorVars n P.r (t + expStep s))).Eval env₁ := by
      rw [eval_psiCfg_iff P n _ (basicColorVars_sized n P.r (t + expStep s)), hytEnd_eq]
      exact probeColorVal_psiCfg P n ktEnd hmu
    have hphi := hphi₀ env₁ hout hpsi_ktEnd
    have hpsiL := hvalid env₁ ⟨hpsi_t, hphi⟩
    rwa [eval_psiCfg_iff P n L (basicColorVars_sized n P.r (t + expStep s)), hytEnd_eq] at hpsiL
  have hp0 := hprobe 0 (Nat.zero_le _)
  refine ⟨?_, ?_, ?_⟩
  · have hbL := bitsToNat_natToBits_of_lt hLstate
    have hbK := bitsToNat_natToBits_of_lt hstEnd
    rw [← hbL, ← hbK]
    exact congrArg bitsToNat hp0.2.1.symm
  · have hbL := bitsToNat_natToBits_of_lt (len := n + 1) (m := L.head) (by omega)
    have hbK := bitsToNat_natToBits_of_lt (len := n + 1) (m := ktEnd.head) (by omega)
    rw [← hbL, ← hbK]
    exact congrArg bitsToNat hp0.2.2.1.symm
  · intro mu hmu
    have hpm := hprobe mu hmu
    exact P.symCode_injective (hpm.2.2.2 mu hmu rfl).symm

/-! ### Soundness direction of Proposition 5 (, `main.tex:1312-1315`) -/

private theorem specialColorVal_zero_chiInit {A : Type*} [DecidableEq A] (P : SingleTapeTM A)
    (X : List A) {env : BAVar → Bool}
    (hy0 : (basicColorVars X.length P.r 0).evalVal env = specialColorVal P X 0) :
    (chiInit P X (basicColorVars X.length P.r 0)).Eval env := by
  have h1head : (runSingleCfg P X 1).head ≤ 1 := (runSingleCfg_invariants P X 1).2.1
  let n := X.length
  let y0 := basicColorVars n P.r 0
  have hpow : 1 < 2 ^ (n + 1) := by
    have : 2 ^ 1 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hnlt : n < 2 ^ (n + 1) := by
    have := Nat.lt_two_pow_self (n := n + 1)
    omega
  rw [eval_chiInit_raw_iff]
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [eval_piTimer_iff,
      eval_baTupleEq (by simp [P.symCode_len]),
      eval_baTupleEq (by simp),
      eval_baTupleEq (by simp),
      map_eval_boolTerm, map_eval_natToTermTuple, map_eval_natToTermTuple]
    exact ⟨congrArg ColorVal.d hy0, congrArg ColorVal.q hy0, congrArg ColorVal.z hy0⟩
  · rw [eval_baBigConj]
    simp only [List.mem_map, List.mem_range]
    rintro _ ⟨eta, heta, rfl⟩
    rw [eval_psiClause_iff,
      eval_baTupleEq (by simp),
      eval_baTupleEq (by simp [P.symCode_len]),
      map_eval_natToTermTuple, map_eval_boolTerm]
    intro hxEq
    have hx1 : (y0.evalVal env).x = natToBits (n + 1) (runSingleCfg P X 1).head :=
      congrArg ColorVal.x hy0
    have hheadEq : (runSingleCfg P X 1).head = eta := by
      have hb1 := bitsToNat_natToBits_of_lt (len := n + 1) (m := (runSingleCfg P X 1).head)
        (by omega)
      have hb2 := bitsToNat_natToBits_of_lt (len := n + 1) (m := eta)
        (by dsimp only [n] at hnlt ⊢; omega)
      rw [← hb1, ← hb2]
      exact congrArg bitsToNat (hx1.symm.trans hxEq)
    refine (congrArg ColorVal.f hy0).trans ?_
    dsimp only [specialColorVal]
    rw [Nat.zero_add, hheadEq]
    rfl
  · rw [eval_baAlls_iff]
    intro envU hUout hlt
    have hy0U : y0.evalVal envU = specialColorVal P X 0 :=
      (evalVal_eq_of_clean (basicColorVars_clean n P.r 0) fun v hv ↦
        hUout v fun hm ↦ hv.1 (mem_varTuple_iff.mp hm).1).trans hy0
    rw [eval_baTupleLt (by simp), map_eval_natToTermTuple, bitsToNat_natToBits_of_lt hnlt] at hlt
    rw [eval_psiClause_iff, eval_baTupleEq (by simp),
      eval_baTupleEq (by simp [P.symCode_len]), map_eval_boolTerm]
    intro hxEq
    have hx1 : y0.x.map (BATerm.eval envU) = natToBits (n + 1) (runSingleCfg P X 1).head :=
      congrArg ColorVal.x hy0U
    have huVal : bitsToNat ((varTermTuple .u 0 (X.length + 1)).map (BATerm.eval envU)) =
        (runSingleCfg P X 1).head := by
      rw [← hxEq, hx1, bitsToNat_natToBits_of_lt (by omega)]
    rw [huVal] at hlt
    have hn0 : X.length = 0 ∧ (runSingleCfg P X 1).head = 1 := by dsimp only [n] at hlt; omega
    refine (congrArg ColorVal.f hy0U).trans ?_
    dsimp only [specialColorVal]
    rw [Nat.zero_add, hn0.2]
    have hX0 : ¬(0 < X.length) := by omega
    simp [hX0]

private theorem eval_baTupleEq_congr {xs ys : List BATerm} {e₁ e₂ : BAVar → Bool}
    (hx : xs.map (BATerm.eval e₁) = xs.map (BATerm.eval e₂))
    (hy : ys.map (BATerm.eval e₁) = ys.map (BATerm.eval e₂)) :
    (baTupleEq xs ys).Eval e₁ ↔ (baTupleEq xs ys).Eval e₂ := by
  induction xs generalizing ys with
  | nil => simp
  | cons a as ih =>
    cases ys with
    | nil => simp
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at hx hy
      cases as with
      | nil =>
        cases bs with
        | nil => simp [hx.1, hy.1]
        | cons b' bs' =>
          have h1 : baTupleEq [a] (b :: b' :: bs') = .eq a b := rfl
          rw [h1]
          simp [hx.1, hy.1]
      | cons a' as' =>
        cases bs with
        | nil =>
          have h1 : baTupleEq (a :: a' :: as') [b] = .eq a b := rfl
          rw [h1]
          simp [hx.1, hy.1]
        | cons b' bs' =>
          simp only [baTupleEq_cons_cons_cons, BAFormula.eval_conj, BAFormula.eval_eq, hx.1, hy.1,
            ih hx.2 hy.2]

private theorem thetaSpring_unchanged {len n j s : ℕ} {y0 yT : ColorVars}
    (hy0 : y0.LevelClean s) (hyT : yT.LevelClean s)
    (hjs : s < j) {e₁ e₂ : BAVar → Bool}
    (heq : ∀ v : BAVar, ((v.kind = .v ∨ v.kind = .a ∨ v.kind = .b) → s < v.idx1) → e₁ v = e₂ v) :
    (thetaSpring len n y0 yT j).Eval e₁ ↔ (thetaSpring len n y0 yT j).Eval e₂ := by
  have hnextA :
      (if j = n then y0.toList else varTermTuple .a (j + 1) len).map (BATerm.eval e₁) =
        (if j = n then y0.toList else varTermTuple .a (j + 1) len).map (BATerm.eval e₂) := by
    split_ifs
    · rw [map_eval_toList_eq_evalVal_toList, map_eval_toList_eq_evalVal_toList,
        evalVal_eq_of_levelClean hy0 fun v hv _ ↦ heq v hv]
    · exact map_eval_varTermTuple_congr fun _ _ ↦ heq _ fun _ ↦ by dsimp only; omega
  have hnextB :
      (if j = n then yT.toList else varTermTuple .b (j + 1) len).map (BATerm.eval e₁) =
        (if j = n then yT.toList else varTermTuple .b (j + 1) len).map (BATerm.eval e₂) := by
    split_ifs
    · rw [map_eval_toList_eq_evalVal_toList, map_eval_toList_eq_evalVal_toList,
        evalVal_eq_of_levelClean hyT fun v hv _ ↦ heq v hv]
    · exact map_eval_varTermTuple_congr fun _ _ ↦ heq _ fun _ ↦ by dsimp only; omega
  have hvEq : (varTermTuple .v j len).map (BATerm.eval e₁) =
      (varTermTuple .v j len).map (BATerm.eval e₂) :=
    map_eval_varTermTuple_congr fun _ _ ↦ heq _ fun _ ↦ hjs
  have haEq : (varTermTuple .a j len).map (BATerm.eval e₁) =
      (varTermTuple .a j len).map (BATerm.eval e₂) :=
    map_eval_varTermTuple_congr fun _ _ ↦ heq _ fun _ ↦ hjs
  have hbEq : (varTermTuple .b j len).map (BATerm.eval e₁) =
      (varTermTuple .b j len).map (BATerm.eval e₂) :=
    map_eval_varTermTuple_congr fun _ _ ↦ heq _ fun _ ↦ hjs
  rw [eval_thetaSpring_iff, eval_thetaSpring_iff]
  dsimp only
  rw [eval_baTupleEq_congr hnextA haEq, eval_baTupleEq_congr hvEq hbEq,
    eval_baTupleEq_congr hvEq haEq, eval_baTupleEq_congr hbEq hnextB]

/-- **Soundness direction of Proposition 5 (, `main.tex:1312-1315`)**: if the closed
sentence `Ω(X, P)` is identically true over `ℬ`, then `P` accepts `X` within `T = 2^|X|` steps. -/
theorem proposition_5_soundness {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (X : List A)
    (hvalid : (omegaSentence P X).Valid) :
    singleAcceptsWithin P X (expStep X.length) := by
  set n := X.length
  set T := expStep n
  set len := 2 * n + 3 * P.r + 5
  let yStar : ℕ → ColorVal := fun t ↦
    if t < T then specialColorVal P X t else probeColorVal P n (runSingleCfg P X T) 0
  have hyStarSz (t : ℕ) : (yStar t).Sized n P.r := by
    dsimp only [yStar]
    split_ifs
    · exact specialColorVal_sized P X t
    · exact probeColorVal_sized P n _ 0
  have hyStarPsi (t : ℕ) (ht : t ≤ T) : PsiCfgVal P n (runSingleCfg P X t) (yStar t) := by
    dsimp only [yStar]
    split_ifs with hlt
    · exact specialColorVal_psiCfg P X hlt
    · have htEq : t = T := by omega
      subst htEq
      exact probeColorVal_psiCfg P n _ (Nat.zero_le _)
  have hyStarStep (t : ℕ) (ht : t < T) :
      ∀ ins ∈ P.fullInstrs, PhiInstrVal P n ins (yStar t) (yStar (t + 1)) := by
    have h0 : yStar t = specialColorVal P X t := by simp [yStar, ht]
    rw [h0]
    exact specialColorVal_phiZero_of_psiCfg P X ht (hyStarSz (t + 1))
      (hyStarPsi (t + 1) (by omega))
  let envBase :=
    setBasicColor (setBasicColor (fun _ ↦ false) 0 (yStar 0)) T (yStar T)
  have hTpos : 0 < T := expStep_pos n
  have hy0Val : (basicColorVars n P.r 0).evalVal envBase = specialColorVal P X 0 := by
    dsimp only [envBase]
    rw [evalVal_basicColorVars_setBasicColor_ne _ _ (by omega : T ≠ 0),
      evalVal_basicColorVars_setBasicColor _ (hyStarSz 0)]
    simp [yStar, hTpos]
  have hyTVal : (basicColorVars n P.r T).evalVal envBase = yStar T :=
    evalVal_basicColorVars_setBasicColor _ (hyStarSz T)
  have hchi0 : (chiInit P X (basicColorVars n P.r 0)).Eval envBase :=
    specialColorVal_zero_chiInit P X hy0Val
  have hsim :
      (if n = 0 then
        phiZero P n (basicColorVars n P.r 0) (basicColorVars n P.r T)
      else
        wrapSpringQuantifiers len n
          (.imp (baBigConj ((List.range n).map fun i ↦
              thetaSpring len n (basicColorVars n P.r 0) (basicColorVars n P.r T) (i + 1)))
            (phiZero P n
              (if n = 0 then basicColorVars n P.r 0
               else colorVarsOfFlat n P.r (varTermTuple .a 1 len))
              (if n = 0 then basicColorVars n P.r T
               else colorVarsOfFlat n P.r (varTermTuple .b 1 len))))).Eval envBase := by
    by_cases hn0 : n = 0
    · rw [ite_eq_left hn0]
      have h0 : (basicColorVars n P.r 0).evalVal envBase = yStar 0 := by
        rw [hy0Val]
        simp [yStar, hTpos]
      have hT1 : T = 1 := by simp [T, hn0]
      rw [eval_phiZero_iff P n (basicColorVars_sized n P.r 0) (basicColorVars_sized n P.r T)
        (basicColorVars_clean n P.r 0) (basicColorVars_clean n P.r T), h0, hyTVal, hT1]
      exact hyStarStep 0 (by omega)
    · simp only [hn0, ↓reduceIte]
      let y0 := basicColorVars n P.r 0
      let yT := basicColorVars n P.r T
      let thetas := (List.range n).map fun i ↦ thetaSpring len n y0 yT (i + 1)
      let a1Col := colorVarsOfFlat n P.r (varTermTuple .a 1 len)
      let b1Col := colorVarsOfFlat n P.r (varTermTuple .b 1 len)
      have hrec :
          ∀ s ≤ n, ∀ env : BAVar → Bool,
            ((∃ j, s < j ∧ j ≤ n ∧ ¬(thetaSpring len n y0 yT j).Eval env) ∨
              ∃ t, t + expStep s ≤ T ∧
                (if s = n then y0.toList else varTermTuple .a (s + 1) len).map (BATerm.eval env) =
                  (yStar t).toList ∧
                (if s = n then yT.toList else varTermTuple .b (s + 1) len).map (BATerm.eval env) =
                  (yStar (t + expStep s)).toList) →
            (wrapSpringQuantifiers len s
              (.imp (baBigConj thetas) (phiZero P n a1Col b1Col))).Eval env := by
        intro s hs
        induction s with
        | zero =>
          intro env hcase
          rw [wrapSpringQuantifiers_zero, BAFormula.eval_imp, eval_baBigConj]
          intro hallTh
          rcases hcase with ⟨j, hj0, hjn, hnotj⟩ | ⟨t, ht, ha1, hb1⟩
          · exfalso
            apply hnotj
            refine hallTh _ ?_
            rw [List.mem_map]
            exact ⟨j - 1, List.mem_range.mpr (by omega), by congr 1; omega⟩
          · simp only [Nat.ne_of_lt (Nat.pos_of_ne_zero hn0), ↓reduceIte, Nat.zero_add] at ha1 hb1
            have ha1Val : a1Col.evalVal env = yStar t :=
              evalVal_colorVarsOfFlat (hyStarSz t) ha1
            have hb1Val : b1Col.evalVal env = yStar (t + 1) :=
              evalVal_colorVarsOfFlat (hyStarSz (t + 1)) (by simpa using hb1)
            rw [eval_phiZero_iff P n
              (colorVarsOfFlat_sized (by simp [len]))
              (colorVarsOfFlat_sized (by simp [len]))
              (colorVarsOfFlat_varTermTuple_a_clean n P.r 1 len)
              (colorVarsOfFlat_varTermTuple_b_clean n P.r 1 len), ha1Val, hb1Val]
            exact hyStarStep t (by simpa using ht)
        | succ s ih =>
          intro env hcase
          rw [wrapSpringQuantifiers_succ, eval_baExs_iff]
          rcases hcase with ⟨j, hjs, hjn, hnotj⟩ | ⟨t, ht, haNext, hbNext⟩
          · refine ⟨env, fun _ _ ↦ rfl, ?_⟩
            rw [eval_baAlls_iff]
            intro envA hAout
            rw [eval_baAlls_iff]
            intro envB hBout
            refine ih (by omega) envB (Or.inl ⟨j, by omega, hjn, ?_⟩)
            rw [← thetaSpring_unchanged (basicColorVars_levelClean (s + 1) n P.r 0)
              (basicColorVars_levelClean (s + 1) n P.r T) hjs (e₁ := env) (e₂ := envB)]
            · exact hnotj
            · intro v hv
              have hnb : v ∉ varTuple .b (s + 1) len := by
                rw [mem_varTuple_iff]
                rintro ⟨hk, hi, _⟩
                exact Nat.lt_irrefl (s + 1) (hi ▸ hv (Or.inr (Or.inr hk)))
              have hna : v ∉ varTuple .a (s + 1) len := by
                rw [mem_varTuple_iff]
                rintro ⟨hk, hi, _⟩
                exact Nat.lt_irrefl (s + 1) (hi ▸ hv (Or.inr (Or.inl hk)))
              rw [hBout v hnb, hAout v hna]
          · rw [expStep_succ, ← Nat.add_assoc] at ht hbNext
            let vMid := yStar (t + expStep s)
            have hvMidLen : vMid.toList.length = len := length_colorVal_toList (hyStarSz _)
            let envV := setVarTuple env .v (s + 1) vMid.toList
            refine ⟨envV, fun v hv ↦
              setVarTuple_outside env .v (s + 1) vMid.toList (hvMidLen ▸ hv), ?_⟩
            rw [eval_baAlls_iff]
            intro envA hAout
            rw [eval_baAlls_iff]
            intro envB hBout
            by_cases hth : (thetaSpring len n y0 yT (s + 1)).Eval envB
            · have heq_above (v : BAVar)
                  (hlvl : (v.kind = .v ∨ v.kind = .a ∨ v.kind = .b) → s + 1 < v.idx1) :
                  envB v = env v := by
                have hnb : v ∉ varTuple .b (s + 1) len := by
                  rw [mem_varTuple_iff]
                  rintro ⟨hk, hi, _⟩
                  exact Nat.lt_irrefl (s + 1) (hi ▸ hlvl (Or.inr (Or.inr hk)))
                have hna : v ∉ varTuple .a (s + 1) len := by
                  rw [mem_varTuple_iff]
                  rintro ⟨hk, hi, _⟩
                  exact Nat.lt_irrefl (s + 1) (hi ▸ hlvl (Or.inr (Or.inl hk)))
                have hnv : v ∉ varTuple .v (s + 1) vMid.toList.length := by
                  rw [mem_varTuple_iff]
                  rintro ⟨hk, hi, _⟩
                  exact Nat.lt_irrefl (s + 1) (hi ▸ hlvl (Or.inl hk))
                rw [hBout v hnb, hAout v hna]
                exact setVarTuple_outside env .v (s + 1) vMid.toList hnv
              have haNextB :
                  (if s + 1 = n then y0.toList else varTermTuple .a (s + 2) len).map
                    (BATerm.eval envB) = (yStar t).toList := by
                rw [← haNext]
                split_ifs
                · refine List.map_congr_left fun term hm ↦ ?_
                  rw [← map_var_basicVarList, List.mem_map] at hm
                  obtain ⟨v, hv, rfl⟩ := hm
                  rw [mem_basicVarList_iff] at hv
                  simp only [mem_varTuple_iff] at hv
                  rcases hv with ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ <;>
                    exact heq_above _ (by simp [hk])
                · exact map_eval_varTermTuple_congr fun _ _ ↦
                    heq_above _ fun _ ↦ by dsimp only; omega
              have hbNextB :
                  (if s + 1 = n then yT.toList else varTermTuple .b (s + 2) len).map
                    (BATerm.eval envB) = (yStar (t + expStep s + expStep s)).toList := by
                rw [← hbNext]
                split_ifs
                · refine List.map_congr_left fun term hm ↦ ?_
                  rw [← map_var_basicVarList, List.mem_map] at hm
                  obtain ⟨v, hv, rfl⟩ := hm
                  rw [mem_basicVarList_iff] at hv
                  simp only [mem_varTuple_iff] at hv
                  rcases hv with ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ <;>
                    exact heq_above _ (by simp [hk])
                · exact map_eval_varTermTuple_congr fun _ _ ↦
                    heq_above _ fun _ ↦ by dsimp only; omega
              have hvValB : (varTermTuple .v (s + 1) len).map (BATerm.eval envB) = vMid.toList := by
                have h1 : (varTermTuple .v (s + 1) len).map (BATerm.eval envB) =
                    (varTermTuple .v (s + 1) len).map (BATerm.eval envA) :=
                  map_eval_varTermTuple_congr fun _ _ ↦ hBout _ (by simp [mem_varTuple_iff])
                have h2 : (varTermTuple .v (s + 1) len).map (BATerm.eval envA) =
                    (varTermTuple .v (s + 1) len).map (BATerm.eval envV) :=
                  map_eval_varTermTuple_congr fun _ _ ↦ hAout _ (by simp [mem_varTuple_iff])
                rw [h1, h2, ← map_var_varTuple]
                simpa [hvMidLen] using
                  map_eval_varTuple_setVarTuple env .v (s + 1) vMid.toList
              have hlenNextA :
                  (if s + 1 = n then y0.toList else varTermTuple .a (s + 2) len).length = len := by
                split_ifs
                · exact length_colorVars_toList (basicColorVars_sized n P.r 0)
                · simp
              have hlenNextB :
                  (if s + 1 = n then yT.toList else varTermTuple .b (s + 2) len).length = len := by
                split_ifs
                · exact length_colorVars_toList (basicColorVars_sized n P.r T)
                · simp
              have hlenA1 : (varTermTuple .a (s + 1) len).length = len := by simp
              have hlenV1 : (varTermTuple .v (s + 1) len).length = len := by simp
              have hlenB1 : (varTermTuple .b (s + 1) len).length = len := by simp
              rw [eval_thetaSpring_iff] at hth
              dsimp only at hth
              have hsn_lt : s ≠ n := by omega
              rcases hth with ⟨hl1, hl2⟩ | ⟨hr1, hr2⟩
              · rw [eval_baTupleEq (hlenNextA.trans hlenA1.symm), haNextB] at hl1
                rw [eval_baTupleEq (hlenV1.trans hlenB1.symm), hvValB] at hl2
                refine ih (by omega) envB (Or.inr ⟨t, by omega, ?_, ?_⟩)
                · simp only [hsn_lt, ↓reduceIte]; exact hl1.symm
                · simp only [hsn_lt, ↓reduceIte]; exact hl2.symm
              · rw [eval_baTupleEq (hlenV1.trans hlenA1.symm), hvValB] at hr1
                rw [eval_baTupleEq (hlenB1.trans hlenNextB.symm), hbNextB] at hr2
                refine ih (by omega) envB (Or.inr ⟨t + expStep s, ht, ?_, ?_⟩)
                · simp only [hsn_lt, ↓reduceIte]; exact hr1.symm
                · simp only [hsn_lt, ↓reduceIte]; exact hr2
            · exact ih (by omega) envB (Or.inl ⟨s + 1, Nat.lt_succ_self s, hs, hth⟩)
      refine hrec n le_rfl envBase (Or.inr ⟨0, by simp [T], ?_, ?_⟩)
      · simp only [↓reduceIte, map_eval_toList_eq_evalVal_toList, y0, hy0Val]
        simp [yStar, hTpos]
      · simp only [↓reduceIte, Nat.zero_add, map_eval_toList_eq_evalVal_toList, yT, hyTVal, T]
  have hsentence := hvalid envBase
  rw [eval_omegaSentence_iff] at hsentence
  dsimp only at hsentence
  rw [eval_baAlls_iff] at hsentence
  have h1 := hsentence envBase fun _ _ ↦ rfl
  rw [eval_baAlls_iff] at h1
  have h2 := h1 envBase fun _ _ ↦ rfl
  dsimp only [n, T, len] at hsim
  have hacc : (chiAccept P.r (basicColorVars n P.r T)).Eval envBase :=
    h2 ⟨hchi0, hsim⟩
  rw [eval_chiAccept_iff, eval_baTupleEq (by simp), map_eval_natToTermTuple] at hacc
  have hqEq : (yStar T).q = natToBits (P.r + 1) 1 :=
    (congrArg ColorVal.q hyTVal).symm.trans hacc
  have hqK : (yStar T).q = natToBits (P.r + 1) (runSingleCfg P X T).state := by
    simp [yStar]
    rfl
  have hstT : (runSingleCfg P X T).state < 2 ^ (P.r + 1) :=
    (runSingleCfg_invariants P X T).2.2.2
  have h1lt : 1 < 2 ^ (P.r + 1) := by
    have := maxStateIndex_lt_capacity P
    have := two_le_maxStateIndex P.instrs
    omega
  rw [singleAcceptsWithin_iff]
  have hbK := bitsToNat_natToBits_of_lt hstT
  have hb1 := bitsToNat_natToBits_of_lt h1lt
  exact hbK.symm.trans ((congrArg bitsToNat (hqK.symm.trans hqEq)).trans hb1)

end Papers.arxiv_1907_04521
