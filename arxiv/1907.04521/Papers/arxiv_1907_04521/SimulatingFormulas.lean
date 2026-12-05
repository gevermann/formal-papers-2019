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

public import PaperLib.ModelTheory.Semantics.EquivalenceRelativization
public import Papers.arxiv_1907_04521.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Simulating Formulas and Equivalence-Nontrivial Theories for `arXiv:1907.04521`

This module formalizes the simulating Boolean algebra formulas of Sections 4–6, their semantic
evaluation, symbol-length, closedness, and alphabet-uniform representation interfaces, and the
equivalence-nontrivial theory definitions of Section 7 of Ivan V. Latkin, *"The complexity of the
first-order theory of pure equality"* (`arXiv:1907.04521`):

* **Sections 4–6 (`main.tex:667-1310`)**: clauses $\psi_t$ (`psiClause`), timers $\pi_t$
  (`piTimer`), instruction formulas $\varphi(k)$ (`phiInstr`) built from $\Delta^{\mathrm{cop}}$
  (`deltaCop`), $\Gamma^{\mathrm{ret}}$ (`gammaRet`), and $\Delta^{\mathrm{wr}}$ (`deltaWr`),
  one-step formula $\Phi^{(0)}(P)$ (`phiZero`), recursive Stockmeyer–Meyer formula $\Phi^{(s)}(P)$
  (`phiIter`), configuration formula $\Psi L(t)$ (`psiCfg`), step simulation formulas
  $\Omega^{(0)}(X, P)$ (`omegaZero`) and $\Omega^{(s)}(X, P)$ (`omegaIter`), compact initial/accept
  formulas $\chi(0)$ (`chiInit`, `chiInitGuarded`) and $\chi(\omega)$ (`chiAccept`), the
  prenex-compressed sentence $\Omega(X, P)$ (`omegaSentence`, Eq. (1)), its closedness
  (`closed_omegaSentence`), and its alphabet-uniform builder (`UniformSingleTMInput`,
  `encodeSingleTMInput`, `buildOmegaUniform`, `buildOmegaUniform_eq_omegaSentence`).
* **Section 7 (`main.tex:1462-1608`)**: $\sim$-nontrivial and equational-nontrivial structures,
  classes, and theories (, recalled from `PaperLib.ModelTheory`).
-/

public section

open FirstOrder Language PaperLib

namespace Papers.arxiv_1907_04521

/-! ## Sections 4–6: Exact simulating formulas (`main.tex:667-1310`) -/

/-- Grouped tuple `ŷ_t = ⟨x̂_t, q̂_t, ẑ_t, d̂_t, f̂_t⟩` of free variables of color `t`
(`main.tex:852`). -/
structure ColorVars where
  /-- `(n + 1)`-tuple `x̂` encoding a cell address. -/
  x : List BATerm
  /-- `(r + 1)`-tuple `q̂` encoding the machine state. -/
  q : List BATerm
  /-- `(n + 1)`-tuple `ẑ` encoding the head address. -/
  z : List BATerm
  /-- `(r + 1)`-tuple `d̂` encoding the scanned symbol. -/
  d : List BATerm
  /-- `(r + 1)`-tuple `f̂` encoding the symbol at cell `x̂`. -/
  f : List BATerm

/-- Standard basic variables `ŷ_t = ⟨x̂_t, q̂_t, ẑ_t, d̂_t, f̂_t⟩` at step color `t`
(`main.tex:683-747`). -/
@[expose]
def basicColorVars (n r t : ℕ) : ColorVars where
  x := varTermTuple .x t (n + 1)
  q := varTermTuple .q t (r + 1)
  z := varTermTuple .z t (n + 1)
  d := varTermTuple .d t (r + 1)
  f := varTermTuple .f t (r + 1)

@[simp] theorem basicColorVars_x (n r t : ℕ) :
    (basicColorVars n r t).x = varTermTuple .x t (n + 1) := by rfl
@[simp] theorem basicColorVars_q (n r t : ℕ) :
    (basicColorVars n r t).q = varTermTuple .q t (r + 1) := by rfl
@[simp] theorem basicColorVars_z (n r t : ℕ) :
    (basicColorVars n r t).z = varTermTuple .z t (n + 1) := by rfl
@[simp] theorem basicColorVars_d (n r t : ℕ) :
    (basicColorVars n r t).d = varTermTuple .d t (r + 1) := by rfl
@[simp] theorem basicColorVars_f (n r t : ℕ) :
    (basicColorVars n r t).f = varTermTuple .f t (r + 1) := by rfl

/-- Flatten `ColorVars` into a single `(2n + 3r + 5)`-list of terms (`main.tex:855`). -/
@[expose]
def ColorVars.toList (y : ColorVars) : List BATerm :=
  y.x ++ y.q ++ y.z ++ y.d ++ y.f

@[simp]
theorem ColorVars.toList_mk (x q z d f : List BATerm) :
    (ColorVars.mk x q z d f).toList = x ++ q ++ z ++ d ++ f := by rfl

theorem ColorVars.length_toList (y : ColorVars) :
    y.toList.length = y.x.length + y.q.length + y.z.length + y.d.length + y.f.length := by
  simp [ColorVars.toList]; omega

theorem ColorVars.mem_toList_iff {y : ColorVars} {t : BATerm} :
    t ∈ y.toList ↔ t ∈ y.x ∨ t ∈ y.q ∨ t ∈ y.z ∨ t ∈ y.d ∨ t ∈ y.f := by
  simp only [ColorVars.toList, List.mem_append]
  tauto

theorem ColorVars.mem_toList_of_mem_x {y : ColorVars} {t : BATerm} (h : t ∈ y.x) :
    t ∈ y.toList := ColorVars.mem_toList_iff.mpr (Or.inl h)
theorem ColorVars.mem_toList_of_mem_q {y : ColorVars} {t : BATerm} (h : t ∈ y.q) :
    t ∈ y.toList := ColorVars.mem_toList_iff.mpr (Or.inr (Or.inl h))
theorem ColorVars.mem_toList_of_mem_z {y : ColorVars} {t : BATerm} (h : t ∈ y.z) :
    t ∈ y.toList := ColorVars.mem_toList_iff.mpr (Or.inr (Or.inr (Or.inl h)))
theorem ColorVars.mem_toList_of_mem_d {y : ColorVars} {t : BATerm} (h : t ∈ y.d) :
    t ∈ y.toList := ColorVars.mem_toList_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl h))))
theorem ColorVars.mem_toList_of_mem_f {y : ColorVars} {t : BATerm} (h : t ∈ y.f) :
    t ∈ y.toList := ColorVars.mem_toList_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr h))))

@[simp]
theorem ColorVars.map_toList {α : Type*} (f : BATerm → α) (y : ColorVars) :
    y.toList.map f = y.x.map f ++ y.q.map f ++ y.z.map f ++ y.d.map f ++ y.f.map f := by
  simp [ColorVars.toList]

/-- Slice a flat `(2n + 3r + 5)`-tuple of variables (such as `v̂_s, â_s, b̂_s` in Eq. (1),
`main.tex:1380-1386`) back into its five components `⟨x̂, q̂, ẑ, d̂, f̂⟩`. -/
@[expose]
def colorVarsOfFlat (n r : ℕ) (ts : List BATerm) : ColorVars where
  x := ts.take (n + 1)
  q := (ts.drop (n + 1)).take (r + 1)
  z := (ts.drop (n + 1 + (r + 1))).take (n + 1)
  d := (ts.drop (n + 1 + (r + 1) + (n + 1))).take (r + 1)
  f := (ts.drop (n + 1 + (r + 1) + (n + 1) + (r + 1))).take (r + 1)

@[simp] theorem colorVarsOfFlat_x (n r : ℕ) (ts : List BATerm) :
    (colorVarsOfFlat n r ts).x = ts.take (n + 1) := by rfl
@[simp] theorem colorVarsOfFlat_q (n r : ℕ) (ts : List BATerm) :
    (colorVarsOfFlat n r ts).q = (ts.drop (n + 1)).take (r + 1) := by rfl
@[simp] theorem colorVarsOfFlat_z (n r : ℕ) (ts : List BATerm) :
    (colorVarsOfFlat n r ts).z = (ts.drop (n + 1 + (r + 1))).take (n + 1) := by rfl
@[simp] theorem colorVarsOfFlat_d (n r : ℕ) (ts : List BATerm) :
    (colorVarsOfFlat n r ts).d = (ts.drop (n + 1 + (r + 1) + (n + 1))).take (r + 1) := by rfl
@[simp] theorem colorVarsOfFlat_f (n r : ℕ) (ts : List BATerm) :
    (colorVarsOfFlat n r ts).f =
      (ts.drop (n + 1 + (r + 1) + (n + 1) + (r + 1))).take (r + 1) := by rfl

theorem mem_of_mem_toList_colorVarsOfFlat {n r : ℕ} {ts : List BATerm} {t : BATerm}
    (ht : t ∈ (colorVarsOfFlat n r ts).toList) : t ∈ ts := by
  rw [ColorVars.mem_toList_iff] at ht
  rcases ht with ht | ht | ht | ht | ht
  · exact List.mem_of_mem_take ht
  · exact List.mem_of_mem_drop (List.mem_of_mem_take ht)
  · exact List.mem_of_mem_drop (List.mem_of_mem_take ht)
  · exact List.mem_of_mem_drop (List.mem_of_mem_take ht)
  · exact List.mem_of_mem_drop (List.mem_of_mem_take ht)

theorem toList_colorVarsOfFlat {n r : ℕ} {ts : List BATerm}
    (hts : ts.length = 2 * n + 3 * r + 5) :
    (colorVarsOfFlat n r ts).toList = ts := by
  rw [colorVarsOfFlat, ColorVars.toList_mk]
  rw [← List.take_add, ← List.take_add, ← List.take_add, ← List.take_add]
  exact List.take_of_length_le (by omega)

/-- Standard flat variable list of length `2n + 3r + 5` for basic color `t`. -/
@[expose]
def basicVarList (n r t : ℕ) : List BAVar :=
  varTuple .x t (n + 1) ++ varTuple .q t (r + 1) ++ varTuple .z t (n + 1) ++
    varTuple .d t (r + 1) ++ varTuple .f t (r + 1)

@[simp]
theorem length_basicVarList (n r t : ℕ) :
    (basicVarList n r t).length = 2 * n + 3 * r + 5 := by
  simp [basicVarList]; omega

@[simp]
theorem map_var_basicVarList (n r t : ℕ) :
    (basicVarList n r t).map BATerm.var = (basicColorVars n r t).toList := by
  simp [basicVarList, basicColorVars, ColorVars.toList]

theorem mem_basicVarList_iff {v : BAVar} {n r t : ℕ} :
    v ∈ basicVarList n r t ↔
      v ∈ varTuple .x t (n + 1) ∨ v ∈ varTuple .q t (r + 1) ∨ v ∈ varTuple .z t (n + 1) ∨
        v ∈ varTuple .d t (r + 1) ∨ v ∈ varTuple .f t (r + 1) := by
  simp only [basicVarList, List.mem_append]
  tauto

theorem not_mem_basicVarList_of_idx1_ne {v : BAVar} {n r t : ℕ} (h : v.idx1 ≠ t) :
    v ∉ basicVarList n r t := by
  rw [mem_basicVarList_iff]
  simp only [mem_varTuple_iff]
  omega

theorem tupleSymLen_basicVarList (n r t : ℕ) :
    tupleSymLen ((basicVarList n r t).map .var) =
      tupleSymLen (varTermTuple .x t (n + 1)) + tupleSymLen (varTermTuple .q t (r + 1)) +
        tupleSymLen (varTermTuple .z t (n + 1)) + tupleSymLen (varTermTuple .d t (r + 1)) +
        tupleSymLen (varTermTuple .f t (r + 1)) := by
  simp [basicVarList, List.map_append]; omega

/-- Clause (quasi-equation) `ψ_t(μ̂ → ε̂) ⇌ (x̂_t ≈ μ̂ → f̂_t ≈ ε̂)` (`main.tex:708-714`). -/
@[expose]
def psiClause (y : ColorVars) (mu eps : List BATerm) : BAFormula :=
  .imp (baTupleEq y.x mu) (baTupleEq y.f eps)

@[simp]
theorem symLen_psiClause (y : ColorVars) (mu eps : List BATerm) :
    (psiClause y mu eps).symLen = (baTupleEq y.x mu).symLen + (baTupleEq y.f eps).symLen + 3 := by
  rfl

@[simp]
theorem unindexedLen_psiClause (y : ColorVars) (mu eps : List BATerm) :
    (psiClause y mu eps).unindexedLen =
      (baTupleEq y.x mu).unindexedLen + (baTupleEq y.f eps).unindexedLen + 3 := by
  rfl

theorem eval_psiClause_iff {env : BAVar → Bool} {y : ColorVars} {mu eps : List BATerm} :
    (psiClause y mu eps).Eval env ↔ ((baTupleEq y.x mu).Eval env →
      (baTupleEq y.f eps).Eval env) := by
  rfl

/-- Timer (`π`-formula) `π_t(α̂, δ̂, ξ̂) ⇌ (d̂_t ≈ α̂ ∧ q̂_t ≈ δ̂ ∧ ẑ_t ≈ ξ̂)`
(`main.tex:723-731`). -/
@[expose]
def piTimer (y : ColorVars) (symBits stateBits headBits : List BATerm) : BAFormula :=
  .conj (baTupleEq y.d symBits) (.conj (baTupleEq y.q stateBits) (baTupleEq y.z headBits))

@[simp]
theorem symLen_piTimer (y : ColorVars) (symBits stateBits headBits : List BATerm) :
    (piTimer y symBits stateBits headBits).symLen =
      (baTupleEq y.d symBits).symLen +
        ((baTupleEq y.q stateBits).symLen + (baTupleEq y.z headBits).symLen + 3) + 3 := by
  rfl

@[simp]
theorem unindexedLen_piTimer (y : ColorVars) (symBits stateBits headBits : List BATerm) :
    (piTimer y symBits stateBits headBits).unindexedLen =
      (baTupleEq y.d symBits).unindexedLen +
        ((baTupleEq y.q stateBits).unindexedLen + (baTupleEq y.z headBits).unindexedLen + 3) +
        3 := by
  rfl

theorem eval_piTimer_iff {env : BAVar → Bool} {y : ColorVars}
    {symBits stateBits headBits : List BATerm} :
    (piTimer y symBits stateBits headBits).Eval env ↔
      (baTupleEq y.d symBits).Eval env ∧ (baTupleEq y.q stateBits).Eval env ∧
        (baTupleEq y.z headBits).Eval env := by
  rfl

/-- Target cell tuple `û_k(β)` after action `β` (`main.tex:788-791`): `((û_k)+1)₂` for `R`,
`((û_k)-1)₂` for `L`, and `û_k` for `β ∈ A`. -/
@[expose]
def stepAddrTerms {A : Type*} (u : List BATerm) (act : SingleAct A) : List BATerm :=
  match act with
  | .write _ => u
  | .moveR => baIncTuple u
  | .moveL => baDecTuple u

@[simp] theorem stepAddrTerms_write {A : Type*} (u : List BATerm) (b : A) :
    stepAddrTerms u (.write b) = u := by rfl
@[simp] theorem stepAddrTerms_moveR {A : Type*} (u : List BATerm) :
    stepAddrTerms u (.moveR : SingleAct A) = baIncTuple u := by rfl
@[simp] theorem stepAddrTerms_moveL {A : Type*} (u : List BATerm) :
    stepAddrTerms u (.moveL : SingleAct A) = baDecTuple u := by rfl

@[simp]
theorem length_stepAddrTerms {A : Type*} (u : List BATerm) (act : SingleAct A) :
    (stepAddrTerms u act).length = u.length := by
  cases act <;> simp

/-- Copy formula `Δ^{cop}(û_k(β))` (`main.tex:796-800`):
`∀ ŵ_k [¬(ŵ_k ≈ û_k(β)) → ∃ ĝ_k (ψ_t(ŵ_k → ĝ_k) ∧ ψ_{t+1}(ŵ_k → ĝ_k))]`. -/
@[expose]
def deltaCop (n r k : ℕ) (yt yt1 : ColorVars) (uBeta : List BATerm) : BAFormula :=
  let wVars := varTuple .w k (n + 1)
  let gVars := varTuple .g k (r + 1)
  let wTerms := wVars.map .var
  let gTerms := gVars.map .var
  baAlls wVars
    (.imp (.neg (baTupleEq wTerms uBeta))
      (baExs gVars (.conj (psiClause yt wTerms gTerms) (psiClause yt1 wTerms gTerms))))

theorem symLen_deltaCop (n r k : ℕ) (yt yt1 : ColorVars) (uBeta : List BATerm) :
    (deltaCop n r k yt yt1 uBeta).symLen =
      (baTupleEq (varTermTuple .w k (n + 1)) uBeta).symLen + 3 +
        ((psiClause yt (varTermTuple .w k (n + 1)) (varTermTuple .g k (r + 1))).symLen +
          (psiClause yt1 (varTermTuple .w k (n + 1)) (varTermTuple .g k (r + 1))).symLen + 3 +
          tupleSymLen (varTermTuple .g k (r + 1)) + 3 * (r + 1)) + 3 +
        tupleSymLen (varTermTuple .w k (n + 1)) + 3 * (n + 1) := by
  unfold deltaCop
  dsimp only
  rw [symLen_baAlls, BAFormula.symLen_imp, BAFormula.symLen_neg, symLen_baExs,
    BAFormula.symLen_conj]
  simp

theorem eval_deltaCop_raw_iff {env : BAVar → Bool} {n r k : ℕ} {yt yt1 : ColorVars}
    {uBeta : List BATerm} :
    (deltaCop n r k yt yt1 uBeta).Eval env ↔
      (baAlls (varTuple .w k (n + 1))
        (.imp (.neg (baTupleEq (varTermTuple .w k (n + 1)) uBeta))
          (baExs (varTuple .g k (r + 1))
            (.conj (psiClause yt (varTermTuple .w k (n + 1)) (varTermTuple .g k (r + 1)))
              (psiClause yt1 (varTermTuple .w k (n + 1)) (varTermTuple .g k (r + 1))))))).Eval
        env := by
  rfl

/-- Retrieval formula `Γ^{ret}(β)` (`main.tex:802-811`): `ψ_t(û_k(β) → ĥ_k)` if `β ∈ {R, L}`, and
`ĥ_k ≈ cβ` if `β ∈ A`. -/
@[expose]
def gammaRet {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (yt : ColorVars)
    (uBeta hTerms : List BATerm) (act : SingleAct A) : BAFormula :=
  match act with
  | .write b => baTupleEq hTerms ((P.symCode b).map boolTerm)
  | .moveR => psiClause yt uBeta hTerms
  | .moveL => psiClause yt uBeta hTerms

@[simp] theorem gammaRet_write {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (yt : ColorVars)
    (uBeta hTerms : List BATerm) (b : A) :
    gammaRet P yt uBeta hTerms (.write b) = baTupleEq hTerms ((P.symCode b).map boolTerm) := by rfl
@[simp] theorem gammaRet_moveR {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (yt : ColorVars)
    (uBeta hTerms : List BATerm) :
    gammaRet P yt uBeta hTerms .moveR = psiClause yt uBeta hTerms := by rfl
@[simp] theorem gammaRet_moveL {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (yt : ColorVars)
    (uBeta hTerms : List BATerm) :
    gammaRet P yt uBeta hTerms .moveL = psiClause yt uBeta hTerms := by rfl

/-- Write formula `Δ^{wr}(β) ⇌ ψ_{t+1}(û_k(β) → ĥ_k)` (`main.tex:813-816`). -/
@[expose]
def deltaWr (yt1 : ColorVars) (uBeta hTerms : List BATerm) : BAFormula :=
  psiClause yt1 uBeta hTerms

@[simp]
theorem symLen_deltaWr (yt1 : ColorVars) (uBeta hTerms : List BATerm) :
    (deltaWr yt1 uBeta hTerms).symLen = (psiClause yt1 uBeta hTerms).symLen := by
  rfl

theorem eval_deltaWr_iff {env : BAVar → Bool} {yt1 : ColorVars} {uBeta hTerms : List BATerm} :
    (deltaWr yt1 uBeta hTerms).Eval env ↔ (psiClause yt1 uBeta hTerms).Eval env := by
  rfl

/-- Formula `φ(k)(ŷ_t, ŷ_{t+1})` describing the `k`-th instruction `M(k) : q_i α → q_j β`
(`main.tex:769-773`). -/
@[expose]
def phiInstr {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (n k : ℕ) (ins : SingleInstr A)
    (yt yt1 : ColorVars) : BAFormula :=
  let uVars := varTuple .u k (n + 1)
  let hVars := varTuple .h k (P.r + 1)
  let uTerms := uVars.map .var
  let hTerms := hVars.map .var
  let uBeta := stepAddrTerms uTerms ins.act
  let cAlpha := (P.symCode ins.readSym).map boolTerm
  let iBits := natToTermTuple (P.r + 1) ins.srcState
  let jBits := natToTermTuple (P.r + 1) ins.dstState
  baAlls uVars
    (.imp (piTimer yt cAlpha iBits uTerms)
      (.conj (deltaCop n P.r k yt yt1 uBeta)
        (baAlls hVars
          (.imp (gammaRet P yt uBeta hTerms ins.act)
            (.conj (deltaWr yt1 uBeta hTerms) (piTimer yt1 hTerms jBits uBeta))))))

theorem symLen_phiInstr {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (n k : ℕ)
    (ins : SingleInstr A) (yt yt1 : ColorVars) :
    let uTerms := varTermTuple .u k (n + 1)
    let hTerms := varTermTuple .h k (P.r + 1)
    let uBeta := stepAddrTerms uTerms ins.act
    (phiInstr P n k ins yt yt1).symLen =
      (piTimer yt ((P.symCode ins.readSym).map boolTerm)
          (natToTermTuple (P.r + 1) ins.srcState) uTerms).symLen +
        ((deltaCop n P.r k yt yt1 uBeta).symLen +
          ((gammaRet P yt uBeta hTerms ins.act).symLen +
            ((deltaWr yt1 uBeta hTerms).symLen +
              (piTimer yt1 hTerms (natToTermTuple (P.r + 1) ins.dstState) uBeta).symLen + 3) +
            3 + tupleSymLen hTerms + 3 * (P.r + 1)) + 3) + 3 +
        tupleSymLen uTerms + 3 * (n + 1) := by
  dsimp only
  unfold phiInstr
  dsimp only
  rw [symLen_baAlls, BAFormula.symLen_imp, BAFormula.symLen_conj, symLen_baAlls,
    BAFormula.symLen_imp, BAFormula.symLen_conj]
  simp

theorem eval_phiInstr_raw_iff {A : Type*} [DecidableEq A] {env : BAVar → Bool}
    {P : SingleTapeTM A} {n k : ℕ} {ins : SingleInstr A} {yt yt1 : ColorVars} :
    (phiInstr P n k ins yt yt1).Eval env ↔
      let uVars := varTuple .u k (n + 1)
      let hVars := varTuple .h k (P.r + 1)
      let uTerms := varTermTuple .u k (n + 1)
      let hTerms := varTermTuple .h k (P.r + 1)
      let uBeta := stepAddrTerms uTerms ins.act
      (baAlls uVars
        (.imp (piTimer yt ((P.symCode ins.readSym).map boolTerm)
            (natToTermTuple (P.r + 1) ins.srcState) uTerms)
          (.conj (deltaCop n P.r k yt yt1 uBeta)
            (baAlls hVars
              (.imp (gammaRet P yt uBeta hTerms ins.act)
                (.conj (deltaWr yt1 uBeta hTerms)
                  (piTimer yt1 hTerms (natToTermTuple (P.r + 1) ins.dstState) uBeta))))))).Eval
        env := by
  rfl

/-- One-step formula `Φ^(0)(P)(ŷ_t, ŷ_{t+1}) = ⋀_{1 ≤ k ≤ N} φ(k)(ŷ_t, ŷ_{t+1})`
(`main.tex:849-850`). -/
@[expose]
def phiZero {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (n : ℕ) (yt yt1 : ColorVars) :
    BAFormula :=
  baBigConj
    (P.fullInstrs.zipIdx.map fun ⟨ins, idx⟩ ↦ phiInstr P n (idx + 1) ins yt yt1)

theorem symLen_phiZero {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (n : ℕ)
    (yt yt1 : ColorVars) :
    (phiZero P n yt yt1).symLen =
      (baBigConj (P.fullInstrs.zipIdx.map fun ⟨ins, idx⟩ ↦
        phiInstr P n (idx + 1) ins yt yt1)).symLen := by
  rfl

theorem eval_phiZero_raw_iff {A : Type*} [DecidableEq A] {env : BAVar → Bool}
    {P : SingleTapeTM A} {n : ℕ} {yt yt1 : ColorVars} :
    (phiZero P n yt yt1).Eval env ↔
      (baBigConj (P.fullInstrs.zipIdx.map fun ⟨ins, idx⟩ ↦
        phiInstr P n (idx + 1) ins yt yt1)).Eval env := by
  rfl

/-- Recursive Stockmeyer–Meyer formula `Φ^(s)(P)(ŷ_t, ŷ_{t+e(s)})` (`main.tex:883-888`). -/
@[expose]
def phiIter {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (n : ℕ) :
    ℕ → ColorVars → ColorVars → BAFormula
  | 0, yt, yt1 => phiZero P n yt yt1
  | s + 1, yt, ytEnd =>
    let len := 2 * n + 3 * P.r + 5
    let vVars := varTuple .v (s + 1) len
    let aVars := varTuple .a (s + 1) len
    let bVars := varTuple .b (s + 1) len
    let vTerms := vVars.map .var
    let aTerms := aVars.map .var
    let bTerms := bVars.map .var
    let aCol := colorVarsOfFlat n P.r aTerms
    let bCol := colorVarsOfFlat n P.r bTerms
    let spring :=
      BAFormula.disj
        (.conj (baTupleEq yt.toList aTerms) (baTupleEq vTerms bTerms))
        (.conj (baTupleEq vTerms aTerms) (baTupleEq bTerms ytEnd.toList))
    baExs vVars (baAlls aVars (baAlls bVars (.imp spring (phiIter P n s aCol bCol))))

@[simp]
theorem phiIter_zero {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (n : ℕ)
    (yt yt1 : ColorVars) : phiIter P n 0 yt yt1 = phiZero P n yt yt1 := by
  rfl

theorem phiIter_succ {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (n s : ℕ)
    (yt ytEnd : ColorVars) :
    phiIter P n (s + 1) yt ytEnd =
      let len := 2 * n + 3 * P.r + 5
      let vVars := varTuple .v (s + 1) len
      let aVars := varTuple .a (s + 1) len
      let bVars := varTuple .b (s + 1) len
      let vTerms := varTermTuple .v (s + 1) len
      let aTerms := varTermTuple .a (s + 1) len
      let bTerms := varTermTuple .b (s + 1) len
      let aCol := colorVarsOfFlat n P.r aTerms
      let bCol := colorVarsOfFlat n P.r bTerms
      let spring :=
        BAFormula.disj
          (.conj (baTupleEq yt.toList aTerms) (baTupleEq vTerms bTerms))
          (.conj (baTupleEq vTerms aTerms) (baTupleEq bTerms ytEnd.toList))
      baExs vVars (baAlls aVars (baAlls bVars (.imp spring (phiIter P n s aCol bCol)))) := by
  rfl

/-- Full configuration formula `Ψ L(t)(ŷ_t)` (`main.tex:898-901`) over cells `0 ≤ μ ≤ T = 2 ^ n`. -/
@[expose]
def psiCfg {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (n : ℕ) (cfg : SingleTapeCfg A)
    (yt : ColorVars) : BAFormula :=
  let cAlpha := (P.symCode (cfg.tape cfg.head)).map boolTerm
  let iBits := natToTermTuple (P.r + 1) cfg.state
  let etaBits := natToTermTuple (n + 1) cfg.head
  let clauses :=
    (List.range (expStep n + 1)).map fun mu ↦
      psiClause yt (natToTermTuple (n + 1) mu) ((P.symCode (cfg.tape mu)).map boolTerm)
  .conj (piTimer yt cAlpha iBits etaBits) (baBigConj clauses)

theorem eval_psiCfg_raw_iff {A : Type*} [DecidableEq A] {env : BAVar → Bool} {P : SingleTapeTM A}
    {n : ℕ} {cfg : SingleTapeCfg A} {yt : ColorVars} :
    (psiCfg P n cfg yt).Eval env ↔
      (piTimer yt ((P.symCode (cfg.tape cfg.head)).map boolTerm)
          (natToTermTuple (P.r + 1) cfg.state) (natToTermTuple (n + 1) cfg.head)).Eval env ∧
        (baBigConj ((List.range (expStep n + 1)).map fun mu ↦
          psiClause yt (natToTermTuple (n + 1) mu)
            ((P.symCode (cfg.tape mu)).map boolTerm))).Eval env := by
  rfl

/-- One-step simulating formula `Ω^(0)(X, P)(ŷ_t, ŷ_{t+1})` (`main.tex:917-920`). -/
@[expose]
def omegaZero {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (X : List A) (t : ℕ) : BAFormula :=
  let n := X.length
  let yt := basicColorVars n P.r t
  let yt1 := basicColorVars n P.r (t + 1)
  .imp (.conj (psiCfg P n (runSingleCfg P X t) yt) (phiZero P n yt yt1))
    (psiCfg P n (runSingleCfg P X (t + 1)) yt1)

/-- `e(s)`-step simulating formula `Ω^(s)(X, P)(ŷ_t, ŷ_{t+e(s)})` (`main.tex:1124-1127`). -/
@[expose]
def omegaIter {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (X : List A) (s t : ℕ) : BAFormula :=
  let n := X.length
  let yt := basicColorVars n P.r t
  let ytEnd := basicColorVars n P.r (t + expStep s)
  .imp (.conj (psiCfg P n (runSingleCfg P X t) yt) (phiIter P n s yt ytEnd))
    (psiCfg P n (runSingleCfg P X (t + expStep s)) ytEnd)

/-- Acceptance condition `χ(ω)(ŷ_T) ⇌ q̂_T ≈ (1)₂` (`main.tex:1231`). -/
@[expose]
def chiAccept (r : ℕ) (yT : ColorVars) : BAFormula :=
  baTupleEq yT.q (natToTermTuple (r + 1) 1)

@[simp]
theorem symLen_chiAccept (r : ℕ) (yT : ColorVars) :
    (chiAccept r yT).symLen = (baTupleEq yT.q (natToTermTuple (r + 1) 1)).symLen := by
  rfl

theorem eval_chiAccept_iff {env : BAVar → Bool} {r : ℕ} {yT : ColorVars} :
    (chiAccept r yT).Eval env ↔ (baTupleEq yT.q (natToTermTuple (r + 1) 1)).Eval env := by
  rfl

/-- Compact initial configuration formula `χ(0)(ŷ_0)` (`main.tex:1248-1253`). -/
@[expose]
def chiInit {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (X : List A) (y0 : ColorVars) :
    BAFormula :=
  let n := X.length
  let cfg0 := initSingleCfg P.alph X
  let timer0 :=
    piTimer y0 ((P.symCode P.alph.start).map boolTerm) (natToTermTuple (P.r + 1) 0)
      (natToTermTuple (n + 1) 0)
  let initClauses :=
    (List.range (n + 1)).map fun eta ↦
      psiClause y0 (natToTermTuple (n + 1) eta) ((P.symCode (cfg0.tape eta)).map boolTerm)
  let u0Vars := varTuple .u 0 (n + 1)
  let u0Terms := u0Vars.map .var
  let gammaTerms := natToTermTuple (n + 1) n
  let blankTerms := (P.symCode P.alph.blank).map boolTerm
  let tailBlank :=
    baAlls u0Vars (.imp (baTupleLt gammaTerms u0Terms) (psiClause y0 u0Terms blankTerms))
  .conj timer0 (.conj (baBigConj initClauses) tailBlank)

theorem symLen_chiInit {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (X : List A)
    (y0 : ColorVars) :
    let n := X.length
    let cfg0 := initSingleCfg P.alph X
    (chiInit P X y0).symLen =
      (piTimer y0 ((P.symCode P.alph.start).map boolTerm) (natToTermTuple (P.r + 1) 0)
          (natToTermTuple (n + 1) 0)).symLen +
        ((baBigConj ((List.range (n + 1)).map fun eta ↦
            psiClause y0 (natToTermTuple (n + 1) eta)
              ((P.symCode (cfg0.tape eta)).map boolTerm))).symLen +
          (baAlls (varTuple .u 0 (n + 1))
            (.imp (baTupleLt (natToTermTuple (n + 1) n) (varTermTuple .u 0 (n + 1)))
              (psiClause y0 (varTermTuple .u 0 (n + 1))
                ((P.symCode P.alph.blank).map boolTerm)))).symLen + 3) + 3 := by
  rfl

theorem eval_chiInit_raw_iff {A : Type*} [DecidableEq A] {env : BAVar → Bool}
    {P : SingleTapeTM A} {X : List A} {y0 : ColorVars} :
    (chiInit P X y0).Eval env ↔
      let n := X.length
      let cfg0 := initSingleCfg P.alph X
      (piTimer y0 ((P.symCode P.alph.start).map boolTerm) (natToTermTuple (P.r + 1) 0)
          (natToTermTuple (n + 1) 0)).Eval env ∧
        (baBigConj ((List.range (n + 1)).map fun eta ↦
            psiClause y0 (natToTermTuple (n + 1) eta)
              ((P.symCode (cfg0.tape eta)).map boolTerm))).Eval env ∧
        (baAlls (varTuple .u 0 (n + 1))
            (.imp (baTupleLt (natToTermTuple (n + 1) n) (varTermTuple .u 0 (n + 1)))
              (psiClause y0 (varTermTuple .u 0 (n + 1))
                ((P.symCode P.alph.blank).map boolTerm)))).Eval env := by
  rfl

/-- Guarded initial configuration formula restricting the universal blank tail to `û₀ ≤ (T)₂`,
matching the `0 ≤ μ ≤ T` domain of `Ψ K(0)` (`main.tex:900, 1248`). -/
@[expose]
def chiInitGuarded {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (X : List A) (y0 : ColorVars) :
    BAFormula :=
  let n := X.length
  let cfg0 := initSingleCfg P.alph X
  let timer0 :=
    piTimer y0 ((P.symCode P.alph.start).map boolTerm) (natToTermTuple (P.r + 1) 0)
      (natToTermTuple (n + 1) 0)
  let initClauses :=
    (List.range (n + 1)).map fun eta ↦
      psiClause y0 (natToTermTuple (n + 1) eta) ((P.symCode (cfg0.tape eta)).map boolTerm)
  let u0Vars := varTuple .u 0 (n + 1)
  let u0Terms := u0Vars.map .var
  let gammaTerms := natToTermTuple (n + 1) n
  let tMaxTerms := natToTermTuple (n + 1) (expStep n)
  let blankTerms := (P.symCode P.alph.blank).map boolTerm
  let tailBlank :=
    baAlls u0Vars
      (.imp (.conj (baTupleLt gammaTerms u0Terms) (.neg (baTupleLt tMaxTerms u0Terms)))
        (psiClause y0 u0Terms blankTerms))
  .conj timer0 (.conj (baBigConj initClauses) tailBlank)

theorem eval_chiInitGuarded_raw_iff {A : Type*} [DecidableEq A] {env : BAVar → Bool}
    {P : SingleTapeTM A} {X : List A} {y0 : ColorVars} :
    (chiInitGuarded P X y0).Eval env ↔
      let n := X.length
      let cfg0 := initSingleCfg P.alph X
      (piTimer y0 ((P.symCode P.alph.start).map boolTerm) (natToTermTuple (P.r + 1) 0)
          (natToTermTuple (n + 1) 0)).Eval env ∧
        (baBigConj ((List.range (n + 1)).map fun eta ↦
            psiClause y0 (natToTermTuple (n + 1) eta)
              ((P.symCode (cfg0.tape eta)).map boolTerm))).Eval env ∧
        (baAlls (varTuple .u 0 (n + 1))
            (.imp (.conj (baTupleLt (natToTermTuple (n + 1) n) (varTermTuple .u 0 (n + 1)))
                (.neg (baTupleLt (natToTermTuple (n + 1) (expStep n))
                  (varTermTuple .u 0 (n + 1)))))
              (psiClause y0 (varTermTuple .u 0 (n + 1))
                ((P.symCode P.alph.blank).map boolTerm)))).Eval env := by
  rfl

/-- Prenex alternation block `∃ v̂_s ∀ â_s ∀ b̂_s ... ∃ v̂_1 ∀ â_1 ∀ b̂_1` in Eq. (1)
(`main.tex:1296-1298`). -/
@[expose]
def wrapSpringQuantifiers (len : ℕ) : ℕ → BAFormula → BAFormula
  | 0, body => body
  | s + 1, body =>
    let body' := wrapSpringQuantifiers len s body
    let vVars := varTuple .v (s + 1) len
    let aVars := varTuple .a (s + 1) len
    let bVars := varTuple .b (s + 1) len
    baExs vVars (baAlls aVars (baAlls bVars body'))

@[simp]
theorem wrapSpringQuantifiers_zero (len : ℕ) (body : BAFormula) :
    wrapSpringQuantifiers len 0 body = body := by rfl

@[simp]
theorem wrapSpringQuantifiers_succ (len s : ℕ) (body : BAFormula) :
    wrapSpringQuantifiers len (s + 1) body =
      baExs (varTuple .v (s + 1) len)
        (baAlls (varTuple .a (s + 1) len)
          (baAlls (varTuple .b (s + 1) len) (wrapSpringQuantifiers len s body))) := by rfl

/-- Spring equality disjunction
`Θ_s = [(â_{s+1} ≈ â_s ∧ v̂_s ≈ b̂_s) ∨ (v̂_s ≈ â_s ∧ b̂_s ≈ b̂_{s+1})]` in Eq. (1)
(`main.tex:1299-1310`). -/
@[expose]
def thetaSpring (len n : ℕ) (y0 yT : ColorVars) (s : ℕ) : BAFormula :=
  let vTerms := varTermTuple .v s len
  let aTerms := varTermTuple .a s len
  let bTerms := varTermTuple .b s len
  let aNext := if s = n then y0.toList else varTermTuple .a (s + 1) len
  let bNext := if s = n then yT.toList else varTermTuple .b (s + 1) len
  .disj
    (.conj (baTupleEq aNext aTerms) (baTupleEq vTerms bTerms))
    (.conj (baTupleEq vTerms aTerms) (baTupleEq bTerms bNext))

theorem eval_thetaSpring_iff {env : BAVar → Bool} {len n : ℕ} {y0 yT : ColorVars} {s : ℕ} :
    (thetaSpring len n y0 yT s).Eval env ↔
      let vTerms := varTermTuple .v s len
      let aTerms := varTermTuple .a s len
      let bTerms := varTermTuple .b s len
      let aNext := if s = n then y0.toList else varTermTuple .a (s + 1) len
      let bNext := if s = n then yT.toList else varTermTuple .b (s + 1) len
      ((baTupleEq aNext aTerms).Eval env ∧ (baTupleEq vTerms bTerms).Eval env) ∨
        ((baTupleEq vTerms aTerms).Eval env ∧ (baTupleEq bTerms bNext).Eval env) := by
  rfl

theorem symLen_thetaSpring_of_eq {len n : ℕ} {y0 yT : ColorVars} {s : ℕ} (h : s = n) :
    (thetaSpring len n y0 yT s).symLen =
      ((baTupleEq y0.toList (varTermTuple .a s len)).symLen +
        (baTupleEq (varTermTuple .v s len) (varTermTuple .b s len)).symLen + 3) +
      ((baTupleEq (varTermTuple .v s len) (varTermTuple .a s len)).symLen +
        (baTupleEq (varTermTuple .b s len) yT.toList).symLen + 3) + 3 := by
  simp [thetaSpring, h]

theorem symLen_thetaSpring_of_ne {len n : ℕ} {y0 yT : ColorVars} {s : ℕ} (h : s ≠ n) :
    (thetaSpring len n y0 yT s).symLen =
      ((baTupleEq (varTermTuple .a (s + 1) len) (varTermTuple .a s len)).symLen +
        (baTupleEq (varTermTuple .v s len) (varTermTuple .b s len)).symLen + 3) +
      ((baTupleEq (varTermTuple .v s len) (varTermTuple .a s len)).symLen +
        (baTupleEq (varTermTuple .b s len) (varTermTuple .b (s + 1) len)).symLen + 3) + 3 := by
  simp [thetaSpring, h]

/-- The closed simulating sentence `Ω(X, P)` of Equation (1) (`main.tex:1293-1310`). -/
@[expose]
def omegaSentence {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (X : List A) : BAFormula :=
  let n := X.length
  let T := expStep n
  let len := 2 * n + 3 * P.r + 5
  let y0Vars := basicVarList n P.r 0
  let yTVars := basicVarList n P.r T
  let y0 := basicColorVars n P.r 0
  let yT := basicColorVars n P.r T
  let a1Col :=
    if n = 0 then y0 else colorVarsOfFlat n P.r (varTermTuple .a 1 len)
  let b1Col :=
    if n = 0 then yT else colorVarsOfFlat n P.r (varTermTuple .b 1 len)
  let thetas := (List.range n).map fun i ↦ thetaSpring len n y0 yT (i + 1)
  let compressedSim :=
    if n = 0 then phiZero P n y0 yT
    else wrapSpringQuantifiers len n (.imp (baBigConj thetas) (phiZero P n a1Col b1Col))
  baAlls y0Vars (baAlls yTVars (.imp (.conj (chiInit P X y0) compressedSim) (chiAccept P.r yT)))

theorem eval_omegaSentence_iff {A : Type*} [DecidableEq A] {env : BAVar → Bool}
    {P : SingleTapeTM A} {X : List A} :
    (omegaSentence P X).Eval env ↔
      let n := X.length
      let T := expStep n
      let len := 2 * n + 3 * P.r + 5
      let y0 := basicColorVars n P.r 0
      let yT := basicColorVars n P.r T
      let a1Col := if n = 0 then y0 else colorVarsOfFlat n P.r (varTermTuple .a 1 len)
      let b1Col := if n = 0 then yT else colorVarsOfFlat n P.r (varTermTuple .b 1 len)
      let thetas := (List.range n).map fun i ↦ thetaSpring len n y0 yT (i + 1)
      let compressedSim :=
        if n = 0 then phiZero P n y0 yT
        else wrapSpringQuantifiers len n (.imp (baBigConj thetas) (phiZero P n a1Col b1Col))
      (baAlls (basicVarList n P.r 0)
        (baAlls (basicVarList n P.r T)
          (.imp (.conj (chiInit P X y0) compressedSim) (chiAccept P.r yT)))).Eval env := by
  rfl

theorem symLen_omegaSentence_of_ne_nil {A : Type*} [DecidableEq A] (P : SingleTapeTM A)
    {X : List A} (hX : X ≠ []) :
    let n := X.length
    let T := expStep n
    let len := 2 * n + 3 * P.r + 5
    let y0 := basicColorVars n P.r 0
    let yT := basicColorVars n P.r T
    let a1Col := colorVarsOfFlat n P.r (varTermTuple .a 1 len)
    let b1Col := colorVarsOfFlat n P.r (varTermTuple .b 1 len)
    let thetas := (List.range n).map fun i ↦ thetaSpring len n y0 yT (i + 1)
    (omegaSentence P X).symLen =
      (chiInit P X y0).symLen +
        (wrapSpringQuantifiers len n (.imp (baBigConj thetas) (phiZero P n a1Col b1Col))).symLen +
        3 + (chiAccept P.r yT).symLen + 3 +
        tupleSymLen ((basicVarList n P.r T).map .var) + 3 * len +
        tupleSymLen ((basicVarList n P.r 0).map .var) + 3 * len := by
  have hn : X.length ≠ 0 := List.length_pos_of_ne_nil hX |>.ne'
  dsimp only
  unfold omegaSentence
  simp only [hn, ↓reduceIte]
  rw [symLen_baAlls, symLen_baAlls, BAFormula.symLen_imp, BAFormula.symLen_conj,
    length_basicVarList, length_basicVarList]

theorem le_symLen_omegaSentence_y0 {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (X : List A) :
    tupleSymLen ((basicVarList X.length P.r 0).map .var) + 3 * (2 * X.length + 3 * P.r + 5) ≤
      (omegaSentence P X).symLen := by
  unfold omegaSentence
  dsimp only
  rw [symLen_baAlls, length_basicVarList]
  omega

/-! ### Closedness of `omegaSentence` (`BAFormula.Closed`) -/

private def ColorVars.TermVars (yt : ColorVars) (v : BAVar) : Prop :=
  ∃ t ∈ yt.toList, v ∈ t.freeVars

private theorem mem_freeVars_stepAddrTerms {A : Type*} {u : List BATerm} {act : SingleAct A}
    {t : BATerm} {v : BAVar} (ht : t ∈ stepAddrTerms u act) (hv : v ∈ t.freeVars) :
    ∃ w ∈ u, v ∈ w.freeVars := by
  cases act with
  | write _ => exact ⟨t, ht, hv⟩
  | moveR => exact mem_freeVars_baIncTuple ht hv
  | moveL => exact mem_freeVars_baDecTuple ht hv

private theorem mem_basicVarList_of_termVars {n r t : ℕ} {v : BAVar}
    (hv : (basicColorVars n r t).TermVars v) : v ∈ basicVarList n r t := by
  obtain ⟨u, hu, hvu⟩ := hv
  rw [ColorVars.mem_toList_iff] at hu
  rw [mem_basicVarList_iff]
  simp only [basicColorVars_x, basicColorVars_q, basicColorVars_z, basicColorVars_d,
    basicColorVars_f] at hu
  rcases hu with hu | hu | hu | hu | hu
  · exact Or.inl (mem_varTuple_of_mem_varTermTuple hu hvu)
  · exact Or.inr (Or.inl (mem_varTuple_of_mem_varTermTuple hu hvu))
  · exact Or.inr (Or.inr (Or.inl (mem_varTuple_of_mem_varTermTuple hu hvu)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (mem_varTuple_of_mem_varTermTuple hu hvu))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (mem_varTuple_of_mem_varTermTuple hu hvu))))

private theorem mem_ts_of_termVars_colorVarsOfFlat {n r : ℕ} {ts : List BATerm} {v : BAVar}
    (hv : (colorVarsOfFlat n r ts).TermVars v) : ∃ t ∈ ts, v ∈ t.freeVars := by
  obtain ⟨t, ht, hvt⟩ := hv
  exact ⟨t, mem_of_mem_toList_colorVarsOfFlat ht, hvt⟩

private theorem mem_freeVars_psiClause {yt : ColorVars} {mu eps : List BATerm} {v : BAVar}
    (hv : v ∈ (psiClause yt mu eps).freeVars) :
    yt.TermVars v ∨ (∃ t ∈ mu, v ∈ t.freeVars) ∨ ∃ t ∈ eps, v ∈ t.freeVars := by
  simp only [psiClause, BAFormula.freeVars_imp, Finset.mem_union] at hv
  rcases hv with hv | hv
  · rcases mem_freeVars_baTupleEq hv with ⟨t, ht, hvt⟩ | ⟨t, ht, hvt⟩
    · exact Or.inl ⟨t, ColorVars.mem_toList_of_mem_x ht, hvt⟩
    · exact Or.inr (Or.inl ⟨t, ht, hvt⟩)
  · rcases mem_freeVars_baTupleEq hv with ⟨t, ht, hvt⟩ | ⟨t, ht, hvt⟩
    · exact Or.inl ⟨t, ColorVars.mem_toList_of_mem_f ht, hvt⟩
    · exact Or.inr (Or.inr ⟨t, ht, hvt⟩)

private theorem mem_freeVars_piTimer {yt : ColorVars} {symB stB hdB : List BATerm} {v : BAVar}
    (hv : v ∈ (piTimer yt symB stB hdB).freeVars) :
    yt.TermVars v ∨ (∃ t ∈ symB, v ∈ t.freeVars) ∨ (∃ t ∈ stB, v ∈ t.freeVars) ∨
      ∃ t ∈ hdB, v ∈ t.freeVars := by
  simp only [piTimer, BAFormula.freeVars_conj, Finset.mem_union] at hv
  rcases hv with hv | hv | hv
  · rcases mem_freeVars_baTupleEq hv with ⟨t, ht, hvt⟩ | ⟨t, ht, hvt⟩
    · exact Or.inl ⟨t, ColorVars.mem_toList_of_mem_d ht, hvt⟩
    · exact Or.inr (Or.inl ⟨t, ht, hvt⟩)
  · rcases mem_freeVars_baTupleEq hv with ⟨t, ht, hvt⟩ | ⟨t, ht, hvt⟩
    · exact Or.inl ⟨t, ColorVars.mem_toList_of_mem_q ht, hvt⟩
    · exact Or.inr (Or.inr (Or.inl ⟨t, ht, hvt⟩))
  · rcases mem_freeVars_baTupleEq hv with ⟨t, ht, hvt⟩ | ⟨t, ht, hvt⟩
    · exact Or.inl ⟨t, ColorVars.mem_toList_of_mem_z ht, hvt⟩
    · exact Or.inr (Or.inr (Or.inr ⟨t, ht, hvt⟩))

private theorem mem_freeVars_phiInstr {A : Type*} [DecidableEq A] {P : SingleTapeTM A} {n k : ℕ}
    {ins : SingleInstr A} {yt yt1 : ColorVars} {v : BAVar}
    (hv : v ∈ (phiInstr P n k ins yt yt1).freeVars) :
    yt.TermVars v ∨ yt1.TermVars v := by
  unfold phiInstr at hv
  rw [mem_freeVars_baAlls] at hv
  obtain ⟨hv, hnotU⟩ := hv
  have notInUBeta {t : BATerm} (ht : t ∈ stepAddrTerms ((varTuple .u k (n + 1)).map .var) ins.act)
      (hvt : v ∈ t.freeVars) : False := by
    obtain ⟨w, hw, hvw⟩ := mem_freeVars_stepAddrTerms ht hvt
    rw [map_var_varTuple] at hw
    exact hnotU (mem_varTuple_of_mem_varTermTuple hw hvw)
  simp only [BAFormula.freeVars_imp, BAFormula.freeVars_conj, Finset.mem_union] at hv
  rcases hv with hpi | hcop | hret
  · rcases mem_freeVars_piTimer hpi with hyt | ⟨t, ht, hvt⟩ | ⟨t, ht, hvt⟩ | ⟨t, ht, hvt⟩
    · exact Or.inl hyt
    · exact False.elim (notMem_freeVars_of_mem_map_boolTerm ht v hvt)
    · exact False.elim (notMem_freeVars_of_mem_natToTermTuple ht v hvt)
    · rw [map_var_varTuple] at ht
      exact False.elim (hnotU (mem_varTuple_of_mem_varTermTuple ht hvt))
  · unfold deltaCop at hcop
    rw [mem_freeVars_baAlls] at hcop
    obtain ⟨hcop, hnotW⟩ := hcop
    simp only [BAFormula.freeVars_imp, BAFormula.freeVars_neg, Finset.mem_union] at hcop
    rcases hcop with hwEq | hexG
    · rcases mem_freeVars_baTupleEq hwEq with ⟨t, ht, hvt⟩ | ⟨t, ht, hvt⟩
      · rw [map_var_varTuple] at ht
        exact False.elim (hnotW (mem_varTuple_of_mem_varTermTuple ht hvt))
      · exact False.elim (notInUBeta ht hvt)
    · rw [mem_freeVars_baExs] at hexG
      obtain ⟨hexG, hnotG⟩ := hexG
      simp only [BAFormula.freeVars_conj, Finset.mem_union] at hexG
      rcases hexG with hc1 | hc2
      · rcases mem_freeVars_psiClause hc1 with hyt | ⟨t, ht, hvt⟩ | ⟨t, ht, hvt⟩
        · exact Or.inl hyt
        · rw [map_var_varTuple] at ht
          exact False.elim (hnotW (mem_varTuple_of_mem_varTermTuple ht hvt))
        · rw [map_var_varTuple] at ht
          exact False.elim (hnotG (mem_varTuple_of_mem_varTermTuple ht hvt))
      · rcases mem_freeVars_psiClause hc2 with hyt1 | ⟨t, ht, hvt⟩ | ⟨t, ht, hvt⟩
        · exact Or.inr hyt1
        · rw [map_var_varTuple] at ht
          exact False.elim (hnotW (mem_varTuple_of_mem_varTermTuple ht hvt))
        · rw [map_var_varTuple] at ht
          exact False.elim (hnotG (mem_varTuple_of_mem_varTermTuple ht hvt))
  · rw [mem_freeVars_baAlls] at hret
    obtain ⟨hret, hnotH⟩ := hret
    simp only [BAFormula.freeVars_imp, BAFormula.freeVars_conj, Finset.mem_union] at hret
    rcases hret with hgam | hwr | hpi1
    · cases hact : ins.act with
      | write b =>
        simp only [hact, gammaRet_write] at hgam
        rcases mem_freeVars_baTupleEq hgam with ⟨t, ht, hvt⟩ | ⟨t, ht, hvt⟩
        · rw [map_var_varTuple] at ht
          exact False.elim (hnotH (mem_varTuple_of_mem_varTermTuple ht hvt))
        · exact False.elim (notMem_freeVars_of_mem_map_boolTerm ht v hvt)
      | moveR =>
        simp only [hact, gammaRet_moveR] at hgam
        rcases mem_freeVars_psiClause hgam with hyt | ⟨t, ht, hvt⟩ | ⟨t, ht, hvt⟩
        · exact Or.inl hyt
        · exact False.elim (notInUBeta (hact ▸ ht) hvt)
        · rw [map_var_varTuple] at ht
          exact False.elim (hnotH (mem_varTuple_of_mem_varTermTuple ht hvt))
      | moveL =>
        simp only [hact, gammaRet_moveL] at hgam
        rcases mem_freeVars_psiClause hgam with hyt | ⟨t, ht, hvt⟩ | ⟨t, ht, hvt⟩
        · exact Or.inl hyt
        · exact False.elim (notInUBeta (hact ▸ ht) hvt)
        · rw [map_var_varTuple] at ht
          exact False.elim (hnotH (mem_varTuple_of_mem_varTermTuple ht hvt))
    · unfold deltaWr at hwr
      rcases mem_freeVars_psiClause hwr with hyt1 | ⟨t, ht, hvt⟩ | ⟨t, ht, hvt⟩
      · exact Or.inr hyt1
      · exact False.elim (notInUBeta ht hvt)
      · rw [map_var_varTuple] at ht
        exact False.elim (hnotH (mem_varTuple_of_mem_varTermTuple ht hvt))
    · rcases mem_freeVars_piTimer hpi1 with hyt1 | ⟨t, ht, hvt⟩ | ⟨t, ht, hvt⟩ | ⟨t, ht, hvt⟩
      · exact Or.inr hyt1
      · rw [map_var_varTuple] at ht
        exact False.elim (hnotH (mem_varTuple_of_mem_varTermTuple ht hvt))
      · exact False.elim (notMem_freeVars_of_mem_natToTermTuple ht v hvt)
      · exact False.elim (notInUBeta ht hvt)

private theorem mem_freeVars_phiZero {A : Type*} [DecidableEq A] {P : SingleTapeTM A} {n : ℕ}
    {yt yt1 : ColorVars} {v : BAVar} (hv : v ∈ (phiZero P n yt yt1).freeVars) :
    yt.TermVars v ∨ yt1.TermVars v := by
  obtain ⟨φ, hφ, hvφ⟩ := mem_freeVars_baBigConj hv
  rw [List.mem_map] at hφ
  obtain ⟨⟨ins, idx⟩, _, rfl⟩ := hφ
  exact mem_freeVars_phiInstr hvφ

private theorem mem_freeVars_chiInit {A : Type*} [DecidableEq A] {P : SingleTapeTM A} {X : List A}
    {y0 : ColorVars} {v : BAVar} (hv : v ∈ (chiInit P X y0).freeVars) : y0.TermVars v := by
  unfold chiInit at hv
  simp only [BAFormula.freeVars_conj, Finset.mem_union] at hv
  rcases hv with htim | hcl | htail
  · rcases mem_freeVars_piTimer htim with hy0 | ⟨t, ht, hvt⟩ | ⟨t, ht, hvt⟩ | ⟨t, ht, hvt⟩
    · exact hy0
    · exact False.elim (notMem_freeVars_of_mem_map_boolTerm ht v hvt)
    · exact False.elim (notMem_freeVars_of_mem_natToTermTuple ht v hvt)
    · exact False.elim (notMem_freeVars_of_mem_natToTermTuple ht v hvt)
  · obtain ⟨φ, hφ, hvφ⟩ := mem_freeVars_baBigConj hcl
    rw [List.mem_map] at hφ
    obtain ⟨eta, _, rfl⟩ := hφ
    rcases mem_freeVars_psiClause hvφ with hy0 | ⟨t, ht, hvt⟩ | ⟨t, ht, hvt⟩
    · exact hy0
    · exact False.elim (notMem_freeVars_of_mem_natToTermTuple ht v hvt)
    · exact False.elim (notMem_freeVars_of_mem_map_boolTerm ht v hvt)
  · rw [mem_freeVars_baAlls] at htail
    obtain ⟨htail, hnotU⟩ := htail
    simp only [BAFormula.freeVars_imp, Finset.mem_union] at htail
    rcases htail with hlt | hpsi
    · rcases mem_freeVars_baTupleLt hlt with ⟨t, ht, hvt⟩ | ⟨t, ht, hvt⟩
      · exact False.elim (notMem_freeVars_of_mem_natToTermTuple ht v hvt)
      · rw [map_var_varTuple] at ht
        exact False.elim (hnotU (mem_varTuple_of_mem_varTermTuple ht hvt))
    · rcases mem_freeVars_psiClause hpsi with hy0 | ⟨t, ht, hvt⟩ | ⟨t, ht, hvt⟩
      · exact hy0
      · rw [map_var_varTuple] at ht
        exact False.elim (hnotU (mem_varTuple_of_mem_varTermTuple ht hvt))
      · exact False.elim (notMem_freeVars_of_mem_map_boolTerm ht v hvt)

/-- **Every `omegaSentence P X` is a syntactically closed sentence (`BAFormula.Closed`).** -/
theorem closed_omegaSentence {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (X : List A) :
    (omegaSentence P X).Closed := by
  rw [BAFormula.closed_iff]
  intro v hv
  unfold omegaSentence at hv
  rw [mem_freeVars_baAlls, mem_freeVars_baAlls] at hv
  obtain ⟨⟨hv, hnotYT⟩, hnotY0⟩ := hv
  simp only [BAFormula.freeVars_imp, BAFormula.freeVars_conj, Finset.mem_union] at hv
  rcases hv with (hchi0 | hsim) | hacc
  · exact hnotY0 (mem_basicVarList_of_termVars (mem_freeVars_chiInit hchi0))
  · by_cases hn : X.length = 0
    · simp only [hn, ↓reduceIte] at hsim
      rcases mem_freeVars_phiZero hsim with hy0 | hyT
      · rw [hn] at hnotY0
        exact hnotY0 (mem_basicVarList_of_termVars hy0)
      · rw [hn] at hnotYT
        exact hnotYT (mem_basicVarList_of_termVars hyT)
    · simp only [hn, ↓reduceIte] at hsim
      have hwrap :
          ∀ m (body : BAFormula), v ∈ (wrapSpringQuantifiers (2 * X.length + 3 * P.r +
            5) m body).freeVars →
            v ∈ body.freeVars ∧ ∀ s, 1 ≤ s → s ≤ m →
              v ∉ varTuple .v s (2 * X.length + 3 * P.r + 5) ∧
                v ∉ varTuple .a s (2 * X.length + 3 * P.r + 5) ∧
                v ∉ varTuple .b s (2 * X.length + 3 * P.r + 5) := by
        intro m body hm
        induction m with
        | zero => exact ⟨hm, fun s h1 h0 ↦ by omega⟩
        | succ m ihm =>
          simp only [wrapSpringQuantifiers_succ, mem_freeVars_baExs, mem_freeVars_baAlls] at hm
          obtain ⟨⟨⟨hm', hnotB⟩, hnotA⟩, hnotV⟩ := hm
          obtain ⟨hbody, hall⟩ := ihm hm'
          refine ⟨hbody, fun s hs1 hsm ↦ ?_⟩
          rcases Nat.eq_or_lt_of_le hsm with rfl | hslt
          · exact ⟨hnotV, hnotA, hnotB⟩
          · exact hall s hs1 (Nat.lt_succ_iff.mp hslt)
      obtain ⟨hbody, hnotSpring⟩ := hwrap X.length _ hsim
      simp only [BAFormula.freeVars_imp, Finset.mem_union] at hbody
      rcases hbody with hthetas | hphi0
      · obtain ⟨θ, hθ, hvθ⟩ := mem_freeVars_baBigConj hthetas
        rw [List.mem_map] at hθ
        obtain ⟨i, hi, rfl⟩ := hθ
        rw [List.mem_range] at hi
        have hs1 : 1 ≤ i + 1 := Nat.succ_le_succ (Nat.zero_le i)
        have hsn : i + 1 ≤ X.length := hi
        obtain ⟨hnotVi, hnotAi, hnotBi⟩ := hnotSpring (i + 1) hs1 hsn
        unfold thetaSpring at hvθ
        simp only [BAFormula.freeVars_disj, BAFormula.freeVars_conj, Finset.mem_union] at hvθ
        have checkNextA {t : BATerm}
            (ht : t ∈ if i + 1 = X.length then (basicColorVars X.length P.r 0).toList
              else varTermTuple .a (i + 1 + 1) (2 * X.length + 3 * P.r + 5))
            (hvt : v ∈ t.freeVars) : False := by
          split_ifs at ht with heq
          · exact hnotY0 (mem_basicVarList_of_termVars ⟨t, ht, hvt⟩)
          · have hlt : i + 1 + 1 ≤ X.length := by omega
            exact (hnotSpring (i + 1 + 1) (by omega) hlt).2.1
              (mem_varTuple_of_mem_varTermTuple ht hvt)
        have checkNextB {t : BATerm}
            (ht : t ∈ if i + 1 = X.length then
              (basicColorVars X.length P.r (expStep X.length)).toList
              else varTermTuple .b (i + 1 + 1) (2 * X.length + 3 * P.r + 5))
            (hvt : v ∈ t.freeVars) : False := by
          split_ifs at ht with heq
          · exact hnotYT (mem_basicVarList_of_termVars ⟨t, ht, hvt⟩)
          · have hlt : i + 1 + 1 ≤ X.length := by omega
            exact (hnotSpring (i + 1 + 1) (by omega) hlt).2.2
              (mem_varTuple_of_mem_varTermTuple ht hvt)
        rcases hvθ with (heq1 | heq2) | (heq3 | heq4)
        · rcases mem_freeVars_baTupleEq heq1 with ⟨t, ht, hvt⟩ | ⟨t, ht, hvt⟩
          · exact checkNextA ht hvt
          · exact hnotAi (mem_varTuple_of_mem_varTermTuple ht hvt)
        · rcases mem_freeVars_baTupleEq heq2 with ⟨t, ht, hvt⟩ | ⟨t, ht, hvt⟩
          · exact hnotVi (mem_varTuple_of_mem_varTermTuple ht hvt)
          · exact hnotBi (mem_varTuple_of_mem_varTermTuple ht hvt)
        · rcases mem_freeVars_baTupleEq heq3 with ⟨t, ht, hvt⟩ | ⟨t, ht, hvt⟩
          · exact hnotVi (mem_varTuple_of_mem_varTermTuple ht hvt)
          · exact hnotAi (mem_varTuple_of_mem_varTermTuple ht hvt)
        · rcases mem_freeVars_baTupleEq heq4 with ⟨t, ht, hvt⟩ | ⟨t, ht, hvt⟩
          · exact hnotBi (mem_varTuple_of_mem_varTermTuple ht hvt)
          · exact checkNextB ht hvt
      · have h1le : 1 ≤ X.length := Nat.pos_of_ne_zero hn
        obtain ⟨_, hnotA1, hnotB1⟩ := hnotSpring 1 (le_refl 1) h1le
        rcases mem_freeVars_phiZero hphi0 with ha1 | hb1
        · obtain ⟨t, ht, hvt⟩ := mem_ts_of_termVars_colorVarsOfFlat ha1
          exact hnotA1 (mem_varTuple_of_mem_varTermTuple ht hvt)
        · obtain ⟨t, ht, hvt⟩ := mem_ts_of_termVars_colorVarsOfFlat hb1
          exact hnotB1 (mem_varTuple_of_mem_varTermTuple ht hvt)
  · unfold chiAccept at hacc
    rcases mem_freeVars_baTupleEq hacc with ⟨t, ht, hvt⟩ | ⟨t, ht, hvt⟩
    · exact hnotYT (mem_basicVarList_of_termVars ⟨t, ColorVars.mem_toList_of_mem_q ht, hvt⟩)
    · exact notMem_freeVars_of_mem_natToTermTuple ht v hvt

/-! ### Alphabet-uniform representation of `Ω(X, P)` for Corollary 5 (`main.tex:1435-1459`) -/

/-- Bit-coded instruction action for the alphabet-uniform polynomial-time builder of `Ω(X, P)`. -/
inductive CodeAct where
  /-- Overwrite scanned cell with symbol bit-code `code`. -/
  | write (code : List Bool)
  /-- Move head right (`R`). -/
  | moveR
  /-- Move head left (`L`). -/
  | moveL
  deriving DecidableEq, Inhabited

/-- Bit-coded single-operand Turing machine instruction. -/
structure CodeInstr where
  /-- Source state index `i`. -/
  srcState : ℕ
  /-- Inner bit-code `cα` of scanned symbol `α`. -/
  readCode : List Bool
  /-- Destination state index `j`. -/
  dstState : ℕ
  /-- Bit-coded action `β`. -/
  act : CodeAct
  deriving DecidableEq, Inhabited

/-- Alphabet-uniform input record representing any `(P : SingleTapeTM A, X : List A)` for
polynomial-time construction of `omegaSentence P X` (`Corollary 5`, `main.tex:1435-1459`). -/
structure UniformSingleTMInput where
  /-- Bit-width parameter `r` (`(r + 1)`-bit inner codes). -/
  r : ℕ
  /-- `(r + 1)`-bit code of `⊳`. -/
  startCode : List Bool
  /-- `(r + 1)`-bit code of `Λ`. -/
  blankCode : List Bool
  /-- Full instruction list (idle-run rules followed by `P.instrs`). -/
  fullInstrs : List CodeInstr
  /-- Input word `X` encoded symbol-by-symbol via `P.symCode`. -/
  inputCodes : List (List Bool)
  deriving DecidableEq, Inhabited

/-- Canonical projection of any `(P : SingleTapeTM A, X : List A)` to `UniformSingleTMInput`. -/
@[expose]
def encodeSingleTMInput {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (X : List A) :
    UniformSingleTMInput where
  r := P.r
  startCode := P.symCode P.alph.start
  blankCode := P.symCode P.alph.blank
  fullInstrs := P.fullInstrs.map fun ins ↦
    { srcState := ins.srcState
      readCode := P.symCode ins.readSym
      dstState := ins.dstState
      act := match ins.act with
        | .write b => .write (P.symCode b)
        | .moveR => .moveR
        | .moveL => .moveL }
  inputCodes := X.map P.symCode

/-- Build `Ω(X, P)` uniformly from `u : UniformSingleTMInput`. -/
@[expose]
def buildOmegaUniform (u : UniformSingleTMInput) : BAFormula :=
  let n := u.inputCodes.length
  let T := expStep n
  let len := 2 * n + 3 * u.r + 5
  let y0Vars := basicVarList n u.r 0
  let yTVars := basicVarList n u.r T
  let y0 := basicColorVars n u.r 0
  let yT := basicColorVars n u.r T
  let timer0 :=
    piTimer y0 (u.startCode.map boolTerm) (natToTermTuple (u.r + 1) 0)
      (natToTermTuple (n + 1) 0)
  let initClauses :=
    (List.range (n + 1)).map fun eta ↦
      let code := if eta == 0 then u.startCode else u.inputCodes.getD (eta - 1) u.blankCode
      psiClause y0 (natToTermTuple (n + 1) eta) (code.map boolTerm)
  let u0Vars := varTuple .u 0 (n + 1)
  let u0Terms := u0Vars.map .var
  let tailBlank :=
    baAlls u0Vars
      (.imp (baTupleLt (natToTermTuple (n + 1) n) u0Terms)
        (psiClause y0 u0Terms (u.blankCode.map boolTerm)))
  let chi0 := BAFormula.conj timer0 (.conj (baBigConj initClauses) tailBlank)
  let a1Col := if n = 0 then y0 else colorVarsOfFlat n u.r (varTermTuple .a 1 len)
  let b1Col := if n = 0 then yT else colorVarsOfFlat n u.r (varTermTuple .b 1 len)
  let buildPhiInstr (ins : CodeInstr) (k : ℕ) (yt yt1 : ColorVars) : BAFormula :=
    let uVars := varTuple .u k (n + 1)
    let hVars := varTuple .h k (u.r + 1)
    let uTerms := uVars.map .var
    let hTerms := hVars.map .var
    let uBeta := match ins.act with
      | .write _ => uTerms
      | .moveR => baIncTuple uTerms
      | .moveL => baDecTuple uTerms
    let gam := match ins.act with
      | .write bCode => baTupleEq hTerms (bCode.map boolTerm)
      | .moveR | .moveL => psiClause yt uBeta hTerms
    baAlls uVars
      (.imp (piTimer yt (ins.readCode.map boolTerm) (natToTermTuple (u.r + 1) ins.srcState) uTerms)
        (.conj (deltaCop n u.r k yt yt1 uBeta)
          (baAlls hVars
            (.imp gam
              (.conj (deltaWr yt1 uBeta hTerms)
                (piTimer yt1 hTerms (natToTermTuple (u.r + 1) ins.dstState) uBeta))))))
  let phi0 := baBigConj (u.fullInstrs.zipIdx.map fun ⟨ins, idx⟩ ↦
    buildPhiInstr ins (idx + 1) a1Col b1Col)
  let thetas := (List.range n).map fun i ↦ thetaSpring len n y0 yT (i + 1)
  let compressedSim :=
    if n = 0 then phi0
    else wrapSpringQuantifiers len n (.imp (baBigConj thetas) phi0)
  baAlls y0Vars (baAlls yTVars (.imp (.conj chi0 compressedSim) (chiAccept u.r yT)))

/-- **Exact agreement**: `buildOmegaUniform (encodeSingleTMInput P X) = omegaSentence P X` for
every finite alphabet `A`, every `P : SingleTapeTM A`, and every input word `X : List A`. -/
theorem buildOmegaUniform_eq_omegaSentence {A : Type*} [DecidableEq A] (P : SingleTapeTM A)
    (X : List A) :
    buildOmegaUniform (encodeSingleTMInput P X) = omegaSentence P X := by
  unfold buildOmegaUniform encodeSingleTMInput omegaSentence
  dsimp only [chiInit]
  simp only [List.length_map]
  congr 2
  congr 2
  · congr 1
    congr 2
    refine List.map_congr_left fun eta heta ↦ ?_
    rw [List.mem_range] at heta
    by_cases h0 : eta = 0
    · subst h0; simp
    · have hlt : eta - 1 < X.length := by omega
      simp [h0, hlt, List.getD_eq_getElem?_getD]
  · have hphiEq (yt yt1 : ColorVars) :
        baBigConj
          (((P.fullInstrs.map fun ins ↦
            ({ srcState := ins.srcState
               readCode := P.symCode ins.readSym
               dstState := ins.dstState
               act := match ins.act with
                 | .write b => .write (P.symCode b)
                 | .moveR => .moveR
                 | .moveL => .moveL } : CodeInstr)).zipIdx).map fun ⟨ins, idx⟩ ↦
            let uVars := varTuple .u (idx + 1) (X.length + 1)
            let hVars := varTuple .h (idx + 1) (P.r + 1)
            let uTerms := uVars.map .var
            let hTerms := hVars.map .var
            let uBeta := match ins.act with
              | .write _ => uTerms
              | .moveR => baIncTuple uTerms
              | .moveL => baDecTuple uTerms
            let gam := match ins.act with
              | .write bCode => baTupleEq hTerms (bCode.map boolTerm)
              | .moveR | .moveL => psiClause yt uBeta hTerms
            baAlls uVars
              (.imp (piTimer yt (ins.readCode.map boolTerm)
                  (natToTermTuple (P.r + 1) ins.srcState) uTerms)
                (.conj (deltaCop X.length P.r (idx + 1) yt yt1 uBeta)
                  (baAlls hVars
                    (.imp gam
                      (.conj (deltaWr yt1 uBeta hTerms)
                        (piTimer yt1 hTerms (natToTermTuple (P.r + 1) ins.dstState) uBeta))))))) =
        phiZero P X.length yt yt1 := by
      unfold phiZero
      rw [List.zipIdx_map, List.map_map]
      congr 1
      refine List.map_congr_left fun ⟨ins, idx⟩ _ ↦ ?_
      dsimp only [Function.comp_apply, Prod.map_apply, id_eq, phiInstr]
      cases ins.act <;> rfl
    split_ifs with hn0
    · exact hphiEq _ _
    · congr 1
      congr 1
      exact hphiEq _ _

/-! ## Section 7: Equivalence-nontrivial theories (`main.tex:1462-1608`) -/

/-- Definition 3 (, `main.tex:1470-1473`): an `L`-structure `M` is `~`-nontrivial for
a binary relation `r : L.Relations 2` if `r` is an equivalence relation on `M` with at least two
`r`-inequivalent elements. -/
public abbrev IsEquivRelNontrivialStructure {L : FirstOrder.Language} (r : L.Relations 2)
    (M : Type*) [L.Structure M] : Prop :=
  ModelTheory.IsFormulaEquiv (ModelTheory.relFormula₂ r) M ∧
    ModelTheory.IsFormulaNontrivial (ModelTheory.relFormula₂ r) M

/-- Definition 3 (, `main.tex:1473-1474`): a class `K` of `L`-structures is
`~`-nontrivial for `r : L.Relations 2`. -/
public abbrev IsEquivRelNontrivialClass {L : FirstOrder.Language} (r : L.Relations 2)
    (K : Set (CategoryTheory.Bundled L.Structure)) : Prop :=
  ModelTheory.IsClassEquivNontrivial (ModelTheory.relFormula₂ r) K

/-- Definition 3 (, `main.tex:1474-1475`): a theory `T : L.Theory` is `~`-nontrivial
for `r : L.Relations 2`. -/
public abbrev IsEquivRelNontrivialTheory {L : FirstOrder.Language} (r : L.Relations 2)
    (T : L.Theory) : Prop :=
  ModelTheory.IsTheoryEquivNontrivial (ModelTheory.relFormula₂ r) T

/-- Definition 3 (, `main.tex:1475-1481`): a theory `T : L.Theory` is
*equational-nontrivial* via an inequality formula `neq : L.Formula (Fin 2)` if `¬neq` defines an
equivalence relation on every model of `T` and `∃ x y, neq(x, y)` holds in some model of `T`. -/
@[expose]
def IsEquationalNontrivialTheory {L : FirstOrder.Language} (neq : L.Formula (Fin 2))
    (T : L.Theory) : Prop :=
  ModelTheory.IsTheoryEquivNontrivial neq.not T

end Papers.arxiv_1907_04521
