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

public import CslibFrontier.Computability.Complexity.Problems.TQBF
public import Papers.arxiv_1907_04521.SimulatingFormulas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# Equivalence-Relation Relativization and Boolean Elimination (`arXiv:1907.04521`, Section 7)

This module formalizes the model-theoretic and syntactic Boolean-elimination reductions in
Section 7 of `arXiv:1907.04521` (*"The complexity of the theory of a single equivalence relation"*,
`main.tex:1462-1618`):

* **Closed Boolean sentences and `QBF` bridge**: exact evaluation-preserving and free-variable
  preserving translation `baFormulaToQBF : BAFormula → QBF BAVar`
  (`eval_baFormulaToQBF_eq_true_iff`, `closed_baFormulaToQBF_iff`).
* **Model-theoretic translations `φ^(2.0)`, `φ^(2.1)`, `φ^(2.2)` (`main.tex:1506-1618`)**:
  `phi20`, `phi21`, `phi21Univ`, `phi22`, and `phi22Univ`, proving exact truth and semantic
  consequence equivalences over `~`-nontrivial structures, classes, and theories (including
  equational-nontrivial theories and pure equality) via `PaperLib.ModelTheory`.
* **Syntactic Boolean elimination with linear symbol-length growth (`main.tex:1511-1608`)**:
  pure equivalence-signature syntax `EquivFormula` and translations `elimBA20` and `elimBA21`
  eliminating `∩, ∪, C, 0, 1` with linear `symLen` bounds (`symLen_elimBA20_le`,
  `symLen_elimOmega20_le`, `symLen_elimOmega21_le`, `symLen_elimOmega22_le`).
-/

public section

open FirstOrder Language PaperLib Cslib.Logic.PL

namespace Papers.arxiv_1907_04521

/-! ## Part 1: `BAFormula` to `QBF` bridge -/

/-- Translate a `BATerm` to a quantifier-free `QBF BAVar`. -/
@[expose]
def baTermToQBF : BATerm → QBF BAVar
  | .var v => .var v
  | .zero => .bot
  | .one => .top
  | .compl t => .not (baTermToQBF t)
  | .inter t₁ t₂ => .and (baTermToQBF t₁) (baTermToQBF t₂)
  | .union t₁ t₂ => .or (baTermToQBF t₁) (baTermToQBF t₂)

/-- Translate a `BAFormula` to an equivalent `QBF BAVar`. -/
@[expose]
def baFormulaToQBF : BAFormula → QBF BAVar
  | .eq t₁ t₂ =>
    .or (.and (baTermToQBF t₁) (baTermToQBF t₂))
      (.and (.not (baTermToQBF t₁)) (.not (baTermToQBF t₂)))
  | .neg φ => .not (baFormulaToQBF φ)
  | .conj φ ψ => .and (baFormulaToQBF φ) (baFormulaToQBF ψ)
  | .disj φ ψ => .or (baFormulaToQBF φ) (baFormulaToQBF ψ)
  | .imp φ ψ => .or (.not (baFormulaToQBF φ)) (baFormulaToQBF ψ)
  | .all v φ => .all v (baFormulaToQBF φ)
  | .ex v φ => .ex v (baFormulaToQBF φ)

@[simp]
theorem eval_baTermToQBF (env : BAVar → Bool) (t : BATerm) :
    (baTermToQBF t).eval env = t.eval env := by
  induction t with
  | var _ | zero | one => rfl
  | compl t ih => simp [baTermToQBF, ih]
  | inter t₁ t₂ ih₁ ih₂ => simp [baTermToQBF, ih₁, ih₂]
  | union t₁ t₂ ih₁ ih₂ => simp [baTermToQBF, ih₁, ih₂]

theorem eval_baFormulaToQBF_eq_true_iff (env : BAVar → Bool) (φ : BAFormula) :
    (baFormulaToQBF φ).eval env = true ↔ φ.Eval env := by
  induction φ generalizing env with
  | eq t₁ t₂ =>
    simp only [baFormulaToQBF, QBF.eval_or, QBF.eval_and, QBF.eval_not, eval_baTermToQBF,
      BAFormula.eval_eq]
    cases t₁.eval env <;> cases t₂.eval env <;> simp
  | neg φ ih =>
    simp only [baFormulaToQBF, QBF.eval_not, Bool.not_eq_true', BAFormula.eval_neg, ← ih]
    cases (baFormulaToQBF φ).eval env <;> simp
  | conj φ ψ ih₁ ih₂ =>
    simp [baFormulaToQBF, ← ih₁, ← ih₂]
  | disj φ ψ ih₁ ih₂ =>
    simp [baFormulaToQBF, ← ih₁, ← ih₂]
  | imp φ ψ ih₁ ih₂ =>
    simp only [baFormulaToQBF, QBF.eval_or, QBF.eval_not, BAFormula.eval_imp, ← ih₁, ← ih₂]
    cases (baFormulaToQBF φ).eval env <;> cases (baFormulaToQBF ψ).eval env <;> simp
  | all v φ ih =>
    rw [baFormulaToQBF, QBF.eval_all_eq_true_iff, BAFormula.eval_all]
    exact forall_congr' fun b ↦ ih _
  | ex v φ ih =>
    rw [baFormulaToQBF, QBF.eval_ex_eq_true_iff, BAFormula.eval_ex]
    exact exists_congr fun b ↦ ih _

@[simp]
theorem freeVars_baTermToQBF (t : BATerm) : (baTermToQBF t).freeVars = t.freeVars := by
  induction t with
  | var _ | zero | one => rfl
  | compl t ih => exact ih
  | inter t₁ t₂ ih₁ ih₂ => rw [baTermToQBF, QBF.freeVars, BATerm.freeVars_inter, ih₁, ih₂]
  | union t₁ t₂ ih₁ ih₂ => rw [baTermToQBF, QBF.freeVars, BATerm.freeVars_union, ih₁, ih₂]

@[simp]
theorem freeVars_baFormulaToQBF (φ : BAFormula) : (baFormulaToQBF φ).freeVars = φ.freeVars := by
  induction φ with
  | eq t₁ t₂ =>
    simp [baFormulaToQBF, QBF.freeVars]
  | neg φ ih => simpa [baFormulaToQBF, QBF.freeVars] using ih
  | conj φ ψ ih₁ ih₂ => rw [baFormulaToQBF, QBF.freeVars, BAFormula.freeVars_conj, ih₁, ih₂]
  | disj φ ψ ih₁ ih₂ => rw [baFormulaToQBF, QBF.freeVars, BAFormula.freeVars_disj, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ =>
    simp [baFormulaToQBF, QBF.freeVars, ih₁, ih₂]
  | all v φ ih =>
    rw [baFormulaToQBF, QBF.freeVars, BAFormula.freeVars_all, ih]
  | ex v φ ih =>
    rw [baFormulaToQBF, QBF.freeVars, BAFormula.freeVars_ex, ih]

theorem closed_baFormulaToQBF_iff {φ : BAFormula} : (baFormulaToQBF φ).Closed ↔ φ.Closed := by
  rw [QBF.Closed, BAFormula.closed_iff, ← Finset.eq_empty_iff_forall_notMem,
    freeVars_baFormulaToQBF]

/-! ## Part 2: Model-theoretic translations `φ^(2.0)`, `φ^(2.1)`,
  `φ^(2.2)` (`main.tex:1506-1618`) -/

section ModelTheoreticTranslations

universe u v w

variable {L : FirstOrder.Language.{u, v}}

/-- Sentence `φ^(2.0) = φ^~_{c₀, c₁}` (`main.tex:1511-1561`) in a language `L` equipped with an
equivalence formula `eqv : L.Formula (Fin 2)` and two constant symbols `c₀, c₁ : L.Constants`. -/
@[expose]
def phi20 (eqv : L.Formula (Fin 2)) (c₀ c₁ : L.Constants) (φ : BAFormula) : L.Sentence :=
  BoundedFormula.subst (ModelTheory.relativizeQBF eqv (baFormulaToQBF φ))
    (Sum.elim ![Constants.term c₀, Constants.term c₁] fun _ ↦ Constants.term c₀)

/-- **Semantic equivalence for `φ^(2.0)` (`main.tex:1507-1513, 1609-1613`)**: in any structure `M`
where `eqv` is an equivalence relation and `¬eqv(c₀, c₁)`, a closed Boolean sentence `φ` is valid
over `ℬ` iff `M ⊨ phi20 eqv c₀ c₁ φ`. -/
theorem realize_phi20_iff {M : Type w} [L.Structure M] {eqv : L.Formula (Fin 2)}
    (hEqv : ModelTheory.IsFormulaEquiv eqv M) (c₀ c₁ : L.Constants)
    (hne : ¬eqv.Realize ![(c₀ : M), (c₁ : M)]) {φ : BAFormula} (hφ : φ.Closed) :
    M ⊨ phi20 eqv c₀ c₁ φ ↔ φ.Valid := by
  rw [phi20, Sentence.Realize, Formula.Realize, BoundedFormula.realize_subst]
  have hfn :
      (fun a : Fin 2 ⊕ BAVar ↦
          (Sum.elim ![Constants.term c₀, Constants.term c₁] (fun _ ↦ Constants.term c₀) a).realize
            (default : Empty → M)) =
        Sum.elim ![(c₀ : M), (c₁ : M)] fun _ ↦ (c₀ : M) := by
    ext s
    rcases s with ⟨i, hi⟩ | _
    · rcases i with _ | _ | i
      · simp
      · simp
      · omega
    · simp
  rw [hfn]
  change (ModelTheory.relativizeQBF eqv (baFormulaToQBF φ)).Realize
      (Sum.elim ![(c₀ : M), (c₁ : M)] fun _ ↦ (c₀ : M)) ↔ φ.Valid
  rw [ModelTheory.realize_relativizeQBF_iff (σ := fun _ ↦ false) hEqv hne (baFormulaToQBF φ)
      (fun x hx ↦ by
        rw [freeVars_baFormulaToQBF] at hx
        exact absurd hx (BAFormula.closed_iff.mp hφ x)),
    eval_baFormulaToQBF_eq_true_iff, φ.eval_iff_valid_of_closed hφ]

/-- Existentially parameterized sentence `φ^(2.1) = ∃ a b, ¬a ~ b ∧ φ^~_{a,b}`
(`main.tex:1594-1596`) for a binary relation symbol `r : L.Relations 2`. -/
@[expose]
def phi21 (r : L.Relations 2) (φ : BAFormula) : L.Sentence :=
  ModelTheory.existsRelativizeQBF (ModelTheory.relFormula₂ r) (baFormulaToQBF φ)

/-- Universally parameterized sentence `∀ a b, ¬a ~ b → φ^~_{a,b}` (`main.tex:1616-1618`) for a
binary relation symbol `r : L.Relations 2`. -/
@[expose]
def phi21Univ (r : L.Relations 2) (φ : BAFormula) : L.Sentence :=
  ModelTheory.forallRelativizeQBF (ModelTheory.relFormula₂ r) (baFormulaToQBF φ)

/-- **Semantic equivalence for `φ^(2.1)` on `~`-nontrivial structures (`main.tex:1609-1613`)**. -/
theorem realize_phi21_iff {M : Type w} [L.Structure M] {r : L.Relations 2}
    (hM : IsEquivRelNontrivialStructure r M) {φ : BAFormula} (hφ : φ.Closed) :
    M ⊨ phi21 r φ ↔ φ.Valid := by
  rw [phi21, ModelTheory.realize_existsRelativizeQBF_iff hM.1 hM.2
      (closed_baFormulaToQBF_iff.mpr hφ),
    eval_baFormulaToQBF_eq_true_iff, φ.eval_iff_valid_of_closed hφ]

/-- **Semantic equivalence for `phi21Univ` on `~`-nontrivial structures**. -/
theorem realize_phi21Univ_iff {M : Type w} [L.Structure M] {r : L.Relations 2}
    (hM : IsEquivRelNontrivialStructure r M) {φ : BAFormula} (hφ : φ.Closed) :
    M ⊨ phi21Univ r φ ↔ φ.Valid := by
  rw [phi21Univ, ModelTheory.realize_forallRelativizeQBF_iff hM.1 hM.2
      (closed_baFormulaToQBF_iff.mpr hφ),
    eval_baFormulaToQBF_eq_true_iff, φ.eval_iff_valid_of_closed hφ]

/-- **Class-level equivalence for `~`-nontrivial classes `K` (`main.tex:1614-1618`)**. -/
theorem class_models_phi21Univ_iff {r : L.Relations 2}
    {K : Set (CategoryTheory.Bundled.{w} L.Structure)} (hK : IsEquivRelNontrivialClass r K)
    {φ : BAFormula} (hφ : φ.Closed) :
    (∀ S ∈ K, S ⊨ phi21Univ r φ) ↔ φ.Valid := by
  obtain ⟨hAllEqv, ⟨S₀, hS₀, hNt₀⟩⟩ := ModelTheory.isClassEquivNontrivial_iff.mp hK
  constructor
  · intro hall
    exact (realize_phi21Univ_iff ⟨hAllEqv S₀ hS₀, hNt₀⟩ hφ).mp (hall S₀ hS₀)
  · intro hval S hS
    by_cases hNtS : ModelTheory.IsFormulaNontrivial (ModelTheory.relFormula₂ r) S
    · exact (realize_phi21Univ_iff ⟨hAllEqv S hS, hNtS⟩ hφ).mpr hval
    · rw [ModelTheory.isFormulaNontrivial_iff] at hNtS
      push Not at hNtS
      exact ModelTheory.realize_forallRelativizeQBF_of_all_equiv hNtS (baFormulaToQBF φ)

/-- **Theory-level equivalence for `~`-nontrivial theories `T` (`main.tex:1614-1618`)**. -/
theorem theory_models_phi21Univ_iff {r : L.Relations 2} {T : L.Theory}
    (hT : IsEquivRelNontrivialTheory r T) {φ : BAFormula} (hφ : φ.Closed) :
    T ⊨ᵇ phi21Univ r φ ↔ φ.Valid := by
  rw [phi21Univ, ModelTheory.models_forallRelativizeQBF_iff hT (closed_baFormulaToQBF_iff.mpr hφ),
    eval_baFormulaToQBF_eq_true_iff, φ.eval_iff_valid_of_closed hφ]

/-- Existentially parameterized sentence `φ^(2.2) = ∃ a b, N(a, b) ∧ φ^N_{a,b}`
(`main.tex:1600-1605`) for an inequality formula `neq : L.Formula (Fin 2)`. -/
@[expose]
def phi22 (neq : L.Formula (Fin 2)) (φ : BAFormula) : L.Sentence :=
  ModelTheory.existsRelativizeQBF neq.not (baFormulaToQBF φ)

/-- Universally parameterized sentence `∀ a b, N(a, b) → φ^N_{a,b}` (`main.tex:1616-1618`) for an
inequality formula `neq : L.Formula (Fin 2)`. -/
@[expose]
def phi22Univ (neq : L.Formula (Fin 2)) (φ : BAFormula) : L.Sentence :=
  ModelTheory.forallRelativizeQBF neq.not (baFormulaToQBF φ)

/-- **Semantic equivalence for `φ^(2.2)` on equational-nontrivial structures
(`main.tex:1609-1613`)**. -/
theorem realize_phi22_iff {M : Type w} [L.Structure M] {neq : L.Formula (Fin 2)}
    (hEqv : ModelTheory.IsFormulaEquiv neq.not M) (hNt : ∃ a b : M, neq.Realize ![a, b])
    {φ : BAFormula} (hφ : φ.Closed) :
    M ⊨ phi22 neq φ ↔ φ.Valid := by
  have hNt' : ModelTheory.IsFormulaNontrivial neq.not M := by
    rw [ModelTheory.isFormulaNontrivial_iff]
    obtain ⟨a, b, hab⟩ := hNt
    exact ⟨a, b, by simpa using hab⟩
  rw [phi22, ModelTheory.realize_existsRelativizeQBF_iff hEqv hNt'
      (closed_baFormulaToQBF_iff.mpr hφ),
    eval_baFormulaToQBF_eq_true_iff, φ.eval_iff_valid_of_closed hφ]

/-- **Theory-level equivalence for equational-nontrivial theories (`main.tex:1614-1618`)**. -/
theorem theory_models_phi22Univ_iff {neq : L.Formula (Fin 2)} {T : L.Theory}
    (hT : IsEquationalNontrivialTheory neq T) {φ : BAFormula} (hφ : φ.Closed) :
    T ⊨ᵇ phi22Univ neq φ ↔ φ.Valid := by
  rw [phi22Univ, ModelTheory.models_forallRelativizeQBF_iff hT (closed_baFormulaToQBF_iff.mpr hφ),
    eval_baFormulaToQBF_eq_true_iff, φ.eval_iff_valid_of_closed hφ]

/-- **Pure-equality specialization**: for any first-order theory `T : L.Theory` admitting a
`Nontrivial` model and any closed `φ : BAFormula`, `T` models the pure-equality relativization of
`φ` iff `φ` is valid over `ℬ`. -/
theorem pureEquality_models_iff {T : L.Theory}
    (hT : ∃ M : Theory.ModelType.{u, v, max u v} T, Nontrivial M) {φ : BAFormula} (hφ : φ.Closed) :
    T ⊨ᵇ ModelTheory.forallRelativizeQBF (ModelTheory.equalFormula L) (baFormulaToQBF φ) ↔
      φ.Valid := by
  rw [ModelTheory.models_forallRelativizeQBF_equalFormula_iff hT
      (closed_baFormulaToQBF_iff.mpr hφ),
    eval_baFormulaToQBF_eq_true_iff, φ.eval_iff_valid_of_closed hφ]

end ModelTheoreticTranslations

/-! ## Part 3: Syntactic Boolean elimination & linear length bounds (`main.tex:1511-1608`) -/

/-- Atomic endpoint in a pure equivalence-signature formula (`BAVar` or one of the two class
representatives `c₀ / a` and `c₁ / b`). -/
inductive EquivEndpoint where
  /-- Boolean variable `v : BAVar`. -/
  | bavar (v : BAVar)
  /-- First parameter (`c₀` in `2.0`, `a` in `2.1`/`2.2`). -/
  | param0
  /-- Second parameter (`c₁` in `2.0`, `b` in `2.1`/`2.2`). -/
  | param1
  deriving DecidableEq, Inhabited

/-- Natural-language symbol length of an `EquivEndpoint`. -/
@[expose]
def EquivEndpoint.symLen : EquivEndpoint → ℕ
  | .bavar v => v.symLen
  | .param0 => 1
  | .param1 => 1

/-- Pure equivalence-signature formulas produced by eliminating Boolean operations `∩, ∪, C, 0, 1`
(`main.tex:1511-1608`). -/
inductive EquivFormula where
  /-- Atomic equivalence `x ~ y`. -/
  | rel (x y : EquivEndpoint)
  /-- Negation `¬(φ)`. -/
  | neg (φ : EquivFormula)
  /-- Conjunction `(φ ∧ ψ)`. -/
  | conj (φ ψ : EquivFormula)
  /-- Disjunction `(φ ∨ ψ)`. -/
  | disj (φ ψ : EquivFormula)
  /-- Implication `(φ → ψ)`. -/
  | imp (φ ψ : EquivFormula)
  /-- Universal quantification `∀ v (φ)`. -/
  | allBAVar (v : BAVar) (φ : EquivFormula)
  /-- Existential quantification `∃ v (φ)`. -/
  | exBAVar (v : BAVar) (φ : EquivFormula)
  /-- Existential quantification `∃ a, b (φ)` over the two class parameters (`2.1`/`2.2`). -/
  | exParams (φ : EquivFormula)
  /-- Universal quantification `∀ a, b (φ)` over the two class parameters. -/
  | allParams (φ : EquivFormula)
  deriving DecidableEq, Inhabited

/-- Natural-language symbol count of `EquivFormula`. -/
@[expose]
def EquivFormula.symLen : EquivFormula → ℕ
  | .rel x y => x.symLen + y.symLen + 1
  | .neg φ => φ.symLen + 3
  | .conj φ ψ => φ.symLen + ψ.symLen + 3
  | .disj φ ψ => φ.symLen + ψ.symLen + 3
  | .imp φ ψ => φ.symLen + ψ.symLen + 3
  | .allBAVar v φ => v.symLen + φ.symLen + 3
  | .exBAVar v φ => v.symLen + φ.symLen + 3
  | .exParams φ => φ.symLen + 8
  | .allParams φ => φ.symLen + 8

/-- Natural-language symbol count when every atomic `x ~ y` is replaced by `¬N(x, y)` using an
inequality formula `N` of base overhead `neqBaseLen` (`main.tex:1600-1607`). -/
@[expose]
def EquivFormula.symLenViaNeq (neqBaseLen : ℕ) : EquivFormula → ℕ
  | .rel x y => x.symLen + y.symLen + neqBaseLen + 4
  | .neg φ => φ.symLenViaNeq neqBaseLen + 3
  | .conj φ ψ => φ.symLenViaNeq neqBaseLen + ψ.symLenViaNeq neqBaseLen + 3
  | .disj φ ψ => φ.symLenViaNeq neqBaseLen + ψ.symLenViaNeq neqBaseLen + 3
  | .imp φ ψ => φ.symLenViaNeq neqBaseLen + ψ.symLenViaNeq neqBaseLen + 3
  | .allBAVar v φ => v.symLen + φ.symLenViaNeq neqBaseLen + 3
  | .exBAVar v φ => v.symLen + φ.symLenViaNeq neqBaseLen + 3
  | .exParams φ => φ.symLenViaNeq neqBaseLen + 8
  | .allParams φ => φ.symLenViaNeq neqBaseLen + 8

/-- Evaluation of `EquivEndpoint` in a domain `M` with parameters `c₀, c₁ : M`. -/
@[expose]
def EquivEndpoint.eval {M : Type*} (c₀ c₁ : M) (env : BAVar → M) : EquivEndpoint → M
  | .bavar v => env v
  | .param0 => c₀
  | .param1 => c₁

/-- Satisfaction of `EquivFormula` over `(M, r)` with parameters `c₀, c₁ : M`. -/
@[expose]
def EquivFormula.Eval {M : Type*} (r : M → M → Prop) (c₀ c₁ : M) (env : BAVar → M) :
    EquivFormula → Prop
  | .rel x y => r (x.eval c₀ c₁ env) (y.eval c₀ c₁ env)
  | .neg φ => ¬φ.Eval r c₀ c₁ env
  | .conj φ ψ => φ.Eval r c₀ c₁ env ∧ ψ.Eval r c₀ c₁ env
  | .disj φ ψ => φ.Eval r c₀ c₁ env ∨ ψ.Eval r c₀ c₁ env
  | .imp φ ψ => φ.Eval r c₀ c₁ env → ψ.Eval r c₀ c₁ env
  | .allBAVar v φ => ∀ m : M, φ.Eval r c₀ c₁ (Function.update env v m)
  | .exBAVar v φ => ∃ m : M, φ.Eval r c₀ c₁ (Function.update env v m)
  | .exParams φ => ∃ a b : M, φ.Eval r a b env
  | .allParams φ => ∀ a b : M, φ.Eval r a b env

mutual
  /-- Elimination of Boolean operations testing `t ~ c₁` (`main.tex:1520-1549`). -/
  @[expose]
  def elimTermIsOne : BATerm → EquivFormula
    | .var v => .rel (.bavar v) .param1
    | .zero => .rel .param0 .param1
    | .one => .rel .param1 .param1
    | .compl t => elimTermIsZero t
    | .inter t₁ t₂ => .conj (elimTermIsOne t₁) (elimTermIsOne t₂)
    | .union t₁ t₂ => .disj (elimTermIsOne t₁) (elimTermIsOne t₂)

  /-- Elimination of Boolean operations testing `t ~ c₀` (`main.tex:1520-1549`). -/
  @[expose]
  def elimTermIsZero : BATerm → EquivFormula
    | .var v => .rel (.bavar v) .param0
    | .zero => .rel .param0 .param0
    | .one => .rel .param1 .param0
    | .compl t => elimTermIsOne t
    | .inter t₁ t₂ => .disj (elimTermIsZero t₁) (elimTermIsZero t₂)
    | .union t₁ t₂ => .conj (elimTermIsZero t₁) (elimTermIsZero t₂)
end

/-- Syntactic elimination `φ ↦ φ^(2.0)` into the pure equivalence signature with constants `c₀, c₁`
(`main.tex:1514-1561`). -/
@[expose]
def elimBA20 : BAFormula → EquivFormula
  | .eq t₁ t₂ =>
    .disj (.conj (elimTermIsOne t₁) (elimTermIsOne t₂))
      (.conj (elimTermIsZero t₁) (elimTermIsZero t₂))
  | .neg φ => .neg (elimBA20 φ)
  | .conj φ ψ => .conj (elimBA20 φ) (elimBA20 ψ)
  | .disj φ ψ => .disj (elimBA20 φ) (elimBA20 ψ)
  | .imp φ ψ => .imp (elimBA20 φ) (elimBA20 ψ)
  | .all v φ =>
    .allBAVar v (.imp (.disj (.rel (.bavar v) .param0) (.rel (.bavar v) .param1)) (elimBA20 φ))
  | .ex v φ =>
    .exBAVar v (.conj (.disj (.rel (.bavar v) .param0) (.rel (.bavar v) .param1)) (elimBA20 φ))

/-- Parameter-quantified syntactic elimination `φ^(2.1) = ∃ a, b [¬a ~ b ∧ φ^~_{a,b}]`
(`main.tex:1594-1596`). -/
@[expose]
def elimBA21 (φ : BAFormula) : EquivFormula :=
  .exParams (.conj (.neg (.rel .param0 .param1)) (elimBA20 φ))

private theorem symLen_elimTerm_le (t : BATerm) :
    (elimTermIsOne t).symLen ≤ 3 * t.symLen ∧ (elimTermIsZero t).symLen ≤ 3 * t.symLen := by
  induction t with
  | var v =>
    have hv := v.four_le_symLen
    simp only [elimTermIsOne, elimTermIsZero, EquivFormula.symLen, EquivEndpoint.symLen,
      BATerm.symLen_var]
    omega
  | zero =>
    simp [elimTermIsOne, elimTermIsZero, EquivFormula.symLen, EquivEndpoint.symLen]
  | one =>
    simp [elimTermIsOne, elimTermIsZero, EquivFormula.symLen, EquivEndpoint.symLen]
  | compl t ih =>
    simp only [elimTermIsOne, elimTermIsZero, BATerm.symLen_compl]
    omega
  | inter t₁ t₂ ih₁ ih₂ =>
    simp only [elimTermIsOne, elimTermIsZero, EquivFormula.symLen, BATerm.symLen_inter]
    omega
  | union t₁ t₂ ih₁ ih₂ =>
    simp only [elimTermIsOne, elimTermIsZero, EquivFormula.symLen, BATerm.symLen_union]
    omega

/-- **Linear symbol-length bound for `elimBA20`**: for every `φ : BAFormula`,
`(elimBA20 φ).symLen ≤ 9 * φ.symLen`. -/
theorem symLen_elimBA20_le (φ : BAFormula) : (elimBA20 φ).symLen ≤ 9 * φ.symLen := by
  induction φ with
  | eq t₁ t₂ =>
    obtain ⟨h1a, h1b⟩ := symLen_elimTerm_le t₁
    obtain ⟨h2a, h2b⟩ := symLen_elimTerm_le t₂
    simp only [elimBA20, EquivFormula.symLen, BAFormula.symLen_eq]
    omega
  | neg φ ih =>
    simp only [elimBA20, EquivFormula.symLen, BAFormula.symLen_neg]
    omega
  | conj φ ψ ih₁ ih₂ =>
    simp only [elimBA20, EquivFormula.symLen, BAFormula.symLen_conj]
    omega
  | disj φ ψ ih₁ ih₂ =>
    simp only [elimBA20, EquivFormula.symLen, BAFormula.symLen_disj]
    omega
  | imp φ ψ ih₁ ih₂ =>
    simp only [elimBA20, EquivFormula.symLen, BAFormula.symLen_imp]
    omega
  | all v φ ih =>
    simp only [elimBA20, EquivFormula.symLen, EquivEndpoint.symLen, BAFormula.symLen_all]
    omega
  | ex v φ ih =>
    simp only [elimBA20, EquivFormula.symLen, EquivEndpoint.symLen, BAFormula.symLen_ex]
    omega

private theorem baFormula_symLen_ge_three (φ : BAFormula) : 3 ≤ φ.symLen := by
  have hterm (t : BATerm) : 1 ≤ t.symLen := by
    cases t with
    | var v => have := v.four_le_symLen; simp only [BATerm.symLen_var]; omega
    | zero | one => simp
    | compl _ | inter _ _ | union _ _ => simp
  cases φ with
  | eq t₁ t₂ =>
    have := hterm t₁
    have := hterm t₂
    simp only [BAFormula.symLen_eq]
    omega
  | neg _ | conj _ _ | disj _ _ | imp _ _ | all _ _ | ex _ _ =>
    simp

/-- **Linear symbol-length bound for `Ω(X, P)^(2.0)` (`main.tex:1585-1586`)**. -/
theorem symLen_elimOmega20_le {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (X : List A) :
    (elimBA20 (omegaSentence P X)).symLen ≤ 9 * (omegaSentence P X).symLen := by
  exact symLen_elimBA20_le (omegaSentence P X)

/-- **Linear symbol-length bound for `Ω(X, P)^(2.1)` (`main.tex:1596-1598`)**. -/
theorem symLen_elimOmega21_le {A : Type*} [DecidableEq A] (P : SingleTapeTM A) (X : List A) :
    (elimBA21 (omegaSentence P X)).symLen ≤ 15 * (omegaSentence P X).symLen := by
  have h20 := symLen_elimBA20_le (omegaSentence P X)
  have hge := baFormula_symLen_ge_three (omegaSentence P X)
  simp only [elimBA21, EquivFormula.symLen, EquivEndpoint.symLen]
  omega

/-- **Linear symbol-length bound for `Ω(X, P)^(2.2)` (`main.tex:1605-1608`)**. -/
theorem symLen_elimOmega22_le {A : Type*} [DecidableEq A] (neqBaseLen : ℕ) (P : SingleTapeTM A)
    (X : List A) :
    (elimBA21 (omegaSentence P X)).symLenViaNeq neqBaseLen ≤
      15 * (neqBaseLen + 3) * (omegaSentence P X).symLen := by
  have hmul (θ : EquivFormula) : θ.symLenViaNeq neqBaseLen ≤ (neqBaseLen + 3) * θ.symLen := by
    induction θ with
    | rel x y =>
      have hx : 1 ≤ x.symLen := by
        cases x with
        | bavar v => have := v.four_le_symLen; simp only [EquivEndpoint.symLen]; omega
        | param0 | param1 => simp [EquivEndpoint.symLen]
      have hy : 1 ≤ y.symLen := by
        cases y with
        | bavar v => have := v.four_le_symLen; simp only [EquivEndpoint.symLen]; omega
        | param0 | param1 => simp [EquivEndpoint.symLen]
      simp only [EquivFormula.symLenViaNeq, EquivFormula.symLen]
      nlinarith
    | neg _ ih =>
      simp only [EquivFormula.symLenViaNeq, EquivFormula.symLen]
      nlinarith
    | conj _ _ ih₁ ih₂ | disj _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
      simp only [EquivFormula.symLenViaNeq, EquivFormula.symLen]
      nlinarith
    | allBAVar _ _ ih | exBAVar _ _ ih | exParams _ ih | allParams _ ih =>
      simp only [EquivFormula.symLenViaNeq, EquivFormula.symLen]
      nlinarith
  exact (hmul _).trans (by
    have h21 := symLen_elimOmega21_le P X
    nlinarith)

private theorem elimTerm_eval_iff {M : Type*} {r : M → M → Prop} (hEqv : Equivalence r)
    {c₀ c₁ : M} (hne : ¬r c₀ c₁) (t : BATerm) {env : BAVar → M} {σ : BAVar → Bool}
    (hcoupl : ∀ v ∈ t.freeVars, r (env v) (cond (σ v) c₁ c₀)) :
    ((elimTermIsOne t).Eval r c₀ c₁ env ↔ t.eval σ = true) ∧
      ((elimTermIsZero t).Eval r c₀ c₁ env ↔ t.eval σ = false) := by
  induction t with
  | var v =>
    have hv := hcoupl v (by simp)
    simp only [elimTermIsOne, elimTermIsZero, EquivFormula.Eval, EquivEndpoint.eval,
      BATerm.eval_var]
    cases hσ : σ v
    · simp only [hσ, Bool.cond_false] at hv ⊢
      exact ⟨⟨fun h1 ↦ False.elim (hne (hEqv.trans (hEqv.symm hv) h1)), Bool.noConfusion⟩,
        ⟨fun _ ↦ trivial, fun _ ↦ hv⟩⟩
    · simp only [hσ, Bool.cond_true] at hv ⊢
      exact ⟨⟨fun _ ↦ trivial, fun _ ↦ hv⟩,
        ⟨fun h0 ↦ False.elim (hne (hEqv.trans (hEqv.symm h0) hv)), Bool.noConfusion⟩⟩
  | zero =>
    simp only [elimTermIsOne, elimTermIsZero, EquivFormula.Eval, EquivEndpoint.eval,
      BATerm.eval_zero]
    exact ⟨⟨fun h ↦ False.elim (hne h), Bool.noConfusion⟩, ⟨fun _ ↦ trivial, fun _ ↦ hEqv.refl _⟩⟩
  | one =>
    simp only [elimTermIsOne, elimTermIsZero, EquivFormula.Eval, EquivEndpoint.eval,
      BATerm.eval_one]
    exact ⟨⟨fun _ ↦ trivial, fun _ ↦ hEqv.refl _⟩,
      ⟨fun h ↦ False.elim (hne (hEqv.symm h)), Bool.noConfusion⟩⟩
  | compl t ih =>
    obtain ⟨ih1, ih0⟩ := ih hcoupl
    simp only [elimTermIsOne, elimTermIsZero, BATerm.eval_compl, ih0, ih1]
    cases t.eval σ <;> simp
  | inter t₁ t₂ ih₁ ih₂ =>
    obtain ⟨ih1a, ih0a⟩ := ih₁ fun v hv ↦ hcoupl v (Finset.mem_union_left _ hv)
    obtain ⟨ih1b, ih0b⟩ := ih₂ fun v hv ↦ hcoupl v (Finset.mem_union_right _ hv)
    simp only [elimTermIsOne, elimTermIsZero, EquivFormula.Eval, BATerm.eval_inter, ih1a, ih1b,
      ih0a, ih0b]
    cases t₁.eval σ <;> cases t₂.eval σ <;> simp
  | union t₁ t₂ ih₁ ih₂ =>
    obtain ⟨ih1a, ih0a⟩ := ih₁ fun v hv ↦ hcoupl v (Finset.mem_union_left _ hv)
    obtain ⟨ih1b, ih0b⟩ := ih₂ fun v hv ↦ hcoupl v (Finset.mem_union_right _ hv)
    simp only [elimTermIsOne, elimTermIsZero, EquivFormula.Eval, BATerm.eval_union, ih1a, ih1b,
      ih0a, ih0b]
    cases t₁.eval σ <;> cases t₂.eval σ <;> simp

/-- **Semantic correctness of syntactic elimination `elimBA20` (`main.tex:1609-1613`)**. -/
theorem elimBA20_eval_iff {M : Type*} {r : M → M → Prop} (hEqv : Equivalence r) {c₀ c₁ : M}
    (hne : ¬r c₀ c₁) (φ : BAFormula) {env : BAVar → M} {σ : BAVar → Bool}
    (hcoupl : ∀ v ∈ φ.freeVars, r (env v) (cond (σ v) c₁ c₀)) :
    (elimBA20 φ).Eval r c₀ c₁ env ↔ φ.Eval σ := by
  induction φ generalizing env σ with
  | eq t₁ t₂ =>
    obtain ⟨h1a, h0a⟩ := elimTerm_eval_iff hEqv hne t₁
      fun v hv ↦ hcoupl v (Finset.mem_union_left _ hv)
    obtain ⟨h1b, h0b⟩ := elimTerm_eval_iff hEqv hne t₂
      fun v hv ↦ hcoupl v (Finset.mem_union_right _ hv)
    simp only [elimBA20, EquivFormula.Eval, BAFormula.eval_eq, h1a, h1b, h0a, h0b]
    cases t₁.eval σ <;> cases t₂.eval σ <;> simp
  | neg φ ih => exact not_congr (ih hcoupl)
  | conj φ ψ ih₁ ih₂ =>
    exact and_congr (ih₁ fun v hv ↦ hcoupl v (Finset.mem_union_left _ hv))
      (ih₂ fun v hv ↦ hcoupl v (Finset.mem_union_right _ hv))
  | disj φ ψ ih₁ ih₂ =>
    exact or_congr (ih₁ fun v hv ↦ hcoupl v (Finset.mem_union_left _ hv))
      (ih₂ fun v hv ↦ hcoupl v (Finset.mem_union_right _ hv))
  | imp φ ψ ih₁ ih₂ =>
    exact imp_congr (ih₁ fun v hv ↦ hcoupl v (Finset.mem_union_left _ hv))
      (ih₂ fun v hv ↦ hcoupl v (Finset.mem_union_right _ hv))
  | all u φ ih =>
    simp only [elimBA20, EquivFormula.Eval, EquivEndpoint.eval, Function.update_self,
      BAFormula.eval_all]
    constructor
    · intro hall b
      refine (ih ?_).mp (hall (cond b c₁ c₀) (by cases b <;> simp [hEqv.refl]))
      intro v hv
      rcases eq_or_ne v u with rfl | hvu
      · simp [hEqv.refl]
      · simpa [hvu] using hcoupl v (Finset.mem_erase.mpr ⟨hvu, hv⟩)
    · intro hall m hm
      rcases hm with hm0 | hm1
      · refine (ih ?_).mpr (hall false)
        intro v hv
        rcases eq_or_ne v u with rfl | hvu
        · simpa using hm0
        · simpa [hvu] using hcoupl v (Finset.mem_erase.mpr ⟨hvu, hv⟩)
      · refine (ih ?_).mpr (hall true)
        intro v hv
        rcases eq_or_ne v u with rfl | hvu
        · simpa using hm1
        · simpa [hvu] using hcoupl v (Finset.mem_erase.mpr ⟨hvu, hv⟩)
  | ex u φ ih =>
    simp only [elimBA20, EquivFormula.Eval, EquivEndpoint.eval, Function.update_self,
      BAFormula.eval_ex]
    constructor
    · rintro ⟨m, hm0 | hm1, hreal⟩
      · refine ⟨false, (ih ?_).mp hreal⟩
        intro v hv
        rcases eq_or_ne v u with rfl | hvu
        · simpa using hm0
        · simpa [hvu] using hcoupl v (Finset.mem_erase.mpr ⟨hvu, hv⟩)
      · refine ⟨true, (ih ?_).mp hreal⟩
        intro v hv
        rcases eq_or_ne v u with rfl | hvu
        · simpa using hm1
        · simpa [hvu] using hcoupl v (Finset.mem_erase.mpr ⟨hvu, hv⟩)
    · rintro ⟨b, hb⟩
      refine ⟨cond b c₁ c₀, by cases b <;> simp [hEqv.refl], (ih ?_).mpr hb⟩
      intro v hv
      rcases eq_or_ne v u with rfl | hvu
      · simp [hEqv.refl]
      · simpa [hvu] using hcoupl v (Finset.mem_erase.mpr ⟨hvu, hv⟩)

/-- **Semantic correctness of `elimBA21` on closed formulas (`main.tex:1609-1613`)**. -/
theorem elimBA21_eval_iff {M : Type*} {r : M → M → Prop} (hEqv : Equivalence r)
    (hNt : ∃ a b : M, ¬r a b) {φ : BAFormula} (hφ : φ.Closed) (c₀ c₁ : M) (env : BAVar → M) :
    (elimBA21 φ).Eval r c₀ c₁ env ↔ φ.Valid := by
  simp only [elimBA21, EquivFormula.Eval, EquivEndpoint.eval]
  constructor
  · rintro ⟨a, b, hne, hbody⟩
    refine (φ.eval_iff_valid_of_closed hφ (fun _ ↦ false)).mp ?_
    exact (elimBA20_eval_iff hEqv hne φ fun v hv ↦
      absurd hv (BAFormula.closed_iff.mp hφ v)).mp hbody
  · intro hval
    obtain ⟨a, b, hne⟩ := hNt
    refine ⟨a, b, hne, (elimBA20_eval_iff hEqv hne φ fun v hv ↦
      absurd hv (BAFormula.closed_iff.mp hφ v)).mpr (hval fun _ ↦ false)⟩

end Papers.arxiv_1907_04521
