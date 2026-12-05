module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuangjie Xu, "A syntactic approach to
   continuity of T-definable functionals", arXiv:1904.09794, https://arxiv.org/abs/1904.09794,
   DOI: https://doi.org/10.23638/LMCS-16(1:22)2020. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.TypeTheory.SystemT

/-!
# Generalized $X$-Translation and the $\mathrm{b}$-Translation of System $\mathrm{T}$

This module formalizes Section 2 and the general $X$-translation of Section 5 of Chuangjie Xu,
*"A syntactic approach to continuity of T-definable
functionals"* (`arXiv:1904.09794`, `TCont.tex`).

Given any simple type $X \in \mathrm{SimpleType}$, the syntactic $X$-translation sends every
simple type $\rho$ to $\rho^X$ with $\mathbb{N}^X := X \Rightarrow \mathbb{N}$ and
$(\sigma \Rightarrow \tau)^X := \sigma^X \Rightarrow \tau^X$, and translates every well-typed
System $\mathrm{T}$ term $t : \Gamma \vdash \rho$ syntactically to a System $\mathrm{T}$ term
$t^X : \Gamma^X \vdash \rho^X$ using the Kleisli-like extension term $\mathrm{ke}_\rho^X$.
Specializing $X$ to the Baire type $\mathbb{N} \Rightarrow \mathbb{N}$ recovers the
$\mathrm{b}$-translation, its parametrized logical relation
$\mathrm{R}_\rho^\alpha$, the fundamental lemma
$t^{\mathrm{b}} \mathrel{\mathrm{R}^\alpha} t$, the generic
sequence $\Omega : \mathbb{N}^{\mathrm{b}} \to \mathbb{N}^{\mathrm{b}}$ with
$\Omega \mathrel{\mathrm{R}^\alpha} \alpha$, and the pointwise equality
$f^{\mathrm{b}}(\Omega)(\alpha) = f(\alpha)$.

## Main declarations

- `xTransType`, `xKeTerm`, `xKe`, `xTransVar`, `xTransTerm`: syntactic $X$-translation of types
  and terms of System $\mathrm{T}$ for arbitrary $X : \mathrm{SimpleType}$.
- `xLogRel`, `XEnvRel`, `xLogRel_xTransTerm`, `xLogRel_xTransTerm_closed`: parametrized logical
  relation $\mathrm{R}_\rho^\alpha$ for arbitrary $X : \mathrm{SimpleType}$ and its fundamental
  theorem.
- `baireType`, `bTransType`, `bKeTerm`, `bKe`, `bTransTerm`: the Baire-type specialization
  ($\mathrm{b}$-translation), together with the computational preservation equations for `rec^b`,
  `ke`, and translated numerals.
- `bLogRel`, `BEnvRel`, `bLogRel_bTransTerm`, `bLogRel_bTransTerm_closed`: the parametrized
  logical relation $\mathrm{R}_\rho^\alpha \subseteq \rho^{\mathrm{b}} \times \rho$ and its
  fundamental lemma.
- `genericSeqTerm`, `genericSeq`, `bLogRel_genericSeq`: the $\mathrm{T}$-definable generic
  sequence $\Omega(f)(\alpha) = \alpha(f(\alpha))$ and $\Omega \mathrel{\mathrm{R}^\alpha} \alpha$.
- `bTransTerm_genericSeq_eq`, `eval_app_bTransTerm_genericSeqTerm`: pointwise equality
  $f^{\mathrm{b}}(\Omega)(\alpha) = f(\alpha)$ for every closed System $\mathrm{T}$ term
  $f : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$.
- `natGenericTerm`, `xLogRel_natGeneric`, `xTransTerm_natGeneric_eq`: specialization $X =
  \mathbb{N}$ with $\Omega_{\mathbb{N}}(n) = n$ and $f^{\mathbb{N}}(\Omega_{\mathbb{N}})(n) =
  f(n)$.

## Source correspondence

- `TCont.tex` Section 2:
  -  (and lines 152--158): `bTransType`, `bKeTerm`, `bKe`, `bTransTerm`,
    `eval_bTransTerm_numeral`, `bKe_const`, `bTransRec_zero`, `bTransRec_succ`.
  - : `bLogRel`, `bLogRel_base`, `bLogRel_arrow`.
  - : `bLogRel_bKe`, `bLogRel_natRec`, `BEnvRel`,
    `bLogRel_bTransTerm`, `bLogRel_bTransTerm_closed`.
  - : `genericSeqTerm`, `genericSeq`, `eval_genericSeqTerm`,
    `isDefinable_genericSeq`, `bLogRel_genericSeq`.
  - : `bTransTerm_genericSeq_eq`, `eval_app_bTransTerm_genericSeqTerm`.
- `TCont.tex` Section 5:
  - `xTransType`, `xKeTerm`, `xKe`, `xTransVar`, `xTransTerm`, `xLogRel`, `XEnvRel`,
    `xLogRel_xTransTerm`, `xLogRel_xTransTerm_closed`, `natGenericTerm`, `xLogRel_natGeneric`,
    `xTransTerm_natGeneric_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1904_09794

open SystemT

/-! ### Generalized $X$-Translation -/

section XTranslation

/-- The $X$-translation $\rho^X$ of a simple type $\rho$ relative to a parameter type
$X : \mathrm{SimpleType}$, defined by $\mathbb{N}^X = X \Rightarrow \mathbb{N}$ and
$(\sigma \Rightarrow \tau)^X = \sigma^X \Rightarrow \tau^X$. -/
def xTransType (X : SimpleType) : SimpleType → SimpleType
  | .base => .arrow X .base
  | .arrow σ τ => .arrow (xTransType X σ) (xTransType X τ)

@[simp, grind =]
lemma xTransType_base (X : SimpleType) : xTransType X .base = .arrow X .base := rfl

@[simp, grind =]
lemma xTransType_arrow (X σ τ : SimpleType) :
    xTransType X (.arrow σ τ) = .arrow (xTransType X σ) (xTransType X τ) := rfl

/-- Syntactic Kleisli-like extension term
$\mathrm{ke}_\rho^X : (\mathbb{N} \Rightarrow \rho^X) \Rightarrow \mathbb{N}^X \Rightarrow \rho^X$
in System $\mathrm{T}$, defined inductively on $\rho$ by
$\mathrm{ke}_{\mathbb{N}}^X(g)(f) = \lambda \alpha.\, g(f(\alpha))(\alpha)$ and
$\mathrm{ke}_{\sigma \to \tau}^X(g)(f) =
\lambda x.\, \mathrm{ke}_\tau^X(\lambda k.\, g(k)(x))(f)$. -/
def xKeTerm (X : SimpleType) :
    (ρ : SimpleType) → {Γ : List SimpleType} →
      Term Γ (.arrow (.arrow .base (xTransType X ρ))
        (.arrow (xTransType X .base) (xTransType X ρ)))
  | .base, _ =>
    .lam (.lam (.lam
      (.app (.app (.var (.there (.there .here)))
        (.app (.var (.there .here)) (.var .here)))
        (.var .here))))
  | .arrow _ τ, _ =>
    .lam (.lam (.lam
      (.app (.app (xKeTerm X τ)
        (.lam (.app (.app (.var (.there (.there (.there .here)))) (.var .here))
          (.var (.there .here)))))
        (.var (.there .here)))))

/-- Semantic Kleisli-like extension
$\mathrm{ke}_\rho^X : (\mathbb{N} \to \llbracket \rho^X \rrbracket) \to (\llbracket X \rrbracket
\to \mathbb{N}) \to \llbracket \rho^X \rrbracket$. -/
def xKe (X : SimpleType) :
    (ρ : SimpleType) → (ℕ → (xTransType X ρ).carrier) → (X.carrier → ℕ) → (xTransType X ρ).carrier
  | .base => fun g f α ↦ g (f α) α
  | .arrow _ τ => fun g f x ↦ xKe X τ (fun k ↦ g k x) f

@[simp, grind =]
lemma xKe_base (X : SimpleType) (g : ℕ → X.carrier → ℕ) (f : X.carrier → ℕ) (α : X.carrier) :
    xKe X .base g f α = g (f α) α := rfl

@[simp, grind =]
lemma xKe_arrow (X σ τ : SimpleType) (g : ℕ → (xTransType X σ).carrier → (xTransType X τ).carrier)
    (f : X.carrier → ℕ) (x : (xTransType X σ).carrier) :
    xKe X (.arrow σ τ) g f x = xKe X τ (fun k ↦ g k x) f := rfl

/-- The syntactic term `xKeTerm X ρ` denotes `xKe X ρ` in every environment. -/
@[simp, grind =]
theorem eval_xKeTerm (X ρ : SimpleType) {Γ : List SimpleType} (γ : Env Γ) :
    (xKeTerm X ρ).eval γ = xKe X ρ := by
  induction ρ generalizing Γ with
  | base =>
    funext g f α
    rfl
  | arrow σ τ _ ihτ =>
    funext g f x
    change ((xKeTerm X τ).eval (.cons x (.cons f (.cons g γ)))) (fun k ↦ g k x) f =
      xKe X τ (fun k ↦ g k x) f
    rw [ihτ]
    rfl

/-- Evaluating `xKe X ρ g` at the constant functional `fun _ ↦ i` recovers `g i`. -/
@[simp]
theorem xKe_const (X ρ : SimpleType) (g : ℕ → (xTransType X ρ).carrier) (i : ℕ) :
    xKe X ρ g (fun _ ↦ i) = g i := by
  induction ρ with
  | base =>
    funext α
    rfl
  | arrow σ τ _ ihτ =>
    funext x
    exact ihτ (fun k ↦ g k x)

/-- Variable translation mapping `Var Γ σ` to `Var (Γ.map (xTransType X)) (xTransType X σ)`. -/
def xTransVar (X : SimpleType) :
    {Γ : List SimpleType} → {σ : SimpleType} →
      Var Γ σ → Var (Γ.map (xTransType X)) (xTransType X σ)
  | _, _, .here => .here
  | _, _, .there v => .there (xTransVar X v)

/-- Syntactic $X$-translation $t \mapsto t^X$ of System $\mathrm{T}$ terms:
variables, $\lambda$-abstractions, and applications are translated structurally;
$0^X = \lambda \alpha.\, 0$; $\mathrm{succ}^X = \lambda f\,\alpha.\, \mathrm{succ}(f\,\alpha)$;
$\mathrm{rec}_\rho^X = \lambda a\,f.\, \mathrm{ke}_\rho^X(\mathrm{rec}_{\rho^X}\,a\,
(\lambda k.\, f(\lambda \alpha.\, k)))$. -/
def xTransTerm (X : SimpleType) :
    {Γ : List SimpleType} → {σ : SimpleType} →
      Term Γ σ → Term (Γ.map (xTransType X)) (xTransType X σ)
  | _, _, .var v => .var (xTransVar X v)
  | _, _, .lam t => .lam (xTransTerm X t)
  | _, _, .app t u => .app (xTransTerm X t) (xTransTerm X u)
  | _, _, .zero => .lam .zero
  | _, _, .succ => .lam (.lam (.app .succ (.app (.var (.there .here)) (.var .here))))
  | _, _, .primRec ρ =>
    .lam (.lam
      (.app (xKeTerm X ρ)
        (.app (.app (.primRec (xTransType X ρ)) (.var (.there .here)))
          (.lam (.app (.var (.there .here)) (.lam (.var (.there .here))))))))

@[simp, grind =]
lemma eval_xTransTerm_zero (X : SimpleType) {Γ : List SimpleType}
    (γ : Env (Γ.map (xTransType X))) :
    (xTransTerm X (.zero : Term Γ .base)).eval γ = fun _ ↦ (0 : ℕ) := rfl

@[simp, grind =]
lemma eval_xTransTerm_succ (X : SimpleType) {Γ : List SimpleType}
    (γ : Env (Γ.map (xTransType X))) :
    (xTransTerm X (.succ : Term Γ (.arrow .base .base))).eval γ =
      fun f α ↦ Nat.succ (f α) := rfl

@[simp, grind =]
lemma eval_xTransTerm_primRec (X ρ : SimpleType) {Γ : List SimpleType}
    (γ : Env (Γ.map (xTransType X))) :
    (xTransTerm X (.primRec ρ : Term Γ _)).eval γ =
      fun a f ↦ xKe X ρ (natRec a (fun k ↦ f (fun _ ↦ k))) := by
  funext a f
  change ((xKeTerm X ρ).eval (.cons f (.cons a γ)))
    (natRec a (fun k ↦ f (fun _ ↦ k))) = _
  rw [eval_xKeTerm]

/-- The $X$-translation of the numeral term `Term.numeral n` denotes the constant functional
`fun _ ↦ n`. -/
@[simp, grind =]
theorem eval_xTransTerm_numeral (X : SimpleType) (n : ℕ) {Γ : List SimpleType}
    (γ : Env (Γ.map (xTransType X))) :
    (xTransTerm X (Term.numeral n : Term Γ .base)).eval γ = fun _ ↦ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (fun α ↦ Nat.succ ((xTransTerm X (Term.numeral n : Term Γ .base)).eval γ α)) = _
    rw [ih]

/-- Base computational rule for the translated recursor at $0^X = \lambda \alpha.\, 0$:
$\mathrm{rec}^X(a)(f)(0^X) = a$. -/
theorem xTransRec_zero (X ρ : SimpleType) (a : (xTransType X ρ).carrier)
    (f : (X.carrier → ℕ) → (xTransType X ρ).carrier → (xTransType X ρ).carrier) :
    ClosedTerm.eval (xTransTerm X (.primRec ρ : ClosedTerm _)) a f (fun _ ↦ (0 : ℕ)) = a := by
  have h : ClosedTerm.eval (xTransTerm X (.primRec ρ : ClosedTerm _)) a f (fun _ ↦ (0 : ℕ)) =
      xKe X ρ (natRec a (fun k ↦ f (fun _ ↦ k))) (fun _ ↦ (0 : ℕ)) := by
    rw [ClosedTerm.eval_def, eval_xTransTerm_primRec]
    rfl
  rw [h, xKe_const, natRec_zero]

/-- Step computational rule for the translated recursor at $(n + 1)^X = \lambda \alpha.\, (n + 1)$:
$\mathrm{rec}^X(a)(f)((n + 1)^X) = f(n^X)(\mathrm{rec}^X(a)(f)(n^X))$. -/
theorem xTransRec_succ (X ρ : SimpleType) (a : (xTransType X ρ).carrier)
    (f : (X.carrier → ℕ) → (xTransType X ρ).carrier → (xTransType X ρ).carrier) (n : ℕ) :
    ClosedTerm.eval (xTransTerm X (.primRec ρ : ClosedTerm _)) a f (fun _ ↦ n + 1) =
      f (fun _ ↦ n)
        (ClosedTerm.eval (xTransTerm X (.primRec ρ : ClosedTerm _)) a f (fun _ ↦ n)) := by
  have h1 : ClosedTerm.eval (xTransTerm X (.primRec ρ : ClosedTerm _)) a f (fun _ ↦ n + 1) =
      xKe X ρ (natRec a (fun k ↦ f (fun _ ↦ k))) (fun _ ↦ n + 1) := by
    rw [ClosedTerm.eval_def, eval_xTransTerm_primRec]
    rfl
  have h2 : ClosedTerm.eval (xTransTerm X (.primRec ρ : ClosedTerm _)) a f (fun _ ↦ n) =
      xKe X ρ (natRec a (fun k ↦ f (fun _ ↦ k))) (fun _ ↦ n) := by
    rw [ClosedTerm.eval_def, eval_xTransTerm_primRec]
    rfl
  rw [h1, h2, xKe_const, xKe_const, natRec_succ]

/-- Parametrized logical relation $\mathrm{R}_\rho^\alpha \subseteq \llbracket \rho^X \rrbracket
\times \llbracket \rho \rrbracket$ indexed by $\alpha \in \llbracket X \rrbracket$:
at base type, $f \mathrel{\mathrm{R}_{\mathbb{N}}^\alpha} n \iff f(\alpha) = n$;
at arrow types, $g \mathrel{\mathrm{R}_{\sigma \to \tau}^\alpha} h \iff
\forall x, y,\, x \mathrel{\mathrm{R}_\sigma^\alpha} y \to
g(x) \mathrel{\mathrm{R}_\tau^\alpha} h(y)$. -/
def xLogRel (X : SimpleType) (α : X.carrier) :
    (ρ : SimpleType) → (xTransType X ρ).carrier → ρ.carrier → Prop
  | .base => fun f n ↦ f α = n
  | .arrow σ τ => fun g h ↦
    ∀ (x : (xTransType X σ).carrier) (y : σ.carrier),
      xLogRel X α σ x y → xLogRel X α τ (g x) (h y)

@[simp, grind =]
lemma xLogRel_base (X : SimpleType) (α : X.carrier) (f : X.carrier → ℕ) (n : ℕ) :
    xLogRel X α .base f n ↔ f α = n := Iff.rfl

@[simp, grind =]
lemma xLogRel_arrow (X : SimpleType) (α : X.carrier) (σ τ : SimpleType)
    (g : (xTransType X σ).carrier → (xTransType X τ).carrier) (h : σ.carrier → τ.carrier) :
    xLogRel X α (.arrow σ τ) g h ↔
      ∀ x y, xLogRel X α σ x y → xLogRel X α τ (g x) (h y) := Iff.rfl

/-- The Kleisli-like extension `xKe X ρ` preserves the parametrized logical relation
`xLogRel X α`. -/
theorem xLogRel_xKe (X : SimpleType) (α : X.carrier) (ρ : SimpleType)
    (g : ℕ → (xTransType X ρ).carrier) (h : ℕ → ρ.carrier)
    (hgh : ∀ i : ℕ, xLogRel X α ρ (g i) (h i)) :
    xLogRel X α (.arrow .base ρ) (xKe X ρ g) h := by
  induction ρ with
  | base =>
    intro f n hfn
    change g (f α) α = h n
    rw [hfn]
    exact hgh n
  | arrow σ τ _ ihτ =>
    intro f n hfn x y hxy
    exact ihτ (fun k ↦ g k x) (fun k ↦ h k y) (fun k ↦ hgh k x y hxy) f n hfn

/-- Semantic primitive recursion `natRec x (fun k ↦ f (fun _ ↦ k)) i` is `xLogRel`-related to
`natRec y g i` for every $i \in \mathbb{N}$ whenever the base and step data are related. -/
theorem xLogRel_natRec (X : SimpleType) (α : X.carrier) (ρ : SimpleType)
    (x : (xTransType X ρ).carrier) (y : ρ.carrier) (hxy : xLogRel X α ρ x y)
    (f : (X.carrier → ℕ) → (xTransType X ρ).carrier → (xTransType X ρ).carrier)
    (g : ℕ → ρ.carrier → ρ.carrier)
    (hfg : xLogRel X α (.arrow .base (.arrow ρ ρ)) f g) (i : ℕ) :
    xLogRel X α ρ (natRec x (fun k ↦ f (fun _ ↦ k)) i) (natRec y g i) := by
  induction i with
  | zero => exact hxy
  | succ i ih => exact hfg (fun _ ↦ i) i rfl _ _ ih

/-- Pointwise relatedness of environments `γX : Env (Γ.map (xTransType X))` and `γ : Env Γ` under
`xLogRel X α`. -/
def XEnvRel (X : SimpleType) (α : X.carrier) :
    {Γ : List SimpleType} → Env (Γ.map (xTransType X)) → Env Γ → Prop
  | [], .nil, .nil => True
  | σ :: _, .cons x γX, .cons y γ => xLogRel X α σ x y ∧ XEnvRel X α γX γ

@[simp]
lemma xEnvRel_nil (X : SimpleType) (α : X.carrier) :
    XEnvRel X α (Γ := []) .nil .nil := trivial

@[simp]
lemma xEnvRel_cons (X : SimpleType) (α : X.carrier) {Γ : List SimpleType} {σ : SimpleType}
    (x : (xTransType X σ).carrier) (γX : Env (Γ.map (xTransType X)))
    (y : σ.carrier) (γ : Env Γ) :
    XEnvRel X α (Γ := σ :: Γ) (.cons x γX) (.cons y γ) ↔
      xLogRel X α σ x y ∧ XEnvRel X α γX γ := Iff.rfl

private theorem xLogRel_xTransVar (X : SimpleType) (α : X.carrier) {Γ : List SimpleType}
    {σ : SimpleType} (v : Var Γ σ) (γX : Env (Γ.map (xTransType X))) (γ : Env Γ)
    (hγ : XEnvRel X α γX γ) :
    xLogRel X α σ ((xTransVar X v).eval γX) (v.eval γ) := by
  induction v with
  | here =>
    cases γX with
    | cons x γX =>
      cases γ with
      | cons y γ => exact hγ.1
  | there v ih =>
    cases γX with
    | cons x γX =>
      cases γ with
      | cons y γ => exact ih γX γ hγ.2

/-- Fundamental theorem of the parametrized logical relation for the $X$-translation: for every
System $\mathrm{T}$ term $t : \Gamma \vdash \rho$ and `XEnvRel`-related environments
$\gamma^X, \gamma$, $t^X[\gamma^X] \mathrel{\mathrm{R}_\rho^\alpha} t[\gamma]$ for every
$\alpha \in \llbracket X \rrbracket$. -/
theorem xLogRel_xTransTerm (X : SimpleType) (α : X.carrier) {Γ : List SimpleType}
    {ρ : SimpleType} (t : Term Γ ρ) (γX : Env (Γ.map (xTransType X))) (γ : Env Γ)
    (hγ : XEnvRel X α γX γ) :
    xLogRel X α ρ ((xTransTerm X t).eval γX) (t.eval γ) := by
  induction t with
  | var v => exact xLogRel_xTransVar X α v γX γ hγ
  | lam t ih =>
    intro x y hxy
    exact ih (.cons x γX) (.cons y γ) ⟨hxy, hγ⟩
  | app t u iht ihu =>
    exact iht γX γ hγ _ _ (ihu γX γ hγ)
  | zero => rfl
  | succ =>
    intro f n hfn
    change Nat.succ (f α) = Nat.succ n
    exact congrArg Nat.succ hfn
  | primRec ρ =>
    rw [eval_xTransTerm_primRec]
    intro x y hxy f g hfg
    exact xLogRel_xKe X α ρ (natRec x (fun k ↦ f (fun _ ↦ k))) (natRec y g)
      (fun i ↦ xLogRel_natRec X α ρ x y hxy f g hfg i)

/-- Closed-term specialization of `xLogRel_xTransTerm`: for every closed System $\mathrm{T}$ term
$t : \rho$ and every $\alpha \in \llbracket X \rrbracket$,
$t^X \mathrel{\mathrm{R}_\rho^\alpha} t$. -/
theorem xLogRel_xTransTerm_closed (X : SimpleType) (α : X.carrier) {ρ : SimpleType}
    (t : ClosedTerm ρ) :
    xLogRel X α ρ (ClosedTerm.eval (xTransTerm X t)) t.eval :=
  xLogRel_xTransTerm X α t .nil .nil trivial

/-- Generic element $\Omega_{\mathbb{N}} : \mathbb{N}^{\mathbb{N}} = \mathbb{N} \to \mathbb{N}$
for $X = \mathbb{N}$, given by the identity term $\lambda n.\, n$. -/
def natGenericTerm {Γ : List SimpleType} : Term Γ (xTransType .base .base) :=
  .lam (.var .here)

@[simp, grind =]
lemma eval_natGenericTerm {Γ : List SimpleType} (γ : Env Γ) :
    natGenericTerm.eval γ = fun n : ℕ ↦ n := rfl

/-- For $X = \mathbb{N}$, the generic element $\Omega_{\mathbb{N}} = \mathrm{id}_{\mathbb{N}}$
satisfies $\Omega_{\mathbb{N}} \mathrel{\mathrm{R}_{\mathbb{N}}^n} n$ for all $n \in \mathbb{N}$. -/
theorem xLogRel_natGeneric (n : ℕ) :
    xLogRel .base n .base (ClosedTerm.eval natGenericTerm) n := rfl

/-- For $X = \mathbb{N}$ and any closed term $f : \mathbb{N} \to \mathbb{N}$ in System $\mathrm{T}$,
$f^{\mathbb{N}}(\Omega_{\mathbb{N}})(n) = f(n)$ for all $n \in \mathbb{N}$. -/
theorem xTransTerm_natGeneric_eq (f : ClosedTerm (.arrow .base .base)) (n : ℕ) :
    ClosedTerm.eval (xTransTerm .base f) (ClosedTerm.eval natGenericTerm) n = f.eval n :=
  xLogRel_xTransTerm_closed .base n f _ n (xLogRel_natGeneric n)

end XTranslation

/-! ### The $\mathrm{b}$-Translation and Generic Sequence -/

section BTranslation

/-- The Baire simple type $\mathbb{N} \Rightarrow \mathbb{N}$. -/
abbrev baireType : SimpleType :=
  .arrow .base .base

/-- The $\mathrm{b}$-translation $\rho^{\mathrm{b}}$ of a simple type $\rho$:
$\mathbb{N}^{\mathrm{b}} = (\mathbb{N} \Rightarrow \mathbb{N}) \Rightarrow \mathbb{N}$ and
$(\sigma \Rightarrow \tau)^{\mathrm{b}} = \sigma^{\mathrm{b}} \Rightarrow \tau^{\mathrm{b}}$. -/
def bTransType (ρ : SimpleType) : SimpleType :=
  xTransType baireType ρ

lemma bTransType_def (ρ : SimpleType) : bTransType ρ = xTransType baireType ρ := rfl

@[simp, grind =]
lemma bTransType_base : bTransType .base = .arrow (.arrow .base .base) .base := rfl

@[simp, grind =]
lemma bTransType_arrow (σ τ : SimpleType) :
    bTransType (.arrow σ τ) = .arrow (bTransType σ) (bTransType τ) := rfl

/-- Syntactic Kleisli-like extension term $\mathrm{ke}_\rho$ for the $\mathrm{b}$-translation. -/
def bKeTerm (ρ : SimpleType) {Γ : List SimpleType} :
    Term Γ (.arrow (.arrow .base (bTransType ρ)) (.arrow (bTransType .base) (bTransType ρ))) :=
  xKeTerm baireType ρ

/-- Semantic Kleisli-like extension $\mathrm{ke}_\rho : (\mathbb{N} \to \llbracket \rho^{\mathrm{b}}
\rrbracket) \to ((\mathbb{N} \to \mathbb{N}) \to \mathbb{N}) \to \llbracket \rho^{\mathrm{b}}
\rrbracket$ for the $\mathrm{b}$-translation. -/
def bKe (ρ : SimpleType) :
    (ℕ → (bTransType ρ).carrier) → ((ℕ → ℕ) → ℕ) → (bTransType ρ).carrier :=
  xKe baireType ρ

@[simp, grind =]
lemma bKe_base (g : ℕ → (ℕ → ℕ) → ℕ) (f : (ℕ → ℕ) → ℕ) (α : ℕ → ℕ) :
    bKe .base g f α = g (f α) α := rfl

@[simp, grind =]
lemma bKe_arrow (σ τ : SimpleType) (g : ℕ → (bTransType σ).carrier → (bTransType τ).carrier)
    (f : (ℕ → ℕ) → ℕ) (x : (bTransType σ).carrier) :
    bKe (.arrow σ τ) g f x = bKe τ (fun k ↦ g k x) f := rfl

/-- The syntactic term `bKeTerm ρ` denotes `bKe ρ` in every environment. -/
@[simp, grind =]
theorem eval_bKeTerm (ρ : SimpleType) {Γ : List SimpleType} (γ : Env Γ) :
    (bKeTerm ρ).eval γ = bKe ρ :=
  eval_xKeTerm baireType ρ γ

/-- Constant-input identity for `bKe`: $\mathrm{ke}_\rho(g)(\lambda \alpha.\, i) = g(i)$ for every
$i \in \mathbb{N}$. -/
@[simp]
theorem bKe_const (ρ : SimpleType) (g : ℕ → (bTransType ρ).carrier) (i : ℕ) :
    bKe ρ g (fun _ ↦ i) = g i :=
  xKe_const baireType ρ g i

/-- Syntactic $\mathrm{b}$-translation $t \mapsto t^{\mathrm{b}}$ of System $\mathrm{T}$ terms. -/
def bTransTerm {Γ : List SimpleType} {σ : SimpleType} (t : Term Γ σ) :
    Term (Γ.map bTransType) (bTransType σ) :=
  xTransTerm baireType t

lemma bTransTerm_def {Γ : List SimpleType} {σ : SimpleType} (t : Term Γ σ) :
    bTransTerm t = xTransTerm baireType t := rfl

/-- The $\mathrm{b}$-translation of the numeral term `Term.numeral n` denotes the constant Baire
functional `fun _ ↦ n`. -/
@[simp, grind =]
theorem eval_bTransTerm_numeral (n : ℕ) {Γ : List SimpleType} (γ : Env (Γ.map bTransType)) :
    (bTransTerm (Term.numeral n : Term Γ .base)).eval γ = fun _ ↦ n :=
  eval_xTransTerm_numeral baireType n γ

/-- Base computational rule for $\mathrm{rec}^{\mathrm{b}}$ at
$0^{\mathrm{b}} = \lambda \alpha.\, 0$:
$\mathrm{rec}^{\mathrm{b}}(a)(f)(0^{\mathrm{b}}) = a$. -/
theorem bTransRec_zero (ρ : SimpleType) (a : (bTransType ρ).carrier)
    (f : ((ℕ → ℕ) → ℕ) → (bTransType ρ).carrier → (bTransType ρ).carrier) :
    ClosedTerm.eval (bTransTerm (.primRec ρ : ClosedTerm _)) a f (fun _ ↦ (0 : ℕ)) = a :=
  xTransRec_zero baireType ρ a f

/-- Step computational rule for $\mathrm{rec}^{\mathrm{b}}$ at $(n + 1)^{\mathrm{b}} =
\lambda \alpha.\, (n + 1)$:
$\mathrm{rec}^{\mathrm{b}}(a)(f)((n + 1)^{\mathrm{b}}) =
f(n^{\mathrm{b}})(\mathrm{rec}^{\mathrm{b}}(a)(f)(n^{\mathrm{b}}))$. -/
theorem bTransRec_succ (ρ : SimpleType) (a : (bTransType ρ).carrier)
    (f : ((ℕ → ℕ) → ℕ) → (bTransType ρ).carrier → (bTransType ρ).carrier) (n : ℕ) :
    ClosedTerm.eval (bTransTerm (.primRec ρ : ClosedTerm _)) a f (fun _ ↦ n + 1) =
      f (fun _ ↦ n)
        (ClosedTerm.eval (bTransTerm (.primRec ρ : ClosedTerm _)) a f (fun _ ↦ n)) :=
  xTransRec_succ baireType ρ a f n

/-- Parametrized logical relation $\mathrm{R}_\rho^\alpha \subseteq \llbracket \rho^{\mathrm{b}}
\rrbracket \times \llbracket \rho \rrbracket$ indexed by $\alpha : \mathbb{N} \to \mathbb{N}$. -/
def bLogRel (α : ℕ → ℕ) (ρ : SimpleType) : (bTransType ρ).carrier → ρ.carrier → Prop :=
  xLogRel baireType α ρ

lemma bLogRel_def (α : ℕ → ℕ) (ρ : SimpleType) : bLogRel α ρ = xLogRel baireType α ρ := rfl

@[simp, grind =]
lemma bLogRel_base (α : ℕ → ℕ) (f : (ℕ → ℕ) → ℕ) (n : ℕ) :
    bLogRel α .base f n ↔ f α = n := Iff.rfl

@[simp, grind =]
lemma bLogRel_arrow (α : ℕ → ℕ) (σ τ : SimpleType)
    (g : (bTransType σ).carrier → (bTransType τ).carrier) (h : σ.carrier → τ.carrier) :
    bLogRel α (.arrow σ τ) g h ↔ ∀ x y, bLogRel α σ x y → bLogRel α τ (g x) (h y) := Iff.rfl

/-- `bKe ρ` preserves the parametrized logical relation `bLogRel α`. -/
theorem bLogRel_bKe (α : ℕ → ℕ) (ρ : SimpleType) (g : ℕ → (bTransType ρ).carrier)
    (h : ℕ → ρ.carrier) (hgh : ∀ i : ℕ, bLogRel α ρ (g i) (h i)) :
    bLogRel α (.arrow .base ρ) (bKe ρ g) h :=
  xLogRel_xKe baireType α ρ g h hgh

/-- Semantic primitive recursion preserves `bLogRel α` whenever the base and step arguments are
related. -/
theorem bLogRel_natRec (α : ℕ → ℕ) (ρ : SimpleType)
    (x : (bTransType ρ).carrier) (y : ρ.carrier) (hxy : bLogRel α ρ x y)
    (f : ((ℕ → ℕ) → ℕ) → (bTransType ρ).carrier → (bTransType ρ).carrier)
    (g : ℕ → ρ.carrier → ρ.carrier)
    (hfg : bLogRel α (.arrow .base (.arrow ρ ρ)) f g) (i : ℕ) :
    bLogRel α ρ (natRec x (fun k ↦ f (fun _ ↦ k)) i) (natRec y g i) :=
  xLogRel_natRec baireType α ρ x y hxy f g hfg i

/-- Pointwise environment relatedness under `bLogRel α`, modeling the free-variable assumption
$x^{\mathrm{b}} \mathrel{\mathrm{R}^\alpha} x$ for all free variables of a term. -/
abbrev BEnvRel (α : ℕ → ℕ) {Γ : List SimpleType}
    (γb : Env (Γ.map bTransType)) (γ : Env Γ) : Prop :=
  XEnvRel baireType α γb γ

/-- Fundamental theorem of `bLogRel`: for every System $\mathrm{T}$ term $t : \Gamma \vdash \rho$,
every $\alpha : \mathbb{N} \to \mathbb{N}$, and environments $\gamma^{\mathrm{b}}, \gamma$
satisfying `BEnvRel α γb γ`,
$t^{\mathrm{b}}[\gamma^{\mathrm{b}}] \mathrel{\mathrm{R}_\rho^\alpha} t[\gamma]$. -/
theorem bLogRel_bTransTerm (α : ℕ → ℕ) {Γ : List SimpleType} {ρ : SimpleType} (t : Term Γ ρ)
    (γb : Env (Γ.map bTransType)) (γ : Env Γ) (hγ : BEnvRel α γb γ) :
    bLogRel α ρ ((bTransTerm t).eval γb) (t.eval γ) :=
  xLogRel_xTransTerm baireType α t γb γ hγ

/-- Closed-term specialization of `bLogRel_bTransTerm`: for every closed System $\mathrm{T}$ term
$t : \rho$ and every $\alpha : \mathbb{N} \to \mathbb{N}$,
$t^{\mathrm{b}} \mathrel{\mathrm{R}_\rho^\alpha} t$. -/
theorem bLogRel_bTransTerm_closed (α : ℕ → ℕ) {ρ : SimpleType} (t : ClosedTerm ρ) :
    bLogRel α ρ (ClosedTerm.eval (bTransTerm t)) t.eval :=
  xLogRel_xTransTerm_closed baireType α t

/-- Syntactic System $\mathrm{T}$ term for the generic sequence
$\Omega : \mathbb{N}^{\mathrm{b}} \Rightarrow \mathbb{N}^{\mathrm{b}}$, defined by
$\Omega = \lambda f\,\alpha.\, \alpha(f\,\alpha)$. -/
def genericSeqTerm {Γ : List SimpleType} :
    Term Γ (.arrow (bTransType .base) (bTransType .base)) :=
  .lam (.lam (.app (.var .here) (.app (.var (.there .here)) (.var .here))))

/-- Semantic generic sequence $\Omega : ((\mathbb{N} \to \mathbb{N}) \to \mathbb{N}) \to
((\mathbb{N} \to \mathbb{N}) \to \mathbb{N})$ given by $\Omega(f)(\alpha) = \alpha(f(\alpha))$. -/
def genericSeq (f : (ℕ → ℕ) → ℕ) (α : ℕ → ℕ) : ℕ :=
  α (f α)

@[simp, grind =]
lemma genericSeq_apply (f : (ℕ → ℕ) → ℕ) (α : ℕ → ℕ) : genericSeq f α = α (f α) := rfl

/-- The syntactic term `genericSeqTerm` denotes `genericSeq` in every environment. -/
@[simp, grind =]
theorem eval_genericSeqTerm {Γ : List SimpleType} (γ : Env Γ) :
    genericSeqTerm.eval γ = genericSeq := rfl

/-- The generic sequence `genericSeq` is $\mathrm{T}$-definable. -/
theorem isDefinable_genericSeq :
    IsDefinable (σ := .arrow (bTransType .base) (bTransType .base)) genericSeq :=
  ⟨genericSeqTerm, rfl⟩

/-- For every $\alpha : \mathbb{N} \to \mathbb{N}$, the generic sequence $\Omega$ satisfies
$\Omega \mathrel{\mathrm{R}_{\mathbb{N} \to \mathbb{N}}^\alpha} \alpha$. -/
theorem bLogRel_genericSeq (α : ℕ → ℕ) :
    bLogRel α (.arrow .base .base) genericSeq α := by
  intro f n hfn
  change α (f α) = α n
  exact congrArg α hfn

/-- For every closed System $\mathrm{T}$ term $f : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$
and every $\alpha : \mathbb{N} \to \mathbb{N}$, $f^{\mathrm{b}}(\Omega)(\alpha) = f(\alpha)$. -/
theorem bTransTerm_genericSeq_eq (f : ClosedTerm (.arrow (.arrow .base .base) .base))
    (α : ℕ → ℕ) :
    ClosedTerm.eval (bTransTerm f) genericSeq α = f.eval α :=
  bLogRel_bTransTerm_closed α f genericSeq α (bLogRel_genericSeq α)

/-- Syntactic closed-application form of `bTransTerm_genericSeq_eq`: the closed System $\mathrm{T}$
term $f^{\mathrm{b}}\,\Omega$ denotes a functional pointwise equal to $f$. -/
theorem eval_app_bTransTerm_genericSeqTerm (f : ClosedTerm (.arrow (.arrow .base .base) .base))
    (α : ℕ → ℕ) :
    ClosedTerm.eval (.app (bTransTerm f) genericSeqTerm) α = f.eval α :=
  bTransTerm_genericSeq_eq f α

end BTranslation

end Papers.arxiv_1904_09794
