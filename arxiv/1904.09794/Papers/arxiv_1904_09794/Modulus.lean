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

public import Papers.arxiv_1904_09794.Continuity
public import PaperLib.Computability.TypeTheory.ProductElimination

/-!
# $\mathrm{T}$-Definable Moduli of Continuity

This module formalizes Section 4.1 and  of Chuangjie Xu,
*"A syntactic approach to continuity of T-definable functionals"* (`arXiv:1904.09794`,
`TCont.tex`).

Working in product-extended System $\mathrm{T}$ (`SystemT.ProdType`, `SystemT.ProdTerm`), we
define the bold $\mathbf{b}$-translation $\rho \mapsto \rho^{\mathbf{b}}$ with
$\mathbb{N}^{\mathbf{b}} = ((\mathbb{N} \to \mathbb{N}) \to \mathbb{N}) \times
((\mathbb{N} \to \mathbb{N}) \to \mathbb{N})$, where each pair $w = \langle \mathrm{V}_w ;
\mathrm{M}_w \rangle$ carries both a value functional $\mathrm{V}_w$ and a modulus-of-continuity
functional $\mathrm{M}_w$. Combining the $\mathbf{b}$-translation with conservative product
elimination (`PaperLib.Computability.TypeTheory.ProductElimination`) yields explicit closed
moduli terms in both product-extended System $\mathrm{T}$ (`modulusProdTerm`) and pure System
$\mathrm{T}$ (`modulusTerm`), establishing  (`exists_definable_modulus` and
`exists_prodDefinable_modulus`).

## Main declarations

- `prodBaireFunType`, `boldTransType`, `boldVal`, `boldMod`, `boldKeTerm`, `boldKe`,
  `boldTransVar`, `boldTransTerm`: the $\mathbf{b}$-translation into product-extended System
  $\mathrm{T}$.
- `boldGenericSeqTerm`, `boldGenericSeq`: the value-and-modulus generic sequence
  $\mathbf{\Omega}$.
- `boldLogRel`, `BoldEnvRel`, `boldLogRel_boldTransTerm`, `boldLogRel_boldGenericSeq`,
  `boldTransTerm_genericSeq_val_eq`: logical relation $\mathbf{R}_\rho^\alpha$ and pointwise
  equality $\mathrm{V}_{f^{\mathbf{b}}(\mathbf{\Omega})}(\alpha) = f(\alpha)$.
- `BoldContPred`, `BoldContEnv`, `boldContPred_boldTransTerm`, `boldContPred_boldGenericSeq`,
  `modulusProdTerm`, `isModulusOfCont_boldTransTerm_genericSeq`: correctness of the extracted
  modulus $\mathrm{M}_{f^{\mathbf{b}}(\mathbf{\Omega})}$.
- `modulusTerm`, `eval_modulusTerm`, `isModulusOfCont_modulusTerm`, `exists_prodDefinable_modulus`,
  `exists_definable_modulus`, `exists_definable_continuous_modulus`: every $\mathrm{T}$-definable
  function $f : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$ admits a $\mathrm{T}$-definable (hence
  itself Baire continuous) modulus of continuity.

## Source correspondence

- `TCont.tex` Section 4.1:
  - Bold translation $\rho^{\mathbf{b}}$, $\mathrm{V}_w$, $\mathrm{M}_w$, $t^{\mathbf{b}}$,
    $\mathbf{ke}_\rho$, $\mathbf{\Omega}$ (lines 342--376): `prodBaireFunType`, `boldTransType`,
    `boldVal`, `boldMod`, `boldKeTerm`, `boldKe`, `boldTransVar`, `boldTransTerm`,
    `boldGenericSeqTerm`, `boldGenericSeq`.
  - Logical relation $\mathbf{R}_\rho^\alpha$ and pointwise equality
    $f(\alpha) = \mathrm{V}_{f^{\mathbf{b}}(\mathbf{\Omega})}(\alpha)$ (lines 377--384):
    `boldLogRel`, `BoldEnvRel`, `boldLogRel_boldTransTerm`, `boldLogRel_boldGenericSeq`,
    `boldTransTerm_genericSeq_val_eq`.
  - Predicate $\mathbf{C}_\rho$, $\mathbf{C}_\rho(t^{\mathbf{b}})$, $\mathbf{C}(\mathbf{\Omega})$
    (lines 385--390): `BoldContPred`, `BoldContEnv`, `boldContPred_boldTransTerm`,
    `boldContPred_boldGenericSeq`, `modulusProdTerm`, `isModulusOfCont_boldTransTerm_genericSeq`.
  - : `modulusTerm`, `eval_modulusTerm`, `isModulusOfCont_modulusTerm`,
    `exists_prodDefinable_modulus`, `exists_definable_modulus`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1904_09794

open SystemT

/-! ### The $\mathbf{b}$-Translation in Product-Extended System $\mathrm{T}$ -/

section BoldTranslation

/-- The Baire functional type $(\mathbb{N} \Rightarrow \mathbb{N}) \Rightarrow \mathbb{N}$ inside
`ProdType`. -/
abbrev prodBaireFunType : ProdType :=
  .arrow (.arrow .base .base) .base

/-- The type translation $\rho \mapsto \rho^{\mathbf{b}}$:
$\mathbb{N}^{\mathbf{b}} = ((\mathbb{N} \Rightarrow \mathbb{N}) \Rightarrow \mathbb{N}) \times
((\mathbb{N} \Rightarrow \mathbb{N}) \Rightarrow \mathbb{N})$ and
$(\sigma \Rightarrow \tau)^{\mathbf{b}} = \sigma^{\mathbf{b}} \Rightarrow \tau^{\mathbf{b}}$. -/
def boldTransType : SimpleType → ProdType
  | .base => .prod prodBaireFunType prodBaireFunType
  | .arrow σ τ => .arrow (boldTransType σ) (boldTransType τ)

@[simp, grind =]
lemma boldTransType_base :
    boldTransType .base = .prod prodBaireFunType prodBaireFunType := rfl

@[simp, grind =]
lemma boldTransType_arrow (σ τ : SimpleType) :
    boldTransType (.arrow σ τ) = .arrow (boldTransType σ) (boldTransType τ) := rfl

/-- First component $\mathrm{V}_w : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$ (value part) of
$w \in \llbracket \mathbb{N}^{\mathbf{b}} \rrbracket$. -/
def boldVal (w : (boldTransType .base).carrier) : (ℕ → ℕ) → ℕ :=
  w.1

/-- Second component $\mathrm{M}_w : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$ (modulus part) of
$w \in \llbracket \mathbb{N}^{\mathbf{b}} \rrbracket$. -/
def boldMod (w : (boldTransType .base).carrier) : (ℕ → ℕ) → ℕ :=
  w.2

@[simp, grind =]
lemma boldVal_mk (v m : (ℕ → ℕ) → ℕ) : boldVal (v, m) = v := rfl

@[simp, grind =]
lemma boldMod_mk (v m : (ℕ → ℕ) → ℕ) : boldMod (v, m) = m := rfl

/-- Syntactic Kleisli-like extension
$\mathbf{ke}_\rho : (\mathbb{N} \Rightarrow \rho^{\mathbf{b}}) \Rightarrow
\mathbb{N}^{\mathbf{b}} \Rightarrow \rho^{\mathbf{b}}$:
$\mathbf{ke}_{\mathbb{N}}(g)(f) =
\langle \lambda \alpha.\, \mathrm{V}_{g(\mathrm{V}_f(\alpha))}(\alpha) ;
\lambda \alpha.\, \max(\mathrm{M}_{g(\mathrm{V}_f(\alpha))}(\alpha), \mathrm{M}_f(\alpha)) \rangle$
and $\mathbf{ke}_{\sigma \to \tau}(g)(f) =
\lambda x.\, \mathbf{ke}_\tau(\lambda k.\, g(k)(x))(f)$. -/
def boldKeTerm :
    (ρ : SimpleType) → {Γ : List ProdType} →
      ProdTerm Γ (.arrow (.arrow .base (boldTransType ρ))
        (.arrow (boldTransType .base) (boldTransType ρ)))
  | .base, _ =>
    .lam (.lam (.pair
      (.lam (.app (.fst (.app (.var (.there (.there .here)))
        (.app (.fst (.var (.there .here))) (.var .here)))) (.var .here)))
      (.lam (.app (.app ProdTerm.max
        (.app (.snd (.app (.var (.there (.there .here)))
          (.app (.fst (.var (.there .here))) (.var .here)))) (.var .here)))
        (.app (.snd (.var (.there .here))) (.var .here))))))
  | .arrow _ τ, _ =>
    .lam (.lam (.lam
      (.app (.app (boldKeTerm τ)
        (.lam (.app (.app (.var (.there (.there (.there .here)))) (.var .here))
          (.var (.there .here)))))
        (.var (.there .here)))))

/-- Semantic Kleisli-like extension
$\mathbf{ke}_\rho : (\mathbb{N} \to \llbracket \rho^{\mathbf{b}} \rrbracket) \to
\llbracket \mathbb{N}^{\mathbf{b}} \rrbracket \to \llbracket \rho^{\mathbf{b}} \rrbracket$. -/
def boldKe :
    (ρ : SimpleType) → (ℕ → (boldTransType ρ).carrier) → (boldTransType .base).carrier →
      (boldTransType ρ).carrier
  | .base => fun g f ↦
    (fun (α : ℕ → ℕ) ↦ boldVal (g (boldVal f α)) α,
     fun (α : ℕ → ℕ) ↦ (Max.max (boldMod (g (boldVal f α)) α) (boldMod f α) : ℕ))
  | .arrow _ τ => fun g f x ↦ boldKe τ (fun k ↦ g k x) f

@[simp, grind =]
lemma boldKe_base (g : ℕ → ((ℕ → ℕ) → ℕ) × ((ℕ → ℕ) → ℕ))
    (f : ((ℕ → ℕ) → ℕ) × ((ℕ → ℕ) → ℕ)) :
    boldKe .base g f =
      (fun (α : ℕ → ℕ) ↦ boldVal (g (boldVal f α)) α,
       fun (α : ℕ → ℕ) ↦ (Max.max (boldMod (g (boldVal f α)) α) (boldMod f α) : ℕ)) := rfl

@[simp, grind =]
lemma boldKe_arrow (σ τ : SimpleType)
    (g : ℕ → (boldTransType σ).carrier → (boldTransType τ).carrier)
    (f : (boldTransType .base).carrier) (x : (boldTransType σ).carrier) :
    boldKe (.arrow σ τ) g f x = boldKe τ (fun k ↦ g k x) f := rfl

/-- `boldKeTerm ρ` denotes `boldKe ρ` in every environment. -/
@[simp, grind =]
theorem eval_boldKeTerm (ρ : SimpleType) {Γ : List ProdType} (γ : ProdEnv Γ) :
    (boldKeTerm ρ).eval γ = boldKe ρ := by
  induction ρ generalizing Γ with
  | base =>
    funext (g : ℕ → (boldTransType .base).carrier) (f : (boldTransType .base).carrier)
    apply Prod.ext
    · funext (α : ℕ → ℕ)
      rfl
    · funext (α : ℕ → ℕ)
      let env : ProdEnv (.arrow .base .base :: boldTransType .base ::
          .arrow .base (boldTransType .base) :: Γ) :=
        .cons (σ := .arrow .base .base) α
          (.cons (σ := boldTransType .base) f
            (.cons (σ := .arrow .base (boldTransType .base)) g γ))
      change ProdTerm.max.eval env ((g (f.1 α)).2 α) (f.2 α) =
        (Max.max (boldMod (g (boldVal f α)) α) (boldMod f α) : ℕ)
      rw [ProdTerm.eval_max]
      rfl
  | arrow σ τ _ ihτ =>
    funext g f x
    change ((boldKeTerm τ).eval (.cons x (.cons f (.cons g γ)))) (fun k ↦ g k x) f =
      boldKe τ (fun k ↦ g k x) f
    rw [ihτ]
    rfl

/-- Variable translation mapping `Var Γ σ` to `ProdVar (Γ.map boldTransType) (boldTransType σ)`. -/
def boldTransVar :
    {Γ : List SimpleType} → {σ : SimpleType} →
      Var Γ σ → ProdVar (Γ.map boldTransType) (boldTransType σ)
  | _, _, .here => .here
  | _, _, .there v => .there (boldTransVar v)

/-- Syntactic $\mathbf{b}$-translation $t \mapsto t^{\mathbf{b}}$ into product-extended System
$\mathrm{T}$:
$0^{\mathbf{b}} = \langle \lambda \alpha.\, 0 ; \lambda \alpha.\, 0 \rangle$,
$\mathrm{succ}^{\mathbf{b}} =
\lambda x.\, \langle \lambda \alpha.\, \mathrm{succ}(\mathrm{V}_x(\alpha)) ; \mathrm{M}_x \rangle$,
$\mathrm{rec}_\rho^{\mathbf{b}} = \lambda a\,f.\,
\mathbf{ke}_\rho(\mathrm{rec}_{\rho^{\mathbf{b}}}\,a\,
(\lambda k.\, f\,\langle \lambda \alpha.\, k ; \lambda \alpha.\, 0 \rangle))$. -/
def boldTransTerm :
    {Γ : List SimpleType} → {σ : SimpleType} →
      Term Γ σ → ProdTerm (Γ.map boldTransType) (boldTransType σ)
  | _, _, .var v => .var (boldTransVar v)
  | _, _, .lam t => .lam (boldTransTerm t)
  | _, _, .app t u => .app (boldTransTerm t) (boldTransTerm u)
  | _, _, .zero => .pair (.lam .zero) (.lam .zero)
  | _, _, .succ =>
    .lam (.pair (.lam (.app .succ (.app (.fst (.var (.there .here))) (.var .here))))
      (.snd (.var .here)))
  | _, _, .primRec ρ =>
    .lam (.lam
      (.app (boldKeTerm ρ)
        (.app (.app (.primRec (boldTransType ρ)) (.var (.there .here)))
          (.lam (.app (.var (.there .here))
            (.pair (.lam (.var (.there .here))) (.lam .zero)))))))

@[simp, grind =]
lemma eval_boldTransTerm_zero {Γ : List SimpleType} (γ : ProdEnv (Γ.map boldTransType)) :
    (boldTransTerm (.zero : Term Γ .base)).eval γ = (fun _ ↦ (0 : ℕ), fun _ ↦ (0 : ℕ)) := rfl

@[simp, grind =]
lemma eval_boldTransTerm_succ {Γ : List SimpleType} (γ : ProdEnv (Γ.map boldTransType)) :
    (boldTransTerm (.succ : Term Γ (.arrow .base .base))).eval γ =
      fun x ↦ (fun α ↦ Nat.succ (boldVal x α), boldMod x) := rfl

@[simp, grind =]
lemma eval_boldTransTerm_primRec (ρ : SimpleType) {Γ : List SimpleType}
    (γ : ProdEnv (Γ.map boldTransType)) :
    (boldTransTerm (.primRec ρ : Term Γ _)).eval γ =
      fun a f ↦ boldKe ρ (ProdType.natRec a (fun k ↦ f (fun _ ↦ (k : ℕ), fun _ ↦ (0 : ℕ)))) := by
  funext a f
  change ((boldKeTerm ρ).eval (.cons f (.cons a γ)))
    (ProdType.natRec a (fun k ↦ f (fun _ ↦ (k : ℕ), fun _ ↦ (0 : ℕ)))) = _
  rw [eval_boldKeTerm]

/-- Syntactic generic sequence $\mathbf{\Omega} : \mathbb{N}^{\mathbf{b}} \Rightarrow
\mathbb{N}^{\mathbf{b}}$ in product-extended System $\mathrm{T}$, given by
$\mathbf{\Omega}(f) = \langle \lambda \alpha.\, \alpha(\mathrm{V}_f(\alpha)) ;
\lambda \alpha.\, \max(\mathrm{M}_f(\alpha), \mathrm{V}_f(\alpha) + 1) \rangle$. -/
def boldGenericSeqTerm {Γ : List ProdType} :
    ProdTerm Γ (.arrow (boldTransType .base) (boldTransType .base)) :=
  .lam (.pair
    (.lam (.app (.var .here) (.app (.fst (.var (.there .here))) (.var .here))))
    (.lam (.app (.app ProdTerm.max (.app (.snd (.var (.there .here))) (.var .here)))
      (.app .succ (.app (.fst (.var (.there .here))) (.var .here))))))

/-- Semantic value-and-modulus generic sequence $\mathbf{\Omega}$. -/
def boldGenericSeq (f : (boldTransType .base).carrier) : (boldTransType .base).carrier :=
  (fun (α : ℕ → ℕ) ↦ α (boldVal f α),
   fun (α : ℕ → ℕ) ↦ (Max.max (boldMod f α) (boldVal f α + 1) : ℕ))

@[simp, grind =]
lemma boldGenericSeq_apply (f : (boldTransType .base).carrier) :
    boldGenericSeq f =
      (fun (α : ℕ → ℕ) ↦ α (boldVal f α),
       fun (α : ℕ → ℕ) ↦ (Max.max (boldMod f α) (boldVal f α + 1) : ℕ)) :=
  rfl

/-- `boldGenericSeqTerm` denotes `boldGenericSeq` in every environment. -/
@[simp, grind =]
theorem eval_boldGenericSeqTerm {Γ : List ProdType} (γ : ProdEnv Γ) :
    boldGenericSeqTerm.eval γ = boldGenericSeq := by
  funext (f : (boldTransType .base).carrier)
  apply Prod.ext
  · funext (α : ℕ → ℕ)
    rfl
  · funext (α : ℕ → ℕ)
    let env : ProdEnv (.arrow .base .base :: boldTransType .base :: Γ) :=
      .cons (σ := .arrow .base .base) α (.cons (σ := boldTransType .base) f γ)
    change ProdTerm.max.eval env (f.2 α) (Nat.succ (f.1 α)) =
      (Max.max (boldMod f α) (boldVal f α + 1) : ℕ)
    rw [ProdTerm.eval_max]
    rfl

end BoldTranslation

/-! ### Logical Relation $\mathbf{R}_\rho^\alpha$ and Modulus Predicate $\mathbf{C}_\rho$ -/

section BoldRelations

/-- Parametrized logical relation $\mathbf{R}_\rho^\alpha \subseteq \llbracket \rho^{\mathbf{b}}
\rrbracket \times \llbracket \rho \rrbracket$:
at base type, $f \mathrel{\mathbf{R}_{\mathbb{N}}^\alpha} n \iff \mathrm{V}_f(\alpha) = n$;
at arrow types, $g \mathrel{\mathbf{R}_{\sigma \to \tau}^\alpha} h \iff
\forall x, y,\, x \mathrel{\mathbf{R}_\sigma^\alpha} y \to
g(x) \mathrel{\mathbf{R}_\tau^\alpha} h(y)$. -/
def boldLogRel (α : ℕ → ℕ) : (ρ : SimpleType) → (boldTransType ρ).carrier → ρ.carrier → Prop
  | .base => fun f n ↦ boldVal f α = n
  | .arrow σ τ => fun g h ↦
    ∀ (x : (boldTransType σ).carrier) (y : σ.carrier),
      boldLogRel α σ x y → boldLogRel α τ (g x) (h y)

@[simp, grind =]
lemma boldLogRel_base (α : ℕ → ℕ) (f : (boldTransType .base).carrier) (n : ℕ) :
    boldLogRel α .base f n ↔ boldVal f α = n := Iff.rfl

@[simp, grind =]
lemma boldLogRel_arrow (α : ℕ → ℕ) (σ τ : SimpleType)
    (g : (boldTransType σ).carrier → (boldTransType τ).carrier) (h : σ.carrier → τ.carrier) :
    boldLogRel α (.arrow σ τ) g h ↔
      ∀ x y, boldLogRel α σ x y → boldLogRel α τ (g x) (h y) := Iff.rfl

/-- `boldKe ρ` preserves `boldLogRel α`. -/
theorem boldLogRel_boldKe (α : ℕ → ℕ) (ρ : SimpleType) (g : ℕ → (boldTransType ρ).carrier)
    (h : ℕ → ρ.carrier) (hgh : ∀ i : ℕ, boldLogRel α ρ (g i) (h i)) :
    boldLogRel α (.arrow .base ρ) (boldKe ρ g) h := by
  induction ρ with
  | base =>
    intro f n hfn
    change boldVal (g (boldVal f α)) α = h n
    rw [hfn]
    exact hgh n
  | arrow σ τ _ ihτ =>
    intro f n hfn x y hxy
    exact ihτ (fun k ↦ g k x) (fun k ↦ h k y) (fun k ↦ hgh k x y hxy) f n hfn

/-- Environment relatedness for `boldLogRel α`. -/
def BoldEnvRel (α : ℕ → ℕ) :
    {Γ : List SimpleType} → ProdEnv (Γ.map boldTransType) → Env Γ → Prop
  | [], .nil, .nil => True
  | σ :: _, .cons x γb, .cons y γ => boldLogRel α σ x y ∧ BoldEnvRel α γb γ

private theorem boldLogRel_boldTransVar (α : ℕ → ℕ) {Γ : List SimpleType} {σ : SimpleType}
    (v : Var Γ σ) (γb : ProdEnv (Γ.map boldTransType)) (γ : Env Γ) (hγ : BoldEnvRel α γb γ) :
    boldLogRel α σ ((boldTransVar v).eval γb) (v.eval γ) := by
  induction v with
  | here =>
    cases γb with
    | cons x γb =>
      cases γ with
      | cons y γ => exact hγ.1
  | there v ih =>
    cases γb with
    | cons x γb =>
      cases γ with
      | cons y γ => exact ih γb γ hγ.2

/-- Fundamental theorem of $\mathbf{R}_\rho^\alpha$: every System $\mathrm{T}$ term $t$ satisfies
$t^{\mathbf{b}}[\gamma^{\mathbf{b}}] \mathrel{\mathbf{R}_\rho^\alpha} t[\gamma]$ for related
environments. -/
theorem boldLogRel_boldTransTerm (α : ℕ → ℕ) {Γ : List SimpleType} {ρ : SimpleType} (t : Term Γ ρ)
    (γb : ProdEnv (Γ.map boldTransType)) (γ : Env Γ) (hγ : BoldEnvRel α γb γ) :
    boldLogRel α ρ ((boldTransTerm t).eval γb) (t.eval γ) := by
  induction t with
  | var v => exact boldLogRel_boldTransVar α v γb γ hγ
  | lam t ih =>
    intro x y hxy
    exact ih (.cons x γb) (.cons y γ) ⟨hxy, hγ⟩
  | app t u iht ihu =>
    exact iht γb γ hγ _ _ (ihu γb γ hγ)
  | zero => rfl
  | succ =>
    intro f n hfn
    change Nat.succ (boldVal f α) = Nat.succ n
    exact congrArg Nat.succ hfn
  | @primRec Γ' ρ =>
    have hev : (boldTransTerm (.primRec ρ : Term Γ' _)).eval γb =
        fun a f ↦ boldKe ρ (ProdType.natRec a (fun k ↦ f (fun _ ↦ (k : ℕ), fun _ ↦ (0 : ℕ)))) :=
      eval_boldTransTerm_primRec ρ γb
    rw [hev]
    intro x y hxy f g hfg
    refine boldLogRel_boldKe α ρ
      (ProdType.natRec x (fun k ↦ f (fun _ ↦ (k : ℕ), fun _ ↦ (0 : ℕ)))) (natRec y g) (fun i ↦ ?_)
    induction i with
    | zero => exact hxy
    | succ i ih => exact hfg (fun _ ↦ (i : ℕ), fun _ ↦ (0 : ℕ)) i rfl _ _ ih

/-- The generic sequence $\mathbf{\Omega}$ satisfies
$\mathbf{\Omega} \mathrel{\mathbf{R}_{\mathbb{N} \to \mathbb{N}}^\alpha} \alpha$. -/
theorem boldLogRel_boldGenericSeq (α : ℕ → ℕ) :
    boldLogRel α (.arrow .base .base) boldGenericSeq α := by
  intro f n hfn
  change α (boldVal f α) = α n
  exact congrArg α hfn

/-- Every closed term $f : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$ in System $\mathrm{T}$ is
pointwise equal to $\mathrm{V}_{f^{\mathbf{b}}(\mathbf{\Omega})}$. -/
theorem boldTransTerm_genericSeq_val_eq (f : ClosedTerm (.arrow (.arrow .base .base) .base))
    (α : ℕ → ℕ) :
    boldVal (ProdClosedTerm.eval (boldTransTerm f) boldGenericSeq) α = f.eval α :=
  boldLogRel_boldTransTerm α f .nil .nil trivial boldGenericSeq α (boldLogRel_boldGenericSeq α)

/-- Modulus-correctness predicate $\mathbf{C}_\rho \subseteq \llbracket \rho^{\mathbf{b}}
\rrbracket$: at base type, $\mathbf{C}_{\mathbb{N}}(f) \iff
\mathrm{IsModulusOfCont}(\mathrm{V}_f, \mathrm{M}_f)$;
at arrow types, $\mathbf{C}_{\sigma \to \tau}(g) \iff \forall x,\, \mathbf{C}_\sigma(x) \to
\mathbf{C}_\tau(g(x))$. -/
def BoldContPred : (ρ : SimpleType) → (boldTransType ρ).carrier → Prop
  | .base => fun f ↦ IsModulusOfCont (boldVal f) (boldMod f)
  | .arrow σ τ => fun g ↦ ∀ x : (boldTransType σ).carrier, BoldContPred σ x → BoldContPred τ (g x)

@[simp, grind =]
lemma boldContPred_base (f : (boldTransType .base).carrier) :
    BoldContPred .base f ↔ IsModulusOfCont (boldVal f) (boldMod f) := Iff.rfl

@[simp, grind =]
lemma boldContPred_arrow (σ τ : SimpleType)
    (g : (boldTransType σ).carrier → (boldTransType τ).carrier) :
    BoldContPred (.arrow σ τ) g ↔ ∀ x, BoldContPred σ x → BoldContPred τ (g x) := Iff.rfl

/-- `boldKe ρ` preserves `BoldContPred`. -/
theorem boldContPred_boldKe (ρ : SimpleType) (g : ℕ → (boldTransType ρ).carrier)
    (hg : ∀ i : ℕ, BoldContPred ρ (g i)) :
    BoldContPred (.arrow .base ρ) (boldKe ρ g) := by
  induction ρ with
  | base =>
    intro f hf α β hαβ
    have hpre : PrefixEq (Max.max (boldMod (g (boldVal f α)) α) (boldMod f α)) α β := hαβ
    have h1 : boldVal (g (boldVal f α)) α = boldVal (g (boldVal f α)) β :=
      hg (boldVal f α) α β (hpre.mono (le_max_left _ _))
    have h2 : boldVal f α = boldVal f β :=
      hf α β (hpre.mono (le_max_right _ _))
    change boldVal (g (boldVal f α)) α = boldVal (g (boldVal f β)) β
    rw [h1, h2]
  | arrow σ τ _ ihτ =>
    intro f hf a ha
    exact ihτ (fun k ↦ g k a) (fun k ↦ hg k a ha) f hf

/-- Environment-level lift of `BoldContPred`. -/
def BoldContEnv : {Γ : List SimpleType} → ProdEnv (Γ.map boldTransType) → Prop
  | [], .nil => True
  | σ :: _, .cons x γ => BoldContPred σ x ∧ BoldContEnv γ

private theorem boldContPred_boldTransVar {Γ : List SimpleType} {σ : SimpleType} (v : Var Γ σ)
    (γ : ProdEnv (Γ.map boldTransType)) (hγ : BoldContEnv γ) :
    BoldContPred σ ((boldTransVar v).eval γ) := by
  induction v with
  | here =>
    cases γ with
    | cons x γ => exact hγ.1
  | there v ih =>
    cases γ with
    | cons x γ => exact ih γ hγ.2

/-- For every System $\mathrm{T}$ term $t : \Gamma \vdash \rho$ and environment $\gamma$ satisfying
`BoldContEnv γ`, $\mathbf{C}_\rho(t^{\mathbf{b}}[\gamma])$. -/
theorem boldContPred_boldTransTerm {Γ : List SimpleType} {ρ : SimpleType} (t : Term Γ ρ)
    (γ : ProdEnv (Γ.map boldTransType)) (hγ : BoldContEnv γ) :
    BoldContPred ρ ((boldTransTerm t).eval γ) := by
  induction t with
  | var v => exact boldContPred_boldTransVar v γ hγ
  | lam t ih =>
    intro x hx
    exact ih (.cons x γ) ⟨hx, hγ⟩
  | app t u iht ihu =>
    exact iht γ hγ _ (ihu γ hγ)
  | zero =>
    intro _ _ _
    rfl
  | succ =>
    intro x hx α β hαβ
    exact congrArg Nat.succ (hx α β hαβ)
  | @primRec Γ' ρ =>
    have hev : (boldTransTerm (.primRec ρ : Term Γ' _)).eval γ =
        fun a f ↦ boldKe ρ (ProdType.natRec a (fun k ↦ f (fun _ ↦ (k : ℕ), fun _ ↦ (0 : ℕ)))) :=
      eval_boldTransTerm_primRec ρ γ
    rw [hev]
    intro a ha f hf
    refine boldContPred_boldKe ρ
      (ProdType.natRec a (fun k ↦ f (fun _ ↦ (k : ℕ), fun _ ↦ (0 : ℕ)))) (fun i ↦ ?_)
    induction i with
    | zero => exact ha
    | succ i ih => exact hf (fun _ ↦ (i : ℕ), fun _ ↦ (0 : ℕ)) (fun _ _ _ ↦ rfl) _ ih

/-- The generic sequence $\mathbf{\Omega}$ satisfies
$\mathbf{C}_{\mathbb{N} \to \mathbb{N}}(\mathbf{\Omega})$. -/
theorem boldContPred_boldGenericSeq : BoldContPred (.arrow .base .base) boldGenericSeq := by
  intro (f : (boldTransType .base).carrier) hf α β hαβ
  have hpre : PrefixEq (Max.max (boldMod f α) (boldVal f α + 1)) α β := hαβ
  have h1 : α (boldVal f α) = β (boldVal f α) :=
    hpre (boldVal f α) (lt_of_lt_of_le (Nat.lt_succ_self (boldVal f α)) (le_max_right _ _))
  have h2 : boldVal f α = boldVal f β :=
    hf α β (hpre.mono (le_max_left _ _))
  change α (boldVal f α) = β (boldVal f β)
  rw [h1, h2]

/-- The extracted modulus term $\mathrm{M}_{f^{\mathbf{b}}(\mathbf{\Omega})}$ in product-extended
System $\mathrm{T}$ for any closed term $f : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$. -/
def modulusProdTerm (f : ClosedTerm (.arrow (.arrow .base .base) .base)) :
    ProdClosedTerm prodBaireFunType :=
  .snd (.app (boldTransTerm f) boldGenericSeqTerm)

/-- For every closed System $\mathrm{T}$ term $f : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$,
the denotation of `modulusProdTerm f`, namely $\mathrm{M}_{f^{\mathbf{b}}(\mathbf{\Omega})}$, is a
modulus of continuity of $f$. -/
theorem isModulusOfCont_boldTransTerm_genericSeq
    (f : ClosedTerm (.arrow (.arrow .base .base) .base)) :
    IsModulusOfCont f.eval (modulusProdTerm f).eval := by
  have hmod : IsModulusOfCont (boldVal (ProdClosedTerm.eval (boldTransTerm f) boldGenericSeq))
      (boldMod (ProdClosedTerm.eval (boldTransTerm f) boldGenericSeq)) :=
    boldContPred_boldTransTerm f .nil trivial boldGenericSeq boldContPred_boldGenericSeq
  have heval : (modulusProdTerm f).eval =
      boldMod (ProdClosedTerm.eval (boldTransTerm f) boldGenericSeq) := by
    change (((boldTransTerm f).eval .nil) (boldGenericSeqTerm.eval .nil)).2 =
      (((boldTransTerm f).eval .nil) boldGenericSeq).2
    rw [eval_boldGenericSeqTerm]
  rw [heval]
  exact hmod.congr (boldTransTerm_genericSeq_val_eq f)

/-- Every $\mathrm{T}$-definable function $f : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$ has a
modulus of continuity definable in product-extended System $\mathrm{T}$. -/
theorem exists_prodDefinable_modulus {f : (ℕ → ℕ) → ℕ}
    (hf : IsDefinable (σ := .arrow (.arrow .base .base) .base) f) :
    ∃ M : (ℕ → ℕ) → ℕ,
      IsProdDefinable (σ := prodBaireFunType) M ∧ IsModulusOfCont f M := by
  obtain ⟨t, rfl⟩ := hf
  exact ⟨(modulusProdTerm t).eval, ⟨modulusProdTerm t, rfl⟩,
    isModulusOfCont_boldTransTerm_genericSeq t⟩

/-- Pure System $\mathrm{T}$ closed term extracting a modulus of continuity for any closed
System $\mathrm{T}$ term $f : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$. -/
def modulusTerm (f : ClosedTerm (.arrow (.arrow .base .base) .base)) :
    ClosedTerm (.arrow (.arrow .base .base) .base) :=
  ProdClosedTerm.toPure (σ := .arrow (.arrow .base .base) .base) (modulusProdTerm f)

/-- `modulusTerm f` denotes the exact same modulus functional as `modulusProdTerm f`. -/
@[simp, grind =]
theorem eval_modulusTerm (f : ClosedTerm (.arrow (.arrow .base .base) .base)) :
    (modulusTerm f).eval = (modulusProdTerm f).eval :=
  ProdClosedTerm.eval_toPure (σ := .arrow (.arrow .base .base) .base) (modulusProdTerm f)

/-- For every closed System $\mathrm{T}$ term $f : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$,
`(modulusTerm f).eval` is a modulus of continuity of `f.eval`. -/
theorem isModulusOfCont_modulusTerm (f : ClosedTerm (.arrow (.arrow .base .base) .base)) :
    IsModulusOfCont f.eval (modulusTerm f).eval := by
  rw [eval_modulusTerm]
  exact isModulusOfCont_boldTransTerm_genericSeq f

/-- Every $\mathrm{T}$-definable function $f : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$ admits
a $\mathrm{T}$-definable modulus of continuity in pure Gödel's System $\mathrm{T}$. -/
theorem exists_definable_modulus {f : (ℕ → ℕ) → ℕ}
    (hf : IsDefinable (σ := .arrow (.arrow .base .base) .base) f) :
    ∃ M : (ℕ → ℕ) → ℕ,
      IsDefinable (σ := .arrow (.arrow .base .base) .base) M ∧ IsModulusOfCont f M := by
  obtain ⟨t, rfl⟩ := hf
  exact ⟨(modulusTerm t).eval, ⟨modulusTerm t, rfl⟩, isModulusOfCont_modulusTerm t⟩

/-- Since every $\mathrm{T}$-definable Baire functional is continuous, every $\mathrm{T}$-definable
function $f : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$ admits a $\mathrm{T}$-definable modulus
of continuity $M$ that is itself Baire continuous. -/
theorem exists_definable_continuous_modulus {f : (ℕ → ℕ) → ℕ}
    (hf : IsDefinable (σ := .arrow (.arrow .base .base) .base) f) :
    ∃ M : (ℕ → ℕ) → ℕ,
      IsDefinable (σ := .arrow (.arrow .base .base) .base) M ∧
        IsBaireContinuous M ∧ IsModulusOfCont f M := by
  obtain ⟨M, hMdef, hMmod⟩ := exists_definable_modulus hf
  exact ⟨M, hMdef, isBaireContinuous_of_isDefinable hMdef, hMmod⟩

end BoldRelations

end Papers.arxiv_1904_09794
