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

public import Papers.arxiv_1904_09794.Translation
public import Mathlib.Topology.Constructions

import Mathlib.Topology.Instances.Discrete

/-!
# Continuity of $\mathrm{T}$-Definable Functionals

This module formalizes Section 3 of Chuangjie Xu, *"A syntactic approach to
continuity of T-definable functionals"* (`arXiv:1904.09794`, `TCont.tex`).

We define finite-prefix agreement $\alpha =_m \beta$ (`PrefixEq`), Baire continuity
`IsBaireContinuous` (and prove its equivalence with Mathlib's topological `Continuous` on the
product topology $(\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$ with discrete $\mathbb{N}$), the
inductive continuity predicate $\mathrm{C}_\rho \subseteq \llbracket \rho^{\mathrm{b}} \rrbracket$
(`ContPred`, ), the fundamental theorem $\mathrm{C}_\rho(t^{\mathrm{b}})$
for all System $\mathrm{T}$ terms (`contPred_bTransTerm`, ), continuity of the
generic sequence $\mathrm{C}_{\mathbb{N} \to \mathbb{N}}(\Omega)$ (`contPred_genericSeq`,
), and the main continuity theorem (`isBaireContinuous_of_isDefinable` and
`continuous_of_isDefinable`, ), together with both non-constant positive
witnesses (`doubleLookup`, $F(\alpha) = \alpha(\alpha(0))$, which is $\mathrm{T}$-definable and
Baire continuous yet lacks a uniform modulus on $\mathbb{N}^{\mathbb{N}}$) and negative witnesses
(`exists_not_isBaireContinuous`).

## Main declarations

- `PrefixEq`: finite-prefix agreement $\alpha =_m \beta$ ($\forall i < m,\, \alpha\,i =
  \beta\,i$) on sequences `ℕ → A`.
- `IsModulusAt`, `IsModulusOfCont`, `IsBaireContinuous`: pointwise modulus of continuity,
  modulus-of-continuity function, and Baire continuity of functionals
  $(\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$.
- `isBaireContinuous_iff_continuous`: exact equivalence between `IsBaireContinuous f` and Mathlib's
  topological `Continuous f` on `(ℕ → ℕ) → ℕ`.
- `ContPred`, `ContEnv`: inductive continuity predicate
  $\mathrm{C}_\rho \subseteq \llbracket \rho^{\mathrm{b}} \rrbracket$ and its environment lift.
- `contPred_bKe`, `contPred_natRec`, `contPred_bTransTerm`, `contPred_bTransTerm_closed`:
  preservation of `ContPred` by `bKe`, primitive recursion, and all System $\mathrm{T}$ terms.
- `contPred_genericSeq`: $\mathrm{C}_{\mathbb{N} \to \mathbb{N}}(\Omega)$.
- `isBaireContinuous_of_isDefinable`, `continuous_of_isDefinable`: every $\mathrm{T}$-definable
  function $f : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$ is continuous.
- `doubleLookupTerm`, `doubleLookup`, `isDefinable_doubleLookup`, `isBaireContinuous_doubleLookup`,
  `not_exists_uniformModulus_doubleLookup`, `exists_not_isBaireContinuous`: non-vacuity and
  sharpness witnesses on Baire space.

## Source correspondence

- `TCont.tex` Section 3:
  - Continuity definition & pointwise-equality invariance (lines 237--242): `PrefixEq`,
    `IsModulusAt`, `IsModulusOfCont`, `IsBaireContinuous`, `isBaireContinuous_congr`,
    `isBaireContinuous_iff_continuous`.
  - : `ContPred`, `contPred_base`, `contPred_arrow`.
  - : `contPred_bKe`, `contPred_natRec`, `ContEnv`, `contPred_bTransTerm`,
    `contPred_bTransTerm_closed`.
  - : `contPred_genericSeq`.
  - : `isBaireContinuous_of_isDefinable`, `continuous_of_isDefinable`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1904_09794

open SystemT

/-! ### Prefix Agreement and Baire Continuity -/

section BaireContinuity

/-- Finite-prefix agreement $\alpha =_m \beta$ between sequences $\alpha, \beta : \mathbb{N} \to A$:
they agree at all indices $i < m$. -/
def PrefixEq {A : Type*} (m : ℕ) (α β : ℕ → A) : Prop :=
  ∀ i : ℕ, i < m → α i = β i

lemma prefixEq_def {A : Type*} (m : ℕ) (α β : ℕ → A) :
    PrefixEq m α β = ∀ i : ℕ, i < m → α i = β i := rfl

@[simp, grind =]
lemma prefixEq_iff {A : Type*} {m : ℕ} {α β : ℕ → A} :
    PrefixEq m α β ↔ ∀ i : ℕ, i < m → α i = β i := Iff.rfl

/-- Every pair of sequences agrees on the empty prefix of length `0`. -/
lemma prefixEq_zero {A : Type*} (α β : ℕ → A) : PrefixEq 0 α β :=
  fun _ hi ↦ absurd hi (Nat.not_lt_zero _)

/-- Prefix agreement is reflexive. -/
lemma prefixEq_refl {A : Type*} (m : ℕ) (α : ℕ → A) : PrefixEq m α α :=
  fun _ _ ↦ rfl

/-- Prefix agreement is symmetric. -/
lemma PrefixEq.symm {A : Type*} {m : ℕ} {α β : ℕ → A} (h : PrefixEq m α β) : PrefixEq m β α :=
  fun i hi ↦ (h i hi).symm

/-- Prefix agreement is antitone in the prefix length `m`. -/
lemma PrefixEq.mono {A : Type*} {m n : ℕ} {α β : ℕ → A} (hmn : m ≤ n) (h : PrefixEq n α β) :
    PrefixEq m α β :=
  fun i hi ↦ h i (lt_of_lt_of_le hi hmn)

/-- A natural number $m$ is a *modulus of continuity* of $f : (\mathbb{N} \to \mathbb{N}) \to
\mathbb{N}$ at $\alpha : \mathbb{N} \to \mathbb{N}$ if every $\beta$ agreeing with $\alpha$ on the
first $m$ positions satisfies $f(\alpha) = f(\beta)$. -/
def IsModulusAt (f : (ℕ → ℕ) → ℕ) (α : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ β : ℕ → ℕ, PrefixEq m α β → f α = f β

lemma isModulusAt_def (f : (ℕ → ℕ) → ℕ) (α : ℕ → ℕ) (m : ℕ) :
    IsModulusAt f α m = ∀ β : ℕ → ℕ, PrefixEq m α β → f α = f β := rfl

@[simp, grind =]
lemma isModulusAt_iff {f : (ℕ → ℕ) → ℕ} {α : ℕ → ℕ} {m : ℕ} :
    IsModulusAt f α m ↔ ∀ β : ℕ → ℕ, PrefixEq m α β → f α = f β := Iff.rfl

/-- A function $M : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$ is a *modulus of continuity* of
$f : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$ if $M(\alpha)$ is a modulus of continuity of $f$
at every $\alpha : \mathbb{N} \to \mathbb{N}$. -/
def IsModulusOfCont (f M : (ℕ → ℕ) → ℕ) : Prop :=
  ∀ α β : ℕ → ℕ, PrefixEq (M α) α β → f α = f β

lemma isModulusOfCont_def (f M : (ℕ → ℕ) → ℕ) :
    IsModulusOfCont f M = ∀ α β : ℕ → ℕ, PrefixEq (M α) α β → f α = f β := rfl

@[simp, grind =]
lemma isModulusOfCont_iff {f M : (ℕ → ℕ) → ℕ} :
    IsModulusOfCont f M ↔ ∀ α β : ℕ → ℕ, PrefixEq (M α) α β → f α = f β := Iff.rfl

/-- Pointwise-equality invariance of `IsModulusOfCont`. -/
theorem IsModulusOfCont.congr {f g M : (ℕ → ℕ) → ℕ} (hfg : ∀ α, f α = g α)
    (hM : IsModulusOfCont f M) : IsModulusOfCont g M := by
  intro α β hαβ
  rw [← hfg α, ← hfg β]
  exact hM α β hαβ

/-- A functional $f : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$ is *Baire continuous* if for
every $\alpha : \mathbb{N} \to \mathbb{N}$ there exists a modulus of continuity $m : \mathbb{N}$
of $f$ at $\alpha$. -/
def IsBaireContinuous (f : (ℕ → ℕ) → ℕ) : Prop :=
  ∀ α : ℕ → ℕ, ∃ m : ℕ, IsModulusAt f α m

lemma isBaireContinuous_def (f : (ℕ → ℕ) → ℕ) :
    IsBaireContinuous f = ∀ α : ℕ → ℕ, ∃ m : ℕ, IsModulusAt f α m := rfl

@[simp, grind =]
lemma isBaireContinuous_iff {f : (ℕ → ℕ) → ℕ} :
    IsBaireContinuous f ↔ ∀ α : ℕ → ℕ, ∃ m : ℕ, ∀ β : ℕ → ℕ, PrefixEq m α β → f α = f β :=
  Iff.rfl

/-- Baire continuity is preserved under pointwise equality of functionals. -/
theorem isBaireContinuous_congr {f g : (ℕ → ℕ) → ℕ} (hfg : ∀ α, f α = g α)
    (hf : IsBaireContinuous f) : IsBaireContinuous g := by
  intro α
  obtain ⟨m, hm⟩ := hf α
  exact ⟨m, fun β hαβ ↦ by rw [← hfg α, ← hfg β]; exact hm β hαβ⟩

/-- Every constant functional $(\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$ is Baire continuous
with modulus $0$. -/
theorem isBaireContinuous_const (k : ℕ) : IsBaireContinuous (fun _ : ℕ → ℕ ↦ k) :=
  fun _ ↦ ⟨0, fun _ _ ↦ rfl⟩

/-- Any functional admitting a modulus-of-continuity function $M$ is Baire continuous. -/
theorem IsModulusOfCont.isBaireContinuous {f M : (ℕ → ℕ) → ℕ} (hM : IsModulusOfCont f M) :
    IsBaireContinuous f :=
  fun α ↦ ⟨M α, fun β hαβ ↦ hM α β hαβ⟩

/-- Equivalence between sequential modulus continuity `IsBaireContinuous f` and Mathlib's
topological `Continuous f` on Baire space `(ℕ → ℕ) → ℕ` equipped with the product topology on
`ℕ → ℕ` and the discrete topology on `ℕ`. -/
theorem isBaireContinuous_iff_continuous {f : (ℕ → ℕ) → ℕ} :
    IsBaireContinuous f ↔ Continuous f := by
  constructor
  · intro hf
    rw [continuous_iff_continuousAt]
    intro α U hU
    have hfα : f α ∈ U := mem_of_mem_nhds hU
    obtain ⟨m, hm⟩ := hf α
    have hopen : IsOpen {β : ℕ → ℕ | PrefixEq m α β} := by
      have hset : {β : ℕ → ℕ | PrefixEq m α β} =
          ⋂ i : Fin m, (fun β : ℕ → ℕ ↦ β i.1) ⁻¹' {α i.1} := by
        ext β
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
          prefixEq_iff, Fin.forall_iff]
        exact ⟨fun h i hi ↦ (h i hi).symm, fun h i hi ↦ (h i hi).symm⟩
      rw [hset]
      exact isOpen_iInter_of_finite fun i ↦ (isOpen_discrete _).preimage (continuous_apply i.1)
    rw [Filter.mem_map]
    exact Filter.mem_of_superset (hopen.mem_nhds (prefixEq_refl m α)) fun β hβ ↦
      show f β ∈ U from (hm β hβ) ▸ hfα
  · intro hcont α
    have hnhds : f ⁻¹' {f α} ∈ nhds α :=
      hcont.continuousAt.preimage_mem_nhds ((isOpen_discrete {f α}).mem_nhds rfl)
    rw [nhds_pi, Filter.mem_pi'] at hnhds
    obtain ⟨I, t, ht, hsub⟩ := hnhds
    let m := I.sup id + 1
    refine ⟨m, fun β hαβ ↦ ?_⟩
    have hβ_mem : β ∈ Set.pi (↑I) t := by
      intro i hi
      have him : i < m := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
      have hα_mem : α i ∈ t i := mem_of_mem_nhds (ht i)
      rwa [← hαβ i him]
    exact (Set.mem_singleton_iff.mp (hsub hβ_mem)).symm

/-- Non-vacuity negative witness: there exists a discontinuous functional
$(\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$. -/
theorem exists_not_isBaireContinuous : ∃ f : (ℕ → ℕ) → ℕ, ¬ IsBaireContinuous f := by
  classical
  refine ⟨fun α ↦ if ∀ n : ℕ, α n = 0 then 0 else 1, fun hcont ↦ ?_⟩
  obtain ⟨m, hm⟩ := hcont (fun _ ↦ 0)
  let β : ℕ → ℕ := fun n ↦ if n < m then 0 else 1
  have hpre : PrefixEq m (fun _ ↦ 0) β := fun i hi ↦ by simp [β, hi]
  have heq := hm β hpre
  dsimp only at heq
  have h0 : (if ∀ n : ℕ, (0 : ℕ) = 0 then 0 else 1) = 0 := ite_eq_left fun _ ↦ rfl
  have h1 : (if ∀ n : ℕ, β n = 0 then 0 else 1) = 1 := by
    refine ite_eq_right fun hall ↦ ?_
    have := hall m
    simp [β] at this
  rw [h0, h1] at heq
  exact Nat.zero_ne_one heq

end BaireContinuity

/-! ### Inductive Continuity Predicate $\mathrm{C}_\rho$ and Main Continuity Theorem -/

section ContinuityPredicate

/-- Inductive continuity predicate $\mathrm{C}_\rho \subseteq \llbracket \rho^{\mathrm{b}}
\rrbracket$: at base type, $\mathrm{C}_{\mathbb{N}}(f) \iff \mathrm{IsBaireContinuous}(f)$;
at arrow types, $\mathrm{C}_{\sigma \to \tau}(g) \iff \forall x,\, \mathrm{C}_\sigma(x) \to
\mathrm{C}_\tau(g(x))$. -/
def ContPred : (ρ : SimpleType) → (bTransType ρ).carrier → Prop
  | .base => IsBaireContinuous
  | .arrow σ τ => fun g ↦ ∀ x : (bTransType σ).carrier, ContPred σ x → ContPred τ (g x)

@[simp, grind =]
lemma contPred_base (f : (ℕ → ℕ) → ℕ) : ContPred .base f ↔ IsBaireContinuous f := Iff.rfl

@[simp, grind =]
lemma contPred_arrow (σ τ : SimpleType)
    (g : (bTransType σ).carrier → (bTransType τ).carrier) :
    ContPred (.arrow σ τ) g ↔ ∀ x, ContPred σ x → ContPred τ (g x) := Iff.rfl

/-- The Kleisli-like extension `bKe ρ` preserves `ContPred`. -/
theorem contPred_bKe (ρ : SimpleType) (g : ℕ → (bTransType ρ).carrier)
    (hg : ∀ i : ℕ, ContPred ρ (g i)) :
    ContPred (.arrow .base ρ) (bKe ρ g) := by
  induction ρ with
  | base =>
    intro f hf α
    obtain ⟨m, hm⟩ := hg (f α) α
    obtain ⟨n, hn⟩ := hf α
    refine ⟨max m n, fun β hαβ ↦ ?_⟩
    have h1 : g (f α) α = g (f α) β := hm β (hαβ.mono (le_max_left m n))
    have h2 : f α = f β := hn β (hαβ.mono (le_max_right m n))
    change g (f α) α = g (f β) β
    rw [h1, h2]
  | arrow σ τ _ ihτ =>
    intro f hf a ha
    exact ihτ (fun k ↦ g k a) (fun k ↦ hg k a ha) f hf

/-- Semantic primitive recursion `natRec a (fun k ↦ f (fun _ ↦ k)) i` preserves `ContPred ρ`
for all $i \in \mathbb{N}$ whenever `a` and `f` satisfy `ContPred`. -/
theorem contPred_natRec (ρ : SimpleType) (a : (bTransType ρ).carrier) (ha : ContPred ρ a)
    (f : ((ℕ → ℕ) → ℕ) → (bTransType ρ).carrier → (bTransType ρ).carrier)
    (hf : ContPred (.arrow .base (.arrow ρ ρ)) f) (i : ℕ) :
    ContPred ρ (natRec a (fun k ↦ f (fun _ ↦ k)) i) := by
  induction i with
  | zero => exact ha
  | succ i ih => exact hf (fun _ ↦ i) (isBaireContinuous_const i) _ ih

/-- Environment-level lift of `ContPred`, modeling the assumption that $\mathrm{C}(x^{\mathrm{b}})$
holds for all free variables of a term. -/
def ContEnv : {Γ : List SimpleType} → Env (Γ.map bTransType) → Prop
  | [], .nil => True
  | σ :: _, .cons x γ => ContPred σ x ∧ ContEnv γ

@[simp]
lemma contEnv_nil : ContEnv (Γ := []) .nil := trivial

@[simp]
lemma contEnv_cons {Γ : List SimpleType} {σ : SimpleType}
    (x : (bTransType σ).carrier) (γ : Env (Γ.map bTransType)) :
    ContEnv (Γ := σ :: Γ) (.cons x γ) ↔ ContPred σ x ∧ ContEnv γ := Iff.rfl

private theorem contPred_xTransVar {Γ : List SimpleType} {σ : SimpleType} (v : Var Γ σ)
    (γ : Env (Γ.map bTransType)) (hγ : ContEnv γ) :
    ContPred σ ((xTransVar baireType v).eval γ) := by
  induction v with
  | here =>
    cases γ with
    | cons x γ => exact hγ.1
  | there v ih =>
    cases γ with
    | cons x γ => exact ih γ hγ.2

/-- Fundamental theorem of `ContPred`: for every System $\mathrm{T}$ term $t : \Gamma \vdash \rho$
and every environment $\gamma$ satisfying `ContEnv γ`, $\mathrm{C}_\rho(t^{\mathrm{b}}[\gamma])$. -/
theorem contPred_bTransTerm {Γ : List SimpleType} {ρ : SimpleType} (t : Term Γ ρ)
    (γ : Env (Γ.map bTransType)) (hγ : ContEnv γ) :
    ContPred ρ ((bTransTerm t).eval γ) := by
  induction t with
  | var v => exact contPred_xTransVar v γ hγ
  | lam t ih =>
    intro x hx
    exact ih (.cons x γ) ⟨hx, hγ⟩
  | app t u iht ihu =>
    exact iht γ hγ _ (ihu γ hγ)
  | zero => exact isBaireContinuous_const 0
  | succ =>
    intro f hf α
    obtain ⟨m, hm⟩ := hf α
    exact ⟨m, fun β hαβ ↦ congrArg Nat.succ (hm β hαβ)⟩
  | @primRec Γ' ρ =>
    have hev : (bTransTerm (.primRec ρ : Term Γ' _)).eval γ =
        fun a f ↦ bKe ρ (natRec a (fun k ↦ f (fun _ ↦ k))) :=
      eval_xTransTerm_primRec baireType ρ γ
    rw [hev]
    intro a ha f hf
    exact contPred_bKe ρ (natRec a (fun k ↦ f (fun _ ↦ k)))
      (fun i ↦ contPred_natRec ρ a ha f hf i)

/-- Closed-term specialization of `contPred_bTransTerm`: for every closed System $\mathrm{T}$ term
$t : \rho$, $\mathrm{C}_\rho(t^{\mathrm{b}})$. -/
theorem contPred_bTransTerm_closed {ρ : SimpleType} (t : ClosedTerm ρ) :
    ContPred ρ (ClosedTerm.eval (bTransTerm t)) :=
  contPred_bTransTerm t .nil trivial

/-- The generic sequence $\Omega$ satisfies $\mathrm{C}_{\mathbb{N} \to \mathbb{N}}(\Omega)$. -/
theorem contPred_genericSeq : ContPred (.arrow .base .base) genericSeq := by
  intro (f : (ℕ → ℕ) → ℕ) hf (α : ℕ → ℕ)
  obtain ⟨m, hm⟩ := hf α
  refine ⟨max m (f α + 1), fun β hαβ ↦ ?_⟩
  have h1 : α (f α) = β (f α) := hαβ (f α) (lt_of_lt_of_le (Nat.lt_succ_self (f α))
    (le_max_right m (f α + 1)))
  have h2 : f α = f β := hm β (hαβ.mono (le_max_left m (f α + 1)))
  change α (f α) = β (f β)
  rw [h1, h2]

/-- Every $\mathrm{T}$-definable function $f : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$ is
Baire continuous. -/
theorem isBaireContinuous_of_isDefinable {f : (ℕ → ℕ) → ℕ}
    (hf : IsDefinable (σ := .arrow (.arrow .base .base) .base) f) :
    IsBaireContinuous f := by
  obtain ⟨t, rfl⟩ := hf
  have hcont : IsBaireContinuous (ClosedTerm.eval (bTransTerm t) genericSeq) :=
    contPred_bTransTerm_closed t genericSeq contPred_genericSeq
  exact isBaireContinuous_congr (bTransTerm_genericSeq_eq t) hcont

/-- Topological formulation of continuity: every $\mathrm{T}$-definable function
$f : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$ is continuous in the product topology on Baire
space (`Continuous f`). -/
theorem continuous_of_isDefinable {f : (ℕ → ℕ) → ℕ}
    (hf : IsDefinable (σ := .arrow (.arrow .base .base) .base) f) :
    Continuous f :=
  isBaireContinuous_iff_continuous.mp (isBaireContinuous_of_isDefinable hf)

/-- Closed System $\mathrm{T}$ term $\lambda \alpha.\, \alpha(\alpha\,0)$ denoting the double-lookup
Baire functional. -/
def doubleLookupTerm : ClosedTerm (.arrow (.arrow .base .base) .base) :=
  .lam (.app (.var .here) (.app (.var .here) .zero))

/-- Double-lookup Baire functional $F(\alpha) = \alpha(\alpha(0))$, whose pointwise modulus at
$\alpha$ depends genuinely on $\alpha(0)$. -/
def doubleLookup (α : ℕ → ℕ) : ℕ :=
  α (α 0)

@[simp, grind =]
lemma doubleLookup_apply (α : ℕ → ℕ) : doubleLookup α = α (α 0) := rfl

/-- `doubleLookupTerm` denotes `doubleLookup`. -/
@[simp, grind =]
theorem eval_doubleLookupTerm : doubleLookupTerm.eval = doubleLookup := rfl

/-- The double-lookup functional `doubleLookup` is $\mathrm{T}$-definable. -/
theorem isDefinable_doubleLookup :
    IsDefinable (σ := .arrow (.arrow .base .base) .base) doubleLookup :=
  ⟨doubleLookupTerm, rfl⟩

/-- `doubleLookup` is Baire continuous on $(\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$. -/
theorem isBaireContinuous_doubleLookup : IsBaireContinuous doubleLookup :=
  isBaireContinuous_of_isDefinable isDefinable_doubleLookup

/-- Sharpness on full Baire space: `doubleLookup` admits no uniform modulus of continuity on
all of $\mathbb{N} \to \mathbb{N}$ (showing that uniform continuity requires restricting to
Cantor space or compact bounded fans). -/
theorem not_exists_uniformModulus_doubleLookup :
    ¬ ∃ m : ℕ, ∀ α β : ℕ → ℕ, PrefixEq m α β → doubleLookup α = doubleLookup β := by
  rintro ⟨m, hm⟩
  let α : ℕ → ℕ := fun i ↦ if i = 0 then m + 1 else 0
  let β : ℕ → ℕ := fun i ↦ if i = 0 then m + 1 else if i = m + 1 then 1 else 0
  have hpre : PrefixEq m α β := by
    intro i hi
    have hne : i ≠ m + 1 := by omega
    simp [α, β, hne]
  have heq := hm α β hpre
  have hα : doubleLookup α = 0 := by simp [doubleLookup, α]
  have hβ : doubleLookup β = 1 := by simp [doubleLookup, β]
  rw [hα, hβ] at heq
  exact Nat.zero_ne_one heq

end ContinuityPredicate

end Papers.arxiv_1904_09794
