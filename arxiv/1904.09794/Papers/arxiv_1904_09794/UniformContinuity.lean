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
public import Mathlib.Data.Fin.Basic

/-!
# Uniform Continuity on Cantor Space and Compact Bounded Subspaces

This module formalizes Section 4.2 of Chuangjie Xu, *"A syntactic approach to
continuity of T-definable functionals"* (`arXiv:1904.09794`, `TCont.tex`).

On Cantor space $\mathbb{2}^{\mathbb{N}} = (\mathbb{N} \to \mathrm{Fin}\,2)$ (with canonical
inclusion `cantorToBaire : (ℕ → Fin 2) → (ℕ → ℕ)` sending $\alpha \mapsto (i \mapsto (\alpha\,i).1)$
and restriction `restrictCantor f α = f (cantorToBaire α)`), we formalize:
- uniform continuity on Cantor space (`IsUniformModulus`, `IsUniformlyContinuous`),
- the maximum-image lemma (`exists_max_image_of_isUniformModulus`, ): every
  uniformly continuous function $f : (\mathbb{N} \to \mathbb{2}) \to \mathbb{N}$ attains a maximum
  image on Cantor space, proved constructively by induction on $m$,
- the inductive uniform-continuity predicate $\mathrm{UC}_\rho \subseteq \llbracket
  \rho^{\mathrm{b}} \rrbracket$ (`UCPred`),
- $\mathrm{UC}_\rho(t^{\mathrm{b}})$ for all System $\mathrm{T}$ terms (`ucPred_bTransTerm`),
- $\mathrm{UC}_{\mathbb{N} \to \mathbb{N}}(\Omega)$ (`ucPred_genericSeq`),
- uniform continuity on Cantor space (`isUniformlyContinuous_restrictCantor_of_isDefinable`,
  ): every $\mathrm{T}$-definable function $f : (\mathbb{N} \to \mathbb{N}) \to
  \mathbb{N}$ restricts to a uniformly continuous function
  $f|_{\mathbb{2}^{\mathbb{N}}} : (\mathbb{N} \to \mathbb{2}) \to \mathbb{N}$,
- as well as the generalized bounded-fan uniform continuity remark at the end of Section 4.2
  (uniform continuity on $\{\alpha : \mathbb{N} \to \mathbb{N} \mid \forall i,\, \alpha_i \le
  \gamma_i\}$ for any bounding sequence $\gamma : \mathbb{N} \to \mathbb{N}$,
  `isUniformlyContinuousOn_bounded_of_isDefinable`), together with positive and negative witnesses.

## Main declarations

- `cantorToBaire`, `restrictCantor`: canonical embedding of Cantor space
  $\mathbb{N} \to \mathrm{Fin}\,2$ into Baire space $\mathbb{N} \to \mathbb{N}$ and restriction of
  Baire functionals to Cantor space.
- `IsUniformModulus`, `IsUniformlyContinuous`: modulus of uniform continuity and uniform continuity
  on Cantor space $(\mathbb{N} \to \mathrm{Fin}\,2) \to \mathbb{N}$.
- `exists_max_image_of_isUniformModulus`, `exists_bound_of_isUniformlyContinuous`: a uniformly
  continuous function $(\mathbb{N} \to \mathrm{Fin}\,2) \to \mathbb{N}$ with modulus $m$ attains a
  maximum value on Cantor space.
- `UCPred`, `UCEnv`: inductive uniform-continuity predicate
  $\mathrm{UC}_\rho \subseteq \llbracket \rho^{\mathrm{b}} \rrbracket$.
- `ucPred_bKe`, `ucPred_natRec`, `ucPred_bTransTerm`, `ucPred_bTransTerm_closed`,
  `ucPred_genericSeq`: closure of $\mathrm{UC}$ under `bKe`, primitive recursion, all System
  $\mathrm{T}$ terms, and the generic sequence $\Omega$.
- `isUniformlyContinuous_restrictCantor_of_isDefinable`: the Cantor-space restriction of every
  $\mathrm{T}$-definable functional $(\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$ is uniformly
  continuous.
- `IsUniformlyContinuousOnBounded`, `isUniformlyContinuousOn_bounded_of_isDefinable`: uniform
  continuity of every $\mathrm{T}$-definable functional on the bounded fan
  $\{\alpha : \mathbb{N} \to \mathbb{N} \mid \forall i,\, \alpha_i \le \gamma_i\}$ for any
  $\gamma : \mathbb{N} \to \mathbb{N}$.
- `isUniformlyContinuous_restrictCantor_doubleLookup`, `exists_not_isUniformlyContinuous`:
  positive and negative witnesses on Cantor space.

## Source correspondence

- `TCont.tex` Section 4.2:
  - Uniform continuity definition on $\mathbb{2}^{\mathbb{N}}$ (lines 399--404): `cantorToBaire`,
    `restrictCantor`, `IsUniformModulus`, `IsUniformlyContinuous`, `isUniformlyContinuous_congr`.
  - : `exists_max_image_of_isUniformModulus`,
    `exists_bound_of_isUniformlyContinuous`.
  - Predicate $\mathrm{UC}_\rho$, $\mathrm{UC}_\rho(t^{\mathrm{b}})$, $\mathrm{UC}(\Omega)$
    (lines 414--426): `UCPred`, `ucPred_bKe`, `ucPred_natRec`, `UCEnv`, `ucPred_bTransTerm`,
    `ucPred_bTransTerm_closed`, `ucPred_genericSeq`.
  - : `isUniformlyContinuous_restrictCantor_of_isDefinable`.
  - Closing bounded-fan uniform continuity remark (line 433):
    `IsUniformlyContinuousOnBounded`, `isUniformlyContinuousOn_bounded_of_isDefinable`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1904_09794

open SystemT

/-! ### Cantor Space, Uniform Continuity, and Maximum-Image Lemma -/

section CantorUniformContinuity

/-- Canonical embedding of Cantor space $\mathbb{2}^{\mathbb{N}} =
(\mathbb{N} \to \mathrm{Fin}\,2)$ into Baire space $\mathbb{N} \to \mathbb{N}$ sending
$\alpha \mapsto (i \mapsto (\alpha\,i).1)$. -/
def cantorToBaire (α : ℕ → Fin 2) : ℕ → ℕ :=
  fun i ↦ (α i).1

@[simp, grind =]
lemma cantorToBaire_apply (α : ℕ → Fin 2) (i : ℕ) : cantorToBaire α i = (α i).1 := rfl

/-- Restriction $f|_{\mathbb{2}^{\mathbb{N}}} : (\mathbb{N} \to \mathrm{Fin}\,2) \to \mathbb{N}$
of a Baire functional $f : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$ to Cantor space. -/
def restrictCantor (f : (ℕ → ℕ) → ℕ) : (ℕ → Fin 2) → ℕ :=
  fun α ↦ f (cantorToBaire α)

@[simp, grind =]
lemma restrictCantor_apply (f : (ℕ → ℕ) → ℕ) (α : ℕ → Fin 2) :
    restrictCantor f α = f (cantorToBaire α) := rfl

/-- A natural number $m$ is a *modulus of uniform continuity* of
$f : (\mathbb{N} \to \mathrm{Fin}\,2) \to \mathbb{N}$ if all binary sequences agreeing on the
first $m$ positions yield the same output. -/
def IsUniformModulus (f : (ℕ → Fin 2) → ℕ) (m : ℕ) : Prop :=
  ∀ α β : ℕ → Fin 2, PrefixEq m α β → f α = f β

lemma isUniformModulus_def (f : (ℕ → Fin 2) → ℕ) (m : ℕ) :
    IsUniformModulus f m = ∀ α β : ℕ → Fin 2, PrefixEq m α β → f α = f β := rfl

@[simp, grind =]
lemma isUniformModulus_iff {f : (ℕ → Fin 2) → ℕ} {m : ℕ} :
    IsUniformModulus f m ↔ ∀ α β : ℕ → Fin 2, PrefixEq m α β → f α = f β := Iff.rfl

/-- A function $f : (\mathbb{N} \to \mathrm{Fin}\,2) \to \mathbb{N}$ is *uniformly continuous* if
it admits a modulus of uniform continuity $m \in \mathbb{N}$. -/
def IsUniformlyContinuous (f : (ℕ → Fin 2) → ℕ) : Prop :=
  ∃ m : ℕ, IsUniformModulus f m

lemma isUniformlyContinuous_def (f : (ℕ → Fin 2) → ℕ) :
    IsUniformlyContinuous f = ∃ m : ℕ, IsUniformModulus f m := rfl

@[simp, grind =]
lemma isUniformlyContinuous_iff {f : (ℕ → Fin 2) → ℕ} :
    IsUniformlyContinuous f ↔
      ∃ m : ℕ, ∀ α β : ℕ → Fin 2, PrefixEq m α β → f α = f β := Iff.rfl

/-- Uniform continuity on Cantor space is preserved under pointwise equality. -/
theorem isUniformlyContinuous_congr {f g : (ℕ → Fin 2) → ℕ} (hfg : ∀ α, f α = g α)
    (hf : IsUniformlyContinuous f) : IsUniformlyContinuous g := by
  obtain ⟨m, hm⟩ := hf
  exact ⟨m, fun α β hαβ ↦ by rw [← hfg α, ← hfg β]; exact hm α β hαβ⟩

/-- Every constant function on Cantor space is uniformly continuous with modulus $0$. -/
theorem isUniformlyContinuous_const (k : ℕ) :
    IsUniformlyContinuous (fun _ : ℕ → Fin 2 ↦ k) :=
  ⟨0, fun _ _ _ ↦ rfl⟩

/-- Non-vacuity negative witness on Cantor space: there exists a function
$(\mathbb{N} \to \mathrm{Fin}\,2) \to \mathbb{N}$ that is not uniformly continuous. -/
theorem exists_not_isUniformlyContinuous :
    ∃ f : (ℕ → Fin 2) → ℕ, ¬ IsUniformlyContinuous f := by
  classical
  refine ⟨fun α ↦ if ∀ n : ℕ, α n = 0 then 0 else 1, fun ⟨m, hm⟩ ↦ ?_⟩
  let β : ℕ → Fin 2 := fun n ↦ if n < m then 0 else 1
  have hpre : PrefixEq m (fun _ ↦ 0) β := fun i hi ↦ by simp [β, hi]
  have heq := hm (fun _ ↦ 0) β hpre
  dsimp only at heq
  have h0 : (if ∀ n : ℕ, (0 : Fin 2) = 0 then 0 else 1) = 0 := ite_eq_left fun _ ↦ rfl
  have h1 : (if ∀ n : ℕ, β n = 0 then 0 else 1) = 1 := by
    refine ite_eq_right fun hall ↦ ?_
    have := hall m
    simp [β] at this
  rw [h0, h1] at heq
  exact Nat.zero_ne_one heq

private def consBit (b : Fin 2) (α : ℕ → Fin 2) : ℕ → Fin 2
  | 0 => b
  | i + 1 => α i

private lemma prefixEq_succ_consBit {m : ℕ} {b : Fin 2} {α β : ℕ → Fin 2}
    (h : PrefixEq m α β) : PrefixEq (m + 1) (consBit b α) (consBit b β) := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i => exact h i (Nat.lt_of_succ_lt_succ hi)

private lemma fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  rcases b with ⟨_ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

/-- For any $m : \mathbb{N}$ and $f : (\mathbb{N} \to \mathrm{Fin}\,2) \to \mathbb{N}$, if $m$ is
a modulus of uniform continuity of $f$, then $f$ attains a maximum value on Cantor space (there
exists $\alpha_0$ with $f(\beta) \le f(\alpha_0)$ for all $\beta$). -/
theorem exists_max_image_of_isUniformModulus (m : ℕ) (f : (ℕ → Fin 2) → ℕ)
    (hm : IsUniformModulus f m) :
    ∃ α₀ : ℕ → Fin 2, ∀ β : ℕ → Fin 2, f β ≤ f α₀ := by
  induction m generalizing f with
  | zero =>
    refine ⟨fun _ ↦ 0, fun β ↦ ?_⟩
    rw [hm β (fun _ ↦ 0) (prefixEq_zero β _)]
  | succ m ih =>
    have hm0 : IsUniformModulus (fun α ↦ f (consBit 0 α)) m :=
      fun α β h ↦ hm _ _ (prefixEq_succ_consBit h)
    have hm1 : IsUniformModulus (fun α ↦ f (consBit 1 α)) m :=
      fun α β h ↦ hm _ _ (prefixEq_succ_consBit h)
    obtain ⟨α₀, hα₀⟩ := ih (fun α ↦ f (consBit 0 α)) hm0
    obtain ⟨α₁, hα₁⟩ := ih (fun α ↦ f (consBit 1 α)) hm1
    by_cases hcmp : f (consBit 0 α₀) ≤ f (consBit 1 α₁)
    · refine ⟨consBit 1 α₁, fun β ↦ ?_⟩
      have hdecomp : β = consBit (β 0) (fun i ↦ β (i + 1)) := by
        funext i
        cases i <;> rfl
      rw [hdecomp]
      rcases fin2_cases (β 0) with h0 | h1
      · rw [h0]; exact (hα₀ (fun i ↦ β (i + 1))).trans hcmp
      · rw [h1]; exact hα₁ (fun i ↦ β (i + 1))
    · refine ⟨consBit 0 α₀, fun β ↦ ?_⟩
      have hdecomp : β = consBit (β 0) (fun i ↦ β (i + 1)) := by
        funext i
        cases i <;> rfl
      rw [hdecomp]
      rcases fin2_cases (β 0) with h0 | h1
      · rw [h0]; exact hα₀ (fun i ↦ β (i + 1))
      · rw [h1]; exact (hα₁ (fun i ↦ β (i + 1))).trans (Nat.le_of_not_ge hcmp)

/-- Every uniformly continuous function $f : (\mathbb{N} \to \mathrm{Fin}\,2) \to \mathbb{N}$ is
bounded above by some $M \in \mathbb{N}$. -/
theorem exists_bound_of_isUniformlyContinuous {f : (ℕ → Fin 2) → ℕ}
    (hf : IsUniformlyContinuous f) : ∃ M : ℕ, ∀ α : ℕ → Fin 2, f α ≤ M := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨α₀, hα₀⟩ := exists_max_image_of_isUniformModulus m f hm
  exact ⟨f α₀, hα₀⟩

private theorem exists_common_uniformModulus (g : ℕ → (ℕ → Fin 2) → ℕ)
    (hg : ∀ i : ℕ, IsUniformlyContinuous (g i)) (B : ℕ) :
    ∃ N : ℕ, ∀ i ≤ B, IsUniformModulus (g i) N := by
  induction B with
  | zero =>
    obtain ⟨n, hn⟩ := hg 0
    exact ⟨n, fun i hi ↦ by obtain rfl := Nat.le_zero.mp hi; exact hn⟩
  | succ B ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨n, hn⟩ := hg (B + 1)
    refine ⟨max N n, fun i hi α β hαβ ↦ ?_⟩
    rcases Nat.le_succ_iff.mp hi with hiB | rfl
    · exact hN i hiB α β (hαβ.mono (le_max_left N n))
    · exact hn α β (hαβ.mono (le_max_right N n))

end CantorUniformContinuity

/-! ### Inductive Uniform-Continuity Predicate $\mathrm{UC}_\rho$ and Main Theorem -/

section UniformContinuityPredicate

/-- Inductive uniform-continuity predicate $\mathrm{UC}_\rho \subseteq \llbracket
\rho^{\mathrm{b}} \rrbracket$: at base type,
$\mathrm{UC}_{\mathbb{N}}(f) \iff \mathrm{IsUniformlyContinuous}(f|_{\mathbb{2}^{\mathbb{N}}})$;
at arrow types, $\mathrm{UC}_{\sigma \to \tau}(g) \iff \forall x,\, \mathrm{UC}_\sigma(x) \to
\mathrm{UC}_\tau(g(x))$. -/
def UCPred : (ρ : SimpleType) → (bTransType ρ).carrier → Prop
  | .base => fun f ↦ IsUniformlyContinuous (restrictCantor f)
  | .arrow σ τ => fun g ↦ ∀ x : (bTransType σ).carrier, UCPred σ x → UCPred τ (g x)

@[simp, grind =]
lemma ucPred_base (f : (ℕ → ℕ) → ℕ) :
    UCPred .base f ↔ IsUniformlyContinuous (restrictCantor f) := Iff.rfl

@[simp, grind =]
lemma ucPred_arrow (σ τ : SimpleType)
    (g : (bTransType σ).carrier → (bTransType τ).carrier) :
    UCPred (.arrow σ τ) g ↔ ∀ x, UCPred σ x → UCPred τ (g x) := Iff.rfl

/-- The Kleisli-like extension `bKe ρ` preserves `UCPred`. -/
theorem ucPred_bKe (ρ : SimpleType) (g : ℕ → (bTransType ρ).carrier)
    (hg : ∀ i : ℕ, UCPred ρ (g i)) :
    UCPred (.arrow .base ρ) (bKe ρ g) := by
  induction ρ with
  | base =>
    intro f hf
    obtain ⟨m, hm⟩ := hf
    obtain ⟨α₀, hα₀⟩ := exists_max_image_of_isUniformModulus m (restrictCantor f) hm
    obtain ⟨N, hN⟩ := exists_common_uniformModulus (fun i ↦ restrictCantor (g i)) hg
      (restrictCantor f α₀)
    refine ⟨max m N, fun α β hαβ ↦ ?_⟩
    have hfa : restrictCantor f α = restrictCantor f β :=
      hm α β (hαβ.mono (le_max_left m N))
    have hle : restrictCantor f α ≤ restrictCantor f α₀ := hα₀ α
    have hga : restrictCantor (g (restrictCantor f α)) α =
        restrictCantor (g (restrictCantor f α)) β :=
      hN (restrictCantor f α) hle α β (hαβ.mono (le_max_right m N))
    change g (f (cantorToBaire α)) (cantorToBaire α) =
      g (f (cantorToBaire β)) (cantorToBaire β)
    have hfa' : f (cantorToBaire α) = f (cantorToBaire β) := hfa
    calc g (f (cantorToBaire α)) (cantorToBaire α)
        = g (f (cantorToBaire α)) (cantorToBaire β) := hga
      _ = g (f (cantorToBaire β)) (cantorToBaire β) := by rw [hfa']
  | arrow σ τ _ ihτ =>
    intro f hf a ha
    exact ihτ (fun k ↦ g k a) (fun k ↦ hg k a ha) f hf

/-- Semantic primitive recursion preserves `UCPred`. -/
theorem ucPred_natRec (ρ : SimpleType) (a : (bTransType ρ).carrier) (ha : UCPred ρ a)
    (f : ((ℕ → ℕ) → ℕ) → (bTransType ρ).carrier → (bTransType ρ).carrier)
    (hf : UCPred (.arrow .base (.arrow ρ ρ)) f) (i : ℕ) :
    UCPred ρ (natRec a (fun k ↦ f (fun _ ↦ k)) i) := by
  induction i with
  | zero => exact ha
  | succ i ih => exact hf (fun _ ↦ i) (isUniformlyContinuous_const i) _ ih

/-- Environment-level lift of `UCPred`. -/
def UCEnv : {Γ : List SimpleType} → Env (Γ.map bTransType) → Prop
  | [], .nil => True
  | σ :: _, .cons x γ => UCPred σ x ∧ UCEnv γ

private theorem ucPred_xTransVar {Γ : List SimpleType} {σ : SimpleType} (v : Var Γ σ)
    (γ : Env (Γ.map bTransType)) (hγ : UCEnv γ) :
    UCPred σ ((xTransVar baireType v).eval γ) := by
  induction v with
  | here =>
    cases γ with
    | cons x γ => exact hγ.1
  | there v ih =>
    cases γ with
    | cons x γ => exact ih γ hγ.2

/-- Fundamental theorem of `UCPred`: for every System $\mathrm{T}$ term $t : \Gamma \vdash \rho$
and environment $\gamma$ satisfying `UCEnv γ`, $\mathrm{UC}_\rho(t^{\mathrm{b}}[\gamma])$. -/
theorem ucPred_bTransTerm {Γ : List SimpleType} {ρ : SimpleType} (t : Term Γ ρ)
    (γ : Env (Γ.map bTransType)) (hγ : UCEnv γ) :
    UCPred ρ ((bTransTerm t).eval γ) := by
  induction t with
  | var v => exact ucPred_xTransVar v γ hγ
  | lam t ih =>
    intro x hx
    exact ih (.cons x γ) ⟨hx, hγ⟩
  | app t u iht ihu =>
    exact iht γ hγ _ (ihu γ hγ)
  | zero => exact isUniformlyContinuous_const 0
  | succ =>
    intro f hf
    obtain ⟨m, hm⟩ := hf
    exact ⟨m, fun α β hαβ ↦ congrArg Nat.succ (hm α β hαβ)⟩
  | @primRec Γ' ρ =>
    have hev : (bTransTerm (.primRec ρ : Term Γ' _)).eval γ =
        fun a f ↦ bKe ρ (natRec a (fun k ↦ f (fun _ ↦ k))) :=
      eval_xTransTerm_primRec baireType ρ γ
    rw [hev]
    intro a ha f hf
    exact ucPred_bKe ρ (natRec a (fun k ↦ f (fun _ ↦ k)))
      (fun i ↦ ucPred_natRec ρ a ha f hf i)

/-- Closed-term specialization of `ucPred_bTransTerm`: for every closed System $\mathrm{T}$ term
$t : \rho$, $\mathrm{UC}_\rho(t^{\mathrm{b}})$. -/
theorem ucPred_bTransTerm_closed {ρ : SimpleType} (t : ClosedTerm ρ) :
    UCPred ρ (ClosedTerm.eval (bTransTerm t)) :=
  ucPred_bTransTerm t .nil trivial

/-- The generic sequence $\Omega$ satisfies $\mathrm{UC}_{\mathbb{N} \to \mathbb{N}}(\Omega)$. -/
theorem ucPred_genericSeq : UCPred (.arrow .base .base) genericSeq := by
  intro f hf
  obtain ⟨m, hm⟩ := hf
  obtain ⟨α₀, hα₀⟩ := exists_max_image_of_isUniformModulus m (restrictCantor f) hm
  refine ⟨max m (restrictCantor f α₀ + 1), fun α β hαβ ↦ ?_⟩
  have hfa : restrictCantor f α = restrictCantor f β :=
    hm α β (hαβ.mono (le_max_left m _))
  have hlt : restrictCantor f α < max m (restrictCantor f α₀ + 1) :=
    lt_of_le_of_lt (hα₀ α) (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right m _))
  have hbit : α (restrictCantor f α) = β (restrictCantor f α) := hαβ _ hlt
  change (α (restrictCantor f α)).1 = (β (restrictCantor f β)).1
  rw [← hfa, hbit]

/-- If $f : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$ is $\mathrm{T}$-definable, then its
restriction $f|_{\mathbb{2}^{\mathbb{N}}} : (\mathbb{N} \to \mathrm{Fin}\,2) \to \mathbb{N}$ to
Cantor space is uniformly continuous. -/
theorem isUniformlyContinuous_restrictCantor_of_isDefinable {f : (ℕ → ℕ) → ℕ}
    (hf : IsDefinable (σ := .arrow (.arrow .base .base) .base) f) :
    IsUniformlyContinuous (restrictCantor f) := by
  obtain ⟨t, rfl⟩ := hf
  have huc : IsUniformlyContinuous (restrictCantor (ClosedTerm.eval (bTransTerm t) genericSeq)) :=
    ucPred_bTransTerm_closed t genericSeq ucPred_genericSeq
  exact isUniformlyContinuous_congr (fun α ↦ bTransTerm_genericSeq_eq t (cantorToBaire α)) huc

/-- Positive witness on Cantor space: although `doubleLookup` lacks a uniform modulus on full
Baire space $\mathbb{N}^{\mathbb{N}}$, its Cantor restriction `restrictCantor doubleLookup` is
uniformly continuous. -/
theorem isUniformlyContinuous_restrictCantor_doubleLookup :
    IsUniformlyContinuous (restrictCantor doubleLookup) :=
  isUniformlyContinuous_restrictCantor_of_isDefinable isDefinable_doubleLookup

end UniformContinuityPredicate

/-! ### Generalized Bounded-Fan Uniform Continuity -/

section BoundedFanUniformContinuity

/-- Uniform continuity of $f : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$ on the bounded fan
$\{\alpha \mid \forall i,\, \alpha_i \le \gamma_i\}$ determined by a bounding sequence
$\gamma : \mathbb{N} \to \mathbb{N}$. -/
def IsUniformlyContinuousOnBounded (γ : ℕ → ℕ) (f : (ℕ → ℕ) → ℕ) : Prop :=
  ∃ m : ℕ, ∀ α β : ℕ → ℕ, (∀ i, α i ≤ γ i) → (∀ i, β i ≤ γ i) → PrefixEq m α β → f α = f β

lemma isUniformlyContinuousOnBounded_def (γ : ℕ → ℕ) (f : (ℕ → ℕ) → ℕ) :
    IsUniformlyContinuousOnBounded γ f =
      ∃ m : ℕ, ∀ α β : ℕ → ℕ,
        (∀ i, α i ≤ γ i) → (∀ i, β i ≤ γ i) → PrefixEq m α β → f α = f β := rfl

@[simp, grind =]
lemma isUniformlyContinuousOnBounded_iff {γ : ℕ → ℕ} {f : (ℕ → ℕ) → ℕ} :
    IsUniformlyContinuousOnBounded γ f ↔
      ∃ m : ℕ, ∀ α β : ℕ → ℕ,
        (∀ i, α i ≤ γ i) → (∀ i, β i ≤ γ i) → PrefixEq m α β → f α = f β := Iff.rfl

private def consNat (a : ℕ) (α : ℕ → ℕ) : ℕ → ℕ
  | 0 => a
  | i + 1 => α i

private lemma prefixEq_succ_consNat {m a : ℕ} {α β : ℕ → ℕ} (h : PrefixEq m α β) :
    PrefixEq (m + 1) (consNat a α) (consNat a β) := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i => exact h i (Nat.lt_of_succ_lt_succ hi)

private theorem exists_max_on_bounded (m : ℕ) (γ : ℕ → ℕ) (f : (ℕ → ℕ) → ℕ)
    (hm : ∀ α β : ℕ → ℕ, (∀ i, α i ≤ γ i) → (∀ i, β i ≤ γ i) → PrefixEq m α β → f α = f β) :
    ∃ α₀ : ℕ → ℕ, (∀ i, α₀ i ≤ γ i) ∧ ∀ β : ℕ → ℕ, (∀ i, β i ≤ γ i) → f β ≤ f α₀ := by
  induction m generalizing γ f with
  | zero =>
    refine ⟨fun _ ↦ 0, fun _ ↦ Nat.zero_le _, fun β hβ ↦ ?_⟩
    rw [hm β (fun _ ↦ 0) hβ (fun _ ↦ Nat.zero_le _) (prefixEq_zero β _)]
  | succ m ih =>
    let γ' : ℕ → ℕ := fun i ↦ γ (i + 1)
    have hstep : ∀ a ≤ γ 0,
        ∃ αₐ : ℕ → ℕ, (∀ i, αₐ i ≤ γ' i) ∧
          ∀ β : ℕ → ℕ, (∀ i, β i ≤ γ' i) → f (consNat a β) ≤ f (consNat a αₐ) := by
      intro a ha
      refine ih γ' (fun β ↦ f (consNat a β)) (fun α β hα hβ hpre ↦ ?_)
      refine hm (consNat a α) (consNat a β) ?_ ?_ (prefixEq_succ_consNat hpre)
      · intro i; cases i with | zero => exact ha | succ i => exact hα i
      · intro i; cases i with | zero => exact ha | succ i => exact hβ i
    suffices ∀ k ≤ γ 0,
        ∃ α₀ : ℕ → ℕ, (∀ i, α₀ i ≤ γ i) ∧
          ∀ β : ℕ → ℕ, β 0 ≤ k → (∀ i, β i ≤ γ i) → f β ≤ f α₀ by
      obtain ⟨α₀, hα₀, hmax⟩ := this (γ 0) le_rfl
      exact ⟨α₀, hα₀, fun β hβ ↦ hmax β (hβ 0) hβ⟩
    intro k hk
    induction k with
    | zero =>
      obtain ⟨α', hα', hmax'⟩ := hstep 0 (Nat.zero_le _)
      refine ⟨consNat 0 α', fun i ↦ ?_, fun β hβ0 hβ ↦ ?_⟩
      · cases i with | zero => exact Nat.zero_le _ | succ i => exact hα' i
      · have hdecomp : β = consNat 0 (fun i ↦ β (i + 1)) := by
          funext i
          cases i with
          | zero => exact Nat.le_zero.mp hβ0
          | succ i => rfl
        rw [hdecomp]
        exact hmax' (fun i ↦ β (i + 1)) (fun i ↦ hβ (i + 1))
    | succ k ihk =>
      obtain ⟨α₁, hα₁, hmax₁⟩ := ihk (Nat.le_of_succ_le hk)
      obtain ⟨α', hα', hmax'⟩ := hstep (k + 1) hk
      let α₂ := consNat (k + 1) α'
      have hα₂ : ∀ i, α₂ i ≤ γ i := fun i ↦ by
        cases i with
        | zero => exact hk
        | succ i => exact hα' i
      by_cases hcmp : f α₁ ≤ f α₂
      · refine ⟨α₂, hα₂, fun β hβ0 hβ ↦ ?_⟩
        rcases Nat.le_succ_iff.mp hβ0 with hle | heq
        · exact (hmax₁ β hle hβ).trans hcmp
        · have hdecomp : β = consNat (k + 1) (fun i ↦ β (i + 1)) := by
            funext i
            cases i with
            | zero => exact heq
            | succ i => rfl
          rw [hdecomp]
          exact hmax' (fun i ↦ β (i + 1)) (fun i ↦ hβ (i + 1))
      · refine ⟨α₁, hα₁, fun β hβ0 hβ ↦ ?_⟩
        rcases Nat.le_succ_iff.mp hβ0 with hle | heq
        · exact hmax₁ β hle hβ
        · have hdecomp : β = consNat (k + 1) (fun i ↦ β (i + 1)) := by
            funext i
            cases i with
            | zero => exact heq
            | succ i => rfl
          rw [hdecomp]
          exact (hmax' (fun i ↦ β (i + 1)) (fun i ↦ hβ (i + 1))).trans (Nat.le_of_not_ge hcmp)

private theorem exists_common_boundedModulus (γ : ℕ → ℕ) (g : ℕ → (ℕ → ℕ) → ℕ)
    (hg : ∀ i : ℕ, IsUniformlyContinuousOnBounded γ (g i)) (B : ℕ) :
    ∃ N : ℕ, ∀ i ≤ B, ∀ α β : ℕ → ℕ,
      (∀ j, α j ≤ γ j) → (∀ j, β j ≤ γ j) → PrefixEq N α β → g i α = g i β := by
  induction B with
  | zero =>
    obtain ⟨n, hn⟩ := hg 0
    exact ⟨n, fun i hi ↦ by obtain rfl := Nat.le_zero.mp hi; exact hn⟩
  | succ B ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨n, hn⟩ := hg (B + 1)
    refine ⟨max N n, fun i hi α β hα hβ hαβ ↦ ?_⟩
    rcases Nat.le_succ_iff.mp hi with hiB | rfl
    · exact hN i hiB α β hα hβ (hαβ.mono (le_max_left N n))
    · exact hn α β hα hβ (hαβ.mono (le_max_right N n))

private def BoundedUCPred (γ : ℕ → ℕ) : (ρ : SimpleType) → (bTransType ρ).carrier → Prop
  | .base => IsUniformlyContinuousOnBounded γ
  | .arrow σ τ => fun g ↦ ∀ x : (bTransType σ).carrier,
      BoundedUCPred γ σ x → BoundedUCPred γ τ (g x)

private theorem boundedUCPred_bKe (γ : ℕ → ℕ) (ρ : SimpleType) (g : ℕ → (bTransType ρ).carrier)
    (hg : ∀ i : ℕ, BoundedUCPred γ ρ (g i)) :
    BoundedUCPred γ (.arrow .base ρ) (bKe ρ g) := by
  induction ρ with
  | base =>
    intro f hf
    obtain ⟨m, hm⟩ := hf
    obtain ⟨α₀, _, hα₀⟩ := exists_max_on_bounded m γ f hm
    obtain ⟨N, hN⟩ := exists_common_boundedModulus γ g hg (f α₀)
    refine ⟨max m N, fun α β hα hβ hαβ ↦ ?_⟩
    have hfa : f α = f β := hm α β hα hβ (hαβ.mono (le_max_left m N))
    have hga : g (f α) α = g (f α) β :=
      hN (f α) (hα₀ α hα) α β hα hβ (hαβ.mono (le_max_right m N))
    change g (f α) α = g (f β) β
    rw [hga, hfa]
  | arrow σ τ _ ihτ =>
    intro f hf a ha
    exact ihτ (fun k ↦ g k a) (fun k ↦ hg k a ha) f hf

private def BoundedUCEnv (γ : ℕ → ℕ) : {Γ : List SimpleType} → Env (Γ.map bTransType) → Prop
  | [], .nil => True
  | σ :: _, .cons x env => BoundedUCPred γ σ x ∧ BoundedUCEnv γ env

private theorem boundedUCPred_xTransVar (γ : ℕ → ℕ) {Γ : List SimpleType} {σ : SimpleType}
    (v : Var Γ σ) (env : Env (Γ.map bTransType)) (henv : BoundedUCEnv γ env) :
    BoundedUCPred γ σ ((xTransVar baireType v).eval env) := by
  induction v with
  | here => cases env with | cons _ _ => exact henv.1
  | there v ih => cases env with | cons _ env => exact ih env henv.2

private theorem boundedUCPred_bTransTerm (γ : ℕ → ℕ) {Γ : List SimpleType} {ρ : SimpleType}
    (t : Term Γ ρ) (env : Env (Γ.map bTransType)) (henv : BoundedUCEnv γ env) :
    BoundedUCPred γ ρ ((bTransTerm t).eval env) := by
  induction t with
  | var v => exact boundedUCPred_xTransVar γ v env henv
  | lam t ih => intro x hx; exact ih (.cons x env) ⟨hx, henv⟩
  | app t u iht ihu => exact iht env henv _ (ihu env henv)
  | zero => exact ⟨0, fun _ _ _ _ _ ↦ rfl⟩
  | succ =>
    intro f hf
    obtain ⟨m, hm⟩ := hf
    exact ⟨m, fun α β hα hβ hαβ ↦ congrArg Nat.succ (hm α β hα hβ hαβ)⟩
  | @primRec Γ' ρ =>
    have hev : (bTransTerm (.primRec ρ : Term Γ' _)).eval env =
        fun a f ↦ bKe ρ (natRec a (fun k ↦ f (fun _ ↦ k))) :=
      eval_xTransTerm_primRec baireType ρ env
    rw [hev]
    intro a ha f hf
    refine boundedUCPred_bKe γ ρ (natRec a (fun k ↦ f (fun _ ↦ k))) (fun i ↦ ?_)
    induction i with
    | zero => exact ha
    | succ i ih => exact hf (fun _ ↦ i) ⟨0, fun _ _ _ _ _ ↦ rfl⟩ _ ih

private theorem boundedUCPred_genericSeq (γ : ℕ → ℕ) :
    BoundedUCPred γ (.arrow .base .base) genericSeq := by
  intro (f : (ℕ → ℕ) → ℕ) hf
  obtain ⟨m, hm⟩ := hf
  obtain ⟨α₀, _, hα₀⟩ := exists_max_on_bounded m γ f hm
  refine ⟨max m (f α₀ + 1), fun (α β : ℕ → ℕ) hα hβ hαβ ↦ ?_⟩
  have hfa : f α = f β := hm α β hα hβ (hαβ.mono (le_max_left m _))
  have hlt : f α < max m (f α₀ + 1) :=
    lt_of_le_of_lt (hα₀ α hα) (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right m _))
  have hval : α (f α) = β (f α) := hαβ (f α) hlt
  change α (f α) = β (f β)
  rw [← hfa, hval]

/-- For every $\mathrm{T}$-definable function $f : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$ and
every bounding sequence $\gamma : \mathbb{N} \to \mathbb{N}$, $f$ is uniformly continuous on the
bounded fan $\{\alpha : \mathbb{N} \to \mathbb{N} \mid \forall i,\, \alpha_i \le \gamma_i\}$. -/
theorem isUniformlyContinuousOn_bounded_of_isDefinable (γ : ℕ → ℕ) {f : (ℕ → ℕ) → ℕ}
    (hf : IsDefinable (σ := .arrow (.arrow .base .base) .base) f) :
    IsUniformlyContinuousOnBounded γ f := by
  obtain ⟨t, rfl⟩ := hf
  obtain ⟨m, hm⟩ :=
    boundedUCPred_bTransTerm γ t .nil trivial genericSeq (boundedUCPred_genericSeq γ)
  refine ⟨m, fun α β hα hβ hαβ ↦ ?_⟩
  rw [← bTransTerm_genericSeq_eq t α, ← bTransTerm_genericSeq_eq t β]
  exact hm α β hα hβ hαβ

end BoundedFanUniformContinuity

end Papers.arxiv_1904_09794
