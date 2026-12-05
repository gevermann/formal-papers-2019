module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Hetzl, Jannik Vierling, "Clause Set
   Cycles and Induction", arXiv:1910.03917, https://arxiv.org/abs/1910.03917, DOI:
   https://doi.org/10.23638/LMCS-16(4:11)2020 (LMCS 16(4:11), 2020). Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1910_03917.TriangularSyntax
public import Mathlib.Data.Set.Finite.Basic

/-!
# Comparability Chains, Simple Atoms, and Open Induction in $T_\triangleright^I$

This module formalizes the model-theoretic analysis of Section 3 of
*Clause Set Cycles and Induction* (`DOI: 10.23638/LMCS-16(4:11)2020`, `arXiv:1910.03917`):
- the successor order $\prec$, $\preceq$, comparability chains $\sim$, and standard vs. non-standard
  elements in models of $T_\triangleright^I$ (`Definition 3.7`, `Lemma 3.8`);
- the dichotomy that every simple atomic formula with parameters is either valid in $\mathcal{M}$
  or has at most two pairwise comparable solutions (`Proposition 3.9`);
- Shoenfield-style soundness of open induction: every model of $T_\triangleright^I$ satisfies
  $I\mathrm{Open}(L_\triangleright)$ (`Theorem 3.10`), and finite universal axiomatizability
  $T_\triangleright + I\mathrm{Open}(L_\triangleright) \vdash \varphi \iff T_\triangleright^I
  \vdash \varphi$ (`Theorem 3.11`).

## Main declarations

- `Papers.arxiv_1910_03917.triLt`, `triLe`, `triComparable`, `IsStandardElement`: comparability
  orders and standard elements (`Definition 3.7`).
- `Papers.arxiv_1910_03917.IsTTriIModel.nonstandard_pred`,
  `IsTTriIModel.succ_iterate_pred_iterate`, `IsTTriIModel.isStandardElement_add_iff`: Lemma 3.8.
- `Papers.arxiv_1910_03917.simple_atom_valid_or_at_most_two_comparable_solutions`:
  Proposition 3.9.
- `Papers.arxiv_1910_03917.extended_shoenfield_theorem`: Theorem 3.10.
- `Papers.arxiv_1910_03917.modified_shoenfield_theorem`: Theorem 3.11.

## Source correspondence

- Paper: `paper.tex` (`DOI: 10.23638/LMCS-16(4:11)2020`, `arXiv:1910.03917`, updated `2020-11-27`)
- Section 3 (`\label{sec:org54c1dd2}`, lines 463–613): Definition 3.7, Lemma 3.8,
  Proposition 3.9,
  Theorem 3.10, and Theorem 3.11.
-/

public section

open FirstOrder FirstOrder.MSLanguage

namespace Papers.arxiv_1910_03917

universe u

/-! ### 1. Comparability Orders, Standard Elements, and Lemma 3.8 -/

/-- Strict successor order `a ≺ b` (`∃ n ≥ 1, s^n(a) = b`, Definition 3.7). -/
def triLt (M : Unit → Type u) [LTri.MSStructure M] (a b : M ()) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ (triSuccVal M)^[n] a = b

/-- Reflexive successor order `a ≼ b` (`a ≺ b ∨ a = b`, Definition 3.7). -/
def triLe (M : Unit → Type u) [LTri.MSStructure M] (a b : M ()) : Prop :=
  triLt M a b ∨ a = b

/-- Comparability relation `a ~ b` (`a ≼ b ∨ b ≼ a`, Definition 3.7). -/
def triComparable (M : Unit → Type u) [LTri.MSStructure M] (a b : M ()) : Prop :=
  triLe M a b ∨ triLe M b a

/-- `a` is a standard element of `M` if it is comparable with `0` (`paper.tex` line 490). -/
def IsStandardElement (M : Unit → Type u) [LTri.MSStructure M] (a : M ()) : Prop :=
  triComparable M (triZeroVal M) a

lemma triLe_iff_exists (M : Unit → Type u) [LTri.MSStructure M] (a b : M ()) :
    triLe M a b ↔ ∃ n : ℕ, (triSuccVal M)^[n] a = b := by
  constructor
  · rintro (⟨n, _, hn⟩ | rfl)
    · exact ⟨n, hn⟩
    · exact ⟨0, rfl⟩
  · rintro ⟨_ | n, hn⟩
    · exact Or.inr hn
    · exact Or.inl ⟨n + 1, Nat.succ_pos n, hn⟩

section OrderAndChains

variable {M : Unit → Type u} [LTri.MSStructure M] (hM : IsTTriIModel M)

include hM

lemma IsTTriIModel.triSuccVal_inj {a b : M ()} (h : triSuccVal M a = triSuccVal M b) :
    a = b := by
  have hp := congrArg (triPredVal M) h
  rwa [hM.a3, hM.a3] at hp

lemma IsTTriIModel.triSuccVal_iterate_inj (n : ℕ) {a b : M ()}
    (h : (triSuccVal M)^[n] a = (triSuccVal M)^[n] b) : a = b := by
  induction n generalizing a b with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
    exact ih (hM.triSuccVal_inj h)

lemma IsTTriIModel.triAddVal_triNumeralVal (a : M ()) (k : ℕ) :
    triAddVal M a (triNumeralVal M k) = (triSuccVal M)^[k] a := by
  induction k with
  | zero => rw [triNumeralVal_zero, hM.a4]; rfl
  | succ k ih =>
    rw [triNumeralVal_succ, hM.a5, ih, Function.iterate_succ_apply']

lemma IsTTriIModel.triAddVal_succ_iterate_right (a b : M ()) (k : ℕ) :
    triAddVal M a ((triSuccVal M)^[k] b) = (triSuccVal M)^[k] (triAddVal M a b) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', hM.a5, ih]
    exact (Function.iterate_succ_apply' (triSuccVal M) k (triAddVal M a b)).symm

lemma IsTTriIModel.triAddVal_succ_iterate_left (a b : M ()) (k : ℕ) :
    triAddVal M ((triSuccVal M)^[k] a) b = (triSuccVal M)^[k] (triAddVal M a b) := by
  rw [hM.b2, hM.triAddVal_succ_iterate_right, hM.b2]

omit hM in
lemma IsTTriIModel.triSuccVal_iterate_add (a : M ()) (m n : ℕ) :
    (triSuccVal M)^[m + n] a = (triSuccVal M)^[m] ((triSuccVal M)^[n] a) :=
  Function.iterate_add_apply _ m n a

lemma IsTTriIModel.triSuccVal_iterate_ne_self (a : M ()) {k : ℕ} (hk : 1 ≤ k) :
    (triSuccVal M)^[k] a ≠ a := by
  intro heq
  have hadd : triAddVal M a (triNumeralVal M k) = triAddVal M a (triZeroVal M) := by
    rw [hM.triAddVal_triNumeralVal, hM.a4, heq]
  have hnum := hM.b4 _ _ _ hadd
  cases k with
  | zero => omega
  | succ k =>
    rw [triNumeralVal_succ] at hnum
    exact hM.a1 _ hnum

lemma IsTTriIModel.triNumeralVal_inj {j k : ℕ}
    (h : triNumeralVal M j = triNumeralVal M k) : j = k := by
  induction j generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [triNumeralVal_zero, triNumeralVal_succ] at h
      exact absurd h.symm (hM.a1 _)
  | succ j ih =>
    cases k with
    | zero =>
      rw [triNumeralVal_zero, triNumeralVal_succ] at h
      exact absurd h (hM.a1 _)
    | succ k =>
      rw [triNumeralVal_succ, triNumeralVal_succ] at h
      exact congrArg Nat.succ (ih (hM.triSuccVal_inj h))

omit hM in
lemma IsTTriIModel.triLe_refl (a : M ()) : triLe M a a := Or.inr rfl

omit hM in
lemma IsTTriIModel.triLe_trans {a b c : M ()} (hab : triLe M a b) (hbc : triLe M b c) :
    triLe M a c := by
  rw [triLe_iff_exists] at hab hbc ⊢
  obtain ⟨m, rfl⟩ := hab
  obtain ⟨n, rfl⟩ := hbc
  exact ⟨n + m, Function.iterate_add_apply (triSuccVal M) n m a⟩

lemma IsTTriIModel.triLe_antisymm {a b : M ()} (hab : triLe M a b) (hba : triLe M b a) :
    a = b := by
  rw [triLe_iff_exists] at hab hba
  obtain ⟨m, rfl⟩ := hab
  obtain ⟨n, h⟩ := hba
  rcases Nat.eq_zero_or_pos (n + m) with h0 | hpos
  · have hm : m = 0 := by omega
    subst hm; rfl
  · exfalso
    rw [← Function.iterate_add_apply] at h
    exact hM.triSuccVal_iterate_ne_self a hpos h

omit hM in
lemma IsTTriIModel.triComparable_refl (a : M ()) : triComparable M a a :=
  Or.inl (IsTTriIModel.triLe_refl (M := M) a)

omit hM in
lemma IsTTriIModel.triComparable_symm {a b : M ()} (h : triComparable M a b) :
    triComparable M b a :=
  h.symm

lemma IsTTriIModel.triComparable_trans {a b c : M ()}
    (hab : triComparable M a b) (hbc : triComparable M b c) : triComparable M a c := by
  rcases hab with hab | hba
  · rcases hbc with hbc | hcb
    · exact Or.inl (IsTTriIModel.triLe_trans hab hbc)
    · rw [triLe_iff_exists] at hab hcb
      obtain ⟨m, rfl⟩ := hab
      obtain ⟨n, hn⟩ := hcb
      rcases le_total m n with hmn | hnm
      · refine Or.inr ((triLe_iff_exists M c a).mpr ⟨n - m, ?_⟩)
        have hcomp : (triSuccVal M)^[m] ((triSuccVal M)^[n - m] c) = (triSuccVal M)^[m] a := by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hmn, hn]
        exact hM.triSuccVal_iterate_inj m hcomp
      · refine Or.inl ((triLe_iff_exists M a c).mpr ⟨m - n, ?_⟩)
        have hcomp : (triSuccVal M)^[n] ((triSuccVal M)^[m - n] a) = (triSuccVal M)^[n] c := by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hnm, hn]
        exact hM.triSuccVal_iterate_inj n hcomp
  · rcases hbc with hbc | hcb
    · rw [triLe_iff_exists] at hba hbc
      obtain ⟨m, rfl⟩ := hba
      obtain ⟨n, hn⟩ := hbc
      rcases le_total m n with hmn | hnm
      · refine Or.inl ((triLe_iff_exists M _ c).mpr ⟨n - m, ?_⟩)
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hmn, hn]
      · refine Or.inr ((triLe_iff_exists M c ((triSuccVal M)^[m] b)).mpr ⟨m - n, ?_⟩)
        rw [← hn, ← Function.iterate_add_apply, Nat.sub_add_cancel hnm]
    · exact Or.inr (IsTTriIModel.triLe_trans hcb hba)

lemma IsTTriIModel.isStandardElement_iff {a : M ()} :
    IsStandardElement M a ↔ ∃ n : ℕ, (triSuccVal M)^[n] (triZeroVal M) = a := by
  constructor
  · rintro (h | (⟨_ | n, hpos, hn⟩ | rfl))
    · exact (triLe_iff_exists M (triZeroVal M) a).mp h
    · omega
    · rw [Function.iterate_succ_apply'] at hn
      exact absurd hn (hM.a1 _)
    · exact ⟨0, rfl⟩
  · rintro ⟨n, hn⟩
    exact Or.inl ((triLe_iff_exists M (triZeroVal M) a).mpr ⟨n, hn⟩)

lemma IsTTriIModel.isStandardElement_zero : IsStandardElement M (triZeroVal M) :=
  hM.isStandardElement_iff.mpr ⟨0, rfl⟩

lemma IsTTriIModel.isStandardElement_numeral (n : ℕ) :
    IsStandardElement M (triNumeralVal M n) :=
  hM.isStandardElement_iff.mpr ⟨n, rfl⟩

/-- **Lemma 3.8(1)**: if `a` is non-standard, then `p(a)` is non-standard. -/
theorem IsTTriIModel.nonstandard_pred {a : M ()} (ha : ¬ IsStandardElement M a) :
    ¬ IsStandardElement M (triPredVal M a) := by
  intro hp
  have haNe : a ≠ triZeroVal M := fun h ↦ ha (h ▸ hM.isStandardElement_zero)
  obtain ⟨n, hn⟩ := hM.isStandardElement_iff.mp hp
  apply ha
  refine hM.isStandardElement_iff.mpr ⟨n + 1, ?_⟩
  rw [Function.iterate_succ_apply', hn, ← hM.b1 a haNe]

/-- **Lemma 3.8(2)**: if `a` is non-standard, then `s^m(p^m(a)) = a`. -/
theorem IsTTriIModel.succ_iterate_pred_iterate {a : M ()} (ha : ¬ IsStandardElement M a)
    (m : ℕ) : (triSuccVal M)^[m] ((triPredVal M)^[m] a) = a := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hpm : ¬ IsStandardElement M ((triPredVal M)^[m] a) := by
      clear * - hM ha
      induction m with
      | zero => exact ha
      | succ m ihm =>
        rw [Function.iterate_succ_apply']
        exact hM.nonstandard_pred ihm
    have hpmNe : (triPredVal M)^[m] a ≠ triZeroVal M :=
      fun h ↦ hpm (h ▸ hM.isStandardElement_zero)
    rw [Function.iterate_succ_apply (triSuccVal M) m,
      Function.iterate_succ_apply' (triPredVal M) m a, ← hM.b1 _ hpmNe]
    exact ih

/-- **Lemma 3.8(3)**: `a + b` is standard iff `a` and `b` are standard. -/
theorem IsTTriIModel.isStandardElement_add_iff {a b : M ()} :
    IsStandardElement M (triAddVal M a b) ↔ IsStandardElement M a ∧ IsStandardElement M b := by
  constructor
  · intro hab
    obtain ⟨m, hm⟩ := hM.isStandardElement_iff.mp hab
    have hLeft : ∀ x y : M (), IsStandardElement M (triAddVal M x y) →
        IsStandardElement M x := by
      intro x y hxy
      obtain ⟨k, hk⟩ := hM.isStandardElement_iff.mp hxy
      by_contra hx
      have hdecomp : (triSuccVal M)^[k] (triZeroVal M) =
          (triSuccVal M)^[k] (triAddVal M y (triSuccVal M ((triPredVal M)^[k + 1] x))) := by
        have hxp := hM.succ_iterate_pred_iterate hx (k + 1)
        calc
          (triSuccVal M)^[k] (triZeroVal M)
            = triAddVal M x y := hk
          _ = triAddVal M y x := hM.b2 x y
          _ = triAddVal M y ((triSuccVal M)^[k + 1] ((triPredVal M)^[k + 1] x)) := by rw [hxp]
          _ = (triSuccVal M)^[k] (triAddVal M y (triSuccVal M ((triPredVal M)^[k + 1] x))) := by
              rw [Function.iterate_succ_apply, hM.triAddVal_succ_iterate_right]
      have heq := hM.triSuccVal_iterate_inj k hdecomp
      rw [hM.a5] at heq
      exact hM.a1 _ heq.symm
    exact ⟨hLeft a b hab, hLeft b a (by rwa [hM.b2])⟩
  · rintro ⟨ha, hb⟩
    obtain ⟨j, rfl⟩ := hM.isStandardElement_iff.mp ha
    obtain ⟨k, rfl⟩ := hM.isStandardElement_iff.mp hb
    exact hM.isStandardElement_iff.mpr ⟨j + k, (hM.triNumeralVal_add j k).symm⟩

end OrderAndChains

private def unitBVarToFin : ∀ {Γ : List Unit}, BVar Γ () → Fin Γ.length
  | _ :: _, .zero => 0
  | _ :: _, .succ v => (unitBVarToFin v).succ

private def unitFinToBVar : ∀ (Γ : List Unit), Fin Γ.length → BVar Γ ()
  | () :: _, ⟨0, _⟩ => .zero
  | () :: Γ, ⟨i + 1, hi⟩ => .succ (unitFinToBVar Γ ⟨i, Nat.lt_of_succ_lt_succ hi⟩)

private lemma unitFinToBVar_toFin :
    ∀ {Γ : List Unit} (v : BVar Γ ()), unitFinToBVar Γ (unitBVarToFin v) = v
  | () :: _, .zero => rfl
  | () :: Γ, .succ v => by
    change BVar.succ (unitFinToBVar Γ (unitBVarToFin v)) = BVar.succ v
    rw [unitFinToBVar_toFin v]

/-! ### 2. Simple Atomic Dichotomy (`Proposition 3.9`) -/

section SimpleAtoms

variable {M : Unit → Type u} [LTri.MSStructure M] (hM : IsTTriIModel M)

include hM

private lemma IsTTriIModel.triAddVal_cancel_right {a b c : M ()}
    (h : triAddVal M a c = triAddVal M b c) : a = b :=
  hM.b4 c a b (by rwa [hM.b2 c a, hM.b2 c b])

private lemma IsTTriIModel.triMulVal_numeral (q k : ℕ) :
    triMulVal M q (triNumeralVal M k) = triNumeralVal M (q * k) := by
  induction q with
  | zero => simp [triMulVal_zero, triNumeralVal_zero]
  | succ q ih =>
    rw [triMulVal_succ_fst, ih, hM.triNumeralVal_add, Nat.succ_mul, Nat.add_comm k]

private lemma IsTTriIModel.triMulVal_succ_iterate (m p : ℕ) (e : M ()) :
    triMulVal M m ((triSuccVal M)^[p] e) =
      triAddVal M (triNumeralVal M (m * p)) (triMulVal M m e) := by
  induction p with
  | zero =>
    simp only [Function.iterate_zero_apply, Nat.mul_zero, triNumeralVal_zero]
    rw [hM.b2, hM.a4]
  | succ p ih =>
    rw [Function.iterate_succ_apply', hM.triMulVal_succ, ih, ← hM.b3,
      hM.triNumeralVal_add, Nat.mul_succ, Nat.add_comm m]

private lemma IsTTriIModel.triRelVal_succ_iterate {a b : M ()} (h : triRelVal M a b) (q : ℕ) :
    triRelVal M ((triSuccVal M)^[q] a)
      (triAddVal M (triNumeralVal M (triNum q)) (triAddVal M (triMulVal M q a) b)) := by
  induction q with
  | zero =>
    simp only [Function.iterate_zero_apply, triNum_zero, triNumeralVal_zero, triMulVal_zero]
    rwa [hM.b2 (triZeroVal M), hM.a4, hM.b2 (triZeroVal M), hM.a4]
  | succ q ih =>
    have hstep := hM.a7 _ _ ih
    rw [Function.iterate_succ_apply' (triSuccVal M) q a]
    have hnumSucc : triSuccVal M ((triSuccVal M)^[q] a) =
        triAddVal M (triNumeralVal M (q + 1)) a := by
      rw [← Function.iterate_succ_apply' (triSuccVal M) q a, ← hM.triAddVal_triNumeralVal, hM.b2]
    have heq : triAddVal M (triSuccVal M ((triSuccVal M)^[q] a))
          (triAddVal M (triNumeralVal M (triNum q)) (triAddVal M (triMulVal M q a) b)) =
        triAddVal M (triNumeralVal M (triNum (q + 1)))
          (triAddVal M (triMulVal M (q + 1) a) b) := by
      rw [hnumSucc, triNum_succ, triMulVal_succ_fst]
      calc
        triAddVal M (triAddVal M (triNumeralVal M (q + 1)) a)
            (triAddVal M (triNumeralVal M (triNum q)) (triAddVal M (triMulVal M q a) b))
          = triAddVal M (triNumeralVal M (q + 1))
              (triAddVal M a (triAddVal M (triNumeralVal M (triNum q))
                (triAddVal M (triMulVal M q a) b))) := hM.b3 _ _ _
        _ = triAddVal M (triNumeralVal M (q + 1))
              (triAddVal M (triNumeralVal M (triNum q))
                (triAddVal M a (triAddVal M (triMulVal M q a) b))) := by
            rw [← hM.b3 a, hM.b2 a (triNumeralVal M (triNum q)), hM.b3]
        _ = triAddVal M (triAddVal M (triNumeralVal M (q + 1)) (triNumeralVal M (triNum q)))
              (triAddVal M (triAddVal M a (triMulVal M q a)) b) := by
            rw [← hM.b3, hM.b3 a (triMulVal M q a) b]
        _ = triAddVal M (triNumeralVal M (q + 1 + triNum q))
              (triAddVal M (triAddVal M a (triMulVal M q a)) b) := by
            rw [hM.triNumeralVal_add]
    rwa [heq] at hstep

private lemma simpleTerm_unary_decomp {Γ : List Unit}
    (t : LTri.MSTerm (fun r ↦ Empty ⊕ BVar (() :: Γ) r) ()) (ht : IsSimpleTerm t = true)
    (zs : ∀ ⦃s⦄, BVar Γ s → M s) :
    ∃ (m : ℕ) (c : M ()), ∀ x : M (),
      t.realize (fun _ ↦ Sum.elim Empty.elim (fun v ↦ BVar.cons x zs v)) =
        triAddVal M (triMulVal M m x) c := by
  let emb : BVar (() :: Γ) () → Fin (Γ.length + 1)
    | .zero => 0
    | .succ v => (unitBVarToFin v).succ
  let tFin : LTri.MSTerm (fun _ ↦ Fin (Γ.length + 1)) () :=
    t.relabel (fun _ v ↦ v.elim (fun e ↦ Empty.elim e) emb)
  have htFin : IsSimpleTerm tFin = true := by
    suffices h : ∀ (s : Unit) (u : LTri.MSTerm (fun r ↦ Empty ⊕ BVar (() :: Γ) r) s),
        match s with
        | () => IsSimpleTerm u = true →
          IsSimpleTerm (u.relabel (fun _ v ↦ v.elim (fun e ↦ Empty.elim e) emb)) = true from
      h () t ht
    intro s u
    induction u with
    | @var s x => cases s; intro _; exact isSimpleTerm_var _
    | @func n σ s f us ih =>
      cases s
      have hσ : σ = fun _ ↦ () := funext fun _ ↦ rfl
      subst hσ
      cases f with
      | zero => intro _; rfl
      | succ => intro hu; exact ih 0 hu
      | pred => intro hu; exact Bool.noConfusion hu
      | add =>
        intro hu
        change (IsSimpleTerm (us 0) && IsSimpleTerm (us 1)) = true at hu
        rw [Bool.and_eq_true] at hu
        change (IsSimpleTerm ((us 0).relabel _) && IsSimpleTerm ((us 1).relabel _)) = true
        rw [Bool.and_eq_true]
        exact ⟨ih 0 hu.1, ih 1 hu.2⟩
  obtain ⟨coeffs, k, hnf⟩ := simpleTerm_normal_form tFin htFin
  let ys : Fin Γ.length → M () := fun i ↦ zs (unitFinToBVar Γ i)
  refine ⟨coeffs 0, triLinCombVal M (fun i ↦ coeffs i.succ) k ys, fun x ↦ ?_⟩
  have hreal : t.realize (fun _ ↦ Sum.elim Empty.elim (fun v ↦ BVar.cons x zs v)) =
      tFin.realize (fun _ ↦ Fin.cons (α := fun _ ↦ M ()) x ys) := by
    dsimp only [tFin]
    rw [MSTerm.realize_relabel]
    congr 1; funext r v
    cases r
    rcases v with e | v
    · exact e.elim
    · cases v with
      | zero => rfl
      | succ v =>
        change BVar.cons x zs v.succ = Fin.cons (α := fun _ ↦ M ()) x ys (unitBVarToFin v).succ
        simp only [BVar.cons_succ, Fin.cons_succ, ys, unitFinToBVar_toFin]
  rw [hreal, hnf M hM (Fin.cons (α := fun _ ↦ M ()) x ys), triLinCombVal_succ]
  rfl

private lemma equal_simple_dichotomy {m₁ m₂ : ℕ} {c₁ c₂ : M ()} :
    (∀ x : M (), triAddVal M (triMulVal M m₁ x) c₁ = triAddVal M (triMulVal M m₂ x) c₂) ∨
      ¬ ∃ e : M (), ∃ p : ℕ, 1 ≤ p ∧
        triAddVal M (triMulVal M m₁ e) c₁ = triAddVal M (triMulVal M m₂ e) c₂ ∧
        triAddVal M (triMulVal M m₁ ((triSuccVal M)^[p] e)) c₁ =
          triAddVal M (triMulVal M m₂ ((triSuccVal M)^[p] e)) c₂ := by
  by_cases hvalid : ∀ x : M (),
      triAddVal M (triMulVal M m₁ x) c₁ = triAddVal M (triMulVal M m₂ x) c₂
  · exact Or.inl hvalid
  · refine Or.inr ?_
    rintro ⟨e, p, hp, he, hpe⟩
    rw [hM.triMulVal_succ_iterate, hM.triMulVal_succ_iterate, hM.b3, hM.b3, he] at hpe
    have hnum := hM.triAddVal_cancel_right hpe
    have hmul : m₁ * p = m₂ * p := hM.triNumeralVal_inj hnum
    have hm : m₁ = m₂ := Nat.eq_of_mul_eq_mul_right hp hmul
    subst hm
    have hc : c₁ = c₂ := hM.b4 _ _ _ he
    subst hc
    exact hvalid fun _ ↦ rfl

private lemma triRel_simple_dichotomy {m₁ m₂ : ℕ} {c₁ c₂ : M ()} :
    (∀ x : M (), triRelVal M (triAddVal M (triMulVal M m₁ x) c₁)
        (triAddVal M (triMulVal M m₂ x) c₂)) ∨
      ¬ ∃ e : M (), ∃ p₁ p₂ : ℕ, 1 ≤ p₁ ∧ p₁ < p₂ ∧
        triRelVal M (triAddVal M (triMulVal M m₁ e) c₁)
          (triAddVal M (triMulVal M m₂ e) c₂) ∧
        triRelVal M (triAddVal M (triMulVal M m₁ ((triSuccVal M)^[p₁] e)) c₁)
          (triAddVal M (triMulVal M m₂ ((triSuccVal M)^[p₁] e)) c₂) ∧
        triRelVal M (triAddVal M (triMulVal M m₁ ((triSuccVal M)^[p₂] e)) c₁)
          (triAddVal M (triMulVal M m₂ ((triSuccVal M)^[p₂] e)) c₂) := by
  by_cases hvalid : ∀ x : M (), triRelVal M (triAddVal M (triMulVal M m₁ x) c₁)
      (triAddVal M (triMulVal M m₂ x) c₂)
  · exact Or.inl hvalid
  · refine Or.inr ?_
    rintro ⟨e, p₁, p₂, hp₁, hp₁₂, he, hp1, hp2⟩
    rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁
    · simp only [triMulVal_zero, hM.b2 (triZeroVal M), hM.a4] at he hp1
      rw [hM.triMulVal_succ_iterate, hM.b3] at hp1
      have he' : triAddVal M (triNumeralVal M 0) (triAddVal M (triMulVal M m₂ e) c₂) =
          triAddVal M (triNumeralVal M (m₂ * p₁)) (triAddVal M (triMulVal M m₂ e) c₂) := by
        rw [triNumeralVal_zero, hM.b2 (triZeroVal M), hM.a4]
        exact hM.a9 _ _ _ he hp1
      have hnum := hM.triAddVal_cancel_right he'
      have hmul : 0 = m₂ * p₁ := hM.triNumeralVal_inj hnum
      have hm₂ : m₂ = 0 := by nlinarith
      subst hm₂
      apply hvalid
      intro x
      simpa only [triMulVal_zero, hM.b2 (triZeroVal M), hM.a4] using he
    · have hrelEq : ∀ (p : ℕ), 1 ≤ p →
          triRelVal M (triAddVal M (triMulVal M m₁ ((triSuccVal M)^[p] e)) c₁)
            (triAddVal M (triMulVal M m₂ ((triSuccVal M)^[p] e)) c₂) →
          triAddVal M (triNumeralVal M (triNum (p * m₁)))
            (triMulVal M (p * m₁) (triAddVal M (triMulVal M m₁ e) c₁)) =
            triNumeralVal M (m₂ * p) := by
        intro p hp hsolp
        have h1 : triAddVal M (triMulVal M m₁ ((triSuccVal M)^[p] e)) c₁ =
            (triSuccVal M)^[p * m₁] (triAddVal M (triMulVal M m₁ e) c₁) := by
          rw [hM.triMulVal_succ_iterate, hM.b3, hM.b2 (triNumeralVal M (m₁ * p)),
            hM.triAddVal_triNumeralVal, Nat.mul_comm m₁ p]
        have h2 : triAddVal M (triMulVal M m₂ ((triSuccVal M)^[p] e)) c₂ =
            triAddVal M (triNumeralVal M (m₂ * p)) (triAddVal M (triMulVal M m₂ e) c₂) := by
          rw [hM.triMulVal_succ_iterate, hM.b3]
        have hstep := hM.triRelVal_succ_iterate he (p * m₁)
        rw [← h1] at hstep
        have heq := hM.a9 _ _ _ hstep hsolp
        rw [h2, ← hM.b3] at heq
        exact hM.triAddVal_cancel_right heq
      have hEq1 := hrelEq p₁ hp₁ hp1
      have hEq2 := hrelEq p₂ (by omega) hp2
      have hProdStd : IsStandardElement M
          (triMulVal M (p₁ * m₁) (triAddVal M (triMulVal M m₁ e) c₁)) := by
        have hStdSum : IsStandardElement M
            (triAddVal M (triNumeralVal M (triNum (p₁ * m₁)))
              (triMulVal M (p₁ * m₁) (triAddVal M (triMulVal M m₁ e) c₁))) := by
          rw [hEq1]; exact hM.isStandardElement_numeral _
        exact ((hM.isStandardElement_add_iff).mp hStdSum).2
      have hbaseStd : IsStandardElement M (triAddVal M (triMulVal M m₁ e) c₁) := by
        have hpmPos : 1 ≤ p₁ * m₁ := Nat.mul_pos hp₁ hm₁
        obtain ⟨r, hr⟩ : ∃ r, p₁ * m₁ = r + 1 := ⟨p₁ * m₁ - 1, by omega⟩
        rw [hr, triMulVal_succ_fst] at hProdStd
        exact ((hM.isStandardElement_add_iff).mp hProdStd).1
      obtain ⟨k, hk⟩ := hM.isStandardElement_iff.mp hbaseStd
      have hk' : triAddVal M (triMulVal M m₁ e) c₁ = triNumeralVal M k := hk.symm
      rw [hk', hM.triMulVal_numeral, hM.triNumeralVal_add] at hEq1 hEq2
      have hn1 : triNum (p₁ * m₁) + p₁ * m₁ * k = m₂ * p₁ := hM.triNumeralVal_inj hEq1
      have hn2 : triNum (p₂ * m₁) + p₂ * m₁ * k = m₂ * p₂ := hM.triNumeralVal_inj hEq2
      have h2t1 := two_mul_triNum (p₁ * m₁)
      have h2t2 := two_mul_triNum (p₂ * m₁)
      have hm1eq : p₁ * m₁ * (p₁ * m₁ + 1) + 2 * (p₁ * m₁ * k) = 2 * (m₂ * p₁) := by omega
      have hm2eq : p₂ * m₁ * (p₂ * m₁ + 1) + 2 * (p₂ * m₁ * k) = 2 * (m₂ * p₂) := by omega
      have hdiff : p₂ * (p₁ * m₁ * (p₁ * m₁ + 1) + 2 * (p₁ * m₁ * k)) =
          p₁ * (p₂ * m₁ * (p₂ * m₁ + 1) + 2 * (p₂ * m₁ * k)) := by
        calc
          p₂ * (p₁ * m₁ * (p₁ * m₁ + 1) + 2 * (p₁ * m₁ * k))
            = p₂ * (2 * (m₂ * p₁)) := by rw [hm1eq]
          _ = p₁ * (2 * (m₂ * p₂)) := by ring
          _ = p₁ * (p₂ * m₁ * (p₂ * m₁ + 1) + 2 * (p₂ * m₁ * k)) := by rw [hm2eq]
      have h1lt : p₁ * m₁ < p₂ * m₁ := Nat.mul_lt_mul_of_pos_right hp₁₂ hm₁
      have hmul_pos : 0 < p₁ * p₂ * m₁ := Nat.mul_pos (Nat.mul_pos hp₁ (by omega)) hm₁
      have hstrict : (p₁ * p₂ * m₁) * (p₁ * m₁ + 1) < (p₁ * p₂ * m₁) * (p₂ * m₁ + 1) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hmul_pos
      have hlhs : p₂ * (p₁ * m₁ * (p₁ * m₁ + 1) + 2 * (p₁ * m₁ * k)) =
          (p₁ * p₂ * m₁) * (p₁ * m₁ + 1) + 2 * p₁ * p₂ * m₁ * k := by ring
      have hrhs : p₁ * (p₂ * m₁ * (p₂ * m₁ + 1) + 2 * (p₂ * m₁ * k)) =
          (p₁ * p₂ * m₁) * (p₂ * m₁ + 1) + 2 * p₁ * p₂ * m₁ * k := by ring
      rw [hlhs, hrhs] at hdiff
      omega

private lemma simple_atom_two_point_bound {Γ : List Unit}
    (φ : LTri.MSBoundedFormula (fun _ ↦ Empty) (() :: Γ))
    (hAt : φ.IsAtomic) (hSimp : IsSimpleFormula φ = true)
    (zs : ∀ ⦃s⦄, BVar Γ s → M s) :
    (∀ x : M (), φ.Realize (fun _ ↦ Empty.elim) (BVar.cons x zs)) ∨
      ¬ ∃ e : M (), ∃ p₁ p₂ : ℕ, 1 ≤ p₁ ∧ p₁ < p₂ ∧
        φ.Realize (fun _ ↦ Empty.elim) (BVar.cons e zs) ∧
        φ.Realize (fun _ ↦ Empty.elim) (BVar.cons ((triSuccVal M)^[p₁] e) zs) ∧
        φ.Realize (fun _ ↦ Empty.elim) (BVar.cons ((triSuccVal M)^[p₂] e) zs) := by
  rw [MSBoundedFormula.isAtomic_iff] at hAt
  rcases hAt with ⟨s, t₁, t₂, rfl⟩ | ⟨n, σ, R, ts, rfl⟩
  · cases s
    rw [isSimpleFormula_equal, Bool.and_eq_true] at hSimp
    obtain ⟨m₁, c₁, ht₁⟩ := simpleTerm_unary_decomp hM t₁ hSimp.1 zs
    obtain ⟨m₂, c₂, ht₂⟩ := simpleTerm_unary_decomp hM t₂ hSimp.2 zs
    have hreal : ∀ x : M (),
        (MSBoundedFormula.equal t₁ t₂ : LTri.MSBoundedFormula (fun _ ↦ Empty) (() :: Γ)).Realize
          (fun _ ↦ Empty.elim) (BVar.cons x zs) ↔
        triAddVal M (triMulVal M m₁ x) c₁ = triAddVal M (triMulVal M m₂ x) c₂ := by
      intro x
      rw [MSBoundedFormula.realize_equal]
      have hx1 := ht₁ x
      have hx2 := ht₂ x
      change t₁.realize (fun _ ↦ Sum.elim Empty.elim (fun v ↦ BVar.cons x zs v)) =
          t₂.realize (fun _ ↦ Sum.elim Empty.elim (fun v ↦ BVar.cons x zs v)) ↔ _
      rw [hx1, hx2]
    rcases equal_simple_dichotomy hM (m₁ := m₁) (m₂ := m₂) (c₁ := c₁) (c₂ := c₂) with h | h
    · exact Or.inl fun x ↦ (hreal x).mpr (h x)
    · refine Or.inr ?_
      rintro ⟨e, p₁, p₂, hp₁, hp₁₂, he, hp1, _⟩
      exact h ⟨e, p₁, hp₁, (hreal e).mp he, (hreal _).mp hp1⟩
  · cases R with
    | tri =>
      have hσ : σ = fun _ ↦ () := funext fun _ ↦ rfl
      subst hσ
      rw [isSimpleFormula_rel, Bool.and_eq_true] at hSimp
      obtain ⟨m₁, c₁, ht₁⟩ := simpleTerm_unary_decomp hM (ts 0) hSimp.1 zs
      obtain ⟨m₂, c₂, ht₂⟩ := simpleTerm_unary_decomp hM (ts 1) hSimp.2 zs
      have hreal : ∀ x : M (),
          (MSBoundedFormula.rel (L := LTri) TriRel.tri ts :
            LTri.MSBoundedFormula (fun _ ↦ Empty) (() :: Γ)).Realize
            (fun _ ↦ Empty.elim) (BVar.cons x zs) ↔
          triRelVal M (triAddVal M (triMulVal M m₁ x) c₁)
            (triAddVal M (triMulVal M m₂ x) c₂) := by
        intro x
        rw [MSBoundedFormula.realize_rel, triRelVal_def]
        have hfn : (fun i : Fin 2 ↦ (ts i).realize (fun _ ↦ Sum.elim Empty.elim
            (fun v ↦ BVar.cons x zs v))) =
            (fun i : Fin 2 ↦ match i with
              | ⟨0, _⟩ => triAddVal M (triMulVal M m₁ x) c₁
              | ⟨1, _⟩ => triAddVal M (triMulVal M m₂ x) c₂) := by
          funext i; fin_cases i
          · exact ht₁ x
          · exact ht₂ x
        exact iff_of_eq (congrArg (· ∈ MSStructure.relMap (L := LTri) TriRel.tri) hfn)
      rcases triRel_simple_dichotomy hM (m₁ := m₁) (m₂ := m₂) (c₁ := c₁) (c₂ := c₂) with h | h
      · exact Or.inl fun x ↦ (hreal x).mpr (h x)
      · refine Or.inr ?_
        rintro ⟨e, p₁, p₂, hp₁, hp₁₂, he, hp1, hp2⟩
        exact h ⟨e, p₁, p₂, hp₁, hp₁₂, (hreal e).mp he, (hreal _).mp hp1, (hreal _).mp hp2⟩

omit hM in
private lemma pair_comparable_three_order {a₁ a₂ a₃ : M ()}
    (h12 : triComparable M a₁ a₂) (h13 : triComparable M a₁ a₃) (h23 : triComparable M a₂ a₃)
    (hne12 : a₁ ≠ a₂) (hne13 : a₁ ≠ a₃) (hne23 : a₂ ≠ a₃) :
    ∃ (e : M ()) (p₁ p₂ : ℕ), 1 ≤ p₁ ∧ p₁ < p₂ ∧
      ((e = a₁ ∧ (triSuccVal M)^[p₁] e = a₂ ∧ (triSuccVal M)^[p₂] e = a₃) ∨
       (e = a₁ ∧ (triSuccVal M)^[p₁] e = a₃ ∧ (triSuccVal M)^[p₂] e = a₂) ∨
       (e = a₂ ∧ (triSuccVal M)^[p₁] e = a₁ ∧ (triSuccVal M)^[p₂] e = a₃) ∨
       (e = a₂ ∧ (triSuccVal M)^[p₁] e = a₃ ∧ (triSuccVal M)^[p₂] e = a₁) ∨
       (e = a₃ ∧ (triSuccVal M)^[p₁] e = a₁ ∧ (triSuccVal M)^[p₂] e = a₂) ∨
       (e = a₃ ∧ (triSuccVal M)^[p₁] e = a₂ ∧ (triSuccVal M)^[p₂] e = a₁)) := by
  have hchain : ∀ x y z : M (), triLe M x y → triLe M y z → x ≠ y → y ≠ z →
      ∃ p₁ p₂ : ℕ, 1 ≤ p₁ ∧ p₁ < p₂ ∧ (triSuccVal M)^[p₁] x = y ∧
        (triSuccVal M)^[p₂] x = z := by
    intro x y z hxy hyz hnxy hnyz
    rcases hxy with ⟨p₁, hp₁, rfl⟩ | rfl
    · rcases hyz with ⟨q, hq, rfl⟩ | rfl
      · exact ⟨p₁, q + p₁, hp₁, by omega, rfl,
          Function.iterate_add_apply (triSuccVal M) q p₁ x⟩
      · exact absurd rfl hnyz
    · exact absurd rfl hnxy
  rcases h12 with hle12 | hle21
  · rcases h23 with hle23 | hle32
    · obtain ⟨p₁, p₂, hp₁, hp₁₂, h1, h2⟩ := hchain a₁ a₂ a₃ hle12 hle23 hne12 hne23
      exact ⟨a₁, p₁, p₂, hp₁, hp₁₂, Or.inl ⟨rfl, h1, h2⟩⟩
    · rcases h13 with hle13 | hle31
      · obtain ⟨p₁, p₂, hp₁, hp₁₂, h1, h2⟩ := hchain a₁ a₃ a₂ hle13 hle32 hne13 hne23.symm
        exact ⟨a₁, p₁, p₂, hp₁, hp₁₂, Or.inr (Or.inl ⟨rfl, h1, h2⟩)⟩
      · obtain ⟨p₁, p₂, hp₁, hp₁₂, h1, h2⟩ := hchain a₃ a₁ a₂ hle31 hle12 hne13.symm hne12
        exact ⟨a₃, p₁, p₂, hp₁, hp₁₂, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h1, h2⟩))))⟩
  · rcases h13 with hle13 | hle31
    · obtain ⟨p₁, p₂, hp₁, hp₁₂, h1, h2⟩ := hchain a₂ a₁ a₃ hle21 hle13 hne12.symm hne13
      exact ⟨a₂, p₁, p₂, hp₁, hp₁₂, Or.inr (Or.inr (Or.inl ⟨rfl, h1, h2⟩))⟩
    · rcases h23 with hle23 | hle32
      · obtain ⟨p₁, p₂, hp₁, hp₁₂, h1, h2⟩ := hchain a₂ a₃ a₁ hle23 hle31 hne23 hne13.symm
        exact ⟨a₂, p₁, p₂, hp₁, hp₁₂, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h1, h2⟩)))⟩
      · obtain ⟨p₁, p₂, hp₁, hp₁₂, h1, h2⟩ := hchain a₃ a₂ a₁ hle32 hle21 hne23.symm hne12.symm
        exact ⟨a₃, p₁, p₂, hp₁, hp₁₂, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h1, h2⟩))))⟩

/-- **Proposition 3.9**:
for any simple atomic formula `φ(x, y₁, …, y_k)` and parameter tuple `zs` in a `T_▷^I`-model `M`,
either `φ(x, zs)` is valid for all `x ∈ M`, or every pairwise comparable set of solutions has at
most two elements (in particular, is finite). -/
theorem simple_atom_valid_or_at_most_two_comparable_solutions {Γ : List Unit}
    (φ : LTri.MSBoundedFormula (fun _ ↦ Empty) (() :: Γ))
    (hAt : φ.IsAtomic) (hSimp : IsSimpleFormula φ = true)
    (zs : ∀ ⦃s⦄, BVar Γ s → M s) :
    (∀ x : M (), φ.Realize (fun _ ↦ Empty.elim) (BVar.cons x zs)) ∨
      ∀ S : Set (M ()),
        (∀ a ∈ S, ∀ b ∈ S, triComparable M a b) →
        (∀ a ∈ S, φ.Realize (fun _ ↦ Empty.elim) (BVar.cons a zs)) →
        S.Finite ∧ ∃ a₁ a₂ : M (), S ⊆ {a₁, a₂} := by
  rcases simple_atom_two_point_bound hM φ hAt hSimp zs with hvalid | hno3
  · exact Or.inl hvalid
  · refine Or.inr fun S hcomp hsol ↦ ?_
    have hsub : ∃ a₁ a₂ : M (), S ⊆ {a₁, a₂} := by
      by_cases hE : S = ∅
      · refine ⟨triZeroVal M, triZeroVal M, ?_⟩
        rw [hE]; exact Set.empty_subset _
      · obtain ⟨a₁, ha₁⟩ := Set.nonempty_iff_ne_empty.mpr hE
        by_cases hRest : ∃ a₂ ∈ S, a₂ ≠ a₁
        · obtain ⟨a₂, ha₂, hne21⟩ := hRest
          refine ⟨a₁, a₂, fun x hx ↦ ?_⟩
          by_contra hx12
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx12
          obtain ⟨e, p₁, p₂, hp₁, hp₁₂, hcases⟩ :=
            pair_comparable_three_order (hcomp a₁ ha₁ a₂ ha₂) (hcomp a₁ ha₁ x hx)
              (hcomp a₂ ha₂ x hx) hne21.symm (Ne.symm hx12.1) (Ne.symm hx12.2)
          apply hno3
          rcases hcases with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ |
            ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
          · exact ⟨e, p₁, p₂, hp₁, hp₁₂, hsol _ ha₁, h1 ▸ hsol _ ha₂, h2 ▸ hsol _ hx⟩
          · exact ⟨e, p₁, p₂, hp₁, hp₁₂, hsol _ ha₁, h1 ▸ hsol _ hx, h2 ▸ hsol _ ha₂⟩
          · exact ⟨e, p₁, p₂, hp₁, hp₁₂, hsol _ ha₂, h1 ▸ hsol _ ha₁, h2 ▸ hsol _ hx⟩
          · exact ⟨e, p₁, p₂, hp₁, hp₁₂, hsol _ ha₂, h1 ▸ hsol _ hx, h2 ▸ hsol _ ha₁⟩
          · exact ⟨e, p₁, p₂, hp₁, hp₁₂, hsol _ hx, h1 ▸ hsol _ ha₁, h2 ▸ hsol _ ha₂⟩
          · exact ⟨e, p₁, p₂, hp₁, hp₁₂, hsol _ hx, h1 ▸ hsol _ ha₂, h2 ▸ hsol _ ha₁⟩
        · refine ⟨a₁, a₁, fun x hx ↦ ?_⟩
          push Not at hRest
          exact Or.inl (hRest x hx)
    obtain ⟨a₁, a₂, hS⟩ := hsub
    have hFin : ({a₁, a₂} : Set (M ())).Finite :=
      (Set.finite_singleton a₂).insert a₁
    exact ⟨hFin.subset hS, a₁, a₂, hS⟩

end SimpleAtoms

/-! ### 3. Shoenfield-Style Soundness and Axiomatizability (`Theorems 3.10` and `3.11`) -/

section OpenInduction

private lemma simple_atom_eventually_agree {Γ : List Unit} {M : Unit → Type u}
    [LTri.MSStructure M] (hM : IsTTriIModel M)
    (φ : LTri.MSBoundedFormula (fun _ ↦ Empty) (() :: Γ))
    (hAt : φ.IsAtomic) (hSimp : IsSimpleFormula φ = true)
    (zs : ∀ ⦃s⦄, BVar Γ s → M s) {a : M ()} (ha : ¬ IsStandardElement M a) :
    ∃ N : ℕ, ∀ n ≥ N,
      (φ.Realize (fun _ ↦ Empty.elim)
          (BVar.cons ((triSuccVal M)^[n] (triZeroVal M)) zs) ↔
        φ.Realize (fun _ ↦ Empty.elim)
          (BVar.cons ((triPredVal M)^[n] a) zs)) := by
  rcases simple_atom_valid_or_at_most_two_comparable_solutions hM φ hAt hSimp zs with
    hvalid | hfin
  · exact ⟨0, fun n _ ↦ ⟨fun _ ↦ hvalid _, fun _ ↦ hvalid _⟩⟩
  · let S₁ : Set (M ()) := {x | ∃ n : ℕ, x = (triSuccVal M)^[n] (triZeroVal M) ∧
      φ.Realize (fun _ ↦ Empty.elim) (BVar.cons x zs)}
    have hcomp₁ : ∀ x ∈ S₁, ∀ y ∈ S₁, triComparable M x y := by
      rintro _ ⟨n₁, rfl, _⟩ _ ⟨n₂, rfl, _⟩
      exact hM.triComparable_trans
        (hM.isStandardElement_iff.mpr ⟨n₁, rfl⟩).symm
        (hM.isStandardElement_iff.mpr ⟨n₂, rfl⟩)
    have hsol₁ : ∀ x ∈ S₁, φ.Realize (fun _ ↦ Empty.elim) (BVar.cons x zs) :=
      fun _ ⟨_, _, h⟩ ↦ h
    obtain ⟨_, a₁, a₂, hS₁⟩ := hfin S₁ hcomp₁ hsol₁
    let S₂ : Set (M ()) := {x | ∃ n : ℕ, x = (triPredVal M)^[n] a ∧
      φ.Realize (fun _ ↦ Empty.elim) (BVar.cons x zs)}
    have hpred_comp : ∀ n : ℕ, triComparable M ((triPredVal M)^[n] a) a := fun n ↦
      Or.inl ((triLe_iff_exists M _ a).mpr ⟨n, hM.succ_iterate_pred_iterate ha n⟩)
    have hcomp₂ : ∀ x ∈ S₂, ∀ y ∈ S₂, triComparable M x y := by
      rintro _ ⟨n₁, rfl, _⟩ _ ⟨n₂, rfl, _⟩
      exact hM.triComparable_trans (hpred_comp n₁) (hpred_comp n₂).symm
    have hsol₂ : ∀ x ∈ S₂, φ.Realize (fun _ ↦ Empty.elim) (BVar.cons x zs) :=
      fun _ ⟨_, _, h⟩ ↦ h
    obtain ⟨_, b₁, b₂, hS₂⟩ := hfin S₂ hcomp₂ hsol₂
    let fStd : ℕ → M () := fun n ↦ (triSuccVal M)^[n] (triZeroVal M)
    have hfStd : Function.Injective fStd := fun j k h ↦ hM.triNumeralVal_inj h
    let fPred : ℕ → M () := fun n ↦ (triPredVal M)^[n] a
    have hfPred : Function.Injective fPred := by
      have hltInj : ∀ {j k : ℕ}, j < k → fPred j ≠ fPred k := by
        intro j k hlt h
        change (triPredVal M)^[j] a = (triPredVal M)^[k] a at h
        have hnonstd : ¬ IsStandardElement M ((triPredVal M)^[k - j] a) := by
          clear * - hM ha
          induction (k - j) with
          | zero => exact ha
          | succ d ih => rw [Function.iterate_succ_apply']; exact hM.nonstandard_pred ih
        have h2 : (triSuccVal M)^[j] ((triPredVal M)^[j] a) =
            (triSuccVal M)^[j] ((triPredVal M)^[j] ((triPredVal M)^[k - j] a)) := by
          calc
            (triSuccVal M)^[j] ((triPredVal M)^[j] a)
              = (triSuccVal M)^[j] ((triPredVal M)^[k] a) := by rw [← h]
            _ = (triSuccVal M)^[j] ((triPredVal M)^[j] ((triPredVal M)^[k - j] a)) := by
                rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]
        rw [hM.succ_iterate_pred_iterate ha j, hM.succ_iterate_pred_iterate hnonstd j] at h2
        have h3 := congrArg (fun x ↦ (triSuccVal M)^[k - j] x) h2
        rw [hM.succ_iterate_pred_iterate ha (k - j)] at h3
        exact hM.triSuccVal_iterate_ne_self a (Nat.sub_pos_of_lt hlt) h3
      intro j k h
      rcases lt_trichotomy j k with hlt | rfl | hgt
      · exact absurd h (hltInj hlt)
      · rfl
      · exact absurd h.symm (hltInj hgt)
    obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, ∀ n ≥ N₁, fStd n ≠ a₁ ∧ fStd n ≠ a₂ := by
      classical
      let k₁ := if h : ∃ n, fStd n = a₁ then h.choose + 1 else 0
      let k₂ := if h : ∃ n, fStd n = a₂ then h.choose + 1 else 0
      refine ⟨max k₁ k₂, fun n hn ↦ ⟨?_, ?_⟩⟩
      · intro heq
        have hk : ∃ m, fStd m = a₁ := ⟨n, heq⟩
        have hlt : n ≥ k₁ := le_trans (le_max_left _ _) hn
        have hle : hk.choose + 1 ≤ n := by simpa [k₁, hk] using hlt
        have heq' := hfStd (heq.trans hk.choose_spec.symm)
        omega
      · intro heq
        have hk : ∃ m, fStd m = a₂ := ⟨n, heq⟩
        have hlt : n ≥ k₂ := le_trans (le_max_right _ _) hn
        have hle : hk.choose + 1 ≤ n := by simpa [k₂, hk] using hlt
        have heq' := hfStd (heq.trans hk.choose_spec.symm)
        omega
    obtain ⟨N₂, hN₂⟩ : ∃ N₂ : ℕ, ∀ n ≥ N₂, fPred n ≠ b₁ ∧ fPred n ≠ b₂ := by
      classical
      let k₁ := if h : ∃ n, fPred n = b₁ then h.choose + 1 else 0
      let k₂ := if h : ∃ n, fPred n = b₂ then h.choose + 1 else 0
      refine ⟨max k₁ k₂, fun n hn ↦ ⟨?_, ?_⟩⟩
      · intro heq
        have hk : ∃ m, fPred m = b₁ := ⟨n, heq⟩
        have hlt : n ≥ k₁ := le_trans (le_max_left _ _) hn
        have hle : hk.choose + 1 ≤ n := by simpa [k₁, hk] using hlt
        have heq' := hfPred (heq.trans hk.choose_spec.symm)
        omega
      · intro heq
        have hk : ∃ m, fPred m = b₂ := ⟨n, heq⟩
        have hlt : n ≥ k₂ := le_trans (le_max_right _ _) hn
        have hle : hk.choose + 1 ≤ n := by simpa [k₂, hk] using hlt
        have heq' := hfPred (heq.trans hk.choose_spec.symm)
        omega
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hn1 := hN₁ n (le_trans (le_max_left _ _) hn)
    have hn2 := hN₂ n (le_trans (le_max_right _ _) hn)
    have hnot1 : ¬ φ.Realize (fun _ ↦ Empty.elim) (BVar.cons (fStd n) zs) := by
      intro hmem
      rcases hS₁ ⟨n, rfl, hmem⟩ with h | h
      · exact hn1.1 h
      · exact hn1.2 h
    have hnot2 : ¬ φ.Realize (fun _ ↦ Empty.elim) (BVar.cons (fPred n) zs) := by
      intro hmem
      rcases hS₂ ⟨n, rfl, hmem⟩ with h | h
      · exact hn2.1 h
      · exact hn2.2 h
    exact ⟨fun h ↦ absurd h hnot1, fun h ↦ absurd h hnot2⟩

private lemma simple_qf_eventually_agree {Γ : List Unit} {M : Unit → Type u}
    [LTri.MSStructure M] (hM : IsTTriIModel M) :
    ∀ (θ : LTri.MSBoundedFormula (fun _ ↦ Empty) (() :: Γ)),
      θ.IsQF → IsSimpleFormula θ = true →
      ∀ (zs : ∀ ⦃s⦄, BVar Γ s → M s) {a : M ()}, ¬ IsStandardElement M a →
      ∃ N : ℕ, ∀ n ≥ N,
        (θ.Realize (fun _ ↦ Empty.elim)
            (BVar.cons ((triSuccVal M)^[n] (triZeroVal M)) zs) ↔
          θ.Realize (fun _ ↦ Empty.elim)
            (BVar.cons ((triPredVal M)^[n] a) zs))
  | .falsum, _, _, _, _, _ => ⟨0, fun _ _ ↦ Iff.rfl⟩
  | .equal t₁ t₂, _, hSimp, zs, _, ha =>
    simple_atom_eventually_agree hM _ (MSBoundedFormula.isAtomic_equal t₁ t₂) hSimp zs ha
  | .rel R ts, _, hSimp, zs, _, ha =>
    simple_atom_eventually_agree hM _ (MSBoundedFormula.isAtomic_rel R ts) hSimp zs ha
  | .imp θ₁ θ₂, hQF, hSimp, zs, a, ha => by
    simp only [MSBoundedFormula.isQF_iff, MSBoundedFormula.isQFBool_imp, Bool.and_eq_true] at hQF
    rw [isSimpleFormula_imp, Bool.and_eq_true] at hSimp
    obtain ⟨N₁, h₁⟩ := simple_qf_eventually_agree hM θ₁ hQF.1 hSimp.1 zs ha
    obtain ⟨N₂, h₂⟩ := simple_qf_eventually_agree hM θ₂ hQF.2 hSimp.2 zs ha
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    simp only [MSBoundedFormula.realize_imp,
      h₁ n (le_trans (le_max_left _ _) hn),
      h₂ n (le_trans (le_max_right _ _) hn)]
  | .all _ _, hQF, _, _, _, _ => absurd hQF (MSBoundedFormula.not_all_isQF _ _)

/-- **Theorem 3.10**: every model `M` of `T_▷^I`
is a model of `IOpen(L_▷)`. -/
theorem extended_shoenfield_theorem (M : Unit → Type u) [LTri.MSStructure M]
    (hM : IsTTriIModel M) : M ⊨ theoryIOpen triNatLang := by
  rw [MSTheory.models_iff]
  intro σ hσ
  obtain ⟨Δ, ψ, hqf, rfl⟩ := (mem_theoryIOpen_iff triNatLang σ).mp hσ
  obtain ⟨θ, hSimp, hθQF, hEquiv⟩ := exists_simpleOpenFormula_equiv.{u} ψ
  have hθqf : θ.IsQF := hθQF hqf
  rw [realize_indAxiom]
  intro zs h0 hstep a
  rw [← triZeroVal_def] at h0
  have h0' : θ.Realize (fun _ ↦ Empty.elim) (BVar.cons (triZeroVal M) zs) :=
    (hEquiv M hM (BVar.cons (triZeroVal M) zs)).mpr h0
  have hstep' : ∀ x : M (),
      θ.Realize (fun _ ↦ Empty.elim) (BVar.cons x zs) →
      θ.Realize (fun _ ↦ Empty.elim) (BVar.cons (triSuccVal M x) zs) := by
    intro x hx
    have hx' := hstep x ((hEquiv M hM _).mp hx)
    rw [← triSuccVal_def] at hx'
    exact (hEquiv M hM _).mpr hx'
  have hstd : ∀ n : ℕ,
      θ.Realize (fun _ ↦ Empty.elim)
        (BVar.cons ((triSuccVal M)^[n] (triZeroVal M)) zs) := by
    intro n
    induction n with
    | zero => exact h0'
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hstep' _ ih
  apply (hEquiv M hM _).mp
  by_cases ha : IsStandardElement M a
  · obtain ⟨n, rfl⟩ := hM.isStandardElement_iff.mp ha
    exact hstd n
  · obtain ⟨N, hAgree⟩ := simple_qf_eventually_agree hM θ hθqf hSimp zs ha
    have hPredN : θ.Realize (fun _ ↦ Empty.elim)
        (BVar.cons ((triPredVal M)^[N] a) zs) :=
      (hAgree N (le_refl N)).mp (hstd N)
    have hIter : ∀ k : ℕ, ∀ b : M (),
        θ.Realize (fun _ ↦ Empty.elim) (BVar.cons b zs) →
        θ.Realize (fun _ ↦ Empty.elim) (BVar.cons ((triSuccVal M)^[k] b) zs) := by
      intro k
      induction k with
      | zero => intro b hb; exact hb
      | succ k ih =>
        intro b hb
        rw [Function.iterate_succ_apply']
        exact hstep' _ (ih b hb)
    have hRes := hIter N ((triPredVal M)^[N] a) hPredN
    rwa [hM.succ_iterate_pred_iterate ha N] at hRes

/-- **Theorem 3.11**: `T_▷^I` is a finite
universal axiomatization of `T_▷ + IOpen(L_▷)`, i.e., for every `L_▷`-sentence `φ`,
`T_▷ + IOpen(L_▷) ⊢ φ ↔ T_▷^I ⊢ φ`. -/
theorem modified_shoenfield_theorem (φ : LTri.MSSentence) :
    MSTheory.MSProves (theoryTTri ∪ theoryIOpen triNatLang) φ ↔
      MSTheory.MSProves theoryTTriI φ := by
  rw [msProves_iff_modelsNonempty, msProves_iff_modelsNonempty,
    modelsNonempty_iff, modelsNonempty_iff]
  constructor
  · intro h M _ _ hM v xs
    have hTTriI : IsTTriIModel M := isTTriIModel_iff_models_theoryTTriI.mpr hM
    have hTTri : M ⊨ theoryTTri := fun σ hσ ↦ hM σ ((mem_theoryTTriI_iff σ).mpr (Or.inl hσ))
    have hIOpen : M ⊨ theoryIOpen triNatLang := extended_shoenfield_theorem M hTTriI
    exact h M (fun σ hσ ↦ hσ.elim (hTTri σ) (hIOpen σ)) v xs
  · intro h M _ _ hM v xs
    have hB := fun σ (hσ : σ ∈ ({axiomB1, axiomB2, axiomB3, axiomB4} : Set LTri.MSSentence)) ↦
      MSSentence.realize_iff.mpr
        ((modelsNonempty_iff (theoryTTri ∪ theoryIOpen triNatLang) σ).mp
          ((msProves_iff_modelsNonempty _ _).mp (tTri_iOpen_proves_B1_to_B4 σ hσ))
          M hM (fun _ ↦ Empty.elim) BVar.elimNil)
    have hTTriI : M ⊨ theoryTTriI := by
      intro σ hσ
      rcases (mem_theoryTTriI_iff σ).mp hσ with hT | hBs
      · exact hM σ (Or.inl hT)
      · exact hB σ hBs
    exact h M hTTriI v xs

end OpenInduction

end Papers.arxiv_1910_03917
