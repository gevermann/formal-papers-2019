module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Watson, "Amplification with One NP
   Oracle Query", lipics-icalp-2019-96, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2019.96.
   Original paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2019_96.Defs
public import Papers.lipics_icalp_2019_96.SeparationTools

import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic

/-!
# Zero-Sided Separation Helpers and `k = 2` Promise Problem (Theorem 2(iii))

Shared decision-tree path and fiber-uniformity lemmas together with the `k = 2` tagged-block
promise function `zpp2Fn`, its `ZPP_{1/2}^{NP[1]dt}` upper bound, and its deterministic leaf
witness lemma (used in `ZeroSidedSep2` and `ZeroSidedSep3` for Theorem 2(iii) of Watson,
ICALP 2019).

## Main definitions

* `Papers.«lipics-icalp-2019-96».treePath`: variables queried by a `DecisionTree` on an input `α`.
* `Papers.«lipics-icalp-2019-96».zpp2Fn`: tagged-block promise problem for `k = 2`.

## Main results

* `Papers.«lipics-icalp-2019-96».perm_fiber_uniform`: exact fiber uniformity for permutation
  events invariant under swaps inside a target block `A`.
* `Papers.«lipics-icalp-2019-96».coord_fiber_hits_le`: coordinate-hitting union bound for product
  events invariant on a subset of coordinates `I`.
* `Papers.«lipics-icalp-2019-96».zpp2_ub`: `ZPP_{1/2}^{NP[1]dt}(zpp2Fn N) ≤ 1`.
* `Papers.«lipics-icalp-2019-96».z2_same_leaf_score_le_one`: deterministic leaf witness bound.
-/

namespace Papers.lipics_icalp_2019_96

open Cslib Cslib.Logic.PL
open scoped BigOperators

public section


/-! ### Shared Decision-Tree Path & Fiber-Uniformity Lemmas -/

/-- Set of input coordinates queried by a `DecisionTree` on assignment `α`. -/
def treePath {ι β : Type*} [DecidableEq ι] : DecisionTree ι β → (ι → Bool) → Finset ι
  | .leaf _, _ => ∅
  | .node i t₀ t₁, α => insert i (if α i then treePath t₁ α else treePath t₀ α)

/-- A `DecisionTree` queries at most `t.depth` coordinates on any input `α`. -/
theorem card_treePath_le {ι β : Type*} [DecidableEq ι] (t : DecisionTree ι β) (α : ι → Bool) :
    (treePath t α).card ≤ t.depth := by
  induction t with
  | leaf _ => simp [treePath]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [treePath, DecisionTree.depth_node]
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    split_ifs
    · exact ih₁.trans (le_max_right _ _)
    · exact ih₀.trans (le_max_left _ _)

/-- If `β'` agrees with `α` on `treePath t α`, then `t.eval β' = t.eval α`. -/
theorem eval_eq_of_eq_on_treePath {ι β : Type*} [DecidableEq ι] (t : DecisionTree ι β)
    {α β' : ι → Bool} (h : ∀ i ∈ treePath t α, β' i = α i) :
    t.eval β' = t.eval α := by
  induction t with
  | leaf _ => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.eval_node]
    have hi : β' i = α i := h i (by simp [treePath])
    rw [hi]
    cases hαi : α i
    · exact ih₀ fun j hj => h j (by simp [treePath, hαi, hj])
    · exact ih₁ fun j hj => h j (by simp [treePath, hαi, hj])

/-- Every leaf reached by `t` on an input `α` has width at most `npOracleDTreeMaxWidth t`. -/
theorem eval_maxWidth_le {ι β : Type*} {q : ℕ} (t : NPOracleDTree ι q β) (α : ι → Bool) :
    (t.eval α).maxWidth ≤ npOracleDTreeMaxWidth t :=
  maxWidth_eval_le t α

/-- **Permutation Fiber Uniformity**: if a predicate `P` on `Equiv.Perm (Fin m)` forces `σ i ∈ A`
and is invariant under left-multiplication by transpositions inside `A`, then for every `B ⊆ A`,
`A.card * #{σ | P σ ∧ σ i ∈ B} = B.card * #{σ | P σ}`. -/
theorem perm_fiber_uniform {m : ℕ} (P : Equiv.Perm (Fin m) → Prop) [DecidablePred P]
    (i : Fin m) {A B : Finset (Fin m)} (hBA : B ⊆ A)
    (himg : ∀ σ : Equiv.Perm (Fin m), P σ → σ i ∈ A)
    (hinv : ∀ (σ : Equiv.Perm (Fin m)) (a₁ : Fin m), a₁ ∈ A → ∀ a₂ ∈ A,
      P (Equiv.swap a₁ a₂ * σ) ↔ P σ) :
    A.card * (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => P σ ∧ σ i ∈ B).card =
      B.card * (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => P σ).card := by
  by_cases hAne : A.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hAne
    let C (a : Fin m) : ℕ :=
      (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => P σ ∧ σ i = a).card
    have hC_eq : ∀ a ∈ A, C a = C a₀ := by
      intro a ha
      refine Finset.card_bij (fun σ _ => Equiv.swap a a₀ * σ)
        (fun σ hσ => ?_) (fun σ₁ _ σ₂ _ h => ?_) (fun τ hτ => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        refine ⟨(hinv σ a ha a₀ ha₀).mpr hσ.1, ?_⟩
        simp [Equiv.Perm.mul_apply, hσ.2]
      · exact mul_left_cancel h
      · refine ⟨Equiv.swap a a₀ * τ, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
          refine ⟨(hinv τ a ha a₀ ha₀).mpr hτ.1, ?_⟩
          simp [Equiv.Perm.mul_apply, hτ.2]
        · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
    have hsum_A : (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => P σ).card =
        A.card * C a₀ := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin m) => σ i)
        (t := A) (fun σ hσ => himg σ (Finset.mem_filter.mp hσ).2)]
      have hcongr : ∀ a ∈ A,
          ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) => P σ).filter
            fun σ => σ i = a).card = C a₀ := by
        intro a ha
        rw [Finset.filter_filter]
        exact hC_eq a ha
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
    have hsum_B : (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => P σ ∧ σ i ∈ B).card =
        B.card * C a₀ := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin m) => σ i)
        (t := B) (fun σ hσ => (Finset.mem_filter.mp hσ).2.2)]
      have hcongr : ∀ b ∈ B,
          ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) => P σ ∧ σ i ∈ B).filter
            fun σ => σ i = b).card = C a₀ := by
        intro b hb
        have heq : ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) => P σ ∧ σ i ∈ B).filter
            fun σ => σ i = b) =
            Finset.univ.filter fun σ : Equiv.Perm (Fin m) => P σ ∧ σ i = b := by
          ext σ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨⟨hP, _⟩, he⟩ => ⟨hP, he⟩, fun ⟨hP, he⟩ => ⟨⟨hP, he ▸ hb⟩, he⟩⟩
        rw [heq]
        exact hC_eq b (hBA hb)
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
    rw [hsum_A, hsum_B]; ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hAne
    subst hAne
    have hB : B = ∅ := Finset.subset_empty.mp hBA
    subst hB; simp

/-- **Coordinate-Hitting Union Bound**: if `P` on `Fin m → Fin s` is invariant under changing
coordinates in `I`, and `Q ⊆ I × Fin s`, then
`s * #{p | P p ∧ ∃ q ∈ Q, p q.1 = q.2} ≤ Q.card * #{p | P p}`. -/
theorem coord_fiber_hits_le {m s : ℕ} (P : (Fin m → Fin s) → Prop) [DecidablePred P]
    (I : Finset (Fin m)) (Q : Finset (Fin m × Fin s)) (hQI : ∀ q ∈ Q, q.1 ∈ I)
    (hinv : ∀ (p : Fin m → Fin s) (i : Fin m), i ∈ I → ∀ j : Fin s,
      P (Function.update p i j) ↔ P p) :
    s * (Finset.univ.filter fun p : Fin m → Fin s => P p ∧ ∃ q ∈ Q, p q.1 = q.2).card ≤
      Q.card * (Finset.univ.filter fun p : Fin m → Fin s => P p).card := by
  have hsingle : ∀ (i : Fin m), i ∈ I → ∀ (j : Fin s),
      s * (Finset.univ.filter fun p : Fin m → Fin s => P p ∧ p i = j).card =
        (Finset.univ.filter fun p : Fin m → Fin s => P p).card := by
    intro i hi j
    let C (j' : Fin s) : ℕ :=
      (Finset.univ.filter fun p : Fin m → Fin s => P p ∧ p i = j').card
    have hC : ∀ j' : Fin s, C j' = C j := by
      intro j'
      refine Finset.card_bij (fun p _ => Function.update p i j)
        (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ h => ?_) (fun p hp => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨(hinv p i hi j).mpr hp.1, by simp⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        funext k
        by_cases hk : k = i
        · subst hk; rw [hp₁.2, hp₂.2]
        · have := congrFun h k; simpa [Function.update, hk] using this
      · refine ⟨Function.update p i j', ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact ⟨(hinv p i hi j').mpr hp.1, by simp⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          funext k
          by_cases hk : k = i
          · subst hk; simp [hp.2]
          · simp [Function.update, hk]
    have hsum : (Finset.univ.filter fun p : Fin m → Fin s => P p).card = s * C j := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Fin m → Fin s => p i)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      have hcongr : ∀ j' ∈ (Finset.univ : Finset (Fin s)),
          ((Finset.univ.filter fun p : Fin m → Fin s => P p).filter
            fun p => p i = j').card = C j := by
        intro j' _; rw [Finset.filter_filter]; exact hC j'
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    exact hsum.symm
  have hsub : (Finset.univ.filter fun p : Fin m → Fin s => P p ∧ ∃ q ∈ Q, p q.1 = q.2) ⊆
      Q.biUnion fun q => Finset.univ.filter fun p : Fin m → Fin s => P p ∧ p q.1 = q.2 := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hp ⊢
    obtain ⟨hP, q, hqQ, hpq⟩ := hp
    exact ⟨q, hqQ, hP, hpq⟩
  calc s * (Finset.univ.filter fun p : Fin m → Fin s => P p ∧ ∃ q ∈ Q, p q.1 = q.2).card
      ≤ s * (Q.biUnion fun q =>
          Finset.univ.filter fun p : Fin m → Fin s => P p ∧ p q.1 = q.2).card :=
        Nat.mul_le_mul_left s (Finset.card_le_card hsub)
    _ ≤ s * ∑ q ∈ Q,
          (Finset.univ.filter fun p : Fin m → Fin s => P p ∧ p q.1 = q.2).card :=
        Nat.mul_le_mul_left s Finset.card_biUnion_le
    _ = ∑ q ∈ Q, s *
          (Finset.univ.filter fun p : Fin m → Fin s => P p ∧ p q.1 = q.2).card :=
        Finset.mul_sum _ _ _
    _ = ∑ _q ∈ Q, (Finset.univ.filter fun p : Fin m → Fin s => P p).card :=
        Finset.sum_congr rfl fun q hq => hsingle q.1 (hQI q hq) q.2
    _ = Q.card * (Finset.univ.filter fun p : Fin m → Fin s => P p).card := by
        rw [Finset.sum_const, smul_eq_mul]

/-! ### Tagged-Block Promise Problem `zpp2Fn` (`k = 2`) -/

/-- Block-index bit-length `b = ℓ / 2` for `zpp2Fn`. -/
@[expose] def z2B (ℓ : ℕ) : ℕ := ℓ / 2

/-- Characterization of `z2B`. -/
theorem z2B_eq (ℓ : ℕ) : z2B ℓ = ℓ / 2 := rfl

/-- Payload bit-length `a = ℓ - 1 - ℓ / 2` for `zpp2Fn`. -/
@[expose] def z2A (ℓ : ℕ) : ℕ := ℓ - 1 - ℓ / 2

/-- Number of blocks `m = 2 ^ (ℓ / 2)` for `zpp2Fn`. -/
@[expose] def z2M (ℓ : ℕ) : ℕ := 2 ^ z2B ℓ

/-- Characterization of `z2M`. -/
theorem z2M_eq_pow (ℓ : ℕ) : z2M ℓ = 2 ^ z2B ℓ := rfl

/-- Payload size `s = 2 ^ (ℓ - 1 - ℓ / 2)` per block for `zpp2Fn`. -/
@[expose] def z2S (ℓ : ℕ) : ℕ := 2 ^ z2A ℓ

/-- Exception count `r = 2 ^ (ℓ / 4 - 1)` for `zpp2Fn`. -/
@[expose] def z2R (ℓ : ℕ) : ℕ := 2 ^ (ℓ / 4 - 1)

/-- Characterization of `z2R`. -/
theorem z2R_eq_pow (ℓ : ℕ) : z2R ℓ = 2 ^ (ℓ / 4 - 1) := rfl

theorem z2_param_facts {ℓ : ℕ} (hℓ : 8 ≤ ℓ) :
    1 + z2B ℓ + z2A ℓ = ℓ ∧
    2 * z2M ℓ * z2S ℓ = 2 ^ ℓ ∧
    2 ≤ z2R ℓ ∧
    4 * z2R ℓ * z2R ℓ ≤ z2M ℓ ∧
    z2R ℓ ≤ z2S ℓ ∧
    2 * (z2M ℓ / 2) = z2M ℓ ∧
    4 * z2R ℓ ≤ z2M ℓ / 2 := by
  have hsum : 1 + z2B ℓ + z2A ℓ = ℓ := by unfold z2B z2A; omega
  have hprod : 2 * z2M ℓ * z2S ℓ = 2 ^ ℓ := by
    unfold z2M z2S
    calc 2 * 2 ^ z2B ℓ * 2 ^ z2A ℓ = 2 ^ (1 + z2B ℓ + z2A ℓ) := by
          rw [pow_add, pow_add, pow_one]
      _ = 2 ^ ℓ := by rw [hsum]
  have hr2 : 2 ≤ z2R ℓ := by
    unfold z2R
    have : 1 ≤ ℓ / 4 - 1 := by omega
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (ℓ / 4 - 1) := Nat.pow_le_pow_right (by decide) this
  have h4rr : 4 * z2R ℓ * z2R ℓ ≤ z2M ℓ := by
    unfold z2R z2M z2B
    calc 4 * 2 ^ (ℓ / 4 - 1) * 2 ^ (ℓ / 4 - 1)
        = 2 ^ (2 + (ℓ / 4 - 1) + (ℓ / 4 - 1)) := by
          rw [pow_add, pow_add]; norm_num
      _ ≤ 2 ^ (ℓ / 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hrs : z2R ℓ ≤ z2S ℓ := by
    unfold z2R z2S z2A
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have heven : 2 * (z2M ℓ / 2) = z2M ℓ := by
    unfold z2M z2B
    have hb : 1 ≤ ℓ / 2 := by omega
    have hpow : 2 ^ (ℓ / 2) = 2 * 2 ^ (ℓ / 2 - 1) := by
      conv_lhs => rw [show ℓ / 2 = (ℓ / 2 - 1) + 1 by omega, pow_succ, mul_comm]
    rw [hpow, Nat.mul_div_cancel_left _ (by decide)]
  have h4r_half : 4 * z2R ℓ ≤ z2M ℓ / 2 := by
    have h1 : 8 * z2R ℓ ≤ z2M ℓ := by nlinarith
    omega
  exact ⟨hsum, hprod, hr2, h4rr, hrs, heven, h4r_half⟩

private theorem z2_pow_log_le {N : ℕ} (hℓ : 8 ≤ Nat.log 2 N) : 2 ^ Nat.log 2 N ≤ N := by
  have hN0 : N ≠ 0 := by intro h; subst h; simp at hℓ
  exact Nat.pow_log_le_self 2 hN0

/-- Tag bit coordinate `2 * i` in `Fin N` for block `i` of `zpp2Fn N`. -/
@[expose] def z2TagIdx (N : ℕ) (hℓ : 8 ≤ Nat.log 2 N) (i : Fin (z2M (Nat.log 2 N))) : Fin N :=
  ⟨2 * i.val, by
    have ⟨_, hprod, _, _, _, _, _⟩ := z2_param_facts hℓ
    have hpow := z2_pow_log_le hℓ
    have hs1 : 1 ≤ z2S (Nat.log 2 N) := Nat.one_le_two_pow
    have hi := i.isLt
    nlinarith⟩

/-- Coordinate value of `z2TagIdx`. -/
theorem z2TagIdx_val {N : ℕ} (hℓ : 8 ≤ Nat.log 2 N) (i : Fin (z2M (Nat.log 2 N))) :
    (z2TagIdx N hℓ i).val = 2 * i.val := rfl

/-- Payload bit coordinate `1 + 2 * (i + m * j)` in `Fin N` for block `i` and offset `j`. -/
@[expose] def z2PayIdx (N : ℕ) (hℓ : 8 ≤ Nat.log 2 N) (i : Fin (z2M (Nat.log 2 N)))
    (j : Fin (z2S (Nat.log 2 N))) : Fin N :=
  ⟨1 + 2 * (i.val + z2M (Nat.log 2 N) * j.val), by
    have ⟨_, hprod, _, _, _, _, _⟩ := z2_param_facts hℓ
    have hpow := z2_pow_log_le hℓ
    have hi := i.isLt
    have hj := j.isLt
    have h1 : i.val + z2M (Nat.log 2 N) * j.val < z2M (Nat.log 2 N) * z2S (Nat.log 2 N) := by
      have : z2M (Nat.log 2 N) * (j.val + 1) ≤ z2M (Nat.log 2 N) * z2S (Nat.log 2 N) :=
        Nat.mul_le_mul_left _ hj
      nlinarith
    nlinarith⟩

/-- Coordinate value of `z2PayIdx`. -/
theorem z2PayIdx_val {N : ℕ} (hℓ : 8 ≤ Nat.log 2 N) (i : Fin (z2M (Nat.log 2 N)))
    (j : Fin (z2S (Nat.log 2 N))) :
    (z2PayIdx N hℓ i j).val = 1 + 2 * (i.val + z2M (Nat.log 2 N) * j.val) := rfl

private theorem z2TagIdx_ne_z2PayIdx {N : ℕ} (hℓ : 8 ≤ Nat.log 2 N)
    (i₁ i₂ : Fin (z2M (Nat.log 2 N))) (j : Fin (z2S (Nat.log 2 N))) :
    z2TagIdx N hℓ i₁ ≠ z2PayIdx N hℓ i₂ j := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [z2TagIdx, z2PayIdx] at hv
  omega

theorem z2TagIdx_injective {N : ℕ} (hℓ : 8 ≤ Nat.log 2 N) :
    Function.Injective (z2TagIdx N hℓ) := by
  intro i₁ i₂ h
  have hv := congrArg Fin.val h
  dsimp only [z2TagIdx] at hv
  exact Fin.ext (by omega)

theorem z2PayIdx_injective {N : ℕ} (hℓ : 8 ≤ Nat.log 2 N) :
    Function.Injective fun p : Fin (z2M (Nat.log 2 N)) × Fin (z2S (Nat.log 2 N)) =>
      z2PayIdx N hℓ p.1 p.2 := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have hv := congrArg Fin.val h
  dsimp only [z2PayIdx] at hv
  have hm : 0 < z2M (Nat.log 2 N) := Nat.two_pow_pos _
  have heq : i₁.val + z2M (Nat.log 2 N) * j₁.val = i₂.val + z2M (Nat.log 2 N) * j₂.val := by omega
  have hi : i₁.val = i₂.val := by
    have hmod := congrArg (· % z2M (Nat.log 2 N)) heq
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt i₁.isLt, Nat.mod_eq_of_lt i₂.isLt] at hmod
    exact hmod
  have hj : j₁.val = j₂.val := by nlinarith
  exact Prod.ext (Fin.ext hi) (Fin.ext hj)

/-- Tag bit `t_i` of assignment `α` for block `i`. -/
@[expose] def z2Tag (N : ℕ) (hℓ : 8 ≤ Nat.log 2 N) (α : Fin N → Bool)
    (i : Fin (z2M (Nat.log 2 N))) : Bool :=
  α (z2TagIdx N hℓ i)

/-- Evaluation equation for `z2Tag`. -/
theorem z2Tag_eq {N : ℕ} (hℓ : 8 ≤ Nat.log 2 N) (α : Fin N → Bool)
    (i : Fin (z2M (Nat.log 2 N))) :
    z2Tag N hℓ α i = α (z2TagIdx N hℓ i) := rfl

/-- Hamming weight of the payload block `w^{(i)}` of `α`. -/
@[expose] def z2PayWt (N : ℕ) (hℓ : 8 ≤ Nat.log 2 N) (α : Fin N → Bool)
    (i : Fin (z2M (Nat.log 2 N))) : ℕ :=
  (Finset.univ.filter fun j : Fin (z2S (Nat.log 2 N)) => α (z2PayIdx N hℓ i j) = true).card

/-- Cardinality characterization of `z2PayWt`. -/
theorem z2PayWt_eq_card {N : ℕ} (hℓ : 8 ≤ Nat.log 2 N) (α : Fin N → Bool)
    (i : Fin (z2M (Nat.log 2 N))) :
    z2PayWt N hℓ α i =
      (Finset.univ.filter fun j : Fin (z2S (Nat.log 2 N)) => α (z2PayIdx N hℓ i j) = true).card :=
  rfl

/-- Promise condition for a `b`-input (`b = false` for `0`-inputs, `b = true` for `1`-inputs) of
`zpp2Fn N`. -/
@[expose] def z2IsType (N : ℕ) (hℓ : 8 ≤ Nat.log 2 N) (b : Bool) (α : Fin N → Bool) : Prop :=
  (∀ i : Fin (z2M (Nat.log 2 N)), z2PayWt N hℓ α i ≤ 1) ∧
  (Finset.univ.filter fun i : Fin (z2M (Nat.log 2 N)) => z2Tag N hℓ α i = !b).card =
    z2M (Nat.log 2 N) / 2 + z2R (Nat.log 2 N) ∧
  (Finset.univ.filter fun i : Fin (z2M (Nat.log 2 N)) =>
    z2Tag N hℓ α i = !b ∧ z2PayWt N hℓ α i = 0).card = z2M (Nat.log 2 N) / 2 ∧
  (∀ i : Fin (z2M (Nat.log 2 N)), z2Tag N hℓ α i = b → z2PayWt N hℓ α i = 1)

private theorem z2IsType_disjoint {N : ℕ} (hℓ : 8 ≤ Nat.log 2 N) {α : Fin N → Bool}
    (h0 : z2IsType N hℓ false α) (h1 : z2IsType N hℓ true α) : False := by
  have ⟨_, _, hr2, _, _, heven, _⟩ := z2_param_facts hℓ
  have hsum :
      (Finset.univ.filter fun i : Fin (z2M (Nat.log 2 N)) => z2Tag N hℓ α i = true).card +
      (Finset.univ.filter fun i : Fin (z2M (Nat.log 2 N)) => z2Tag N hℓ α i = false).card =
      z2M (Nat.log 2 N) := by
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin (z2M (Nat.log 2 N)) => z2Tag N hℓ α i = true)
        (Finset.univ.filter fun i : Fin (z2M (Nat.log 2 N)) => z2Tag N hℓ α i = false) := by
      rw [Finset.disjoint_left]; intro i h1' h2'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1' h2'
      rw [h1'] at h2'; cases h2'
    have hunion :
        (Finset.univ.filter fun i : Fin (z2M (Nat.log 2 N)) => z2Tag N hℓ α i = true) ∪
        (Finset.univ.filter fun i : Fin (z2M (Nat.log 2 N)) => z2Tag N hℓ α i = false) =
        Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases z2Tag N hℓ α i <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hc0 := h0.2.1; simp only [Bool.not_false] at hc0
  have hc1 := h1.2.1; simp only [Bool.not_true] at hc1
  omega

/-- Tagged-block partial Boolean function `zpp2Fn N` separating `ZPP_{1/2}^{NP[1]}` from
`ZPP_{>1/2}^{NP[1]}`. For `Nat.log 2 N < 8`, it defaults to the singleton `{all-false} ↦ false`. -/
noncomputable def zpp2Fn (N : ℕ) : PartialBoolFn (Fin N) :=
  if hℓ : 8 ≤ Nat.log 2 N then
    { dom := { α | z2IsType N hℓ false α ∨ z2IsType N hℓ true α }
      val := fun α => @decide (z2IsType N hℓ true α) (Classical.propDecidable _) }
  else
    { dom := { fun _ => false }
      val := fun _ => false }

theorem mem_zpp2Fn_dom_iff {N : ℕ} (hℓ : 8 ≤ Nat.log 2 N) (α : Fin N → Bool) :
    α ∈ (zpp2Fn N).dom ↔ z2IsType N hℓ false α ∨ z2IsType N hℓ true α := by
  simp [zpp2Fn, hℓ]

theorem zpp2Fn_val_eq_of_isType {N : ℕ} (hℓ : 8 ≤ Nat.log 2 N) {b : Bool} {α : Fin N → Bool}
    (hb : z2IsType N hℓ b α) : (zpp2Fn N).val α = b := by
  classical
  simp only [zpp2Fn, hℓ, ↓reduceDIte]
  cases b
  · exact decide_eq_false fun h1 => z2IsType_disjoint hℓ hb h1
  · exact decide_eq_true hb

theorem zpp2Fn_val_eq_false_of_lt {N : ℕ} (hℓ : ¬ (8 ≤ Nat.log 2 N)) (α : Fin N → Bool) :
    (zpp2Fn N).val α = false := by
  simp [zpp2Fn, hℓ]

/-- Canonical valid `0`-input for `zpp2Fn N` (used as background oracle slice). -/
def z2Default (N : ℕ) : Fin N → Bool :=
  if 8 ≤ Nat.log 2 N then
    let ℓ := Nat.log 2 N
    let m := z2M ℓ
    let r := z2R ℓ
    fun idx =>
      if idx.val % 2 = 0 then decide (idx.val / 2 < m / 2 + r)
      else decide (idx.val < 2 ^ ℓ ∧ (idx.val / 2) / m = 0 ∧ m / 2 ≤ (idx.val / 2) % m)
  else
    fun _ => false

theorem z2Default_mem_dom (N : ℕ) : z2Default N ∈ (zpp2Fn N).dom := by
  by_cases hℓ : 8 ≤ Nat.log 2 N
  · rw [mem_zpp2Fn_dom_iff hℓ]
    left
    let ℓ := Nat.log 2 N
    let m := z2M ℓ
    let s := z2S ℓ
    let r := z2R ℓ
    have ⟨_, hprod, hr2, _, hrs, heven, h4r⟩ :
      1 + z2B ℓ + z2A ℓ = ℓ ∧ 2 * m * s = 2 ^ ℓ ∧ 2 ≤ r ∧
      4 * r * r ≤ m ∧ r ≤ s ∧ 2 * (m / 2) = m ∧ 4 * r ≤ m / 2 := z2_param_facts hℓ
    have hm : 0 < m := Nat.two_pow_pos _
    have hs : 0 < s := Nat.two_pow_pos _
    have htag : ∀ i : Fin m, z2Tag N hℓ (z2Default N) i = decide (i.val < m / 2 + r) := by
      intro i
      dsimp only [z2Tag, z2TagIdx, z2Default, m, r, ℓ]
      simp only [hℓ, ↓reduceIte, Nat.mul_mod_right, Nat.mul_div_right _ (by decide : 0 < 2)]
    have hpay : ∀ (i : Fin m) (j : Fin s),
        z2Default N (z2PayIdx N hℓ i j) = decide (j.val = 0 ∧ m / 2 ≤ i.val) := by
      intro i j
      dsimp only [z2Default, z2PayIdx, m, s, r, ℓ]
      have hne : ¬ ((1 + 2 * (i.val + z2M (Nat.log 2 N) * j.val)) % 2 = 0) := by omega
      have hdiv2 : (1 + 2 * (i.val + z2M (Nat.log 2 N) * j.val)) / 2 =
          i.val + z2M (Nat.log 2 N) * j.val := by omega
      have hlt : 1 + 2 * (i.val + z2M (Nat.log 2 N) * j.val) < 2 ^ Nat.log 2 N := by
        have hi := i.isLt; have hj := j.isLt
        have : z2M (Nat.log 2 N) * (j.val + 1) ≤ z2M (Nat.log 2 N) * z2S (Nat.log 2 N) :=
          Nat.mul_le_mul_left _ hj
        dsimp only [m, s, ℓ] at hi hj ⊢; nlinarith
      have hq : (i.val + z2M (Nat.log 2 N) * j.val) / z2M (Nat.log 2 N) = j.val := by
        rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt i.isLt, zero_add]
      have hrem : (i.val + z2M (Nat.log 2 N) * j.val) % z2M (Nat.log 2 N) = i.val := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
      simp only [hℓ, ↓reduceIte, hne, hdiv2, hlt, hq, hrem, true_and]
    have hwt : ∀ i : Fin m, z2PayWt N hℓ (z2Default N) i = if m / 2 ≤ i.val then 1 else 0 := by
      intro i
      simp only [z2PayWt, hpay]
      split_ifs with hi
      · have hfilt : (Finset.univ.filter fun j : Fin s =>
            decide (j.val = 0 ∧ m / 2 ≤ i.val) = true) = {⟨0, hs⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
            Finset.mem_singleton, hi, and_true]
          exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
        rw [hfilt, Finset.card_singleton]
      · have hfilt : (Finset.univ.filter fun j : Fin s =>
            decide (j.val = 0 ∧ m / 2 ≤ i.val) = true) = ∅ := by
          ext j; simp [hi]
        rw [hfilt, Finset.card_empty]
    refine ⟨fun i => by rw [hwt]; split_ifs <;> omega, ?_, ?_, ?_⟩
    · simp only [Bool.not_false, htag, decide_eq_true_eq]
      have hle : m / 2 + r ≤ m := by omega
      have hbij : (Finset.univ.filter fun i : Fin m => i.val < m / 2 + r).card =
          (Finset.univ : Finset (Fin (m / 2 + r))).card :=
        Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun k _ => ⟨⟨k.val, lt_of_lt_of_le k.isLt hle⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩)
      simpa using hbij
    · simp only [Bool.not_false, htag, decide_eq_true_eq, hwt]
      have hfilt : (Finset.univ.filter fun i : Fin m =>
          i.val < m / 2 + r ∧ (if m / 2 ≤ i.val then 1 else 0) = 0) =
          Finset.univ.filter fun i : Fin m => i.val < m / 2 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : m / 2 ≤ i.val
        · simp [hi]
        · simp only [hi, ↓reduceIte, and_true]; omega
      rw [hfilt]
      have hle : m / 2 ≤ m := by dsimp only [m, ℓ]; omega
      have hbij : (Finset.univ.filter fun i : Fin m => i.val < m / 2).card =
          (Finset.univ : Finset (Fin (m / 2))).card :=
        Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun k _ => ⟨⟨k.val, lt_of_lt_of_le k.isLt hle⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩)
      simpa using hbij
    · intro i hi
      rw [htag, decide_eq_false_iff_not] at hi
      rw [hwt]; split_ifs <;> omega
  · simp [zpp2Fn, z2Default, hℓ]

/-! ### Decision-Tree Upper Bound: `ZPP_{1/2}^{NP[1]dt}(zpp2Fn N) ≤ 1` -/

/-- Upper bound: `zpp2Fn N` is computed by a `ZPP_{1/2}^{NP[1]dt}` randomized decision tree of
cost at most `2` (depth `1`, DNF width `1`). -/
theorem zpp2_ub (N : ℕ) :
    ∃ T : RandNPOracleDTree (Fin N) 1 (Option Bool),
      T.cost ≤ 2 ∧ T.ComputesZPP (1 / 2) (zpp2Fn N) := by
  by_cases hℓ : 8 ≤ Nat.log 2 N
  · let ℓ := Nat.log 2 N
    let m := z2M ℓ
    let s := z2S ℓ
    have ⟨_, _, _, _, _, heven, _⟩ := z2_param_facts hℓ
    have hm_pos : 0 < m := Nat.two_pow_pos _
    let payDNF (i : Fin m) : DNF (Fin N) :=
      (List.finRange s).map fun j => [(z2PayIdx N hℓ i j, true)]
    have hpayDNF_eval : ∀ (i : Fin m) (α : Fin N → Bool),
        (payDNF i).eval α = true ↔ 1 ≤ z2PayWt N hℓ α i := by
      intro i α
      rw [DNF.eval_eq_true_iff]
      constructor
      · rintro ⟨term, hmem, hev⟩
        simp only [payDNF, List.mem_map, List.mem_finRange, true_and] at hmem
        obtain ⟨j, rfl⟩ := hmem
        rw [Term.eval_eq_true_iff] at hev
        have hj : α (z2PayIdx N hℓ i j) = true := by
          have := hev (z2PayIdx N hℓ i j, true) (by simp); simpa using this
        exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
      · intro hpos
        obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨[(z2PayIdx N hℓ i j, true)], ?_, ?_⟩
        · simp only [payDNF, List.mem_map, List.mem_finRange, true_and]; exact ⟨j, rfl⟩
        · rw [Term.eval_eq_true_iff]; intro lit hlit
          simp only [List.mem_singleton] at hlit; subst hlit; simpa using hj
    have hpayDNF_w : ∀ i : Fin m, dnfWidth (payDNF i) ≤ 1 := by
      intro i
      rw [dnfWidth_le_iff]
      intro term hmem
      simp only [payDNF, List.mem_map, List.mem_finRange, true_and] at hmem
      obtain ⟨_, rfl⟩ := hmem; simp
    let mkLeaf (i : Fin m) (tVal : Bool) : NPOracleLeaf (Fin N) 1 (Option Bool) :=
      ⟨fun _ => payDNF i, fun ans => if ans 0 then none else some (!tVal)⟩
    let mkTree (i : Fin m) : NPOracleDTree (Fin N) 1 (Option Bool) :=
      .node (z2TagIdx N hℓ i) (.leaf (mkLeaf i false)) (.leaf (mkLeaf i true))
    let T : RandNPOracleDTree (Fin N) 1 (Option Bool) :=
      { size := m
        size_pos := hm_pos
        tree := mkTree }
    refine ⟨T, ?_, ?_⟩
    · have hh : T.height ≤ 1 := RandNPOracleDTree.height_le_iff.mpr fun _ => by simp [T, mkTree]
      have hw : T.maxWidth ≤ 1 := RandNPOracleDTree.maxWidth_le_iff.mpr fun i => by
        simp only [T, mkTree, npOracleDTreeMaxWidth_node, npOracleDTreeMaxWidth_leaf]
        exact max_le (NPOracleLeaf.maxWidth_le_iff.mpr fun _ => hpayDNF_w i)
          (NPOracleLeaf.maxWidth_le_iff.mpr fun _ => hpayDNF_w i)
      exact Nat.add_le_add hh hw
    · intro α hα
      rw [mem_zpp2Fn_dom_iff hℓ] at hα
      have hev_i : ∀ i : Fin m,
          npOracleDTreeEval (mkTree i) α =
            if (payDNF i).eval α then none else some (!(z2Tag N hℓ α i)) := by
        intro i
        simp only [npOracleDTreeEval_eq, NPOracleLeaf.eval_eq, mkTree, DecisionTree.eval_node,
          z2Tag]
        cases α (z2TagIdx N hℓ i) <;> simp [mkLeaf]
      have htype : ∃ b : Bool, z2IsType N hℓ b α := by
        rcases hα with h0 | h1
        · exact ⟨false, h0⟩
        · exact ⟨true, h1⟩
      obtain ⟨b, hb⟩ := htype
      have hval : (zpp2Fn N).val α = b := zpp2Fn_val_eq_of_isType hℓ hb
      constructor
      · intro i out hout
        rw [hev_i i] at hout
        cases hp : (payDNF i).eval α
        · simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hout
          subst hout
          have hwt0 : z2PayWt N hℓ α i = 0 := by
            by_contra hne
            have h1 : 1 ≤ z2PayWt N hℓ α i := Nat.pos_of_ne_zero hne
            rw [(hpayDNF_eval i α).mpr h1] at hp; cases hp
          have htag_ne : z2Tag N hℓ α i ≠ b := by
            intro htb; have := hb.2.2.2 i htb; omega
          rw [hval]
          cases b <;> cases hti : z2Tag N hℓ α i <;> simp_all
        · simp only [hp, ↓reduceIte] at hout; cases hout
      · have hfilt : (Finset.univ.filter fun i : Fin m =>
            (npOracleDTreeEval (mkTree i) α).isSome = true) =
            Finset.univ.filter fun i : Fin m =>
              z2Tag N hℓ α i = !b ∧ z2PayWt N hℓ α i = 0 := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hev_i i]
          cases hp : (payDNF i).eval α
          · simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_some, true_iff]
            have hwt0 : z2PayWt N hℓ α i = 0 := by
              by_contra hne
              have h1 : 1 ≤ z2PayWt N hℓ α i := Nat.pos_of_ne_zero hne
              rw [(hpayDNF_eval i α).mpr h1] at hp; cases hp
            have htag : z2Tag N hℓ α i = !b := by
              cases b <;> cases hti : z2Tag N hℓ α i
              · exfalso; have := hb.2.2.2 i hti; omega
              · rfl
              · rfl
              · exfalso; have := hb.2.2.2 i hti; omega
            exact ⟨htag, hwt0⟩
          · simp only [↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
            intro _ hwt0
            have h1 := (hpayDNF_eval i α).mp hp; omega
        change (1 / 2 : ℝ) * (m : ℝ) ≤
          ((Finset.univ.filter fun i : Fin m =>
            (npOracleDTreeEval (mkTree i) α).isSome = true).card : ℝ)
        rw [hfilt, hb.2.2.1]
        have hmR : (m : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) := by exact_mod_cast heven.symm
        linarith
  · let leaf0 : NPOracleLeaf (Fin N) 1 (Option Bool) := ⟨fun _ => [], fun _ => some false⟩
    let T : RandNPOracleDTree (Fin N) 1 (Option Bool) :=
      { size := 1, size_pos := Nat.one_pos, tree := fun _ => .leaf leaf0 }
    refine ⟨T, ?_, ?_⟩
    · have hh : T.height ≤ 0 := RandNPOracleDTree.height_le_iff.mpr fun _ => by simp [T]
      have hw : T.maxWidth ≤ 0 := RandNPOracleDTree.maxWidth_le_iff.mpr fun _ => by
        simp only [T, npOracleDTreeMaxWidth_leaf]
        exact NPOracleLeaf.maxWidth_le_iff.mpr fun _ =>
          dnfWidth_le_iff.mpr fun _ ht => by cases ht
      exact (Nat.add_le_add hh hw).trans (by decide)
    · intro α hα
      simp only [zpp2Fn, hℓ, ↓reduceDIte, Set.mem_singleton_iff] at hα ⊢
      refine ⟨fun _ b hb => ?_, ?_⟩
      · simp only [T, npOracleDTreeEval_leaf, NPOracleLeaf.eval_eq, leaf0,
          Option.some.injEq] at hb
        exact hb.symm
      · simp [T, npOracleDTreeEval_leaf, NPOracleLeaf.eval_eq, leaf0]; norm_num

/-! ### Deterministic Leaf Witness Lemma for `zpp2Fn` -/

/-- Block index touched by coordinate `idx : Fin N`, if any. -/
private def z2BlockOf (N : ℕ) (_hℓ : 8 ≤ Nat.log 2 N) (idx : Fin N) :
    Option (Fin (z2M (Nat.log 2 N))) :=
  let ℓ := Nat.log 2 N
  let m := z2M ℓ
  if h0 : idx.val % 2 = 0 ∧ idx.val / 2 < m then some ⟨idx.val / 2, h0.2⟩
  else if idx.val % 2 = 1 ∧ idx.val < 2 ^ ℓ then
    some ⟨(idx.val / 2) % m, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  else none

private theorem z2BlockOf_tag {N : ℕ} (hℓ : 8 ≤ Nat.log 2 N) (i : Fin (z2M (Nat.log 2 N))) :
    z2BlockOf N hℓ (z2TagIdx N hℓ i) = some i := by
  simp only [z2BlockOf, z2TagIdx, Nat.mul_mod_right, Nat.mul_div_right _ (by decide : 0 < 2),
    i.isLt, and_self, ↓reduceDIte]

private theorem z2BlockOf_pay {N : ℕ} (hℓ : 8 ≤ Nat.log 2 N) (i : Fin (z2M (Nat.log 2 N)))
    (j : Fin (z2S (Nat.log 2 N))) :
    z2BlockOf N hℓ (z2PayIdx N hℓ i j) = some i := by
  have ⟨_, hprod, _, _, _, _, _⟩ := z2_param_facts hℓ
  have hmod : (1 + 2 * (i.val + z2M (Nat.log 2 N) * j.val)) % 2 = 1 := by omega
  have hlt : 1 + 2 * (i.val + z2M (Nat.log 2 N) * j.val) < 2 ^ Nat.log 2 N := by
    have hi := i.isLt; have hj := j.isLt
    have : z2M (Nat.log 2 N) * (j.val + 1) ≤ z2M (Nat.log 2 N) * z2S (Nat.log 2 N) :=
      Nat.mul_le_mul_left _ hj
    nlinarith
  have hdiv : (1 + 2 * (i.val + z2M (Nat.log 2 N) * j.val)) / 2 =
      i.val + z2M (Nat.log 2 N) * j.val := by omega
  have hne : ¬ ((1 : ℕ) = 0 ∧ i.val + z2M (Nat.log 2 N) * j.val < z2M (Nat.log 2 N)) := by omega
  simp only [z2BlockOf, z2PayIdx, hmod, hlt, hdiv, hne, and_self, ↓reduceDIte, ↓reduceIte]
  congr 1; apply Fin.ext; dsimp only
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]

/-- Given a `b`-input `x` and a small set of frozen coordinates `V` (`V.card < z2R ℓ`), there
exists a `(!b)`-input `y` agreeing with `x` on every coordinate in `V`. -/
private theorem z2_modify_flip {N : ℕ} (hℓ : 8 ≤ Nat.log 2 N) (b : Bool)
    {x : Fin N → Bool} (hx : z2IsType N hℓ b x)
    (V : Finset (Fin N)) (hV : V.card < z2R (Nat.log 2 N)) :
    ∃ y : Fin N → Bool, z2IsType N hℓ (!b) y ∧ ∀ idx ∈ V, y idx = x idx := by
  classical
  let ℓ := Nat.log 2 N
  let m := z2M ℓ
  let s := z2S ℓ
  let r := z2R ℓ
  have hV' : V.card < r := hV
  have ⟨_, hprod, hr2, _, hrs, heven, h4r⟩ :
      1 + z2B ℓ + z2A ℓ = ℓ ∧ 2 * m * s = 2 ^ ℓ ∧ 2 ≤ r ∧
      4 * r * r ≤ m ∧ r ≤ s ∧ 2 * (m / 2) = m ∧ 4 * r ≤ m / 2 := z2_param_facts hℓ
  have hm_pos : 0 < m := Nat.two_pow_pos _
  have hs_pos : 0 < s := Nat.two_pow_pos _
  let S : Finset (Fin m) := V.biUnion fun idx => (z2BlockOf N hℓ idx).toFinset
  have hS_card : S.card ≤ V.card := by
    calc S.card ≤ ∑ idx ∈ V, ((z2BlockOf N hℓ idx).toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ _idx ∈ V, 1 := Finset.sum_le_sum fun idx _ => by
            cases z2BlockOf N hℓ idx <;> simp
      _ = V.card := by simp
  have hS_lt : S.card < r := lt_of_le_of_lt hS_card hV
  let S_same : Finset (Fin m) := S.filter fun i => z2Tag N hℓ x i = b
  let S_opp : Finset (Fin m) := S.filter fun i => z2Tag N hℓ x i = !b
  have hS_split : S_same.card + S_opp.card = S.card := by
    have hdisj : Disjoint S_same S_opp := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [S_same, S_opp, Finset.mem_filter] at h1 h2
      rw [h1.2] at h2; cases b <;> cases h2.2
    have hunion : S_same ∪ S_opp = S := by
      ext i; simp only [S_same, S_opp, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
      · intro hi; cases b <;> cases z2Tag N hℓ x i <;> simp [hi]
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hFree_card : (Finset.univ \ S).card = m - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  have hFree_ge1 : m / 2 ≤ (Finset.univ \ S).card := by omega
  obtain ⟨F₁, hF₁sub, hF₁card⟩ := Finset.exists_subset_card_eq hFree_ge1
  have hRem1_card : ((Finset.univ \ S) \ F₁).card = m - S.card - m / 2 := by
    rw [Finset.card_sdiff_of_subset hF₁sub, hFree_card, hF₁card]
  have hRem1_ge : r - S_same.card ≤ ((Finset.univ \ S) \ F₁).card := by omega
  obtain ⟨F₂, hF₂sub, hF₂card⟩ := Finset.exists_subset_card_eq hRem1_ge
  -- For each `i ∈ S` with `z2PayWt x i = 0`, pick an untouched offset `pick i : Fin s`.
  have hex_j : ∀ i : Fin m, ∃ j : Fin s, z2PayIdx N hℓ i j ∉ V := by
    intro i
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ.image fun j : Fin s => z2PayIdx N hℓ i j) ⊆ V := by
      intro idx hidx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hidx
      exact hall j
    have hinj : Function.Injective (fun j : Fin s => z2PayIdx N hℓ i j) := by
      intro j₁ j₂ h
      exact congrArg Prod.snd (z2PayIdx_injective hℓ (a₁ := (i, j₁)) (a₂ := (i, j₂)) h)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  choose pick hpick using hex_j
  let y : Fin N → Bool := fun idx =>
    if h0 : idx.val % 2 = 0 ∧ idx.val / 2 < m then
      let i : Fin m := ⟨idx.val / 2, h0.2⟩
      if i ∈ S then x idx
      else if i ∈ F₁ ∨ i ∈ F₂ then b
      else !b
    else if h1 : idx.val % 2 = 1 ∧ idx.val < 2 ^ ℓ then
      let i : Fin m := ⟨(idx.val / 2) % m, Nat.mod_lt _ hm_pos⟩
      let j : Fin s := ⟨(idx.val / 2) / m, by
        have hlt : idx.val / 2 < m * s := by
          have := h1.2; have h2ms : 2 * (m * s) = 2 ^ ℓ := by rw [← mul_assoc]; exact hprod
          omega
        exact Nat.div_lt_of_lt_mul hlt⟩
      if i ∈ S then
        if z2PayWt N hℓ x i = 0 then decide (j = pick i) else x idx
      else if i ∈ F₁ then false
      else decide (j.val = 0)
    else x idx
  have hy_tag : ∀ i : Fin m, z2Tag N hℓ y i =
      if i ∈ S then z2Tag N hℓ x i else if i ∈ F₁ ∨ i ∈ F₂ then b else !b := by
    intro i
    simp only [z2Tag, z2TagIdx, y, Nat.mul_mod_right, Nat.mul_div_right _ (by decide : 0 < 2),
      i.isLt, and_self, ↓reduceDIte]
  have hy_pay : ∀ (i : Fin m) (j : Fin s), y (z2PayIdx N hℓ i j) =
      if i ∈ S then
        if z2PayWt N hℓ x i = 0 then decide (j = pick i) else x (z2PayIdx N hℓ i j)
      else if i ∈ F₁ then false
      else decide (j.val = 0) := by
    intro i j
    dsimp only [y, z2PayIdx, m, s, ℓ]
    have hmod : (1 + 2 * (i.val + z2M (Nat.log 2 N) * j.val)) % 2 = 1 := by omega
    have hne : ¬ ((1 + 2 * (i.val + z2M (Nat.log 2 N) * j.val)) % 2 = 0 ∧
        (1 + 2 * (i.val + z2M (Nat.log 2 N) * j.val)) / 2 < z2M (Nat.log 2 N)) := by omega
    have hlt : 1 + 2 * (i.val + z2M (Nat.log 2 N) * j.val) < 2 ^ Nat.log 2 N := by
      have hi := i.isLt; have hj := j.isLt
      have : z2M (Nat.log 2 N) * (j.val + 1) ≤ z2M (Nat.log 2 N) * z2S (Nat.log 2 N) :=
        Nat.mul_le_mul_left _ hj
      dsimp only [m, s, ℓ] at hi hj ⊢; nlinarith
    have hdiv : (1 + 2 * (i.val + z2M (Nat.log 2 N) * j.val)) / 2 =
        i.val + z2M (Nat.log 2 N) * j.val := by omega
    have hmodm : (i.val + z2M (Nat.log 2 N) * j.val) % z2M (Nat.log 2 N) = i.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
    have hdivm : (i.val + z2M (Nat.log 2 N) * j.val) / z2M (Nat.log 2 N) = j.val := by
      rw [Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt i.isLt, zero_add]
    simp only [hmod, hlt, hdiv, hmodm, hdivm, Nat.one_ne_zero, false_and, and_self, ↓reduceDIte]
    rfl
  have hy_wt : ∀ i : Fin m, z2PayWt N hℓ y i = if i ∈ F₁ then 0 else 1 := by
    intro i
    have hF1_notS : i ∈ F₁ → i ∉ S := fun hi => (Finset.mem_sdiff.mp (hF₁sub hi)).2
    rw [z2PayWt]
    simp only [hy_pay]
    by_cases hiS : i ∈ S
    · have hiF1 : i ∉ F₁ := fun h => hF1_notS h hiS
      simp only [hiS, ↓reduceIte, hiF1]
      by_cases h0 : z2PayWt N hℓ x i = 0
      · simp only [h0, ↓reduceIte, decide_eq_true_eq]
        have : (Finset.univ.filter fun j : Fin s => j = pick i) = {pick i} := by
          ext j; simp
        rw [this, Finset.card_singleton]
      · simp only [h0, ↓reduceIte]
        have hle := hx.1 i
        change z2PayWt N hℓ x i = 1; omega
    · simp only [hiS, ↓reduceIte]
      by_cases hiF1 : i ∈ F₁
      · simp [hiF1]
      · simp only [hiF1, ↓reduceIte, decide_eq_true_eq]
        have : (Finset.univ.filter fun j : Fin s => j.val = 0) = {⟨0, hs_pos⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
        rw [this, Finset.card_singleton]
  have hF1_notS : Disjoint F₁ S :=
    Finset.disjoint_left.mpr fun i hi => (Finset.mem_sdiff.mp (hF₁sub hi)).2
  have hF2_notS : Disjoint F₂ S :=
    Finset.disjoint_left.mpr fun i hi =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hF₂sub hi)).1).2
  have hF2_notF1 : Disjoint F₂ F₁ :=
    Finset.disjoint_left.mpr fun i hi => (Finset.mem_sdiff.mp (hF₂sub hi)).2
  refine ⟨y, ?_, ?_⟩
  · refine ⟨fun i => by rw [hy_wt]; split_ifs <;> omega, ?_, ?_, ?_⟩
    · simp only [Bool.not_not]
      have hset : (Finset.univ.filter fun i : Fin m => z2Tag N hℓ y i = b) =
          S_same ∪ F₁ ∪ F₂ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hy_tag, Finset.mem_union, S_same]
        by_cases hiS : i ∈ S
        · have hi1 : i ∉ F₁ := Finset.disjoint_right.mp hF1_notS hiS
          have hi2 : i ∉ F₂ := Finset.disjoint_right.mp hF2_notS hiS
          simp [hiS, hi1, hi2]
        · simp only [hiS, ↓reduceIte, false_and, false_or]
          by_cases h12 : i ∈ F₁ ∨ i ∈ F₂
          · simp [h12]
          · simp only [h12, ↓reduceIte, iff_false]
            cases b <;> decide
      rw [hset, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
      · rw [hF₁card, hF₂card]; dsimp only [m, r, ℓ]; omega
      · exact Finset.disjoint_left.mpr fun i hi1 hi2 =>
          Finset.disjoint_right.mp hF1_notS (Finset.mem_filter.mp hi1).1 hi2
      · rw [Finset.disjoint_union_left]
        exact ⟨Finset.disjoint_left.mpr fun i hi1 hi2 =>
          Finset.disjoint_right.mp hF2_notS (Finset.mem_filter.mp hi1).1 hi2,
          hF2_notF1.symm⟩
    · simp only [Bool.not_not]
      have hset : (Finset.univ.filter fun i : Fin m =>
          z2Tag N hℓ y i = b ∧ z2PayWt N hℓ y i = 0) = F₁ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hy_tag, hy_wt]
        by_cases hi1 : i ∈ F₁
        · have hiS : i ∉ S := Finset.disjoint_left.mp hF1_notS hi1
          simp [hi1, hiS]
        · simp [hi1]
      rw [hset, hF₁card]
    · intro i hti
      rw [hy_tag] at hti
      rw [hy_wt]
      have hi1 : i ∉ F₁ := by
        intro hi1
        have hiS : i ∉ S := Finset.disjoint_left.mp hF1_notS hi1
        simp only [hiS, ↓reduceIte, hi1, true_or] at hti
        cases b <;> cases hti
      simp [hi1]
  · intro idx hidx
    by_cases h0 : idx.val % 2 = 0 ∧ idx.val / 2 < m
    · dsimp only [y]; simp only [h0]
      have hiS : (⟨idx.val / 2, h0.2⟩ : Fin m) ∈ S := by
        simp only [S, Finset.mem_biUnion]
        exact ⟨idx, hidx, by simp [z2BlockOf, h0, m, ℓ]⟩
      simp [hiS]
    · by_cases h1 : idx.val % 2 = 1 ∧ idx.val < 2 ^ ℓ
      · let i : Fin m := ⟨(idx.val / 2) % m, Nat.mod_lt _ hm_pos⟩
        let j : Fin s := ⟨(idx.val / 2) / m, by
          have hlt : idx.val / 2 < m * s := by
            have := h1.2; have h2ms : 2 * (m * s) = 2 ^ ℓ := by rw [← mul_assoc]; exact hprod
            omega
          exact Nat.div_lt_of_lt_mul hlt⟩
        have hidx_eq : idx = z2PayIdx N hℓ i j := by
          apply Fin.ext; dsimp only [z2PayIdx, i, j, m, ℓ]
          have hdm := Nat.mod_add_div (idx.val / 2) (z2M (Nat.log 2 N))
          omega
        have hiS : i ∈ S := by
          simp only [S, Finset.mem_biUnion]
          exact ⟨idx, hidx, by
            dsimp only [z2BlockOf, i, m, ℓ] at h1 ⊢
            simp [h1.1, h1.2]⟩
        rw [hidx_eq, hy_pay i j]
        simp only [hiS, ↓reduceIte]
        by_cases hw0 : z2PayWt N hℓ x i = 0
        · simp only [hw0, ↓reduceIte]
          have hne : j ≠ pick i := fun heq => hpick i (heq ▸ hidx_eq ▸ hidx)
          have hxf : x (z2PayIdx N hℓ i j) = false := by
            by_contra htrue
            have ht : x (z2PayIdx N hℓ i j) = true := Bool.eq_true_of_not_eq_false htrue
            have hpos : 0 < z2PayWt N hℓ x i :=
              Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
            omega
          rw [decide_eq_false hne, hxf]
        · simp [hw0]
      · dsimp only [y]; simp [h0, h1]

/-- **Deterministic Leaf Lemma for `zpp2Fn`**: on any zero-error tree `t` with
`t.depth + npOracleDTreeMaxWidth t < z2R ℓ`, any leaf `u` reached by both a `0`-input `x₀` and a
`1`-input `x₁` satisfies `u.out (fun _ => true) = none`, and therefore `t` succeeds on at most
one of `{x₀, x₁}`. -/
theorem z2_same_leaf_score_le_one {N : ℕ} (hℓ : 8 ≤ Nat.log 2 N)
    (t : NPOracleDTree (Fin N) 1 (Option Bool))
    (hzero : ∀ α ∈ (zpp2Fn N).dom, ∀ b : Bool,
      npOracleDTreeEval t α = some b → b = (zpp2Fn N).val α)
    (hsmall : t.depth + npOracleDTreeMaxWidth t < z2R (Nat.log 2 N))
    {x₀ x₁ : Fin N → Bool} (hx₀ : z2IsType N hℓ false x₀) (hx₁ : z2IsType N hℓ true x₁)
    (hsame : t.eval x₀ = t.eval x₁) :
    (if (npOracleDTreeEval t x₀).isSome then (1 : ℕ) else 0) +
      (if (npOracleDTreeEval t x₁).isSome then 1 else 0) ≤ 1 := by
  let u := t.eval x₀
  have hu1 : t.eval x₁ = u := hsame.symm
  have hout_true_none : ∀ (b : Bool) (x : Fin N → Bool),
      z2IsType N hℓ b x → t.eval x = u → (u.dnfs 0).eval x = true →
      u.out (fun _ => true) ≠ some b := by
    intro b x hxb htx hdnf hout
    rw [DNF.eval_eq_true_iff] at hdnf
    obtain ⟨term, hterm, hterm_ev⟩ := hdnf
    let V : Finset (Fin N) := treePath t x ∪ termVars term
    have hV_card : V.card < z2R (Nat.log 2 N) := by
      have hw : term.length ≤ u.maxWidth :=
        (length_le_dnfWidth hterm).trans (u.dnfWidth_le_maxWidth 0)
      have huw : u.maxWidth ≤ npOracleDTreeMaxWidth t := htx ▸ eval_maxWidth_le t x
      calc V.card ≤ (treePath t x).card + (termVars term).card := Finset.card_union_le _ _
        _ ≤ t.depth + term.length := Nat.add_le_add (card_treePath_le t x) (card_termVars_le term)
        _ ≤ t.depth + npOracleDTreeMaxWidth t := Nat.add_le_add_left (hw.trans huw) _
        _ < z2R (Nat.log 2 N) := hsmall
    obtain ⟨y, hy, hagree⟩ := z2_modify_flip hℓ b hxb V hV_card
    have hty : t.eval y = u := by
      rw [eval_eq_of_eq_on_treePath t (fun i hi => hagree i (Finset.mem_union_left _ hi)), htx]
    have hdnfy : (u.dnfs 0).eval y = true :=
      dnf_eval_eq_true_of_mem_term hterm hterm_ev
        (fun i hi => (hagree i (Finset.mem_union_right _ hi)).symm)
    have hevy : npOracleDTreeEval t y = some b := by
      simp only [npOracleDTreeEval_eq, NPOracleLeaf.eval_eq, hty]
      have hfn : (fun i : Fin 1 => (u.dnfs i).eval y) = fun _ => true := by
        funext i; fin_cases i; exact hdnfy
      rw [hfn]; exact hout
    have hydom : y ∈ (zpp2Fn N).dom := by
      rw [mem_zpp2Fn_dom_iff hℓ]; cases b <;> [exact Or.inr hy; exact Or.inl hy]
    have hval := hzero y hydom b hevy
    rw [zpp2Fn_val_eq_of_isType hℓ hy] at hval
    cases b <;> cases hval
  have hev0 : npOracleDTreeEval t x₀ = u.out (fun i => (u.dnfs i).eval x₀) := rfl
  have hev1 : npOracleDTreeEval t x₁ = u.out (fun i => (u.dnfs i).eval x₁) := by
    simp [npOracleDTreeEval_eq, NPOracleLeaf.eval_eq, hu1]
  have hfn_eq : ∀ (x : Fin N → Bool),
      (fun i : Fin 1 => (u.dnfs i).eval x) = fun _ => (u.dnfs 0).eval x := fun x => by
    funext i; fin_cases i; rfl
  rw [hev0, hev1, hfn_eq x₀, hfn_eq x₁]
  have h0_not_true : u.out (fun _ => (u.dnfs 0).eval x₀) ≠ some true := by
    intro h
    have hdom0 : x₀ ∈ (zpp2Fn N).dom := (mem_zpp2Fn_dom_iff hℓ x₀).mpr (Or.inl hx₀)
    have hbad := hzero x₀ hdom0 true (by rw [hev0, hfn_eq]; exact h)
    rw [zpp2Fn_val_eq_of_isType hℓ hx₀] at hbad; cases hbad
  have h1_not_false : u.out (fun _ => (u.dnfs 0).eval x₁) ≠ some false := by
    intro h
    have hdom1 : x₁ ∈ (zpp2Fn N).dom := (mem_zpp2Fn_dom_iff hℓ x₁).mpr (Or.inr hx₁)
    have hbad := hzero x₁ hdom1 false (by rw [hev1, hfn_eq]; exact h)
    rw [zpp2Fn_val_eq_of_isType hℓ hx₁] at hbad; cases hbad
  cases hd0 : (u.dnfs 0).eval x₀ <;> cases hd1 : (u.dnfs 0).eval x₁
  · cases ho : u.out (fun _ => false) with
    | none => simp
    | some b =>
      cases b
      · rw [hd1] at h1_not_false; exact absurd ho h1_not_false
      · rw [hd0] at h0_not_true; exact absurd ho h0_not_true
  · have hnt : u.out (fun _ => true) ≠ some true := hout_true_none true x₁ hx₁ hu1 hd1
    cases ho : u.out (fun _ => true) with
    | none => simp; split_ifs <;> omega
    | some b =>
      cases b
      · rw [hd1] at h1_not_false; exact absurd ho h1_not_false
      · exact absurd ho hnt
  · have hnf : u.out (fun _ => true) ≠ some false := hout_true_none false x₀ hx₀ rfl hd0
    cases ho : u.out (fun _ => true) with
    | none => simp; split_ifs <;> omega
    | some b =>
      cases b
      · exact absurd ho hnf
      · rw [hd0] at h0_not_true; exact absurd ho h0_not_true
  · have hnf : u.out (fun _ => true) ≠ some false := hout_true_none false x₀ hx₀ rfl hd0
    have hnt : u.out (fun _ => true) ≠ some true := hout_true_none true x₁ hx₁ hu1 hd1
    cases ho : u.out (fun _ => true) with
    | none => simp
    | some b => cases b <;> [exact absurd ho hnf; exact absurd ho hnt]


end

end Papers.lipics_icalp_2019_96
