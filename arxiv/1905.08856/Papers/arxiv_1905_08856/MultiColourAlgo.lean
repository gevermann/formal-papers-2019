module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anne-Laure Ehresmann, Manuel Lafond, Lata
   Narayanan, Jaroslav Opatrny, "Distributed Pattern Formation in a Ring", arXiv:1905.08856,
   https://arxiv.org/abs/1905.08856. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1905_08856.TwoColourTermination
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Colour Algorithms and Two-Colour Count Coupling (Section 3)

Defines Algorithm 3 and Algorithm 4,
canonical in-block pattern rearrangement for Problem P3, and the exact per-block count coupling
between Algorithm 4 on colour `i` (once colours `< i` have converged) and uncapped two-colour
`cappedRunFrom p`.

## Main definitions

- `rearrangeBlockPerm`: canonical in-block permutation transforming block `S` into target `P`
  whenever all colour counts match (and equal to `1` when `S = P`).
- `firstMismatch`: smallest colour `i` with `i + 1 < q` whose count mismatches in `[S_L | S_R]`.
- `algo3SwapPerm`, `algo3WindowPerm`: Algorithm 3 window permutation.
- `algo4RoundPerm`, `algo4Step`, `algo4RunFrom`, `algo4Run`: Algorithm 4.
- `projColour`: projection collapsing colour `i` to `blue` and all other colours to `red`.

## Main results

- `rearrangeBlockPerm_self`, `rearrangeBlockPerm_apply_symm`: exact P3 block rearrangement.
- `algo4RoundPerm_isLocalMove`: every round of Algorithm 4 respects `IsLocalMove`.
- `algo4RunFrom_projColour_blueCount`: exact per-block count coupling with `cappedRunFrom p`.
-/

public section

namespace Papers.arxiv_1905_08856

/-! ### Canonical in-block pattern rearrangement (Problem P3) -/

private def lexKey {p q : ℕ} (S : Block p (Fin q)) (r : Fin p) : ℕ :=
  (S r).val * p + r.val

private theorem lexKey_injective {p q : ℕ} (S : Block p (Fin q)) :
    Function.Injective (lexKey S) := by
  intro r₁ r₂ heq
  unfold lexKey at heq
  have h1 := r₁.isLt
  have h2 := r₂.isLt
  have hp : 0 < p := Fin.pos r₁
  have hc : (S r₁).val = (S r₂).val := by
    have hd1 : ((S r₁).val * p + r₁.val) / p = (S r₁).val := by
      rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt h1, Nat.add_zero]
    have hd2 : ((S r₂).val * p + r₂.val) / p = (S r₂).val := by
      rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt h2, Nat.add_zero]
    rw [← hd1, ← hd2, heq]
  have hr : r₁.val = r₂.val := by rw [hc] at heq; omega
  exact Fin.ext hr

private def canonOrderFun {p q : ℕ} (S : Block p (Fin q)) (r : Fin p) : Fin p :=
  ⟨(Finset.univ.filter fun s : Fin p ↦ lexKey S s < lexKey S r).card, by
    have hlt : (Finset.univ.filter fun s : Fin p ↦ lexKey S s < lexKey S r).card <
        (Finset.univ : Finset (Fin p)).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
      intro heq
      have hmem : r ∈ Finset.univ.filter fun s : Fin p ↦ lexKey S s < lexKey S r := by
        rw [heq]; exact Finset.mem_univ r
      simp at hmem
    simpa using hlt⟩

private theorem canonOrderFun_injective {p q : ℕ} (S : Block p (Fin q)) :
    Function.Injective (canonOrderFun S) := by
  intro r₁ r₂ heq
  have hcard := congrArg Fin.val heq
  dsimp only [canonOrderFun] at hcard
  by_contra hne
  have hkne : lexKey S r₁ ≠ lexKey S r₂ := fun h ↦ hne (lexKey_injective S h)
  rcases lt_or_gt_of_ne hkne with hlt | hgt
  · have hstrict : (Finset.univ.filter fun s : Fin p ↦ lexKey S s < lexKey S r₁).card <
        (Finset.univ.filter fun s : Fin p ↦ lexKey S s < lexKey S r₂).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
      · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; omega
      · intro heq'
        have hmem : r₁ ∈ Finset.univ.filter fun s : Fin p ↦ lexKey S s < lexKey S r₂ := by
          simp [hlt]
        rw [← heq'] at hmem; simp at hmem
    omega
  · have hstrict : (Finset.univ.filter fun s : Fin p ↦ lexKey S s < lexKey S r₂).card <
        (Finset.univ.filter fun s : Fin p ↦ lexKey S s < lexKey S r₁).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
      · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; omega
      · intro heq'
        have hmem : r₂ ∈ Finset.univ.filter fun s : Fin p ↦ lexKey S s < lexKey S r₁ := by
          simp [hgt]
        rw [← heq'] at hmem; simp at hmem
    omega

private noncomputable def canonOrderPerm {p q : ℕ} (S : Block p (Fin q)) : Equiv.Perm (Fin p) :=
  Equiv.ofBijective (canonOrderFun S)
    (Finite.injective_iff_bijective.mp (canonOrderFun_injective S))

private theorem canonOrderPerm_bounds {p q : ℕ} (S : Block p (Fin q)) (r : Fin p) :
    (∑ c : Fin q with c < S r, blockCount c S) ≤ (canonOrderPerm S r).val ∧
      (canonOrderPerm S r).val < ∑ c : Fin q with c ≤ S r, blockCount c S := by
  have hval : (canonOrderPerm S r).val =
      (Finset.univ.filter fun s : Fin p ↦ lexKey S s < lexKey S r).card := rfl
  rw [hval]
  have hsum_card : ∀ (P : Fin q → Prop) [DecidablePred P],
      (∑ c : Fin q with P c, blockCount c S) =
        (Finset.univ.filter fun s : Fin p ↦ P (S s)).card := by
    intro P _
    have hbi : (Finset.univ.filter fun s : Fin p ↦ P (S s)) =
        (Finset.univ.filter P).biUnion (fun c ↦ Finset.univ.filter fun s : Fin p ↦ S s = c) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h ↦ ⟨S s, h, rfl⟩, fun ⟨c, hc, heq⟩ ↦ by rwa [heq]⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun c _ ↦ blockCount_eq_card c S
    · intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro s h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  rw [hsum_card (fun c ↦ c < S r), hsum_card (fun c ↦ c ≤ S r)]
  constructor
  · refine Finset.card_le_card fun s hs ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    unfold lexKey
    have hs_lt : s.val < p := s.isLt
    have hc_lt : (S s).val + 1 ≤ (S r).val := hs
    have hmul : ((S s).val + 1) * p ≤ (S r).val * p := Nat.mul_le_mul_right p hc_lt
    linarith
  · refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      unfold lexKey at hs
      by_contra hgt
      have hc_gt : (S r).val + 1 ≤ (S s).val := not_le.mp hgt
      have hr_lt : r.val < p := r.isLt
      have hmul : ((S r).val + 1) * p ≤ (S s).val * p := Nat.mul_le_mul_right p hc_gt
      linarith
    · intro heq
      have hmem : r ∈ Finset.univ.filter fun s : Fin p ↦ S s ≤ S r := by simp
      rw [← heq] at hmem; simp at hmem

/-- Canonical in-block permutation transforming block `S` into target pattern `P` whenever all
colour counts match; equals `1` if `S = P` or if the colour counts do not match. -/
noncomputable def rearrangeBlockPerm {p q : ℕ} (S P : Block p (Fin q)) : Equiv.Perm (Fin p) :=
  if ∀ c : Fin q, blockCount c S = blockCount c P then
    (canonOrderPerm P)⁻¹ * canonOrderPerm S
  else
    1

theorem rearrangeBlockPerm_self {p q : ℕ} (P : Block p (Fin q)) :
    rearrangeBlockPerm P P = 1 := by
  unfold rearrangeBlockPerm
  split_ifs
  · exact inv_mul_cancel _
  · rfl

theorem rearrangeBlockPerm_apply_symm {p q : ℕ} {S P : Block p (Fin q)}
    (hcnt : ∀ c : Fin q, blockCount c S = blockCount c P) (r : Fin p) :
    S ((rearrangeBlockPerm S P).symm r) = P r := by
  have hperm : rearrangeBlockPerm S P = (canonOrderPerm P)⁻¹ * canonOrderPerm S := by
    unfold rearrangeBlockPerm
    split_ifs
    rfl
  rw [hperm]
  have hsymm : (((canonOrderPerm P)⁻¹ * canonOrderPerm S).symm r) =
      (canonOrderPerm S).symm (canonOrderPerm P r) := by
    change (((canonOrderPerm P)⁻¹ * canonOrderPerm S)⁻¹) r = _
    rw [mul_inv_rev, inv_inv]
    rfl
  rw [hsymm]
  set s := (canonOrderPerm S).symm (canonOrderPerm P r)
  have hidx : (canonOrderPerm S s).val = (canonOrderPerm P r).val :=
    congrArg Fin.val (Equiv.apply_symm_apply (canonOrderPerm S) (canonOrderPerm P r))
  have hbS := canonOrderPerm_bounds S s
  have hbP := canonOrderPerm_bounds P r
  have hsum_lt : ∀ c : Fin q, (∑ x : Fin q with x < c, blockCount x S) =
      ∑ x : Fin q with x < c, blockCount x P := fun _ ↦
    Finset.sum_congr rfl fun x _ ↦ hcnt x
  have hsum_le : ∀ c : Fin q, (∑ x : Fin q with x ≤ c, blockCount x S) =
      ∑ x : Fin q with x ≤ c, blockCount x P := fun _ ↦
    Finset.sum_congr rfl fun x _ ↦ hcnt x
  rw [hidx, hsum_lt, hsum_le] at hbS
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : (Finset.univ.filter fun x : Fin q ↦ x ≤ S s) ⊆
        (Finset.univ.filter fun x : Fin q ↦ x < P r) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact lt_of_le_of_lt hx hlt
    have hle := Finset.sum_le_sum_of_subset (f := fun x ↦ blockCount x P) hsub
    omega
  · have hsub : (Finset.univ.filter fun x : Fin q ↦ x ≤ P r) ⊆
        (Finset.univ.filter fun x : Fin q ↦ x < S s) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact lt_of_le_of_lt hx hgt
    have hle := Finset.sum_le_sum_of_subset (f := fun x ↦ blockCount x P) hsub
    omega

/-! ### Algorithm 3 window permutation -/

/-- Smallest colour `i` with `i.val + 1 < q` whose block count disagrees with `reqL` or `reqR`
in the window `[SL | SR]`, or `none` if all colours `0, …, q - 2` match in both blocks. -/
def firstMismatch {p q : ℕ} (reqL reqR : Fin q → ℕ) (SL SR : Block p (Fin q)) :
    Option (Fin q) :=
  (List.finRange q).find? fun i ↦
    decide (i.val + 1 < q ∧ (blockCount i SL ≠ reqL i ∨ blockCount i SR ≠ reqR i))

theorem firstMismatch_eq_none_iff {p q : ℕ} (reqL reqR : Fin q → ℕ) (SL SR : Block p (Fin q)) :
    firstMismatch reqL reqR SL SR = none ↔
      ∀ i : Fin q, i.val + 1 < q → blockCount i SL = reqL i ∧ blockCount i SR = reqR i := by
  unfold firstMismatch
  rw [List.find?_eq_none]
  constructor
  · intro h i hi
    have hmem : i ∈ List.finRange q := List.mem_finRange i
    have hnot := h i hmem
    simp only [decide_eq_true_eq, not_and, not_or, not_ne_iff] at hnot
    exact hnot hi
  · intro h i _
    simp only [decide_eq_true_eq, not_and, not_or, not_ne_iff]
    exact h i

theorem firstMismatch_eq_some_iff {p q : ℕ} (reqL reqR : Fin q → ℕ)
    (SL SR : Block p (Fin q)) (i : Fin q) :
    firstMismatch reqL reqR SL SR = some i ↔
      i.val + 1 < q ∧ (blockCount i SL ≠ reqL i ∨ blockCount i SR ≠ reqR i) ∧
        ∀ ℓ : Fin q, ℓ < i → blockCount ℓ SL = reqL ℓ ∧ blockCount ℓ SR = reqR ℓ := by
  unfold firstMismatch
  rw [List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨hpred, idx, hidx_lt, hget, hbefore⟩
    simp only [decide_eq_true_eq] at hpred
    have hidx_eq : idx = i.val := by
      have := congrArg Fin.val hget
      simpa [List.getElem_finRange] using this
    refine ⟨hpred.1, hpred.2, fun ℓ hℓ ↦ ?_⟩
    have hℓ_lt : ℓ.val < idx := by rw [hidx_eq]; exact hℓ
    have hfalse := hbefore ℓ.val hℓ_lt
    have hget_ℓ : (List.finRange q)[ℓ.val]'(by simp) = ℓ := by ext; simp
    rw [hget_ℓ] at hfalse
    simp at hfalse
    exact hfalse.resolve_left (by have := hpred.1; have : ℓ.val < i.val := hℓ; omega)
  · rintro ⟨hi_lt, hmis, hprev⟩
    refine ⟨by simp [hi_lt, hmis], i.val, by simp, by ext; simp, fun j hj ↦ ?_⟩
    have hj_lt : j < q := lt_trans hj i.isLt
    have hget_j : (List.finRange q)[j]'(by simp [hj_lt]) = ⟨j, hj_lt⟩ := by ext; simp
    rw [hget_j]
    have hlt : (⟨j, hj_lt⟩ : Fin q) < i := hj
    have hp := hprev ⟨j, hj_lt⟩ hlt
    simp [hp.1, hp.2]

/-- Involution on `[SL | SR]` swapping `t` agents of colour `> i` in `SL` with `t` agents of
colour `i` in `SR`, fixing all other agents in both blocks. -/
noncomputable def algo3SwapPerm {p q : ℕ} (i : Fin q) (t : ℕ) (ht : t ≤ p)
    (SL SR : Block p (Fin q)) : Equiv.Perm (Bool × Fin p) :=
  let σL := sortBlockPerm (fun r ↦ decide (i < SL r))
  let σR := sortBlockPerm (fun r ↦ decide (SR r = i))
  (blockPairPerm σL σR)⁻¹ * swapWindowInvolution 0 t (by omega) * blockPairPerm σL σR

private theorem algo3SwapPerm_symm {p q : ℕ} (i : Fin q) (t : ℕ) (ht : t ≤ p)
    (SL SR : Block p (Fin q)) :
    (algo3SwapPerm i t ht SL SR).symm = algo3SwapPerm i t ht SL SR := by
  unfold algo3SwapPerm
  set b := blockPairPerm (sortBlockPerm (fun r ↦ decide (i < SL r)))
    (sortBlockPerm (fun r ↦ decide (SR r = i)))
  set τ := swapWindowInvolution 0 t (by omega : 0 + t ≤ p)
  have hτ_inv : τ⁻¹ = τ := by
    refine Equiv.ext fun x ↦ ?_
    change τ.symm x = τ x
    rw [Equiv.symm_apply_eq]
    rcases x with ⟨side, r⟩
    cases side
    · by_cases hlt : r.val < t
      · rw [swapWindowInvolution_false_mem (by omega) (Nat.zero_le _) (by omega),
          swapWindowInvolution_true_lt (by omega) (by dsimp only; omega)]
        congr 1; ext; dsimp only; omega
      · rw [swapWindowInvolution_false_ge (by omega) (by omega),
          swapWindowInvolution_false_ge (by omega) (by omega)]
    · by_cases hlt : r.val < t
      · rw [swapWindowInvolution_true_lt (by omega) hlt,
          swapWindowInvolution_false_mem (by omega) (by dsimp only; omega) (by dsimp only; omega)]
        congr 1; ext; dsimp only; omega
      · rw [swapWindowInvolution_true_ge (by omega) (by omega),
          swapWindowInvolution_true_ge (by omega) (by omega)]
  change (b⁻¹ * τ * b)⁻¹ = b⁻¹ * τ * b
  rw [mul_inv_rev, mul_inv_rev, inv_inv, hτ_inv, mul_assoc]

private theorem algo3SwapPerm_false {p q : ℕ} (i : Fin q) (t : ℕ) (ht : t ≤ p)
    (SL SR : Block p (Fin q)) (s : Fin p) :
    let σL := sortBlockPerm (fun r ↦ decide (i < SL r))
    let σR := sortBlockPerm (fun r ↦ decide (SR r = i))
    algo3SwapPerm i t ht SL SR (false, s) =
      if (σL s).val < t then (true, σR.symm (σL s)) else (false, s) := by
  intro σL σR
  unfold algo3SwapPerm
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, blockPairPerm_false]
  change (blockPairPerm σL σR).symm (swapWindowInvolution 0 t (by omega) (false, σL s)) = _
  rw [blockPairPerm_symm]
  split_ifs with hlt
  · rw [swapWindowInvolution_false_mem (by omega) (Nat.zero_le _) (by omega), blockPairPerm_true]
    congr 1
  · rw [swapWindowInvolution_false_ge (by omega) (by omega), blockPairPerm_false,
      Equiv.symm_apply_apply]

private theorem algo3SwapPerm_true {p q : ℕ} (i : Fin q) (t : ℕ) (ht : t ≤ p)
    (SL SR : Block p (Fin q)) (s : Fin p) :
    let σL := sortBlockPerm (fun r ↦ decide (i < SL r))
    let σR := sortBlockPerm (fun r ↦ decide (SR r = i))
    algo3SwapPerm i t ht SL SR (true, s) =
      if (σR s).val < t then (false, σL.symm (σR s)) else (true, s) := by
  intro σL σR
  unfold algo3SwapPerm
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, blockPairPerm_true]
  change (blockPairPerm σL σR).symm (swapWindowInvolution 0 t (by omega) (true, σR s)) = _
  rw [blockPairPerm_symm]
  split_ifs with hlt
  · rw [swapWindowInvolution_true_lt (by omega) hlt, blockPairPerm_false]
    congr 1
    apply congrArg σL.symm
    ext; dsimp only; omega
  · rw [swapWindowInvolution_true_ge (by omega) (by omega), blockPairPerm_true,
      Equiv.symm_apply_apply]

/-- Algorithm 3 window permutation on `[SL | SR]` with requirements
`reqL`, `reqR` and optional Problem P3 target pair `target`. -/
noncomputable def algo3WindowPerm {p q : ℕ} (reqL reqR : Fin q → ℕ)
    (target : Option (Block p (Fin q) × Block p (Fin q)))
    (SL SR : Block p (Fin q)) : Equiv.Perm (Bool × Fin p) :=
  match firstMismatch reqL reqR SL SR with
  | some i =>
    if blockCount i SL < reqL i then
      let predL : Fin p → Bool := fun r ↦ decide (i < SL r)
      let t := min (reqL i - blockCount i SL) (min (countPred predL) (blockCount i SR))
      algo3SwapPerm i t (by have := countPred_le predL; omega) SL SR
    else
      1
  | none =>
    match target with
    | some (PL, PR) => blockPairPerm (rearrangeBlockPerm SL PL) (rearrangeBlockPerm SR PR)
    | none => 1

/-! ### Exact per-window colour counts under `algo3SwapPerm` -/

/-- Left-block image of applying a window permutation `π` to `[SL | SR]`. -/
def applyWindowLeft {p : ℕ} {α : Type*} (π : Equiv.Perm (Bool × Fin p))
    (SL SR : Block p α) : Block p α :=
  fun s ↦
    let res := π.symm (false, s)
    if res.1 then SR res.2 else SL res.2

/-- Right-block image of applying a window permutation `π` to `[SL | SR]`. -/
def applyWindowRight {p : ℕ} {α : Type*} (π : Equiv.Perm (Bool × Fin p))
    (SL SR : Block p α) : Block p α :=
  fun s ↦
    let res := π.symm (true, s)
    if res.1 then SR res.2 else SL res.2

theorem applyWindowLeft_blockPairPerm {p : ℕ} {α : Type*} (σL σR : Equiv.Perm (Fin p))
    (SL SR : Block p α) (s : Fin p) :
    applyWindowLeft (blockPairPerm σL σR) SL SR s = SL (σL.symm s) := by
  unfold applyWindowLeft
  simp

theorem applyWindowRight_blockPairPerm {p : ℕ} {α : Type*} (σL σR : Equiv.Perm (Fin p))
    (SL SR : Block p α) (s : Fin p) :
    applyWindowRight (blockPairPerm σL σR) SL SR s = SR (σR.symm s) := by
  unfold applyWindowRight
  simp

theorem applyWindowLeft_one {p : ℕ} {α : Type*} (SL SR : Block p α) :
    applyWindowLeft (1 : Equiv.Perm (Bool × Fin p)) SL SR = SL := by
  funext s; rfl

theorem applyWindowRight_one {p : ℕ} {α : Type*} (SL SR : Block p α) :
    applyWindowRight (1 : Equiv.Perm (Bool × Fin p)) SL SR = SR := by
  funext s; rfl

private theorem applyWindowLeft_algo3SwapPerm {p q : ℕ} (i : Fin q) (t : ℕ)
    (SL SR : Block p (Fin q))
    (htL : t ≤ countPred (fun r ↦ decide (i < SL r)))
    (htR : t ≤ blockCount i SR) (s : Fin p) :
    let σL := sortBlockPerm (fun r ↦ decide (i < SL r))
    applyWindowLeft (algo3SwapPerm i t (le_trans htL (countPred_le _)) SL SR) SL SR s =
      if (σL s).val < t then i else SL s := by
  intro σL
  unfold applyWindowLeft
  rw [algo3SwapPerm_symm, algo3SwapPerm_false]
  split_ifs with hlt
  · dsimp only
    set σR := sortBlockPerm (fun r ↦ decide (SR r = i))
    have hcntR : countPred (fun r ↦ decide (SR r = i)) = blockCount i SR := by
      rw [countPred_eq_card, blockCount_eq_card]
      refine congrArg Finset.card ?_
      ext r; simp
    have hlt_σL : (σL s).val < t := hlt
    have hltR : (σR (σR.symm (σL s))).val < countPred (fun r ↦ decide (SR r = i)) := by
      rw [Equiv.apply_symm_apply, hcntR]; omega
    have hpred := (sortBlockPerm_lt_iff (fun r ↦ decide (SR r = i)) (σR.symm (σL s))).mp hltR
    simpa using hpred
  · rfl

private theorem applyWindowRight_algo3SwapPerm_lt {p q : ℕ} (i : Fin q) (t : ℕ)
    (SL SR : Block p (Fin q))
    (htL : t ≤ countPred (fun r ↦ decide (i < SL r))) (s : Fin p)
    (hlt : (sortBlockPerm (fun r ↦ decide (SR r = i)) s).val < t) :
    i < applyWindowRight (algo3SwapPerm i t (le_trans htL (countPred_le _)) SL SR) SL SR s := by
  unfold applyWindowRight
  rw [algo3SwapPerm_symm, algo3SwapPerm_true]
  simp only [hlt, ↓reduceIte, Bool.false_eq_true]
  set σL := sortBlockPerm (fun r ↦ decide (i < SL r))
  set σR := sortBlockPerm (fun r ↦ decide (SR r = i))
  have hltL : (σL (σL.symm (σR s))).val < countPred (fun r ↦ decide (i < SL r)) := by
    rw [Equiv.apply_symm_apply]; omega
  have hpred := (sortBlockPerm_lt_iff (fun r ↦ decide (i < SL r)) (σL.symm (σR s))).mp hltL
  simpa using hpred

private theorem applyWindowRight_algo3SwapPerm_ge {p q : ℕ} (i : Fin q) (t : ℕ)
    (ht : t ≤ p) (SL SR : Block p (Fin q)) (s : Fin p)
    (hge : t ≤ (sortBlockPerm (fun r ↦ decide (SR r = i)) s).val) :
    applyWindowRight (algo3SwapPerm i t ht SL SR) SL SR s = SR s := by
  unfold applyWindowRight
  rw [algo3SwapPerm_symm, algo3SwapPerm_true]
  have hnot : ¬ (sortBlockPerm (fun r ↦ decide (SR r = i)) s).val < t := by omega
  simp [hnot]

private theorem blockCount_applyWindowLeft_lt {p q : ℕ} (i c : Fin q) (hc : c < i) (t : ℕ)
    (SL SR : Block p (Fin q))
    (htL : t ≤ countPred (fun r ↦ decide (i < SL r)))
    (htR : t ≤ blockCount i SR) :
    blockCount c (applyWindowLeft (algo3SwapPerm i t (le_trans htL (countPred_le _)) SL SR)
        SL SR) = blockCount c SL := by
  rw [blockCount_eq_card, blockCount_eq_card]
  congr 1; ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [applyWindowLeft_algo3SwapPerm i t SL SR htL htR s]
  split_ifs with hlt
  · have hltL : (sortBlockPerm (fun r ↦ decide (i < SL r)) s).val <
        countPred (fun r ↦ decide (i < SL r)) := lt_of_lt_of_le hlt htL
    have hgt : i < SL s := by
      have hpred := (sortBlockPerm_lt_iff (fun r ↦ decide (i < SL r)) s).mp hltL
      simpa using hpred
    constructor
    · intro h; exact absurd h (ne_of_gt hc)
    · intro h; rw [h] at hgt; exact absurd (lt_trans hc hgt) (lt_irrefl c)
  · rfl

private theorem blockCount_applyWindowRight_lt {p q : ℕ} (i c : Fin q) (hc : c < i) (t : ℕ)
    (SL SR : Block p (Fin q))
    (htL : t ≤ countPred (fun r ↦ decide (i < SL r)))
    (htR : t ≤ blockCount i SR) :
    blockCount c (applyWindowRight (algo3SwapPerm i t (le_trans htL (countPred_le _)) SL SR)
        SL SR) = blockCount c SR := by
  rw [blockCount_eq_card, blockCount_eq_card]
  congr 1; ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hlt : (sortBlockPerm (fun r ↦ decide (SR r = i)) s).val < t
  · have hgt := applyWindowRight_algo3SwapPerm_lt i t SL SR htL s hlt
    have hcntR : countPred (fun r ↦ decide (SR r = i)) = blockCount i SR := by
      rw [countPred_eq_card, blockCount_eq_card]
      refine congrArg Finset.card ?_
      ext r; simp
    have hSRi : SR s = i := by
      have hpred := (sortBlockPerm_lt_iff (fun r ↦ decide (SR r = i)) s).mp (by omega)
      simpa using hpred
    constructor
    · intro h; rw [h] at hgt; exact absurd (lt_trans hc hgt) (lt_irrefl c)
    · intro h; rw [hSRi] at h; exact absurd h (ne_of_gt hc)
  · rw [applyWindowRight_algo3SwapPerm_ge i t (le_trans htL (countPred_le _)) SL SR s (by omega)]

private theorem card_perm_lt_eq {p : ℕ} (σ : Equiv.Perm (Fin p)) (t : ℕ) (ht : t ≤ p) :
    (Finset.univ.filter fun s : Fin p ↦ (σ s).val < t).card = t := by
  have hbij : (Finset.univ.filter fun s : Fin p ↦ (σ s).val < t).card = (Finset.range t).card := by
    refine Finset.card_bij (fun s _ ↦ (σ s).val) ?_ ?_ ?_
    · intro s hs; exact Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
    · intro s₁ _ s₂ _ h; exact σ.injective (Fin.ext h)
    · intro m hm
      have hm_lt : m < t := Finset.mem_range.mp hm
      refine ⟨σ.symm ⟨m, lt_of_lt_of_le hm_lt ht⟩, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
      exact hm_lt
  rw [hbij, Finset.card_range]

private theorem blockCount_applyWindowLeft_eq {p q : ℕ} (i : Fin q) (t : ℕ)
    (SL SR : Block p (Fin q))
    (htL : t ≤ countPred (fun r ↦ decide (i < SL r)))
    (htR : t ≤ blockCount i SR) :
    blockCount i (applyWindowLeft (algo3SwapPerm i t (le_trans htL (countPred_le _)) SL SR)
        SL SR) = blockCount i SL + t := by
  set σL := sortBlockPerm (fun r ↦ decide (i < SL r))
  rw [blockCount_eq_card, blockCount_eq_card]
  have hunion : (Finset.univ.filter fun s : Fin p ↦
      applyWindowLeft (algo3SwapPerm i t (le_trans htL (countPred_le _)) SL SR) SL SR s = i) =
      (Finset.univ.filter fun s : Fin p ↦ SL s = i) ∪
        (Finset.univ.filter fun s : Fin p ↦ (σL s).val < t) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    rw [applyWindowLeft_algo3SwapPerm i t SL SR htL htR s]
    split_ifs with hlt
    · have hlt' : (σL s).val < t := hlt
      simp [hlt']
    · have hlt' : ¬ (σL s).val < t := hlt
      simp [hlt']
  have hdisj : Disjoint (Finset.univ.filter fun s : Fin p ↦ SL s = i)
      (Finset.univ.filter fun s : Fin p ↦ (σL s).val < t) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2
    have hgt : i < SL s := by
      have hpred := (sortBlockPerm_lt_iff (fun r ↦ decide (i < SL r)) s).mp
        (lt_of_lt_of_le hs2 htL)
      simpa using hpred
    rw [hs1] at hgt
    exact lt_irrefl i hgt
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    card_perm_lt_eq σL t (le_trans htL (countPred_le _))]

private theorem blockCount_applyWindowRight_eq {p q : ℕ} (i : Fin q) (t : ℕ)
    (SL SR : Block p (Fin q))
    (htL : t ≤ countPred (fun r ↦ decide (i < SL r)))
    (htR : t ≤ blockCount i SR) :
    blockCount i (applyWindowRight (algo3SwapPerm i t (le_trans htL (countPred_le _)) SL SR)
        SL SR) = blockCount i SR - t := by
  set σR := sortBlockPerm (fun r ↦ decide (SR r = i))
  have hcntR : countPred (fun r ↦ decide (SR r = i)) = blockCount i SR := by
    rw [countPred_eq_card, blockCount_eq_card]
    refine congrArg Finset.card ?_
    ext r; simp
  have hunion : (Finset.univ.filter fun s : Fin p ↦ SR s = i) =
      (Finset.univ.filter fun s : Fin p ↦
        applyWindowRight (algo3SwapPerm i t (le_trans htL (countPred_le _)) SL SR) SL SR s = i) ∪
        (Finset.univ.filter fun s : Fin p ↦ (σR s).val < t) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases hlt : (σR s).val < t
    · have hlt' : (sortBlockPerm (fun r ↦ decide (SR r = i)) s).val < t := hlt
      have hSRi : SR s = i := by
        have hpred := (sortBlockPerm_lt_iff (fun r ↦ decide (SR r = i)) s).mp (by omega)
        simpa using hpred
      simp [hlt, hSRi]
    · have hge' : t ≤ (sortBlockPerm (fun r ↦ decide (SR r = i)) s).val := by
        change ¬ (sortBlockPerm (fun r ↦ decide (SR r = i)) s).val < t at hlt; omega
      rw [applyWindowRight_algo3SwapPerm_ge i t (le_trans htL (countPred_le _)) SL SR s hge']
      simp [hlt]
  have hdisj : Disjoint (Finset.univ.filter fun s : Fin p ↦
        applyWindowRight (algo3SwapPerm i t (le_trans htL (countPred_le _)) SL SR) SL SR s = i)
      (Finset.univ.filter fun s : Fin p ↦ (σR s).val < t) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2
    have hgt := applyWindowRight_algo3SwapPerm_lt i t SL SR htL s hs2
    rw [hs1] at hgt
    exact lt_irrefl i hgt
  have hcard : blockCount i SR =
      blockCount i (applyWindowRight (algo3SwapPerm i t (le_trans htL (countPred_le _)) SL SR)
        SL SR) + t := by
    rw [blockCount_eq_card, blockCount_eq_card, hunion, Finset.card_union_of_disjoint hdisj,
      card_perm_lt_eq σR t (le_trans htL (countPred_le _))]
  omega

theorem blockCount_applyWindowLeft_blockPairPerm {p : ℕ} {α : Type*} [DecidableEq α]
    (σL σR : Equiv.Perm (Fin p)) (SL SR : Block p α) (c : α) :
    blockCount c (applyWindowLeft (blockPairPerm σL σR) SL SR) = blockCount c SL := by
  rw [blockCount_eq_card, blockCount_eq_card]
  refine Finset.card_bij (fun s _ ↦ σL.symm s) ?_ ?_ ?_
  · intro s hs
    simp only [applyWindowLeft, blockPairPerm_symm, blockPairPerm_false, Bool.false_eq_true,
      ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact hs
  · intro _ _ _ _ h; exact σL.symm.injective h
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine ⟨σL s, ?_, Equiv.symm_apply_apply σL s⟩
    simp only [applyWindowLeft, blockPairPerm_symm, blockPairPerm_false, Bool.false_eq_true,
      ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
    exact hs

theorem blockCount_applyWindowRight_blockPairPerm {p : ℕ} {α : Type*} [DecidableEq α]
    (σL σR : Equiv.Perm (Fin p)) (SL SR : Block p α) (c : α) :
    blockCount c (applyWindowRight (blockPairPerm σL σR) SL SR) = blockCount c SR := by
  rw [blockCount_eq_card, blockCount_eq_card]
  refine Finset.card_bij (fun s _ ↦ σR.symm s) ?_ ?_ ?_
  · intro s hs
    simp only [applyWindowRight, blockPairPerm_symm, blockPairPerm_true,
      ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact hs
  · intro _ _ _ _ h; exact σR.symm.injective h
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine ⟨σR s, ?_, Equiv.symm_apply_apply σR s⟩
    simp only [applyWindowRight, blockPairPerm_symm, blockPairPerm_true,
      ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
    exact hs

/-! ### Algorithm 4 -/

private noncomputable def singleBlockRearrangePerm {k p q : ℕ} (C P : Config k p (Fin q)) :
    Equiv.Perm (Fin k × Fin p) where
  toFun pos := (pos.1, rearrangeBlockPerm (C pos.1) (P pos.1) pos.2)
  invFun pos := (pos.1, (rearrangeBlockPerm (C pos.1) (P pos.1)).symm pos.2)
  left_inv pos := by simp
  right_inv pos := by simp

/-- One round permutation of Algorithm 4 at round index `r` for
requirements `req` and optional Problem P3 target `target`. For `k ≥ 2`, applies Algorithm 3 in
parallel to the `k / 2` disjoint active windows; for `k = 1`,
performs only in-block pattern rearrangement when `target = some P`. -/
noncomputable def algo4RoundPerm {k p q : ℕ} (req : Fin q → Fin k → ℕ)
    (target : Option (Config k p (Fin q))) (r : ℕ) (C : Config k p (Fin q)) :
    Equiv.Perm (Fin k × Fin p) :=
  if 2 ≤ k then
    roundPerm r fun m ↦
      algo3WindowPerm
        (fun i ↦ req i (windowLeft r m))
        (fun i ↦ req i (windowRight r m))
        (target.map fun P ↦ (P (windowLeft r m), P (windowRight r m)))
        (C (windowLeft r m)) (C (windowRight r m))
  else
    match target with
    | some P => singleBlockRearrangePerm C P
    | none => 1

/-- Configuration after one round of Algorithm 4. -/
noncomputable def algo4Step {k p q : ℕ} (req : Fin q → Fin k → ℕ)
    (target : Option (Config k p (Fin q))) (r : ℕ) (C : Config k p (Fin q)) :
    Config k p (Fin q) :=
  applyPerm (algo4RoundPerm req target r C) C

/-- Configuration after `t` rounds of Algorithm 4 starting from round offset `r₀`. -/
noncomputable def algo4RunFrom {k p q : ℕ} (req : Fin q → Fin k → ℕ)
    (target : Option (Config k p (Fin q))) (r₀ : ℕ) (C : Config k p (Fin q)) :
    ℕ → Config k p (Fin q)
  | 0 => C
  | t + 1 => algo4Step req target (r₀ + t) (algo4RunFrom req target r₀ C t)

/-- Configuration after `t` rounds of Algorithm 4 starting at offset 0. -/
noncomputable def algo4Run {k p q : ℕ} (req : Fin q → Fin k → ℕ)
    (target : Option (Config k p (Fin q))) (C : Config k p (Fin q)) (t : ℕ) :
    Config k p (Fin q) :=
  algo4RunFrom req target 0 C t

@[simp]
theorem algo4RunFrom_zero {k p q : ℕ} (req : Fin q → Fin k → ℕ)
    (target : Option (Config k p (Fin q))) (r₀ : ℕ) (C : Config k p (Fin q)) :
    algo4RunFrom req target r₀ C 0 = C := by rfl

@[simp]
theorem algo4RunFrom_succ {k p q : ℕ} (req : Fin q → Fin k → ℕ)
    (target : Option (Config k p (Fin q))) (r₀ : ℕ) (C : Config k p (Fin q)) (t : ℕ) :
    algo4RunFrom req target r₀ C (t + 1) =
      algo4Step req target (r₀ + t) (algo4RunFrom req target r₀ C t) := by rfl

theorem algo4RunFrom_add {k p q : ℕ} (req : Fin q → Fin k → ℕ)
    (target : Option (Config k p (Fin q))) (r₀ : ℕ) (C : Config k p (Fin q)) (a b : ℕ) :
    algo4RunFrom req target r₀ C (a + b) =
      algo4RunFrom req target (r₀ + a) (algo4RunFrom req target r₀ C a) b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, algo4RunFrom_succ, ih, algo4RunFrom_succ, Nat.add_assoc]

theorem algo4Run_eq {k p q : ℕ} (req : Fin q → Fin k → ℕ)
    (target : Option (Config k p (Fin q))) (C : Config k p (Fin q)) (t : ℕ) :
    algo4Run req target C t = algo4RunFrom req target 0 C t := by rfl

theorem algo4Step_eq_applyPerm {k p q : ℕ} (req : Fin q → Fin k → ℕ)
    (target : Option (Config k p (Fin q))) (r : ℕ) (C : Config k p (Fin q)) :
    algo4Step req target r C = applyPerm (algo4RoundPerm req target r C) C := by rfl

theorem algo4RoundPerm_of_ge_two {k p q : ℕ} (hk2 : 2 ≤ k) (req : Fin q → Fin k → ℕ)
    (target : Option (Config k p (Fin q))) (r : ℕ) (C : Config k p (Fin q)) :
    algo4RoundPerm req target r C =
      roundPerm r fun m ↦
        algo3WindowPerm
          (fun i ↦ req i (windowLeft r m))
          (fun i ↦ req i (windowRight r m))
          (target.map fun P ↦ (P (windowLeft r m), P (windowRight r m)))
          (C (windowLeft r m)) (C (windowRight r m)) := by
  unfold algo4RoundPerm
  simp [hk2]

theorem algo4RoundPerm_lt_two_none {k p q : ℕ} (hk : ¬ 2 ≤ k) (req : Fin q → Fin k → ℕ)
    (r : ℕ) (C : Config k p (Fin q)) :
    algo4RoundPerm req none r C = 1 := by
  unfold algo4RoundPerm
  simp [hk]

theorem algo4Step_lt_two_some {k p q : ℕ} (hk : ¬ 2 ≤ k) (req : Fin q → Fin k → ℕ)
    (P : Config k p (Fin q)) (r : ℕ) (C : Config k p (Fin q)) (j : Fin k) (s : Fin p) :
    algo4Step req (some P) r C j s = C j ((rearrangeBlockPerm (C j) (P j)).symm s) := by
  unfold algo4Step algo4RoundPerm
  simp only [hk, ↓reduceIte, applyPerm_apply]
  rfl

theorem algo4RoundPerm_lt_two_some_self {k p q : ℕ} (hk : ¬ 2 ≤ k) (req : Fin q → Fin k → ℕ)
    (P : Config k p (Fin q)) (r : ℕ) :
    algo4RoundPerm req (some P) r P = 1 := by
  unfold algo4RoundPerm
  simp only [hk, ↓reduceIte]
  refine Equiv.ext fun ⟨j, s⟩ ↦ ?_
  change (j, rearrangeBlockPerm (P j) (P j) s) = (j, s)
  rw [rearrangeBlockPerm_self]
  rfl

/-- Every round of Algorithm 4 is a collision-free local move. -/
theorem algo4RoundPerm_isLocalMove {k p q : ℕ} (req : Fin q → Fin k → ℕ)
    (target : Option (Config k p (Fin q))) (r : ℕ) (C : Config k p (Fin q)) :
    IsLocalMove (algo4RoundPerm req target r C) := by
  unfold algo4RoundPerm
  split_ifs with hk2
  · exact roundPerm_isLocalMove r _
  · cases target with
    | none =>
      rw [isLocalMove_iff]
      intro pos
      exact adjacentOrSame_refl pos.1
    | some P =>
      rw [isLocalMove_iff]
      intro pos
      exact adjacentOrSame_refl pos.1

theorem totalCount_algo4Step {k p q : ℕ} (req : Fin q → Fin k → ℕ)
    (target : Option (Config k p (Fin q))) (r : ℕ) (c : Fin q) (C : Config k p (Fin q)) :
    totalCount c (algo4Step req target r C) = totalCount c C :=
  totalCount_applyPerm _ c C

theorem totalCount_algo4RunFrom {k p q : ℕ} (req : Fin q → Fin k → ℕ)
    (target : Option (Config k p (Fin q))) (r₀ : ℕ) (c : Fin q) (C : Config k p (Fin q)) (t : ℕ) :
    totalCount c (algo4RunFrom req target r₀ C t) = totalCount c C := by
  induction t with
  | zero => rfl
  | succ t ih => rw [algo4RunFrom_succ, totalCount_algo4Step, ih]

theorem applyPerm_roundPerm_windowLeft {k p : ℕ} {α : Type*} (r : ℕ)
    (wPerm : Fin (k / 2) → Equiv.Perm (Bool × Fin p)) (C : Config k p α) (m : Fin (k / 2)) :
    applyPerm (roundPerm r wPerm) C (windowLeft r m) =
      applyWindowLeft (wPerm m) (C (windowLeft r m)) (C (windowRight r m)) := by
  funext s
  rw [applyPerm_apply, roundPerm_symm_windowLeft]
  unfold applyWindowLeft
  dsimp only
  cases ((wPerm m).symm (false, s)).1 <;> simp

theorem applyPerm_roundPerm_windowRight {k p : ℕ} {α : Type*} (r : ℕ)
    (wPerm : Fin (k / 2) → Equiv.Perm (Bool × Fin p)) (C : Config k p α) (m : Fin (k / 2)) :
    applyPerm (roundPerm r wPerm) C (windowRight r m) =
      applyWindowRight (wPerm m) (C (windowLeft r m)) (C (windowRight r m)) := by
  funext s
  rw [applyPerm_apply, roundPerm_symm_windowRight]
  unfold applyWindowRight
  dsimp only
  cases ((wPerm m).symm (true, s)).1 <;> simp

theorem applyPerm_roundPerm_outside {k p : ℕ} {α : Type*} (r : ℕ)
    (wPerm : Fin (k / 2) → Equiv.Perm (Bool × Fin p)) (C : Config k p α) {j : Fin k}
    (hj : ¬ relOffset r j < 2 * (k / 2)) :
    applyPerm (roundPerm r wPerm) C j = C j := by
  funext s
  rw [applyPerm_apply, roundPerm_symm_outside r wPerm hj s]

theorem algo3WindowPerm_of_none {p q : ℕ} {reqL reqR : Fin q → ℕ}
    {target : Option (Block p (Fin q) × Block p (Fin q))} {SL SR : Block p (Fin q)}
    (hfm : firstMismatch reqL reqR SL SR = none) :
    algo3WindowPerm reqL reqR target SL SR =
      match target with
      | some (PL, PR) => blockPairPerm (rearrangeBlockPerm SL PL) (rearrangeBlockPerm SR PR)
      | none => 1 := by
  unfold algo3WindowPerm
  rw [hfm]
  rfl

theorem algo3WindowPerm_of_ge {p q : ℕ} {reqL reqR : Fin q → ℕ}
    {SL SR : Block p (Fin q)} (hge : ∀ i : Fin q, reqL i ≤ blockCount i SL) :
    algo3WindowPerm reqL reqR none SL SR = 1 := by
  unfold algo3WindowPerm
  cases hfm : firstMismatch reqL reqR SL SR with
  | none => rfl
  | some i =>
    have hnot : ¬ blockCount i SL < reqL i := by have := hge i; omega
    simp [hnot]

/-! ### Two-colour projection and exact count-level coupling -/

/-- Collapse colour `i` to `blue` and every other colour to `red`. -/
def projColour {k p q : ℕ} (i : Fin q) (C : Config k p (Fin q)) : Config k p TwoColour :=
  fun j r ↦ if C j r = i then TwoColour.blue else TwoColour.red

theorem blueCount_projColour {k p q : ℕ} (i : Fin q) (C : Config k p (Fin q)) (j : Fin k) :
    blueCount (projColour i C j) = blockCount i (C j) := by
  rw [blueCount_eq_card, blockCount_eq_card]
  congr 1; ext s
  simp [projColour]

theorem totalBlue_projColour {k p q : ℕ} (i : Fin q) (C : Config k p (Fin q)) :
    totalBlue (projColour i C) = totalCount i C := by
  rw [totalBlue_eq_sum, totalCount_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ blueCount_projColour i C j

theorem req_le_of_sum_le {k p q : ℕ} {req : Fin q → Fin k → ℕ}
    (hsum : ∀ j : Fin k, ∑ c : Fin q, req c j ≤ p) (i : Fin q) (j : Fin k) :
    req i j ≤ p :=
  le_trans (Finset.single_le_sum (f := fun c ↦ req c j) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ i)) (hsum j)

private theorem transferAmount_congr {p : ℕ} (cap reqL : ℕ)
    {SL₁ SR₁ SL₂ SR₂ : Block p TwoColour}
    (hL : blueCount SL₁ = blueCount SL₂) (hR : blueCount SR₁ = blueCount SR₂) :
    transferAmount cap reqL SL₁ SR₁ = transferAmount cap reqL SL₂ SR₂ := by
  by_cases h : blueCount SL₁ < reqL
  · have h2 : blueCount SL₂ < reqL := by omega
    rw [transferAmount_of_lt cap reqL SL₁ SR₁ h, transferAmount_of_lt cap reqL SL₂ SR₂ h2, hL, hR]
  · rw [transferAmount_eq_zero_of_ge cap reqL SL₁ SR₁ (by omega),
      transferAmount_eq_zero_of_ge cap reqL SL₂ SR₂ (by omega)]

private theorem cappedStep_blueCount_congr {k p : ℕ} (cap : ℕ) (nb : Fin k → ℕ)
    (hnb : ∀ j, nb j ≤ p) (r : ℕ) {C₁ C₂ : Config k p TwoColour}
    (heq : ∀ j : Fin k, blueCount (C₁ j) = blueCount (C₂ j)) :
    ∀ j : Fin k, blueCount (cappedStep cap nb hnb r C₁ j) =
      blueCount (cappedStep cap nb hnb r C₂ j) := by
  intro j
  by_cases hlt : relOffset r j < 2 * (k / 2)
  · set m : Fin (k / 2) := ⟨relOffset r j / 2, by omega⟩
    by_cases heven : relOffset r j % 2 = 0
    · have hj : j = windowLeft r m := (windowLeft_eq_of_relOffset r hlt heven).symm
      rw [hj, blueCount_cappedStep_windowLeft, blueCount_cappedStep_windowLeft, heq,
        transferAmount_congr cap _ (heq _) (heq _)]
    · have hodd : relOffset r j % 2 = 1 := by omega
      have hj : j = windowRight r m := (windowRight_eq_of_relOffset r hlt hodd).symm
      rw [hj, blueCount_cappedStep_windowRight, blueCount_cappedStep_windowRight, heq,
        transferAmount_congr cap _ (heq _) (heq _)]
  · rw [blueCount_cappedStep_outside cap nb hnb r C₁ hlt,
      blueCount_cappedStep_outside cap nb hnb r C₂ hlt, heq]

private theorem countPred_gt_ge_deficit {p q : ℕ} (reqL : Fin q → ℕ)
    (hsum : ∑ c : Fin q, reqL c ≤ p) (SL : Block p (Fin q)) (i : Fin q)
    (hpref : ∀ ℓ : Fin q, ℓ < i → blockCount ℓ SL = reqL ℓ) :
    reqL i - blockCount i SL ≤ countPred (fun r ↦ decide (i < SL r)) := by
  have hcnt_gt : countPred (fun r ↦ decide (i < SL r)) =
      ∑ c : Fin q with i < c, blockCount c SL := by
    rw [countPred_eq_card]
    have hbi : (Finset.univ.filter fun r : Fin p ↦ decide (i < SL r) = true) =
        (Finset.univ.filter fun c : Fin q ↦ i < c).biUnion
          (fun c ↦ Finset.univ.filter fun r : Fin p ↦ SL r = c) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.mem_biUnion]
      exact ⟨fun h ↦ ⟨SL r, h, rfl⟩, fun ⟨c, hc, heq⟩ ↦ by rwa [heq]⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun c _ ↦ (blockCount_eq_card c SL).symm
    · intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro r h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  have hpart_SL : (∑ c : Fin q with c ≤ i, blockCount c SL) +
      (∑ c : Fin q with i < c, blockCount c SL) = p := by
    rw [← Finset.sum_union]
    · have huniv : (Finset.univ.filter fun c : Fin q ↦ c ≤ i) ∪
          (Finset.univ.filter fun c : Fin q ↦ i < c) = Finset.univ := by
        ext c; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact le_or_gt c i
      rw [huniv, sum_blockCount_eq]
    · rw [Finset.disjoint_left]
      intro c h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl c)
  have hsplit_le : ∀ f : Fin q → ℕ,
      (∑ c : Fin q with c ≤ i, f c) = (∑ c : Fin q with c < i, f c) + f i := by
    intro f
    have hset : (Finset.univ.filter fun c : Fin q ↦ c ≤ i) =
        insert i (Finset.univ.filter fun c : Fin q ↦ c < i) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun h ↦ eq_or_lt_of_le h, fun h ↦ by rcases h with rfl | h <;> omega⟩
    have hnot : i ∉ Finset.univ.filter fun c : Fin q ↦ c < i := by simp
    rw [hset, Finset.sum_insert hnot, add_comm]
  have hreq_le : (∑ c : Fin q with c ≤ i, reqL c) ≤ p :=
    le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) hsum
  have hpref_sum : (∑ c : Fin q with c < i, blockCount c SL) =
      ∑ c : Fin q with c < i, reqL c :=
    Finset.sum_congr rfl fun c hc ↦ hpref c (Finset.mem_filter.mp hc).2
  rw [hcnt_gt]
  rw [hsplit_le (fun c ↦ blockCount c SL), hpref_sum] at hpart_SL
  rw [hsplit_le reqL] at hreq_le
  omega

private theorem algo4Step_preserves_and_couples {k p q : ℕ} (hk2 : 2 ≤ k)
    (req : Fin q → Fin k → ℕ) (hsum : ∀ j : Fin k, ∑ c : Fin q, req c j ≤ p)
    (target : Option (Config k p (Fin q))) (r : ℕ) (C : Config k p (Fin q))
    (i : Fin q) (hi : i.val + 1 < q)
    (hpref : ∀ ℓ : Fin q, ℓ < i → ∀ j : Fin k, blockCount ℓ (C j) = req ℓ j) :
    (∀ ℓ : Fin q, ℓ < i → ∀ j : Fin k, blockCount ℓ (algo4Step req target r C j) = req ℓ j) ∧
      (∀ j : Fin k, blockCount i (algo4Step req target r C j) =
        blueCount (cappedStep p (req i) (req_le_of_sum_le hsum i) r (projColour i C) j)) := by
  have hstep_eq : algo4Step req target r C =
      applyPerm (roundPerm r fun m ↦
        algo3WindowPerm
          (fun c ↦ req c (windowLeft r m))
          (fun c ↦ req c (windowRight r m))
          (target.map fun P ↦ (P (windowLeft r m), P (windowRight r m)))
          (C (windowLeft r m)) (C (windowRight r m))) C := by
    rw [algo4Step_eq_applyPerm, algo4RoundPerm_of_ge_two hk2]
  have hwin : ∀ m : Fin (k / 2),
      let jL := windowLeft r m
      let jR := windowRight r m
      let w := algo3WindowPerm (fun c ↦ req c jL) (fun c ↦ req c jR)
        (target.map fun P ↦ (P jL, P jR)) (C jL) (C jR)
      (∀ ℓ : Fin q, ℓ < i →
        blockCount ℓ (applyWindowLeft w (C jL) (C jR)) = req ℓ jL ∧
        blockCount ℓ (applyWindowRight w (C jL) (C jR)) = req ℓ jR) ∧
      blockCount i (applyWindowLeft w (C jL) (C jR)) =
        blockCount i (C jL) + transferAmount p (req i jL) (projColour i C jL) (projColour i C jR) ∧
      blockCount i (applyWindowRight w (C jL) (C jR)) =
        blockCount i (C jR) -
          transferAmount p (req i jL) (projColour i C jL) (projColour i C jR) := by
    intro m jL jR w
    unfold w algo3WindowPerm
    cases hfm : firstMismatch (fun c ↦ req c jL) (fun c ↦ req c jR) (C jL) (C jR) with
    | none =>
      have hall := (firstMismatch_eq_none_iff _ _ _ _).mp hfm
      have hi_eq := hall i hi
      have htr0 : transferAmount p (req i jL) (projColour i C jL) (projColour i C jR) = 0 := by
        apply transferAmount_eq_zero_of_ge
        rw [blueCount_projColour, hi_eq.1]
      rw [htr0, Nat.add_zero, Nat.sub_zero]
      cases target with
      | none =>
        refine ⟨fun ℓ hℓ ↦ ?_, rfl, rfl⟩
        exact ⟨hpref ℓ hℓ jL, hpref ℓ hℓ jR⟩
      | some P =>
        simp only [Option.map_some]
        refine ⟨fun ℓ hℓ ↦ ?_, ?_, ?_⟩
        · rw [blockCount_applyWindowLeft_blockPairPerm, blockCount_applyWindowRight_blockPairPerm]
          exact ⟨hpref ℓ hℓ jL, hpref ℓ hℓ jR⟩
        · exact blockCount_applyWindowLeft_blockPairPerm _ _ _ _ i
        · exact blockCount_applyWindowRight_blockPairPerm _ _ _ _ i
    | some c =>
      dsimp only
      obtain ⟨hc_lt, hmis, hprev⟩ := (firstMismatch_eq_some_iff _ _ _ _ c).mp hfm
      have hi_le_c : i ≤ c := by
        by_contra hlt
        have hc_lt_i : c < i := not_le.mp hlt
        have h1 := hpref c hc_lt_i jL
        have h2 := hpref c hc_lt_i jR
        rcases hmis with hne | hne <;> exact hne (by assumption)
      rcases eq_or_lt_of_le hi_le_c with rfl | hi_lt_c
      · split_ifs with hdef
        · set predL : Fin p → Bool := fun s ↦ decide (i < C jL s)
          set t := min (req i jL - blockCount i (C jL))
            (min (countPred predL) (blockCount i (C jR)))
          have htL : t ≤ countPred predL := by omega
          have htR : t ≤ blockCount i (C jR) := by omega
          have hdef_le : req i jL - blockCount i (C jL) ≤ countPred predL :=
            countPred_gt_ge_deficit (fun x ↦ req x jL) (hsum jL) (C jL) i
              (fun ℓ hℓ ↦ hpref ℓ hℓ jL)
          have ht_eq : t = transferAmount p (req i jL) (projColour i C jL) (projColour i C jR) := by
            rw [transferAmount_of_lt p (req i jL) _ _ (by rw [blueCount_projColour]; exact hdef),
              blueCount_projColour, blueCount_projColour]
            have hle_p : blockCount i (C jR) ≤ p := blockCount_le i (C jR)
            dsimp only [t]
            omega
          refine ⟨fun ℓ hℓ ↦ ?_, ?_, ?_⟩
          · rw [blockCount_applyWindowLeft_lt i ℓ hℓ t (C jL) (C jR) htL htR,
              blockCount_applyWindowRight_lt i ℓ hℓ t (C jL) (C jR) htL htR]
            exact ⟨hpref ℓ hℓ jL, hpref ℓ hℓ jR⟩
          · rw [blockCount_applyWindowLeft_eq i t (C jL) (C jR) htL htR, ht_eq]
          · rw [blockCount_applyWindowRight_eq i t (C jL) (C jR) htL htR, ht_eq]
        · have htr0 : transferAmount p (req i jL) (projColour i C jL) (projColour i C jR) = 0 := by
            apply transferAmount_eq_zero_of_ge
            rw [blueCount_projColour]; omega
          rw [htr0, Nat.add_zero, Nat.sub_zero]
          refine ⟨fun ℓ hℓ ↦ ?_, rfl, rfl⟩
          exact ⟨hpref ℓ hℓ jL, hpref ℓ hℓ jR⟩
      · have hi_eq := hprev i hi_lt_c
        have htr0 : transferAmount p (req i jL) (projColour i C jL) (projColour i C jR) = 0 := by
          apply transferAmount_eq_zero_of_ge
          rw [blueCount_projColour, hi_eq.1]
        rw [htr0, Nat.add_zero, Nat.sub_zero]
        split_ifs with hdef
        · set predL : Fin p → Bool := fun s ↦ decide (c < C jL s)
          set t := min (req c jL - blockCount c (C jL))
            (min (countPred predL) (blockCount c (C jR)))
          have htL : t ≤ countPred predL := by omega
          have htR : t ≤ blockCount c (C jR) := by omega
          refine ⟨fun ℓ hℓ ↦ ?_, ?_, ?_⟩
          · rw [blockCount_applyWindowLeft_lt c ℓ (lt_trans hℓ hi_lt_c) t (C jL) (C jR) htL htR,
              blockCount_applyWindowRight_lt c ℓ (lt_trans hℓ hi_lt_c) t (C jL) (C jR) htL htR]
            exact ⟨hpref ℓ hℓ jL, hpref ℓ hℓ jR⟩
          · exact blockCount_applyWindowLeft_lt c i hi_lt_c t (C jL) (C jR) htL htR
          · exact blockCount_applyWindowRight_lt c i hi_lt_c t (C jL) (C jR) htL htR
        · refine ⟨fun ℓ hℓ ↦ ?_, rfl, rfl⟩
          exact ⟨hpref ℓ hℓ jL, hpref ℓ hℓ jR⟩
  constructor
  · intro ℓ hℓ j
    rw [hstep_eq]
    by_cases hlt : relOffset r j < 2 * (k / 2)
    · set m : Fin (k / 2) := ⟨relOffset r j / 2, by omega⟩
      by_cases heven : relOffset r j % 2 = 0
      · have hj : j = windowLeft r m := (windowLeft_eq_of_relOffset r hlt heven).symm
        rw [hj, applyPerm_roundPerm_windowLeft]
        exact ((hwin m).1 ℓ hℓ).1
      · have hodd : relOffset r j % 2 = 1 := by omega
        have hj : j = windowRight r m := (windowRight_eq_of_relOffset r hlt hodd).symm
        rw [hj, applyPerm_roundPerm_windowRight]
        exact ((hwin m).1 ℓ hℓ).2
    · rw [applyPerm_roundPerm_outside r _ C hlt]
      exact hpref ℓ hℓ j
  · intro j
    rw [hstep_eq]
    by_cases hlt : relOffset r j < 2 * (k / 2)
    · set m : Fin (k / 2) := ⟨relOffset r j / 2, by omega⟩
      by_cases heven : relOffset r j % 2 = 0
      · have hj : j = windowLeft r m := (windowLeft_eq_of_relOffset r hlt heven).symm
        rw [hj, applyPerm_roundPerm_windowLeft, blueCount_cappedStep_windowLeft,
          blueCount_projColour]
        exact (hwin m).2.1
      · have hodd : relOffset r j % 2 = 1 := by omega
        have hj : j = windowRight r m := (windowRight_eq_of_relOffset r hlt hodd).symm
        rw [hj, applyPerm_roundPerm_windowRight, blueCount_cappedStep_windowRight,
          blueCount_projColour]
        exact (hwin m).2.2
    · rw [applyPerm_roundPerm_outside r _ C hlt,
        blueCount_cappedStep_outside p (req i) (req_le_of_sum_le hsum i) r (projColour i C) hlt,
        blueCount_projColour]

/-- Exact per-block count coupling across arbitrarily many rounds: once all colours `< i` have
converged in every block, colour `i` under Algorithm 4 evolves identically in per-block counts to
uncapped two-colour `cappedRunFrom p` on `projColour i C`. -/
theorem algo4RunFrom_projColour_blueCount {k p q : ℕ} (hk2 : 2 ≤ k)
    (req : Fin q → Fin k → ℕ) (hsum : ∀ j : Fin k, ∑ c : Fin q, req c j ≤ p)
    (target : Option (Config k p (Fin q))) (r₀ : ℕ) (C : Config k p (Fin q))
    (i : Fin q) (hi : i.val + 1 < q)
    (hpref : ∀ ℓ : Fin q, ℓ < i → ∀ j : Fin k, blockCount ℓ (C j) = req ℓ j) (t : ℕ) :
    (∀ ℓ : Fin q, ℓ < i → ∀ j : Fin k,
      blockCount ℓ (algo4RunFrom req target r₀ C t j) = req ℓ j) ∧
    (∀ j : Fin k, blockCount i (algo4RunFrom req target r₀ C t j) =
      blueCount (cappedRunFrom p (req i) (req_le_of_sum_le hsum i) r₀ (projColour i C) t j)) := by
  induction t with
  | zero =>
    refine ⟨hpref, fun j ↦ ?_⟩
    rw [algo4RunFrom_zero, cappedRunFrom_zero, blueCount_projColour]
  | succ t ih =>
    obtain ⟨ih_pref, ih_cnt⟩ := ih
    rw [algo4RunFrom_succ, cappedRunFrom_succ]
    obtain ⟨h1, h2⟩ := algo4Step_preserves_and_couples hk2 req hsum target (r₀ + t)
      (algo4RunFrom req target r₀ C t) i hi ih_pref
    refine ⟨h1, fun j ↦ ?_⟩
    rw [h2 j]
    refine cappedStep_blueCount_congr p (req i) (req_le_of_sum_le hsum i) (r₀ + t) (fun j' ↦ ?_) j
    rw [blueCount_projColour]
    exact ih_cnt j'

end Papers.arxiv_1905_08856
