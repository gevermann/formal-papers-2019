module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pankaj K. Agarwal, Hsien-Chih Chang, Allen
   Xiao, "Efficient Algorithms for Geometric Partial Matching", arXiv:1903.09358,
   https://arxiv.org/abs/1903.09358. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.StateTransition.CostHoare
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_1903_09358.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 2: Minimum-Cost Partial Matchings via the Hungarian Algorithm

Formalization of Section 2 (`section:hung`, `main.tex` L416–L591) and Theorem 1.1
(`theorem:hung`, `main.tex` L348–L353) of `arXiv:1903.09358`.

## Main definitions

* `HungarianInv`: primal-dual partial-matching optimality invariant (Ramshaw–Tarjan).
* `LazyPot`: Vaidya-style batched potential representation `(γA, γB, δ)` without resetting `δ`
  across iterations (`main.tex` L560–L587).
* `hungarianPartialMatching`: full `k`-augmentation Hungarian algorithm as a
  `(multiBcpSpec Unit c).Client`, implementing one-time BCP initialization, lazy potential
  updates, and the rewinding mechanism (`main.tex` L535–L553).
* `hungarianBudget`: exact operation-level cost budget for preprocessing and `k` iterations.

## Main results

* `isMinCostPartialMatching_of_hungarianInv`: primal-dual optimality of partial matchings.
* `costHoare_hungarianPartialMatching`: correctness and exact `CostHoare` cost bound
  `B * (r + n + 5 * k^2 + 2 * k) + (4 * k^2 + 4 * k)` under any dynamic BCP charging at most `B`
  per operation.
* `theorem_hung`: Theorem 1.1 (`main.tex` L348–L353) — for planar point sets `A, B` of sizes at
  most `n` and `k ≤ min |A| |B|`, under any `O((log n)^d)` dynamic BCP (e.g. Kaplan et al.),
  a minimum-cost size-`k` matching is computed in `O((n + k^2) * (log n)^d)` time.
-/

public section

namespace Papers.arxiv_1903_09358

open Cslib.Algorithms.Lean.MaxFlow Cslib.DataStructure

/-! ### Primal-dual partial-matching optimality (Ramshaw–Tarjan) -/

section PrimalDual

variable {r n : ℕ}

/-- Primal-dual invariant for a minimum-cost partial matching (`main.tex` L458–L472):
feasibility, admissibility of `M`, and uniform extremal potentials `α` on unmatched `A`
and `β` on unmatched `B`. -/
structure HungarianInv (c : Fin r × Fin n → ℝ) (M : Finset (Fin r × Fin n))
    (πA : Fin r → ℝ) (πB : Fin n → ℝ) (α β : ℝ) : Prop where
  /-- `M` is a valid matching. -/
  isMatching : IsMatching (fun _ : Fin r × Fin n => true) M
  /-- Every edge has nonnegative reduced cost `c(a, b) - πA a + πB b ≥ 0`. -/
  feasible : ∀ a b, 0 ≤ c (a, b) - πA a + πB b
  /-- Every matched edge is admissible (`c_π = 0`). -/
  admissible : ∀ e ∈ M, c e - πA e.1 + πB e.2 = 0
  /-- Every unmatched left vertex has potential `α`. -/
  unmatchedA : ∀ a, a ∉ matchedLeft M → πA a = α
  /-- Every left vertex has potential at most `α`. -/
  matchedA_le : ∀ a, πA a ≤ α
  /-- Every unmatched right vertex has potential `β`. -/
  unmatchedB : ∀ b, b ∉ matchedRight M → πB b = β
  /-- Every right vertex has potential at least `β`. -/
  matchedB_ge : ∀ b, β ≤ πB b

/-- The empty matching with zero potentials satisfies `HungarianInv` for any nonnegative `c`. -/
theorem hungarianInv_empty {c : Fin r × Fin n → ℝ} (hc : ∀ e, 0 ≤ c e) :
    HungarianInv c ∅ (fun _ => 0) (fun _ => 0) 0 0 where
  isMatching := ⟨by simp, by simp, by simp⟩
  feasible a b := by simpa using hc (a, b)
  admissible _ he := by simp at he
  unmatchedA _ _ := rfl
  matchedA_le _ := le_rfl
  unmatchedB _ _ := rfl
  matchedB_ge _ := le_rfl

/-- Primal-dual optimality of partial matchings (Ramshaw–Tarjan [RT12], `main.tex` L472):
any matching `M` satisfying `HungarianInv` has minimum cost among all matchings of size `M.card`. -/
theorem isMinCostPartialMatching_of_hungarianInv {c : Fin r × Fin n → ℝ}
    {M : Finset (Fin r × Fin n)} {πA : Fin r → ℝ} {πB : Fin n → ℝ} {α β : ℝ}
    (h : HungarianInv c M πA πB α β) :
    IsMinCostPartialMatching c M.card M := by
  refine ⟨⟨h.isMatching, rfl⟩, fun M' ⟨hM', hcard'⟩ => ?_⟩
  have hsum_A : ∀ N : Finset (Fin r × Fin n), IsMatching (fun _ => true) N →
      ∑ e ∈ N, πA e.1 = ∑ a ∈ matchedLeft N, πA a :=
    fun N hN => hN.sum_fst_eq πA
  have hsum_B : ∀ N : Finset (Fin r × Fin n), IsMatching (fun _ => true) N →
      ∑ e ∈ N, πB e.2 = ∑ b ∈ matchedRight N, πB b :=
    fun N hN => hN.sum_snd_eq πB
  have hM_cost : matchingCost c M =
      ∑ a ∈ matchedLeft M, πA a - ∑ b ∈ matchedRight M, πB b := by
    unfold matchingCost
    have heq : ∑ e ∈ M, c e = ∑ e ∈ M, (πA e.1 - πB e.2) := by
      refine Finset.sum_congr rfl fun e he => ?_
      linarith [h.admissible e he]
    rw [heq, Finset.sum_sub_distrib, hsum_A M h.isMatching, hsum_B M h.isMatching]
  have hM'_cost : ∑ a ∈ matchedLeft M', πA a - ∑ b ∈ matchedRight M', πB b ≤
      matchingCost c M' := by
    unfold matchingCost
    rw [← hsum_A M' hM', ← hsum_B M' hM', ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    linarith [h.feasible e.1 e.2]
  have hleft_M : ∑ a ∈ matchedLeft M, (α - πA a) = ∑ a : Fin r, (α - πA a) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
    rw [h.unmatchedA a ha, sub_self]
  have hright_M : ∑ b ∈ matchedRight M, (πB b - β) = ∑ b : Fin n, (πB b - β) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
    rw [h.unmatchedB b hb, sub_self]
  have hleft_M' : ∑ a ∈ matchedLeft M', (α - πA a) ≤ ∑ a : Fin r, (α - πA a) :=
    Finset.sum_le_univ_sum_of_nonneg fun a => sub_nonneg.mpr (h.matchedA_le a)
  have hright_M' : ∑ b ∈ matchedRight M', (πB b - β) ≤ ∑ b : Fin n, (πB b - β) :=
    Finset.sum_le_univ_sum_of_nonneg fun b => sub_nonneg.mpr (h.matchedB_ge b)
  have hcardL_M : (matchedLeft M).card = M.card := card_matchedLeft h.isMatching
  have hcardR_M : (matchedRight M).card = M.card := card_matchedRight h.isMatching
  have hcardL_M' : (matchedLeft M').card = M.card := (card_matchedLeft hM').trans hcard'
  have hcardR_M' : (matchedRight M').card = M.card := (card_matchedRight hM').trans hcard'
  have hrewriteA : ∀ S : Finset (Fin r), S.card = M.card →
      ∑ a ∈ S, πA a = (M.card : ℝ) * α - ∑ a ∈ S, (α - πA a) := by
    intro S hS
    have : ∑ a ∈ S, (α - πA a) = (M.card : ℝ) * α - ∑ a ∈ S, πA a := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hS, nsmul_eq_mul]
    linarith
  have hrewriteB : ∀ S : Finset (Fin n), S.card = M.card →
      ∑ b ∈ S, πB b = (M.card : ℝ) * β + ∑ b ∈ S, (πB b - β) := by
    intro S hS
    have : ∑ b ∈ S, (πB b - β) = ∑ b ∈ S, πB b - (M.card : ℝ) * β := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hS, nsmul_eq_mul]
    linarith
  rw [hM_cost]
  linarith [hM'_cost, hrewriteA _ hcardL_M, hrewriteA _ hcardL_M',
    hrewriteB _ hcardR_M, hrewriteB _ hcardR_M', hleft_M, hright_M, hleft_M', hright_M']

end PrimalDual

/-! ### Lazy potentials and alternating-path augmentation -/

section LazyAndAugment

variable {r n : ℕ}

/-- Lazy potential state `(γA, γB, δ)` maintaining `π(v) = γ(v) + δ` for `v ∈ X` and
`π(v) = γ(v)` for `v ∉ X` (`main.tex` L560–L587). -/
@[ext]
structure LazyPot (r n : ℕ) where
  /-- Stored potentials on `Fin r`. -/
  γA : Fin r → ℝ
  /-- Stored potentials on `Fin n`. -/
  γB : Fin n → ℝ
  /-- Accumulated potential offset on reachable set `X`. -/
  δ : ℝ

/-- Initial zero lazy potential state. -/
def LazyPot.zero (r n : ℕ) : LazyPot r n where
  γA := fun _ => 0
  γB := fun _ => 0
  δ := 0

/-- True potential on `Fin r` relative to reachable subset `XA`. -/
def LazyPot.trueA (lp : LazyPot r n) (XA : Finset (Fin r)) (a : Fin r) : ℝ :=
  if a ∈ XA then lp.γA a + lp.δ else lp.γA a

/-- True potential on `Fin n` relative to reachable subset `XB`. -/
def LazyPot.trueB (lp : LazyPot r n) (XB : Finset (Fin n)) (b : Fin n) : ℝ :=
  if b ∈ XB then lp.γB b + lp.δ else lp.γB b

/-- Uniform offset invariance: for `a ∈ XA` and `b ∉ XB`, the BCP pair cost under stored
weights `γ` equals the true reduced cost plus `δ` (`main.tex` L575–L576). -/
theorem bcpPairCost_lazy_eq (c : Fin r × Fin n → ℝ) (lp : LazyPot r n)
    (XA : Finset (Fin r)) (XB : Finset (Fin n)) {a : Fin r} {b : Fin n}
    (ha : a ∈ XA) (hb : b ∉ XB) :
    bcpPairCost c lp.γA lp.γB a b =
      (c (a, b) - lp.trueA XA a + lp.trueB XB b) + lp.δ := by
  simp only [bcpPairCost_eq, LazyPot.trueA, LazyPot.trueB, ha, hb, ↓reduceIte]
  ring

/-- Helper returning the left mate of `b` in matching `M`, if any. -/
def mateOfB (M : Finset (Fin r × Fin n)) (b : Fin n) : Option (Fin r) :=
  (List.finRange r).find? fun a => decide ((a, b) ∈ M)

private theorem mateOfB_eq_some_iff {M : Finset (Fin r × Fin n)}
    (hM : IsMatching (fun _ => true) M) {b : Fin n} {a : Fin r} :
    mateOfB M b = some a ↔ (a, b) ∈ M := by
  unfold mateOfB
  constructor
  · intro h
    exact of_decide_eq_true (List.find?_some (p := fun x => decide ((x, b) ∈ M)) h)
  · intro hab
    cases hfind : (List.finRange r).find? (fun x => decide ((x, b) ∈ M)) with
    | none =>
      have hnone := List.find?_eq_none.mp hfind a (List.mem_finRange a)
      exact absurd (decide_eq_true hab) hnone
    | some a' =>
      have ha' : (a', b) ∈ M :=
        of_decide_eq_true (List.find?_some (p := fun x => decide ((x, b) ∈ M)) hfind)
      rw [hM.2.2 a' a b ha' hab]

private theorem mateOfB_eq_none_iff {M : Finset (Fin r × Fin n)} {b : Fin n} :
    mateOfB M b = none ↔ b ∉ matchedRight M := by
  unfold mateOfB
  rw [List.find?_eq_none, mem_matchedRight]
  simp only [List.mem_finRange, true_implies, decide_eq_true_eq, not_exists]

/-- Inductive witness that `p` is an admissible `M`-alternating path of non-matching edges
from an unmatched root `root` to `a`, with all left endpoints in `XA` and right endpoints in `XB`,
and with `a` (and every subsequent matched vertex) distinct from earlier vertices of `p`. -/
inductive IsAltPathTo (c : Fin r × Fin n → ℝ) (M : Finset (Fin r × Fin n))
    (πA : Fin r → ℝ) (πB : Fin n → ℝ) :
    Finset (Fin r) → Finset (Fin n) → Fin r → Fin r → List (Fin r × Fin n) → Prop
  | root {XA XB} {a : Fin r} (ha : a ∈ XA) (hfree : a ∉ matchedLeft M) :
      IsAltPathTo c M πA πB XA XB a a []
  | step {XA XB} {a aPrev root : Fin r} {bPrev : Fin n} {rest : List (Fin r × Fin n)}
      (ha : a ∈ XA) (hb : bPrev ∈ XB)
      (hMab : (a, bPrev) ∈ M)
      (hadm : c (aPrev, bPrev) - πA aPrev + πB bPrev = 0)
      (ha_fresh : ∀ e ∈ rest, e.1 ≠ a)
      (hb_fresh : ∀ e ∈ rest, e.2 ≠ bPrev)
      (hroot_ne : a ≠ root)
      (hrest : IsAltPathTo c M πA πB (XA.erase a) (XB.erase bPrev) aPrev root rest) :
      IsAltPathTo c M πA πB XA XB a root ((aPrev, bPrev) :: rest)

private theorem IsAltPathTo.mono {c : Fin r × Fin n → ℝ} {M : Finset (Fin r × Fin n)}
    {πA : Fin r → ℝ} {πB : Fin n → ℝ}
    {XA XA' : Finset (Fin r)} {XB XB' : Finset (Fin n)} {a root : Fin r}
    {p : List (Fin r × Fin n)}
    (h : IsAltPathTo c M πA πB XA XB a root p) (hA : XA ⊆ XA') (hB : XB ⊆ XB') :
    IsAltPathTo c M πA πB XA' XB' a root p := by
  induction h generalizing XA' XB' with
  | root ha hfree => exact .root (hA ha) hfree
  | step ha hb hMab hadm haf hbf hrn _ ih =>
    exact .step (hA ha) (hB hb) hMab hadm haf hbf hrn
      (ih (Finset.erase_subset_erase _ hA) (Finset.erase_subset_erase _ hB))

private theorem IsAltPathTo.shift_pot {c : Fin r × Fin n → ℝ} {M : Finset (Fin r × Fin n)}
    {πA : Fin r → ℝ} {πB : Fin n → ℝ} {XA : Finset (Fin r)} {XB : Finset (Fin n)}
    {a root : Fin r} {p : List (Fin r × Fin n)} (Δ : ℝ)
    (h : IsAltPathTo c M πA πB XA XB a root p) :
    IsAltPathTo c M (fun x => if x ∈ XA then πA x + Δ else πA x)
      (fun y => if y ∈ XB then πB y + Δ else πB y) XA XB a root p := by
  suffices ∀ {XA₀ XB₀ a' root' p'},
      IsAltPathTo c M πA πB XA₀ XB₀ a' root' p' → XA₀ ⊆ XA → XB₀ ⊆ XB →
      IsAltPathTo c M (fun x => if x ∈ XA then πA x + Δ else πA x)
        (fun y => if y ∈ XB then πB y + Δ else πB y) XA₀ XB₀ a' root' p' from
    this h (Finset.Subset.refl _) (Finset.Subset.refl _)
  intro XA₀ XB₀ a' root' p' hp
  induction hp with
  | root ha hfree => intro _ _; exact .root ha hfree
  | @step XA₀ XB₀ a₁ aPrev root₁ bPrev rest ha hb hMab hadm haf hbf hrn hrest ih =>
    intro hsubA hsubB
    have haPrev : aPrev ∈ XA := by
      cases hrest with
      | root h1 _ => exact hsubA (Finset.mem_of_mem_erase h1)
      | step h1 _ _ _ _ _ _ _ => exact hsubA (Finset.mem_of_mem_erase h1)
    have hbPrev : bPrev ∈ XB := hsubB hb
    refine .step ha hb hMab ?_ haf hbf hrn
      (ih ((Finset.erase_subset _ _).trans hsubA) ((Finset.erase_subset _ _).trans hsubB))
    simp only [haPrev, hbPrev, ↓reduceIte]
    linarith

private theorem IsAltPathTo.mem_left {c : Fin r × Fin n → ℝ} {M : Finset (Fin r × Fin n)}
    {πA : Fin r → ℝ} {πB : Fin n → ℝ} {XA : Finset (Fin r)} {XB : Finset (Fin n)}
    {a root : Fin r} {p : List (Fin r × Fin n)}
    (h : IsAltPathTo c M πA πB XA XB a root p) :
    (∀ e ∈ p, e.1 ∈ XA) ∧ (∀ e ∈ p, e.2 ∈ XB) ∧ a ∈ XA ∧ root ∈ XA := by
  induction h with
  | root ha _ => exact ⟨by simp, by simp, ha, ha⟩
  | @step XA₀ XB₀ a₁ aPrev root₁ bPrev rest ha hb _ _ _ _ _ hrest ih =>
    obtain ⟨h1, h2, haPrev, hroot⟩ := ih
    refine ⟨fun e he => ?_, fun e he => ?_, ha, Finset.mem_of_mem_erase hroot⟩
    · rcases List.mem_cons.mp he with rfl | he
      · exact Finset.mem_of_mem_erase haPrev
      · exact Finset.mem_of_mem_erase (h1 e he)
    · rcases List.mem_cons.mp he with rfl | he
      · exact hb
      · exact Finset.mem_of_mem_erase (h2 e he)

private theorem IsAltPathTo.root_not_mem {c : Fin r × Fin n → ℝ} {M : Finset (Fin r × Fin n)}
    {πA : Fin r → ℝ} {πB : Fin n → ℝ} {XA : Finset (Fin r)} {XB : Finset (Fin n)}
    {a root : Fin r} {p : List (Fin r × Fin n)}
    (h : IsAltPathTo c M πA πB XA XB a root p) :
    root ∉ matchedLeft M := by
  induction h with
  | root _ hfree => exact hfree
  | step _ _ _ _ _ _ _ _ ih => exact ih

/-- Augment matching `M` along the list `p` of non-matching edges of an alternating path
(from last edge `(a, b)` back to the unmatched root): recursively swaps each edge `(a_i, b_i)`
with the matched edge incident to `b_i`. -/
def augmentByPath (M : Finset (Fin r × Fin n)) :
    Fin r → Fin n → List (Fin r × Fin n) → Finset (Fin r × Fin n)
  | a, b, [] => insert (a, b) M
  | a, b, (aPrev, bPrev) :: rest =>
    insert (a, b) (augmentByPath (M.erase (a, bPrev)) aPrev bPrev rest)

private theorem IsAltPathTo.erase_edge {c : Fin r × Fin n → ℝ} {M : Finset (Fin r × Fin n)}
    {πA : Fin r → ℝ} {πB : Fin n → ℝ} {XA : Finset (Fin r)} {XB : Finset (Fin n)}
    {a root : Fin r} {p : List (Fin r × Fin n)} {a₀ : Fin r} {b₀ : Fin n}
    (h : IsAltPathTo c M πA πB XA XB a root p)
    (ha₀ : a₀ ∉ XA) (hb₀ : b₀ ∉ XB) :
    IsAltPathTo c (M.erase (a₀, b₀)) πA πB XA XB a root p := by
  induction h with
  | root ha hfree =>
    refine .root ha fun hmem => hfree ?_
    obtain ⟨v, hv⟩ := mem_matchedLeft.mp hmem
    exact mem_matchedLeft.mpr ⟨v, Finset.mem_of_mem_erase hv⟩
  | @step XA₀ XB₀ a₁ aPrev root₁ bPrev rest ha hb hMab hadm haf hbf hrn _ ih =>
    have hne : (a₁, bPrev) ≠ (a₀, b₀) := fun heq => by
      cases heq; exact ha₀ ha
    refine .step ha hb (Finset.mem_erase.mpr ⟨hne, hMab⟩) hadm haf hbf hrn
      (ih (fun h => ha₀ (Finset.mem_of_mem_erase h)) (fun h => hb₀ (Finset.mem_of_mem_erase h)))

/-- Augmenting `M` along an admissible alternating path from `root` to an unmatched `b`
produces a valid admissible matching of size `M.card + 1` matching exactly `root` on the left
and `b` on the right (`main.tex` L443–L446, L539). -/
theorem augmentByPath_spec {c : Fin r × Fin n → ℝ}
    {πA : Fin r → ℝ} {πB : Fin n → ℝ} :
    ∀ {p : List (Fin r × Fin n)} {M : Finset (Fin r × Fin n)}
      {XA : Finset (Fin r)} {XB : Finset (Fin n)} {a root : Fin r} {b : Fin n},
      IsMatching (fun _ => true) M →
      (∀ e ∈ M, c e - πA e.1 + πB e.2 = 0) →
      IsAltPathTo c M πA πB XA XB a root p →
      b ∉ matchedRight M →
      b ∉ XB →
      c (a, b) - πA a + πB b = 0 →
      let M' := augmentByPath M a b p
      IsMatching (fun _ => true) M' ∧
      M'.card = M.card + 1 ∧
      matchedLeft M' = insert root (matchedLeft M) ∧
      matchedRight M' = insert b (matchedRight M) ∧
      (∀ e ∈ M', c e - πA e.1 + πB e.2 = 0)
  | [], M, XA, XB, a, root, b, hM, hadmM, hp, hb_free, _, hadm_ab => by
    cases hp with
    | root ha₀ hfree =>
      dsimp only [augmentByPath]
      have hnotMem : (a, b) ∉ M := fun h => hfree (mem_matchedLeft.mpr ⟨b, h⟩)
      refine ⟨⟨fun _ _ => rfl, ?_, ?_⟩, Finset.card_insert_of_notMem hnotMem, ?_, ?_, ?_⟩
      · intro u v₁ v₂ h₁ h₂
        rcases Finset.mem_insert.mp h₁ with h₁ | h₁ <;>
          rcases Finset.mem_insert.mp h₂ with h₂ | h₂
        · cases h₁; cases h₂; rfl
        · cases h₁; exact absurd (mem_matchedLeft.mpr ⟨v₂, h₂⟩) hfree
        · cases h₂; exact absurd (mem_matchedLeft.mpr ⟨v₁, h₁⟩) hfree
        · exact hM.2.1 u v₁ v₂ h₁ h₂
      · intro u₁ u₂ v h₁ h₂
        rcases Finset.mem_insert.mp h₁ with h₁ | h₁ <;>
          rcases Finset.mem_insert.mp h₂ with h₂ | h₂
        · cases h₁; cases h₂; rfl
        · cases h₁; exact absurd (mem_matchedRight.mpr ⟨u₂, h₂⟩) hb_free
        · cases h₂; exact absurd (mem_matchedRight.mpr ⟨u₁, h₁⟩) hb_free
        · exact hM.2.2 u₁ u₂ v h₁ h₂
      · ext x; simp [matchedLeft]
      · ext y; simp [matchedRight]
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | he
        · exact hadm_ab
        · exact hadmM e he
  | (aPrev, bPrev) :: rest, M, XA, XB, a₁, root₁, b, hM, hadmM, hp, hb_free, _, hadm_ab => by
    cases hp with
    | step ha₁ hbPrev hMab hadmPrev _ _ hroot_ne hrest =>
      dsimp only [augmentByPath]
      let M₁ := M.erase (a₁, bPrev)
      have hM₁ : IsMatching (fun _ => true) M₁ :=
        ⟨fun _ _ => rfl,
         fun u v₁ v₂ h₁ h₂ => hM.2.1 u v₁ v₂ (Finset.mem_of_mem_erase h₁)
           (Finset.mem_of_mem_erase h₂),
         fun u₁ u₂ v h₁ h₂ => hM.2.2 u₁ u₂ v (Finset.mem_of_mem_erase h₁)
           (Finset.mem_of_mem_erase h₂)⟩
      have hadmM₁ : ∀ e ∈ M₁, c e - πA e.1 + πB e.2 = 0 :=
        fun e he => hadmM e (Finset.mem_of_mem_erase he)
      have ha₁_free₁ : a₁ ∉ matchedLeft M₁ := by
        intro hmem
        obtain ⟨v, hv⟩ := mem_matchedLeft.mp hmem
        have hv_eq := hM.2.1 a₁ v bPrev (Finset.mem_of_mem_erase hv) hMab
        subst hv_eq
        exact (Finset.mem_erase.mp hv).1 rfl
      have hbPrev_free₁ : bPrev ∉ matchedRight M₁ := by
        intro hmem
        obtain ⟨u, hu⟩ := mem_matchedRight.mp hmem
        have hu_eq := hM.2.2 u a₁ bPrev (Finset.mem_of_mem_erase hu) hMab
        subst hu_eq
        exact (Finset.mem_erase.mp hu).1 rfl
      have hrest₁ : IsAltPathTo c M₁ πA πB (XA.erase a₁) (XB.erase bPrev) aPrev root₁ rest :=
        hrest.erase_edge (Finset.notMem_erase _ _) (Finset.notMem_erase _ _)
      obtain ⟨hM₂, hcard₂, hL₂, hR₂, hadm₂⟩ :=
        augmentByPath_spec hM₁ hadmM₁ hrest₁ hbPrev_free₁ (Finset.notMem_erase _ _) hadmPrev
      have hM₁_card : M₁.card + 1 = M.card := Finset.card_erase_add_one hMab
      have hL₁_ins : insert a₁ (matchedLeft M₁) = matchedLeft M := by
        ext x
        simp only [Finset.mem_insert, mem_matchedLeft, M₁, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨v, _, hv⟩)
          · exact ⟨bPrev, hMab⟩
          · exact ⟨v, hv⟩
        · rintro ⟨v, hv⟩
          by_cases hx : x = a₁
          · exact Or.inl hx
          · exact Or.inr ⟨v, fun heq => hx (congrArg Prod.fst heq), hv⟩
      have hR₁_ins : insert bPrev (matchedRight M₁) = matchedRight M := by
        ext y
        simp only [Finset.mem_insert, mem_matchedRight, M₁, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨u, _, hu⟩)
          · exact ⟨a₁, hMab⟩
          · exact ⟨u, hu⟩
        · rintro ⟨u, hu⟩
          by_cases hy : y = bPrev
          · exact Or.inl hy
          · exact Or.inr ⟨u, fun heq => hy (congrArg Prod.snd heq), hu⟩
      set M₂ := augmentByPath M₁ aPrev bPrev rest
      have ha₁_free₂ : a₁ ∉ matchedLeft M₂ := by
        rw [hL₂, Finset.mem_insert]
        rintro (rfl | h)
        · exact hroot_ne rfl
        · exact ha₁_free₁ h
      have hb_free₂ : b ∉ matchedRight M₂ := by
        rw [hR₂, hR₁_ins]
        exact hb_free
      have hnotMem₂ : (a₁, b) ∉ M₂ := fun h => ha₁_free₂ (mem_matchedLeft.mpr ⟨b, h⟩)
      refine ⟨⟨fun _ _ => rfl, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · intro u v₁ v₂ h₁ h₂
        rcases Finset.mem_insert.mp h₁ with h₁ | h₁ <;>
          rcases Finset.mem_insert.mp h₂ with h₂ | h₂
        · cases h₁; cases h₂; rfl
        · cases h₁; exact absurd (mem_matchedLeft.mpr ⟨v₂, h₂⟩) ha₁_free₂
        · cases h₂; exact absurd (mem_matchedLeft.mpr ⟨v₁, h₁⟩) ha₁_free₂
        · exact hM₂.2.1 u v₁ v₂ h₁ h₂
      · intro u₁ u₂ v h₁ h₂
        rcases Finset.mem_insert.mp h₁ with h₁ | h₁ <;>
          rcases Finset.mem_insert.mp h₂ with h₂ | h₂
        · cases h₁; cases h₂; rfl
        · cases h₁; exact absurd (mem_matchedRight.mpr ⟨u₂, h₂⟩) hb_free₂
        · cases h₂; exact absurd (mem_matchedRight.mpr ⟨u₁, h₁⟩) hb_free₂
        · exact hM₂.2.2 u₁ u₂ v h₁ h₂
      · rw [Finset.card_insert_of_notMem hnotMem₂, hcard₂, hM₁_card]
      · ext x
        simp only [matchedLeft, Finset.image_insert, Finset.mem_insert]
        change x = a₁ ∨ x ∈ matchedLeft M₂ ↔ x = root₁ ∨ x ∈ matchedLeft M
        rw [hL₂, ← hL₁_ins, Finset.mem_insert, Finset.mem_insert]
        tauto
      · ext y
        simp only [matchedRight, Finset.image_insert, Finset.mem_insert]
        change y = b ∨ y ∈ matchedRight M₂ ↔ y = b ∨ y ∈ matchedRight M
        rw [hR₂, hR₁_ins]
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | he
        · exact hadm_ab
        · exact hadm₂ e he

end LazyAndAugment

/-! ### Fast Hungarian search with rewinding and lazy potentials -/

section Algorithm

variable {r n : ℕ}

/-- State carried across iterations of the Hungarian algorithm (`main.tex` §2). -/
structure OuterState (r n : ℕ) where
  /-- Current partial matching `M`. -/
  M : Finset (Fin r × Fin n)
  /-- Lazy potential state `(γA, γB, δ)` (with `δ` NOT reset across iterations). -/
  lp : LazyPot r n
  /-- Common potential of all unmatched nodes in `A`. -/
  α : ℝ
  /-- Common potential of all unmatched nodes in `B`. -/
  β : ℝ

/-- Inner state during a single Hungarian search (`main.tex` L475–L587). -/
structure SearchState (r n : ℕ) where
  /-- Current matching `M` (fixed throughout one search). -/
  M : Finset (Fin r × Fin n)
  /-- Reachable subset of `A`. -/
  XA : Finset (Fin r)
  /-- Reachable subset of `B`. -/
  XB : Finset (Fin n)
  /-- Lazy potentials. -/
  lp : LazyPot r n
  /-- Common potential of unmatched `A`. -/
  α : ℝ
  /-- Common potential of unmatched `B`. -/
  β : ℝ
  /-- Unmatched root in `A` for each `a ∈ XA`. -/
  rootA : Fin r → Fin r
  /-- Admissible alternating path (non-matching edges, last edge first) reaching `a ∈ XA`. -/
  pathA : Fin r → List (Fin r × Fin n)
  /-- Pairs `(b, a')` added to `(XB, XA)` during this search, stored for rewinding. -/
  visited : List (Fin n × Fin r)

/-- One-time BCP preprocessing: insert all `r` left points and `n` right points with weight `0`
(`main.tex` L357, L571–L572). -/
noncomputable def initHungarianBcp (c : Fin r × Fin n → ℝ) :
    (multiBcpSpec Unit c).Client Unit := do
  runBcpOps () ((List.finRange r).map (fun a => BcpOp.insertA a 0) ++
    (List.finRange n).map (fun b => BcpOp.insertB b 0))

/-- Rewind the BCP and restore stored potentials `γ(v) ← γ(v) + δ` for every `(b, a') ∈ visited`
(`main.tex` L543–L552, L579–L581). -/
noncomputable def rewindVisited (c : Fin r × Fin n → ℝ) :
    List (Fin n × Fin r) → LazyPot r n → (multiBcpSpec Unit c).Client (LazyPot r n)
  | [], lp => pure lp
  | (b, a') :: rest, lp => do
    let lp' : LazyPot r n :=
      { lp with
        γB := Function.update lp.γB b (lp.γB b + lp.δ)
        γA := Function.update lp.γA a' (lp.γA a' + lp.δ) }
    let _ ← bcpCall () (BcpOp.insertB b (lp.γB b + lp.δ))
    let _ ← bcpCall () (BcpOp.deleteA a')
    unitCall
    rewindVisited c rest lp'

/-- Inner relaxation loop of one Hungarian search (fuel `m + 1` suffices for `M.card ≤ m`),
followed by augmentation and rewinding (`main.tex` L475–L587). -/
noncomputable def hungarianSearchLoop (c : Fin r × Fin n → ℝ) :
    ℕ → SearchState r n → (multiBcpSpec Unit c).Client (OuterState r n)
  | 0, st => pure ⟨st.M, st.lp, st.α, st.β⟩
  | fuel + 1, st => do
    match ← bcpCall () BcpOp.query with
    | none => pure ⟨st.M, st.lp, st.α, st.β⟩
    | some (a, b) =>
      let Δ := (bcpPairCost c st.lp.γA st.lp.γB a b) - st.lp.δ
      let lp₁ : LazyPot r n := { st.lp with δ := st.lp.δ + Δ }
      let α₁ := st.α + Δ
      unitCall
      match mateOfB st.M b with
      | none =>
        let root := st.rootA a
        let M' := augmentByPath st.M a b (st.pathA a)
        let lp₂ ← rewindVisited c st.visited lp₁
        let lp₃ : LazyPot r n :=
          { lp₂ with γA := Function.update lp₂.γA root (lp₂.γA root + lp₂.δ) }
        let _ ← bcpCall () (BcpOp.deleteA root)
        unitCall
        pure ⟨M', lp₃, α₁, st.β⟩
      | some a' =>
        let lp₂ : LazyPot r n :=
          { lp₁ with
            γB := Function.update lp₁.γB b (lp₁.γB b - lp₁.δ)
            γA := Function.update lp₁.γA a' (lp₁.γA a' - lp₁.δ) }
        let _ ← bcpCall () (BcpOp.deleteB b)
        let _ ← bcpCall () (BcpOp.insertA a' (lp₁.γA a' - lp₁.δ))
        unitCall
        hungarianSearchLoop c fuel
          { st with
            XA := insert a' st.XA
            XB := insert b st.XB
            lp := lp₂
            α := α₁
            rootA := Function.update st.rootA a' (st.rootA a)
            pathA := Function.update st.pathA a' ((a, b) :: st.pathA a)
            visited := (b, a') :: st.visited }

/-- Run `k` iterations of the Hungarian algorithm from an initialized BCP state. -/
noncomputable def hungarianIterations (c : Fin r × Fin n → ℝ) :
    ℕ → OuterState r n → (multiBcpSpec Unit c).Client (OuterState r n)
  | 0, os => pure os
  | m + 1, os => do
    let XA₀ := Finset.univ \ matchedLeft os.M
    let st₀ : SearchState r n :=
      { M := os.M, XA := XA₀, XB := ∅, lp := os.lp, α := os.α, β := os.β,
        rootA := id, pathA := fun _ => [], visited := [] }
    let os' ← hungarianSearchLoop c (os.M.card + 1) st₀
    hungarianIterations c m os'

/-- Full geometric Hungarian partial-matching algorithm (`main.tex` §2):
one-time BCP preprocessing followed by `k` searches with rewinding and lazy potentials. -/
noncomputable def hungarianPartialMatching (c : Fin r × Fin n → ℝ) (k : ℕ) :
    (multiBcpSpec Unit c).Client (Finset (Fin r × Fin n)) := do
  initHungarianBcp c
  let os ← hungarianIterations c k ⟨∅, LazyPot.zero r n, 0, 0⟩
  pure os.M

/-! ### Invariants and `CostHoare` verification -/

/-- Exact alignment between the BCP state and the lazy-potential / reachable-set state. -/
def BcpAligned (st : SearchState r n) (bcp : BcpState r n) : Prop :=
  bcp.activeA = st.XA ∧
  bcp.activeB = Finset.univ \ st.XB ∧
  (∀ a ∈ st.XA, bcp.weightA a = st.lp.γA a) ∧
  (∀ b, b ∉ st.XB → bcp.weightB b = st.lp.γB b)

/-- Alignment of the BCP state between Hungarian iterations (`XA = univ \ matchedLeft M`,
`XB = ∅`). -/
def OuterAligned (os : OuterState r n) (bcp : BcpState r n) : Prop :=
  bcp.activeA = Finset.univ \ matchedLeft os.M ∧
  bcp.activeB = Finset.univ ∧
  (∀ a, a ∉ matchedLeft os.M → bcp.weightA a = os.lp.γA a) ∧
  (∀ b, bcp.weightB b = os.lp.γB b)

/-- Full invariant maintained during `hungarianSearchLoop`. -/
structure SearchInv (c : Fin r × Fin n → ℝ) (st : SearchState r n) : Prop where
  /-- Primal-dual partial-matching invariant on true potentials. -/
  hung : HungarianInv c st.M (st.lp.trueA st.XA) (st.lp.trueB st.XB) st.α st.β
  /-- Every unmatched left node lies in `XA`. -/
  unmatchedA_sub : ∀ a, a ∉ matchedLeft st.M → a ∈ st.XA
  /-- Every reachable right node is matched. -/
  XB_sub_matched : st.XB ⊆ matchedRight st.M
  /-- Every matched edge has both endpoints inside `X` or both outside `X`. -/
  matched_iff : ∀ e ∈ st.M, e.1 ∈ st.XA ↔ e.2 ∈ st.XB
  /-- Every `a ∈ XA` has a valid admissible alternating path from `rootA a`. -/
  altPath : ∀ a ∈ st.XA,
    IsAltPathTo c st.M (st.lp.trueA st.XA) (st.lp.trueB st.XB) st.XA st.XB a (st.rootA a)
      (st.pathA a)
  /-- `visited` lists the pairs `(b, a')` added to `(XB, XA)` with distinct `b` and `a'`. -/
  visited_nodupB : (st.visited.map Prod.fst).Nodup
  /-- Left components of `visited` are pairwise distinct. -/
  visited_nodupA : (st.visited.map Prod.snd).Nodup
  /-- `XB` is exactly the set of first components of `visited`. -/
  visited_XB : ∀ b, b ∈ st.XB ↔ b ∈ st.visited.map Prod.fst
  /-- Every second component of `visited` is in `matchedLeft M ∩ XA`. -/
  visited_XA : ∀ a, a ∈ st.visited.map Prod.snd ↔ a ∈ st.XA ∧ a ∈ matchedLeft st.M

private theorem costHoare_initHungarianBcp (c : Fin r × Fin n → ℝ)
    (bcpCharge : Unit → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    (multiBcpSpec Unit c).CostHoare (multiBcpCharge bcpCharge)
      (· = fun _ => BcpState.empty r n)
      (initHungarianBcp c)
      (fun _ s => OuterAligned ⟨∅, LazyPot.zero r n, 0, 0⟩ (s ()))
      (fun _ => B * (r + n)) := by
  unfold initHungarianBcp
  let opsA := (List.finRange r).map (fun a => BcpOp.insertA (n := n) a 0)
  let opsB := (List.finRange n).map (fun b => BcpOp.insertB (r := r) b 0)
  have hrun := costHoare_runBcpOps (c := c) bcpCharge hB () (opsA ++ opsB)
    (fun _ => BcpState.empty r n)
  refine hrun.consequence (fun _ h => h) (fun _ s hs => ?_) (fun _ _ => ?_)
  · subst hs
    have hfold : ∀ (ops : List (BcpOp r n)) (st : Unit → BcpState r n),
        (ops.foldl (fun s op => (multiBcpStep c s (.bcp () op)).1) st) () =
          ops.foldl (fun s op => (bcpStep c s op).1) (st ()) := by
      intro ops
      induction ops with
      | nil => intro st; rfl
      | cons op ops ih =>
        intro st
        rw [List.foldl_cons, List.foldl_cons, ih]
        simp only [multiBcpStep_bcp, Function.update_self]
    rw [hfold, List.foldl_append]
    have hfoldA : ∀ (l : List (Fin r)) (st : BcpState r n),
        (l.map (fun a => BcpOp.insertA (n := n) a 0)).foldl (fun s op => (bcpStep c s op).1) st =
          { st with
            activeA := st.activeA ∪ l.toFinset
            weightA := fun a => if a ∈ l then 0 else st.weightA a } := by
      intro l
      induction l with
      | nil => intro st; ext x <;> simp
      | cons a l ih =>
        intro st
        simp only [List.map_cons, List.foldl_cons, bcpStep_insertA]
        rw [ih]
        ext x
        · simp [Finset.mem_union, Finset.mem_insert, List.mem_toFinset]
        · rfl
        · by_cases hx : x ∈ l
          · simp [hx]
          · by_cases hxa : x = a
            · subst hxa; simp [hx]
            · simp [hx, hxa]
        · rfl
    have hfoldB : ∀ (l : List (Fin n)) (st : BcpState r n),
        (l.map (fun b => BcpOp.insertB (r := r) b 0)).foldl (fun s op => (bcpStep c s op).1) st =
          { st with
            activeB := st.activeB ∪ l.toFinset
            weightB := fun b => if b ∈ l then 0 else st.weightB b } := by
      intro l
      induction l with
      | nil => intro st; ext x <;> simp
      | cons b l ih =>
        intro st
        simp only [List.map_cons, List.foldl_cons, bcpStep_insertB]
        rw [ih]
        ext x
        · rfl
        · simp [Finset.mem_union, Finset.mem_insert, List.mem_toFinset]
        · rfl
        · by_cases hx : x ∈ l
          · simp [hx]
          · by_cases hxb : x = b
            · subst hxb; simp [hx]
            · simp [hx, hxb]
    rw [hfoldA, hfoldB]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext a; simp [matchedLeft]
    · ext b; simp
    · intro a _; simp [LazyPot.zero]
    · intro b; simp [LazyPot.zero]
  · simp [opsA, opsB]

private theorem costHoare_rewindVisited (c : Fin r × Fin n → ℝ)
    (bcpCharge : Unit → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    ∀ (vis : List (Fin n × Fin r)) (lp : LazyPot r n) (XA : Finset (Fin r)) (XB : Finset (Fin n)),
      (vis.map Prod.fst).Nodup →
      (vis.map Prod.snd).Nodup →
      (∀ b, b ∈ XB ↔ b ∈ vis.map Prod.fst) →
      (∀ a ∈ vis.map Prod.snd, a ∈ XA) →
      (multiBcpSpec Unit c).CostHoare (multiBcpCharge bcpCharge)
        (fun s => (s ()).activeA = XA ∧ (s ()).activeB = Finset.univ \ XB ∧
          (∀ a ∈ XA, (s ()).weightA a = lp.γA a) ∧
          (∀ b, b ∉ XB → (s ()).weightB b = lp.γB b))
        (rewindVisited c vis lp)
        (fun lp' s =>
          lp'.δ = lp.δ ∧
          (∀ a, lp'.trueA (XA \ (vis.map Prod.snd).toFinset) a = lp.trueA XA a) ∧
          (∀ b, lp'.trueB ∅ b = lp.trueB XB b) ∧
          (s ()).activeA = XA \ (vis.map Prod.snd).toFinset ∧
          (s ()).activeB = Finset.univ ∧
          (∀ a ∈ XA \ (vis.map Prod.snd).toFinset, (s ()).weightA a = lp'.γA a) ∧
          (∀ b, (s ()).weightB b = lp'.γB b))
        (fun _ => (2 * B + 1) * vis.length)
  | [], lp, XA, XB, _, _, hXB, _ => by
    have hXB_empty : XB = ∅ := by
      ext b; simp [hXB b]
    subst hXB_empty
    refine StateTransitionSpec.CostHoare.pure lp fun s ⟨hA, hB', hwA, hwB⟩ => ?_
    refine ⟨rfl, fun a => by simp, fun b => rfl, by simp [hA], by simpa using hB',
      fun a ha => hwA a (by simpa using ha), fun b => hwB b (by simp)⟩
  | (b₀, a₀) :: rest, lp, XA, XB, hnodupB, hnodupA, hXB, hsubA => by
    unfold rewindVisited
    simp only [List.map_cons, List.nodup_cons] at hnodupB hnodupA
    let lp₁ : LazyPot r n :=
      { lp with
        γB := Function.update lp.γB b₀ (lp.γB b₀ + lp.δ)
        γA := Function.update lp.γA a₀ (lp.γA a₀ + lp.δ) }
    let XA₁ := XA.erase a₀
    let XB₁ := XB.erase b₀
    have hb₀_XB : b₀ ∈ XB := (hXB b₀).mpr (by simp)
    have ha₀_XA : a₀ ∈ XA := hsubA a₀ (by simp)
    have hXB₁ : ∀ b, b ∈ XB₁ ↔ b ∈ rest.map Prod.fst := by
      intro b
      simp only [XB₁, Finset.mem_erase, hXB, List.map_cons, List.mem_cons]
      exact ⟨fun ⟨hne, h⟩ => h.resolve_left hne, fun hm => ⟨fun h => hnodupB.1 (h ▸ hm), Or.inr hm⟩⟩
    have hsubA₁ : ∀ a ∈ rest.map Prod.snd, a ∈ XA₁ := fun a ha =>
      Finset.mem_erase.mpr ⟨fun h => hnodupA.1 (h ▸ ha), hsubA a (List.mem_cons_of_mem _ ha)⟩
    have hstep1 := costHoare_bcpCall (c := c) bcpCharge hB ()
      (BcpOp.insertB b₀ (lp.γB b₀ + lp.δ))
      (pre := fun s => (s ()).activeA = XA ∧ (s ()).activeB = Finset.univ \ XB ∧
        (∀ a ∈ XA, (s ()).weightA a = lp.γA a) ∧ (∀ b, b ∉ XB → (s ()).weightB b = lp.γB b))
      (post := fun _ s => (s ()).activeA = XA ∧ (s ()).activeB = Finset.univ \ XB₁ ∧
        (∀ a ∈ XA, (s ()).weightA a = lp.γA a) ∧ (∀ b, b ∉ XB₁ → (s ()).weightB b = lp₁.γB b))
      fun s ⟨hA, hB', hwA, hwB⟩ => by
        simp only [Function.update_self, bcpStep_insertB]
        refine ⟨hA, ?_, hwA, ?_⟩
        · ext b
          simp only [hB', XB₁, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ,
            Finset.mem_erase, true_and, not_and]
          by_cases h : b = b₀ <;> simp [h]
        · intro b hb
          by_cases h : b = b₀
          · subst h; simp [lp₁]
          · have hbXB : b ∉ XB := fun hm => hb (Finset.mem_erase.mpr ⟨h, hm⟩)
            simp [lp₁, Function.update_of_ne h, hwB b hbXB]
    have hstep2 := costHoare_bcpCall (c := c) bcpCharge hB () (BcpOp.deleteA a₀)
      (pre := fun s => (s ()).activeA = XA ∧ (s ()).activeB = Finset.univ \ XB₁ ∧
        (∀ a ∈ XA, (s ()).weightA a = lp.γA a) ∧ (∀ b, b ∉ XB₁ → (s ()).weightB b = lp₁.γB b))
      (post := fun _ s => (s ()).activeA = XA₁ ∧ (s ()).activeB = Finset.univ \ XB₁ ∧
        (∀ a ∈ XA₁, (s ()).weightA a = lp₁.γA a) ∧ (∀ b, b ∉ XB₁ → (s ()).weightB b = lp₁.γB b))
      fun s ⟨hA, hB', hwA, hwB⟩ => by
        simp only [Function.update_self, bcpStep_deleteA]
        refine ⟨by simp [hA, XA₁], hB', ?_, hwB⟩
        intro a ha
        have ⟨hne, haXA⟩ := Finset.mem_erase.mp ha
        simp [lp₁, Function.update_of_ne hne, hwA a haXA]
    have hstep3 := costHoare_unitCall (c := c) bcpCharge
      (pre := fun s => (s ()).activeA = XA₁ ∧ (s ()).activeB = Finset.univ \ XB₁ ∧
        (∀ a ∈ XA₁, (s ()).weightA a = lp₁.γA a) ∧ (∀ b, b ∉ XB₁ → (s ()).weightB b = lp₁.γB b))
      (post := fun _ s => (s ()).activeA = XA₁ ∧ (s ()).activeB = Finset.univ \ XB₁ ∧
        (∀ a ∈ XA₁, (s ()).weightA a = lp₁.γA a) ∧ (∀ b, b ∉ XB₁ → (s ()).weightB b = lp₁.γB b))
      fun _ hs => hs
    have hrec := costHoare_rewindVisited c bcpCharge hB rest lp₁ XA₁ XB₁
      hnodupB.2 hnodupA.2 hXB₁ hsubA₁
    have hcomb := (hstep1.bind (fun _ => hstep2) fun _ _ _ _ _ => le_rfl).bind
      (fun _ => hstep3) (fun _ _ _ _ _ => le_rfl)
    refine (hcomb.bind (fun _ => hrec) fun _ _ _ _ _ => ?_).consequence
      (fun _ h => h) (fun lp' s ⟨hδ, htA, htB, hA', hB', hwA', hwB'⟩ => ?_) (fun _ _ => le_rfl)
    · simp only [List.length_cons]
      ring_nf
      omega
    · have hsdiff : XA₁ \ (rest.map Prod.snd).toFinset =
          XA \ ((a₀ :: rest.map Prod.snd)).toFinset := by
        ext x
        simp only [XA₁, Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons,
          Finset.mem_insert, not_or]
        tauto
      refine ⟨hδ, fun a => ?_, fun b => ?_, by simpa [hsdiff] using hA', hB',
        fun a ha => hwA' a (by simpa [hsdiff] using ha), hwB'⟩
      · simp only [List.map_cons]
        rw [← hsdiff, htA a]
        by_cases ha : a = a₀
        · subst ha
          simp only [LazyPot.trueA, XA₁, Finset.notMem_erase, ↓reduceIte, ha₀_XA, lp₁,
            Function.update_self]
        · have hiff : a ∈ XA₁ ↔ a ∈ XA := by simp [XA₁, ha]
          simp only [LazyPot.trueA, hiff, lp₁, Function.update_of_ne ha]
      · rw [htB b]
        by_cases hb : b = b₀
        · subst hb
          simp only [LazyPot.trueB, XB₁, Finset.notMem_erase, ↓reduceIte, hb₀_XB, lp₁,
            Function.update_self]
        · have hiff : b ∈ XB₁ ↔ b ∈ XB := by simp [XB₁, hb]
          simp only [LazyPot.trueB, hiff, lp₁, Function.update_of_ne hb]

private theorem costHoare_hungarianSearchLoop (c : Fin r × Fin n → ℝ)
    (bcpCharge : Unit → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    ∀ (fuel : ℕ) (st : SearchState r n),
      SearchInv c st →
      st.M.card < r →
      st.M.card < n →
      st.M.card - st.XB.card < fuel →
      (multiBcpSpec Unit c).CostHoare (multiBcpCharge bcpCharge)
        (fun s => BcpAligned st (s ()))
        (hungarianSearchLoop c fuel st)
        (fun os s =>
          HungarianInv c os.M (os.lp.trueA (Finset.univ \ matchedLeft os.M))
            (os.lp.trueB ∅) os.α os.β ∧
          os.M.card = st.M.card + 1 ∧
          OuterAligned os (s ()))
        (fun _ => (5 * B + 3) * (st.M.card - st.XB.card) + (2 * B + 1) * st.visited.length +
          (2 * B + 2))
  | 0, st, _, _, _, hfuel => absurd hfuel (Nat.not_lt_zero _)
  | fuel + 1, st, hinv, hMr, hMn, hfuel => by
    unfold hungarianSearchLoop
    have hXA_ne : st.XA ≠ ∅ := by
      have hcard_lt : (matchedLeft st.M).card < Fintype.card (Fin r) := by
        rw [card_matchedLeft hinv.hung.isMatching, Fintype.card_fin]; exact hMr
      obtain ⟨a, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := matchedLeft st.M) (t := Finset.univ) (by simpa using hcard_lt)
      exact Finset.ne_empty_of_mem (hinv.unmatchedA_sub a ha.2)
    have hXB_ne : Finset.univ \ st.XB ≠ ∅ := by
      have hcard_lt : st.XB.card < Fintype.card (Fin n) := by
        calc st.XB.card ≤ (matchedRight st.M).card := Finset.card_le_card hinv.XB_sub_matched
          _ = st.M.card := card_matchedRight hinv.hung.isMatching
          _ < n := hMn
          _ = Fintype.card (Fin n) := (Fintype.card_fin n).symm
      obtain ⟨b, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := st.XB) (t := Finset.univ) (by simpa using hcard_lt)
      exact Finset.ne_empty_of_mem (Finset.mem_sdiff.mpr ⟨hb.1, hb.2⟩)
    have hquery := costHoare_bcpCall (c := c) bcpCharge hB () BcpOp.query
      (pre := fun s => BcpAligned st (s ()))
      (post := fun res s => BcpAligned st (s ()) ∧
        ∃ a b, res = some (a, b) ∧ a ∈ st.XA ∧ b ∉ st.XB ∧
          ∀ a' ∈ st.XA, ∀ b', b' ∉ st.XB →
            c (a, b) - st.lp.trueA st.XA a + st.lp.trueB st.XB b ≤
              c (a', b') - st.lp.trueA st.XA a' + st.lp.trueB st.XB b')
      fun s hal => by
        simp only [bcpStep_query, Function.update_eq_self]
        have hne : bcpQuery c (s ()) ≠ none := by
          rw [ne_eq, bcpQuery_eq_none_iff, hal.1, hal.2.1]
          push Not
          exact ⟨Finset.nonempty_iff_ne_empty.mpr hXA_ne,
            Finset.nonempty_iff_ne_empty.mpr hXB_ne⟩
        cases hq : bcpQuery c (s ()) with
        | none => exact absurd hq hne
        | some ab =>
          rcases ab with ⟨a, b⟩
          obtain ⟨ha_act, hb_act⟩ := bcpQuery_some_mem hq
          have ha : a ∈ st.XA := hal.1 ▸ ha_act
          have hb : b ∉ st.XB := (Finset.mem_sdiff.mp (hal.2.1 ▸ hb_act)).2
          refine ⟨hal, a, b, rfl, ha, hb, fun a' ha' b' hb' => ?_⟩
          have hmin := bcpQuery_some_min hq (hal.1 ▸ ha')
            (hal.2.1 ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb'⟩)
          have h1 : bcpPairCost c (s ()).weightA (s ()).weightB a b =
              bcpPairCost c st.lp.γA st.lp.γB a b := by
            simp only [bcpPairCost_eq, hal.2.2.1 a ha, hal.2.2.2 b hb]
          have h2 : bcpPairCost c (s ()).weightA (s ()).weightB a' b' =
              bcpPairCost c st.lp.γA st.lp.γB a' b' := by
            simp only [bcpPairCost_eq, hal.2.2.1 a' ha', hal.2.2.2 b' hb']
          rw [h1, h2, bcpPairCost_lazy_eq c st.lp st.XA st.XB ha hb,
            bcpPairCost_lazy_eq c st.lp st.XA st.XB ha' hb'] at hmin
          linarith
    refine hquery.bind
      (next := fun _ _ => (5 * B + 3) * (st.M.card - st.XB.card) +
        (2 * B + 1) * st.visited.length + (B + 2))
      (fun res => ?_) (fun _ _ _ _ _ => by omega)
    cases res with
    | none =>
      exact (StateTransitionSpec.CostHoare.pure (D := multiBcpSpec Unit c)
        (⟨st.M, st.lp, st.α, st.β⟩ : OuterState r n)
        (pre := fun s => BcpAligned st (s ()) ∧
          ∃ a b, (none : Option (Fin r × Fin n)) = some (a, b) ∧ a ∈ st.XA ∧ b ∉ st.XB ∧
            ∀ a' ∈ st.XA, ∀ b', b' ∉ st.XB →
              c (a, b) - st.lp.trueA st.XA a + st.lp.trueB st.XB b ≤
                c (a', b') - st.lp.trueA st.XA a' + st.lp.trueB st.XB b')
        (post := fun (os : OuterState r n) s =>
          HungarianInv c os.M (os.lp.trueA (Finset.univ \ matchedLeft os.M))
            (os.lp.trueB ∅) os.α os.β ∧
          os.M.card = st.M.card + 1 ∧
          OuterAligned os (s ()))
        fun s ⟨_, a, b, hsome, _⟩ => nomatch hsome).consequence
        (fun _ h => h) (fun _ _ h => h) fun _ _ => Nat.zero_le _
    | some ab =>
      rcases ab with ⟨a, b⟩
      let Δ := bcpPairCost c st.lp.γA st.lp.γB a b - st.lp.δ
      let lp₁ : LazyPot r n := { st.lp with δ := st.lp.δ + Δ }
      let α₁ := st.α + Δ
      let Q : Prop :=
        a ∈ st.XA ∧ b ∉ st.XB ∧ 0 ≤ Δ ∧
        c (a, b) - lp₁.trueA st.XA a + lp₁.trueB st.XB b = 0 ∧
        HungarianInv c st.M (lp₁.trueA st.XA) (lp₁.trueB st.XB) α₁ st.β ∧
        (∀ x ∈ st.XA, IsAltPathTo c st.M (lp₁.trueA st.XA) (lp₁.trueB st.XB)
          st.XA st.XB x (st.rootA x) (st.pathA x))
      have hunit := costHoare_unitCall (c := c) bcpCharge
        (pre := fun s => BcpAligned st (s ()) ∧
          ∃ a₀ b₀, some (a, b) = some (a₀, b₀) ∧ a₀ ∈ st.XA ∧ b₀ ∉ st.XB ∧
            ∀ a' ∈ st.XA, ∀ b', b' ∉ st.XB →
              c (a₀, b₀) - st.lp.trueA st.XA a₀ + st.lp.trueB st.XB b₀ ≤
                c (a', b') - st.lp.trueA st.XA a' + st.lp.trueB st.XB b')
        (post := fun _ s => Q ∧ BcpAligned st (s ()))
        fun s ⟨hal, a₀, b₀, heq, ha₀, hb₀, hmin⟩ => by
          have hpair : a = a₀ ∧ b = b₀ := Prod.mk.inj (Option.some.inj heq)
          rcases hpair with ⟨rfl, rfl⟩
          have hΔ_eq : Δ = c (a, b) - st.lp.trueA st.XA a + st.lp.trueB st.XB b := by
            dsimp only [Δ]
            rw [bcpPairCost_lazy_eq c st.lp st.XA st.XB ha₀ hb₀]
            ring
          have hΔ_nonneg : 0 ≤ Δ := hΔ_eq ▸ hinv.hung.feasible a b
          have htrueA_eq : lp₁.trueA st.XA =
              fun x => if x ∈ st.XA then st.lp.trueA st.XA x + Δ else st.lp.trueA st.XA x := by
            ext x
            by_cases hx : x ∈ st.XA <;> simp [lp₁, LazyPot.trueA, hx]; ring
          have htrueB_eq : lp₁.trueB st.XB =
              fun y => if y ∈ st.XB then st.lp.trueB st.XB y + Δ else st.lp.trueB st.XB y := by
            ext y
            by_cases hy : y ∈ st.XB <;> simp [lp₁, LazyPot.trueB, hy]; ring
          have hhung₁ : HungarianInv c st.M (lp₁.trueA st.XA) (lp₁.trueB st.XB) α₁ st.β := by
            refine ⟨hinv.hung.isMatching, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro x y
              rw [htrueA_eq, htrueB_eq]
              by_cases hx : x ∈ st.XA <;> by_cases hy : y ∈ st.XB
              · simp only [hx, hy, ↓reduceIte]; linarith [hinv.hung.feasible x y]
              · simp only [hx, hy, ↓reduceIte]; linarith [hmin x hx y hy, hΔ_eq]
              · simp only [hx, hy, ↓reduceIte]; linarith [hinv.hung.feasible x y, hΔ_nonneg]
              · simp only [hx, hy, ↓reduceIte]; exact hinv.hung.feasible x y
            · intro e he
              rw [htrueA_eq, htrueB_eq]
              have hiff := hinv.matched_iff e he
              by_cases h1 : e.1 ∈ st.XA
              · have h2 : e.2 ∈ st.XB := hiff.mp h1
                simp only [h1, h2, ↓reduceIte]; linarith [hinv.hung.admissible e he]
              · have h2 : e.2 ∉ st.XB := fun hm => h1 (hiff.mpr hm)
                simp only [h1, h2, ↓reduceIte]; exact hinv.hung.admissible e he
            · intro x hx
              rw [htrueA_eq]
              simp only [hinv.unmatchedA_sub x hx, ↓reduceIte, hinv.hung.unmatchedA x hx]
              rfl
            · intro x
              rw [htrueA_eq]
              by_cases hx : x ∈ st.XA
              · simp only [hx, ↓reduceIte]; linarith [hinv.hung.matchedA_le x]
              · simp only [hx, ↓reduceIte]; linarith [hinv.hung.matchedA_le x, hΔ_nonneg]
            · intro y hy
              have hyXB : y ∉ st.XB := fun hm => hy (hinv.XB_sub_matched hm)
              rw [htrueB_eq]
              simp only [hyXB, ↓reduceIte, hinv.hung.unmatchedB y hy]
            · intro y
              rw [htrueB_eq]
              by_cases hy : y ∈ st.XB
              · simp only [hy, ↓reduceIte]; linarith [hinv.hung.matchedB_ge y, hΔ_nonneg]
              · simp only [hy, ↓reduceIte]; exact hinv.hung.matchedB_ge y
          refine ⟨⟨ha₀, hb₀, hΔ_nonneg, ?_, hhung₁, fun x hx => ?_⟩, hal⟩
          · rw [htrueA_eq, htrueB_eq]
            simp only [ha₀, hb₀, ↓reduceIte]; linarith [hΔ_eq]
          · rw [htrueA_eq, htrueB_eq]
            exact (hinv.altPath x hx).shift_pot Δ
      cases hmate : mateOfB st.M b with
      | none =>
        have hb_free : b ∉ matchedRight st.M := mateOfB_eq_none_iff.mp hmate
        let root := st.rootA a
        let M' := augmentByPath st.M a b (st.pathA a)
        have hXA_sdiff : st.XA \ (st.visited.map Prod.snd).toFinset =
            Finset.univ \ matchedLeft st.M := by
          ext x
          simp only [Finset.mem_sdiff, List.mem_toFinset, hinv.visited_XA, Finset.mem_univ,
            true_and]
          exact ⟨fun ⟨hx, hnot⟩ hm => hnot ⟨hx, hm⟩,
            fun hm => ⟨hinv.unmatchedA_sub x hm, fun h => hm h.2⟩⟩
        have hbody : (multiBcpSpec Unit c).CostHoare (multiBcpCharge bcpCharge)
            (fun s => Q ∧ BcpAligned st (s ()))
            (do
              let lp₂ ← rewindVisited c st.visited lp₁
              let lp₃ : LazyPot r n :=
                { lp₂ with γA := Function.update lp₂.γA root (lp₂.γA root + lp₂.δ) }
              let _ ← bcpCall () (BcpOp.deleteA root)
              unitCall
              pure ⟨M', lp₃, α₁, st.β⟩)
            (fun os s =>
              HungarianInv c os.M (os.lp.trueA (Finset.univ \ matchedLeft os.M))
                (os.lp.trueB ∅) os.α os.β ∧
              os.M.card = st.M.card + 1 ∧
              OuterAligned os (s ()))
            (fun _ => (2 * B + 1) * st.visited.length + (B + 1)) := by
          refine (costHoare_and_left (Q := Q) fun hQ => ?_).consequence
            (fun _ h => h) (fun _ _ h => h.2) (fun _ _ => le_rfl)
          rcases hQ with ⟨ha, hb, _, hadm_ab, hhung₁, halt₁⟩
          have hp_a := halt₁ a ha
          have hroot_free : root ∉ matchedLeft st.M := hp_a.root_not_mem
          obtain ⟨hM', hcard', hL', hR', hadm'⟩ :=
            augmentByPath_spec hhung₁.isMatching hhung₁.admissible hp_a hb_free hb hadm_ab
          have hrew := costHoare_rewindVisited c bcpCharge hB st.visited lp₁ st.XA st.XB
            hinv.visited_nodupB hinv.visited_nodupA hinv.visited_XB
            (fun x hx => (hinv.visited_XA x).mp hx |>.1)
          refine hrew.bind (fun lp₂ => ?_) (fun _ _ _ _ _ => le_rfl)
          let lp₃ : LazyPot r n :=
            { lp₂ with γA := Function.update lp₂.γA root (lp₂.γA root + lp₂.δ) }
          have hdel := costHoare_bcpCall (c := c) bcpCharge hB () (BcpOp.deleteA root)
            (pre := fun s => lp₂.δ = lp₁.δ ∧
              (∀ x, lp₂.trueA (st.XA \ (st.visited.map Prod.snd).toFinset) x =
                lp₁.trueA st.XA x) ∧
              (∀ y, lp₂.trueB ∅ y = lp₁.trueB st.XB y) ∧
              (s ()).activeA = st.XA \ (st.visited.map Prod.snd).toFinset ∧
              (s ()).activeB = Finset.univ ∧
              (∀ x ∈ st.XA \ (st.visited.map Prod.snd).toFinset, (s ()).weightA x = lp₂.γA x) ∧
              (∀ y, (s ()).weightB y = lp₂.γB y))
            (post := fun _ s =>
              HungarianInv c M' (lp₃.trueA (Finset.univ \ matchedLeft M'))
                (lp₃.trueB ∅) α₁ st.β ∧
              M'.card = st.M.card + 1 ∧
              OuterAligned ⟨M', lp₃, α₁, st.β⟩ (s ()))
            fun s ⟨_, htA, htB, hactA, hactB, hwA, hwB⟩ => by
              have hA_eq : lp₃.trueA (Finset.univ \ matchedLeft M') = lp₁.trueA st.XA := by
                ext x
                rw [← htA x, hXA_sdiff, hL']
                by_cases hx : x = root
                · subst hx
                  have h1 : root ∉ Finset.univ \ insert (st.rootA a) (matchedLeft st.M) := by
                    simp [root]
                  have h2 : root ∈ Finset.univ \ matchedLeft st.M :=
                    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hroot_free⟩
                  simp only [LazyPot.trueA, h1, h2, ↓reduceIte, lp₃, Function.update_self]
                · have hiff : x ∈ Finset.univ \ insert (st.rootA a) (matchedLeft st.M) ↔
                      x ∈ Finset.univ \ matchedLeft st.M := by simp [hx, root]
                  simp only [LazyPot.trueA, hiff, lp₃, Function.update_of_ne hx]
              have hB_eq : lp₃.trueB ∅ = lp₁.trueB st.XB := by ext y; exact htB y
              refine ⟨?_, hcard', ?_⟩
              · rw [hA_eq, hB_eq]
                refine ⟨hM', hhung₁.feasible, hadm', ?_, hhung₁.matchedA_le, ?_, hhung₁.matchedB_ge⟩
                · intro x hx
                  rw [hL'] at hx
                  exact hhung₁.unmatchedA x fun hm => hx (Finset.mem_insert_of_mem hm)
                · intro y hy
                  rw [hR'] at hy
                  exact hhung₁.unmatchedB y fun hm => hy (Finset.mem_insert_of_mem hm)
              · simp only [Function.update_self, bcpStep_deleteA]
                refine ⟨?_, hactB, ?_, hwB⟩
                · rw [hactA, hXA_sdiff, hL']
                  ext x; simp [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, root]
                · intro x hx
                  rw [hL'] at hx
                  have hne : x ≠ root := fun h => hx (h ▸ Finset.mem_insert_self _ _)
                  have hx_old : x ∈ st.XA \ (st.visited.map Prod.snd).toFinset := by
                    rw [hXA_sdiff]
                    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm =>
                      hx (Finset.mem_insert_of_mem hm)⟩
                  simp only [lp₃, Function.update_of_ne hne, hwA x hx_old]
          have hfin := (costHoare_unitCall (c := c) bcpCharge
            (pre := fun s => HungarianInv c M' (lp₃.trueA (Finset.univ \ matchedLeft M'))
              (lp₃.trueB ∅) α₁ st.β ∧ M'.card = st.M.card + 1 ∧
              OuterAligned ⟨M', lp₃, α₁, st.β⟩ (s ()))
            (post := fun _ s => HungarianInv c M' (lp₃.trueA (Finset.univ \ matchedLeft M'))
              (lp₃.trueB ∅) α₁ st.β ∧ M'.card = st.M.card + 1 ∧
              OuterAligned ⟨M', lp₃, α₁, st.β⟩ (s ()))
            fun _ hs => hs).bind
            (fun _ => StateTransitionSpec.CostHoare.pure (D := multiBcpSpec Unit c)
              (⟨M', lp₃, α₁, st.β⟩ : OuterState r n)
              (post := fun (os : OuterState r n) s =>
                HungarianInv c os.M (os.lp.trueA (Finset.univ \ matchedLeft os.M))
                  (os.lp.trueB ∅) os.α os.β ∧
                os.M.card = st.M.card + 1 ∧
                OuterAligned os (s ()))
              fun _ h => h)
            fun _ _ _ _ _ => le_rfl
          exact hdel.bind (fun _ => hfin) fun _ _ _ _ _ => le_rfl
        refine hunit.bind
          (next := fun _ _ => (2 * B + 1) * st.visited.length + (B + 1))
          (fun _ => ?_) (fun _ _ _ _ _ => by omega)
        simpa only [hmate] using hbody
      | some a' =>
        have ha'b : (a', b) ∈ st.M := (mateOfB_eq_some_iff hinv.hung.isMatching).mp hmate
        let lp₂ : LazyPot r n :=
          { lp₁ with
            γB := Function.update lp₁.γB b (lp₁.γB b - lp₁.δ)
            γA := Function.update lp₁.γA a' (lp₁.γA a' - lp₁.δ) }
        let st' : SearchState r n :=
          { st with
            XA := insert a' st.XA
            XB := insert b st.XB
            lp := lp₂
            α := α₁
            rootA := Function.update st.rootA a' (st.rootA a)
            pathA := Function.update st.pathA a' ((a, b) :: st.pathA a)
            visited := (b, a') :: st.visited }
        have hbody : (multiBcpSpec Unit c).CostHoare (multiBcpCharge bcpCharge)
            (fun s => Q ∧ BcpAligned st (s ()))
            (do
              let _ ← bcpCall () (BcpOp.deleteB b)
              let _ ← bcpCall () (BcpOp.insertA a' (lp₁.γA a' - lp₁.δ))
              unitCall
              hungarianSearchLoop c fuel st')
            (fun os s =>
              HungarianInv c os.M (os.lp.trueA (Finset.univ \ matchedLeft os.M))
                (os.lp.trueB ∅) os.α os.β ∧
              os.M.card = st.M.card + 1 ∧
              OuterAligned os (s ()))
            (fun _ => (5 * B + 3) * (st.M.card - st.XB.card) +
              (2 * B + 1) * st.visited.length + (B + 1)) := by
          refine (costHoare_and_left (Q := Q) fun hQ => ?_).consequence
            (fun _ h => h) (fun _ _ h => h.2) (fun _ _ => le_rfl)
          rcases hQ with ⟨ha, hb, _, hadm_ab, hhung₁, halt₁⟩
          have ha'_notXA : a' ∉ st.XA := fun hm => hb ((hinv.matched_iff (a', b) ha'b).mp hm)
          have htrueA₂ : lp₂.trueA st'.XA = lp₁.trueA st.XA := by
            ext x
            by_cases hx : x = a'
            · subst hx
              simp only [LazyPot.trueA, st', Finset.mem_insert_self, ↓reduceIte, ha'_notXA, lp₂,
                Function.update_self]
              ring
            · have hiff : x ∈ st'.XA ↔ x ∈ st.XA := by simp [st', hx]
              simp only [LazyPot.trueA, hiff, lp₂, Function.update_of_ne hx]
          have htrueB₂ : lp₂.trueB st'.XB = lp₁.trueB st.XB := by
            ext y
            by_cases hy : y = b
            · subst hy
              simp only [LazyPot.trueB, st', Finset.mem_insert_self, ↓reduceIte, hb, lp₂,
                Function.update_self]
              ring
            · have hiff : y ∈ st'.XB ↔ y ∈ st.XB := by simp [st', hy]
              simp only [LazyPot.trueB, hiff, lp₂, Function.update_of_ne hy]
          have hinv' : SearchInv c st' := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [htrueA₂, htrueB₂]; exact hhung₁
            · intro x hx; exact Finset.mem_insert_of_mem (hinv.unmatchedA_sub x hx)
            · intro y hy
              rcases Finset.mem_insert.mp hy with rfl | hy
              · exact mem_matchedRight.mpr ⟨a', ha'b⟩
              · exact hinv.XB_sub_matched hy
            · intro e he
              simp only [st', Finset.mem_insert]
              exact ⟨fun h => h.elim
                  (fun h1 => Or.inl (hhung₁.isMatching.2.1 a' e.2 b (h1 ▸ he) ha'b))
                  (fun h1 => Or.inr ((hinv.matched_iff e he).mp h1)),
                fun h => h.elim
                  (fun h2 => Or.inl (hhung₁.isMatching.2.2 e.1 a' b (h2 ▸ he) ha'b))
                  (fun h2 => Or.inr ((hinv.matched_iff e he).mpr h2))⟩
            · intro x hx
              rw [htrueA₂, htrueB₂]
              by_cases hxa' : x = a'
              · subst hxa'
                simp only [st', Function.update_self]
                have hpa := halt₁ a ha
                obtain ⟨hmemL, hmemR, _, hroot_mem⟩ := hpa.mem_left
                refine .step (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _) ha'b
                  hadm_ab
                  (fun e he hEq => ha'_notXA (hEq ▸ hmemL e he))
                  (fun e he hEq => hb (hEq ▸ hmemR e he))
                  (fun hEq => ha'_notXA (hEq ▸ hroot_mem))
                  (by rw [Finset.erase_insert ha'_notXA, Finset.erase_insert hb]; exact hpa)
              · have hxXA : x ∈ st.XA := (Finset.mem_insert.mp hx).resolve_left hxa'
                simp only [st', Function.update_of_ne hxa']
                exact (halt₁ x hxXA).mono (Finset.subset_insert _ _) (Finset.subset_insert _ _)
            · simp only [st', List.map_cons, List.nodup_cons]
              exact ⟨fun hm => hb ((hinv.visited_XB b).mpr hm), hinv.visited_nodupB⟩
            · simp only [st', List.map_cons, List.nodup_cons]
              exact ⟨fun hm => ha'_notXA ((hinv.visited_XA a').mp hm).1, hinv.visited_nodupA⟩
            · intro y
              simp only [st', Finset.mem_insert, List.map_cons, List.mem_cons, hinv.visited_XB]
            · intro x
              simp only [st', List.map_cons, List.mem_cons, hinv.visited_XA, Finset.mem_insert]
              exact ⟨fun h => h.elim
                  (fun r => by subst r; exact ⟨Or.inl rfl, mem_matchedLeft.mpr ⟨b, ha'b⟩⟩)
                  (fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩),
                fun ⟨h1, h2⟩ => h1.elim Or.inl (fun h => Or.inr ⟨h, h2⟩)⟩
          have hXB_lt : st.XB.card < st.M.card := by
            have hb_mr : b ∈ matchedRight st.M := mem_matchedRight.mpr ⟨a', ha'b⟩
            have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨hinv.XB_sub_matched, fun heq => hb (heq ▸ hb_mr)⟩)
            rwa [card_matchedRight hinv.hung.isMatching] at hlt
          have hXB'_card : st'.XB.card = st.XB.card + 1 := Finset.card_insert_of_notMem hb
          have hdelB := costHoare_bcpCall (c := c) bcpCharge hB () (BcpOp.deleteB b)
            (pre := fun s => BcpAligned st (s ()))
            (post := fun _ s => (s ()).activeA = st.XA ∧
              (s ()).activeB = Finset.univ \ st'.XB ∧
              (∀ x ∈ st.XA, (s ()).weightA x = lp₁.γA x) ∧
              (∀ y, y ∉ st'.XB → (s ()).weightB y = lp₂.γB y))
            fun s hal => by
              simp only [Function.update_self, bcpStep_deleteB]
              refine ⟨hal.1, ?_, hal.2.2.1, ?_⟩
              · rw [hal.2.1]
                ext y; simp [st', Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]
              · intro y hy
                have hne : y ≠ b := fun h => hy (h ▸ Finset.mem_insert_self _ _)
                have hyXB : y ∉ st.XB := fun hm => hy (Finset.mem_insert_of_mem hm)
                simp only [lp₂, lp₁, Function.update_of_ne hne, hal.2.2.2 y hyXB]
          have hinsA := costHoare_bcpCall (c := c) bcpCharge hB ()
            (BcpOp.insertA a' (lp₁.γA a' - lp₁.δ))
            (pre := fun s => (s ()).activeA = st.XA ∧ (s ()).activeB = Finset.univ \ st'.XB ∧
              (∀ x ∈ st.XA, (s ()).weightA x = lp₁.γA x) ∧
              (∀ y, y ∉ st'.XB → (s ()).weightB y = lp₂.γB y))
            (post := fun _ s => BcpAligned st' (s ()))
            fun s ⟨hactA, hactB, hwA, hwB⟩ => by
              simp only [Function.update_self, bcpStep_insertA]
              refine ⟨by simp [hactA, st'], hactB, ?_, hwB⟩
              intro x hx
              by_cases hxa' : x = a'
              · subst hxa'; simp [st', lp₂]
              · have hxXA : x ∈ st.XA := (Finset.mem_insert.mp hx).resolve_left hxa'
                simp only [st', lp₂, Function.update_of_ne hxa', hwA x hxXA]
          have hunit₂ := costHoare_unitCall (c := c) bcpCharge
            (pre := fun s => BcpAligned st' (s ())) (post := fun _ s => BcpAligned st' (s ()))
            fun _ hs => hs
          have hrec := costHoare_hungarianSearchLoop c bcpCharge hB fuel st' hinv' hMr hMn
            (by change st.M.card - st'.XB.card < fuel; omega)
          have h123 := (hdelB.bind (fun _ => hinsA) fun _ _ _ _ _ => le_rfl).bind
            (fun _ => hunit₂) fun _ _ _ _ _ => le_rfl
          refine h123.bind (fun _ => hrec) fun _ _ _ _ _ => ?_
          have hsub : st.M.card - st.XB.card = (st'.M.card - st'.XB.card) + 1 := by
            change st.M.card - st.XB.card = (st.M.card - st'.XB.card) + 1; omega
          have hvis_len : st'.visited.length = st.visited.length + 1 := rfl
          rw [hsub, hvis_len]
          exact Nat.le_of_eq (by ring)
        refine hunit.bind
          (next := fun _ _ => (5 * B + 3) * (st.M.card - st.XB.card) +
            (2 * B + 1) * st.visited.length + (B + 1))
          (fun _ => ?_) (fun _ _ _ _ _ => by omega)
        simpa only [hmate] using hbody

private theorem costHoare_hungarianIterations (c : Fin r × Fin n → ℝ)
    (bcpCharge : Unit → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    ∀ (m : ℕ) (os : OuterState r n),
      HungarianInv c os.M (os.lp.trueA (Finset.univ \ matchedLeft os.M))
        (os.lp.trueB ∅) os.α os.β →
      os.M.card + m ≤ r →
      os.M.card + m ≤ n →
      (multiBcpSpec Unit c).CostHoare (multiBcpCharge bcpCharge)
        (fun s => OuterAligned os (s ()))
        (hungarianIterations c m os)
        (fun os' s =>
          HungarianInv c os'.M (os'.lp.trueA (Finset.univ \ matchedLeft os'.M))
            (os'.lp.trueB ∅) os'.α os'.β ∧
          os'.M.card = os.M.card + m ∧
          OuterAligned os' (s ()))
        (fun _ => m * ((5 * B + 3) * (os.M.card + m) + (2 * B + 2)))
  | 0, os, hhung, _, _ =>
    (StateTransitionSpec.CostHoare.pure os fun s hal => ⟨hhung, by simp, hal⟩).consequence
      (fun _ h => h) (fun _ _ h => h) fun _ _ => Nat.zero_le _
  | m + 1, os, hhung, hmr, hmn => by
    unfold hungarianIterations
    let XA₀ := Finset.univ \ matchedLeft os.M
    let st₀ : SearchState r n :=
      { M := os.M, XA := XA₀, XB := ∅, lp := os.lp, α := os.α, β := os.β,
        rootA := id, pathA := fun _ => [], visited := [] }
    have hinv₀ : SearchInv c st₀ := by
      refine ⟨hhung, fun a ha => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩,
        Finset.empty_subset _, ?_, ?_, by simp [st₀], by simp [st₀], by simp [st₀], ?_⟩
      · intro e he
        simp only [st₀, XA₀, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_not]
        exact mem_matchedLeft.mpr ⟨e.2, he⟩
      · intro a ha
        exact .root ha (Finset.mem_sdiff.mp ha).2
      · intro a
        simp only [st₀, List.map_nil, List.not_mem_nil, XA₀, Finset.mem_sdiff, Finset.mem_univ,
          true_and, false_iff, not_and]
        intro h; exact h
    have hal_iff : ∀ s : Unit → BcpState r n, OuterAligned os (s ()) → BcpAligned st₀ (s ()) := by
      rintro s ⟨hA, hB', hwA, hwB⟩
      refine ⟨hA, by simpa [st₀] using hB', fun a ha => hwA a (Finset.mem_sdiff.mp ha).2,
        fun b _ => hwB b⟩
    have hsearch := costHoare_hungarianSearchLoop c bcpCharge hB (os.M.card + 1) st₀ hinv₀
      (by change os.M.card < r; omega) (by change os.M.card < n; omega) (by simp [st₀])
    refine (hsearch.consequence hal_iff (fun _ _ h => h) (fun _ _ => le_rfl)).bind
      (next := fun _ _ => m * ((5 * B + 3) * (os.M.card + (m + 1)) + (2 * B + 2)))
      (fun os' => ?_) (fun _ _ _ _ _ => ?_)
    · refine (costHoare_and_left (D := multiBcpSpec Unit c)
          (Q := HungarianInv c os'.M
            (os'.lp.trueA (Finset.univ \ matchedLeft os'.M)) (os'.lp.trueB ∅) os'.α os'.β ∧
            os'.M.card = os.M.card + 1)
          (post := fun (os'' : OuterState r n) s =>
            HungarianInv c os''.M (os''.lp.trueA (Finset.univ \ matchedLeft os''.M))
              (os''.lp.trueB ∅) os''.α os''.β ∧
            os''.M.card = os'.M.card + m ∧
            OuterAligned os'' (s ()))
          fun ⟨hhung', hcard'⟩ => ?_).consequence
        (fun _ ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩)
        (fun os'' s ⟨⟨_, hcard'⟩, h1, h2, h3⟩ => ⟨h1, by omega, h3⟩)
        (fun _ _ => le_rfl)
      have hrec := costHoare_hungarianIterations c bcpCharge hB m os' hhung'
        (by omega) (by omega)
      exact hrec.consequence (fun _ h => h) (fun _ _ h => h) fun _ _ => by
        rw [hcard']; exact Nat.le_of_eq (by ring)
    · simp only [st₀, Finset.card_empty, Nat.sub_zero, List.length_nil, mul_zero, add_zero]
      have hle : os.M.card ≤ os.M.card + (m + 1) := by omega
      have h1 : (5 * B + 3) * os.M.card ≤ (5 * B + 3) * (os.M.card + (m + 1)) :=
        Nat.mul_le_mul_left _ hle
      have hstep_eq : (m + 1) * ((5 * B + 3) * (os.M.card + (m + 1)) + (2 * B + 2)) =
          ((5 * B + 3) * (os.M.card + (m + 1)) + (2 * B + 2)) +
            m * ((5 * B + 3) * (os.M.card + (m + 1)) + (2 * B + 2)) := by ring
      omega

/-- Operation-level cost budget for `hungarianPartialMatching` when each BCP operation
costs at most `B` (`main.tex` §2). -/
def hungarianBudget (B r n k : ℕ) : ℕ :=
  B * (r + n) + k * ((5 * B + 3) * k + (2 * B + 2))

/-- **Section 2 exact correctness and `CostHoare` bound**: for any nonnegative cost matrix
`c : Fin r × Fin n → ℝ`, `k ≤ r`, `k ≤ n`, and any dynamic BCP charging at most `B` per operation,
`hungarianPartialMatching c k` returns an exact minimum-cost partial matching of size `k`
with total cost at most `hungarianBudget B r n k`. -/
theorem costHoare_hungarianPartialMatching {c : Fin r × Fin n → ℝ} (hc : ∀ e, 0 ≤ c e)
    {k : ℕ} (hkr : k ≤ r) (hkn : k ≤ n)
    (bcpCharge : Unit → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    (multiBcpSpec Unit c).CostHoare (multiBcpCharge bcpCharge)
      (· = fun _ => BcpState.empty r n)
      (hungarianPartialMatching c k)
      (fun M _ => IsMinCostPartialMatching c k M)
      (fun _ => hungarianBudget B r n k) := by
  unfold hungarianPartialMatching
  have hinit := costHoare_initHungarianBcp c bcpCharge hB
  have h0_inv : HungarianInv c (∅ : Finset (Fin r × Fin n))
      ((LazyPot.zero r n).trueA (Finset.univ \ matchedLeft (∅ : Finset (Fin r × Fin n))))
      ((LazyPot.zero r n).trueB ∅) 0 0 := by
    have hA : (LazyPot.zero r n).trueA
        (Finset.univ \ matchedLeft (∅ : Finset (Fin r × Fin n))) = fun _ => 0 := by
      ext a; simp [LazyPot.trueA, LazyPot.zero]
    have hB0 : (LazyPot.zero r n).trueB ∅ = fun _ => 0 := by
      ext b; simp [LazyPot.trueB, LazyPot.zero]
    rw [hA, hB0]
    exact hungarianInv_empty hc
  have hit := costHoare_hungarianIterations c bcpCharge hB k ⟨∅, LazyPot.zero r n, 0, 0⟩
    h0_inv (by simpa using hkr) (by simpa using hkn)
  refine hinit.bind (fun _ => hit.bind (fun os =>
      StateTransitionSpec.CostHoare.pure os.M fun _ ⟨hhung, hcard, _⟩ => by
        have hopt := isMinCostPartialMatching_of_hungarianInv hhung
        simpa [hcard] using hopt)
    fun _ _ _ _ _ => le_rfl) fun _ _ _ _ _ => by
      simp [hungarianBudget]

/-- Monotonicity of `hungarianBudget`. -/
theorem hungarianBudget_mono {B B' r r' n n' k k' : ℕ}
    (hB : B ≤ B') (hr : r ≤ r') (hn : n ≤ n') (hk : k ≤ k') :
    hungarianBudget B r n k ≤ hungarianBudget B' r' n' k' := by
  unfold hungarianBudget
  gcongr

/-- **Theorem 1.1 (`theorem:hung`, `main.tex` L348–L353)**:
Given two planar point sets `A` and `B` each of size at most `n` and an integer `k ≤ min |A| |B|`,
for any dynamic BCP data structure with `O((log n)^d)` per-operation time (such as Kaplan et al.
[KMRSS17]), `hungarianPartialMatching` computes an exact minimum-cost size-`k` matching between
`A` and `B` under `c(a, b) = ‖a - b‖_p^q` in `O((n + k^2) * (log n)^d)` time. -/
theorem theorem_hung (p q : ℕ+) (C d : ℕ) :
    ∃ f : ℕ × ℕ → ℕ, Monotone f ∧
      (fun x : ℕ × ℕ => (f x : ℝ)) =O[Filter.comap Prod.fst Filter.atTop]
        (fun x : ℕ × ℕ => (((x.1 + x.2 ^ 2) * (Nat.log 2 x.1) ^ d : ℕ) : ℝ)) ∧
      ∀ (n k : ℕ) (A B : Finset (EuclideanSpace ℝ (Fin 2))),
        A.card ≤ n → B.card ≤ n → k ≤ A.card → k ≤ B.card →
        let eA := A.equivFin.symm
        let eB := B.equivFin.symm
        let c : Fin A.card × Fin B.card → ℝ := fun e => lpDistPow p q (eA e.1).1 (eB e.2).1
        ∀ bcpCharge : Unit → BcpState A.card B.card → BcpOp A.card B.card → ℕ,
          (∀ idx s op, bcpCharge idx s op ≤ C * (Nat.log 2 n + 1) ^ d) →
          (multiBcpSpec Unit c).CostHoare (multiBcpCharge bcpCharge)
            (· = fun _ => BcpState.empty A.card B.card)
            (do
              let M ← hungarianPartialMatching c k
              pure (mapMatching eA eB M))
            (fun M _ => IsMinCostPartialMatching (planarCost p q A B) k M)
            (fun _ => f (n, k)) := by
  let polylog (n : ℕ) : ℕ := C * (Nat.log 2 n + 1) ^ d
  refine ⟨fun x => hungarianBudget (polylog x.1) x.1 x.1 x.2, ?_, ?_, ?_⟩
  · rintro ⟨n₁, k₁⟩ ⟨n₂, k₂⟩ ⟨hn, hk⟩
    have hpl : polylog n₁ ≤ polylog n₂ :=
      Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right hn) 1) d)
    exact hungarianBudget_mono hpl hn hn hk
  · refine Asymptotics.IsBigO.of_bound ((9 * C + 5) * 2 ^ d : ℝ) (Filter.eventually_comap.mpr ?_)
    filter_upwards [Filter.eventually_ge_atTop 2] with _ hn ⟨n, k⟩ rfl
    have hL : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by simpa using hn)
    have hpow_le : (Nat.log 2 n + 1) ^ d ≤ 2 ^ d * (Nat.log 2 n) ^ d := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by omega) d
    have hLpow_pos : 1 ≤ (Nat.log 2 n) ^ d := Nat.one_le_pow d _ hL
    have hpl_le : polylog n ≤ C * 2 ^ d * (Nat.log 2 n) ^ d := by
      dsimp only [polylog]
      calc C * (Nat.log 2 n + 1) ^ d ≤ C * (2 ^ d * (Nat.log 2 n) ^ d) :=
            Nat.mul_le_mul_left C hpow_le
        _ = C * 2 ^ d * (Nat.log 2 n) ^ d := by ring
    have hnat : hungarianBudget (polylog n) n n k ≤
        (9 * C + 5) * 2 ^ d * ((n + k ^ 2) * (Nat.log 2 n) ^ d) := by
      unfold hungarianBudget
      have hk_le_k2 : k ≤ k ^ 2 := by nlinarith
      have h1_le_2d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
      have h1_le_2dL : 1 ≤ 2 ^ d * (Nat.log 2 n) ^ d := Nat.mul_pos h1_le_2d hLpow_pos
      have hA : polylog n * (n + n) ≤ (2 * C * 2 ^ d * (Nat.log 2 n) ^ d) * n := by
        calc polylog n * (n + n) ≤ (C * 2 ^ d * (Nat.log 2 n) ^ d) * (2 * n) := by
              have : n + n = 2 * n := by ring
              rw [this]; exact Nat.mul_le_mul_right _ hpl_le
          _ = (2 * C * 2 ^ d * (Nat.log 2 n) ^ d) * n := by ring
      have hB : k * ((5 * polylog n + 3) * k + (2 * polylog n + 2)) ≤
          ((7 * C + 5) * 2 ^ d * (Nat.log 2 n) ^ d) * k ^ 2 := by
        calc k * ((5 * polylog n + 3) * k + (2 * polylog n + 2))
            = (5 * polylog n + 3) * k ^ 2 + (2 * polylog n + 2) * k := by ring
          _ ≤ (5 * polylog n + 3) * k ^ 2 + (2 * polylog n + 2) * k ^ 2 := by gcongr
          _ = (7 * polylog n + 5) * k ^ 2 := by ring
          _ ≤ ((7 * C + 5) * 2 ^ d * (Nat.log 2 n) ^ d) * k ^ 2 := by
              gcongr; nlinarith [hpl_le, h1_le_2dL]
      calc polylog n * (n + n) + k * ((5 * polylog n + 3) * k + (2 * polylog n + 2))
          ≤ (2 * C * 2 ^ d * (Nat.log 2 n) ^ d) * n +
              ((7 * C + 5) * 2 ^ d * (Nat.log 2 n) ^ d) * k ^ 2 := add_le_add hA hB
        _ ≤ ((9 * C + 5) * 2 ^ d * (Nat.log 2 n) ^ d) * n +
              ((9 * C + 5) * 2 ^ d * (Nat.log 2 n) ^ d) * k ^ 2 := by gcongr <;> nlinarith
        _ = (9 * C + 5) * 2 ^ d * ((n + k ^ 2) * (Nat.log 2 n) ^ d) := by ring
    rw [Real.norm_natCast, Real.norm_natCast]
    exact_mod_cast hnat
  · intro n k A B hAn hBn hkA hkB eA eB c bcpCharge hcharge
    have hch : (multiBcpSpec Unit c).CostHoare (multiBcpCharge bcpCharge)
        (· = fun _ => BcpState.empty A.card B.card)
        (hungarianPartialMatching c k)
        (fun M _ => IsMinCostPartialMatching c k M)
        (fun _ => hungarianBudget (polylog n) A.card B.card k) :=
      costHoare_hungarianPartialMatching (fun e => lpDistPow_nonneg p q _ _) hkA hkB
        bcpCharge hcharge
    have hbind := hch.bind
      (post := fun M' _ => IsMinCostPartialMatching (planarCost p q A B) k M')
      (fun M => StateTransitionSpec.CostHoare.pure (mapMatching eA eB M)
        (post := fun M' _ => IsMinCostPartialMatching (planarCost p q A B) k M')
        fun _ hM => isMinCostPartialMatching_mapMatching (c' := planarCost p q A B) eA eB hM)
      fun _ _ _ _ _ => le_rfl
    exact hbind.consequence (fun _ h => h) (fun _ _ h => h) fun _ _ =>
      hungarianBudget_mono le_rfl hAn hBn le_rfl

end Algorithm

end Papers.arxiv_1903_09358

