module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darren Glass, Joshua Wagner, "Arithmetical
   Structures on Paths With a Doubled Edge", arXiv:1903.01398 (v1),
   https://arxiv.org/abs/1903.01398.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BallotExt
public import Papers.arxiv_1903_01398.MinusContinuedFraction
public import Papers.arxiv_1903_01398.Smoothing

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smooth Ancestors and Ballot-Number Descendant Enumeration

Formalization of Theorem 2.2 and Corollary 2.3 from Section 2 of Darren Glass and Joshua Wagner,
"Arithmetical Structures on Paths With a Doubled Edge"
(`wagner-glass-2-20-19.tex`, `arXiv:1903.01398v1`, lines 273–285).
See `Papers/arxiv_1903_01398/SmoothParam.lean` for Lemma 2.4, Lemma 2.6, Theorem 2.9, and
$\overline{\mathbf{r}}$ parameterizations.

## Main declarations

- `SubdivTree`, `SubdivForest`, `natCard_subdivTree_leafCount`, `natCard_subdivForest`.
- `leftMinSubseq`, `evalGap`, `expandArm`, `existsUnique_smooth_ancestor`,
  `card_descendants_eq_mul_ballotTriangle`, `card_descendants_eq_mul_ballotTriangle'`,
  `arithCount_eq_sum_smoothArithCount`.

## Source correspondence

- Section 2 (`wagner-glass-2-20-19.tex`, `lines 273–285`):
  Theorem 2.2, Corollary 2.3.
-/

public section

namespace Papers.arxiv_1903_01398

/-! ### Subdivision trees, forests, and ballot counting -/

section SubdivTrees

/-- Full binary subdivision trees indexing reverse-smoothing insertions in a single gap. -/
inductive SubdivTree : Type
  | leaf : SubdivTree
  | node (l r : SubdivTree) : SubdivTree
  deriving DecidableEq

/-- Number of leaves of a subdivision tree (`1` for `leaf`, additive on `node`). -/
def SubdivTree.leafCount : SubdivTree → ℕ
  | .leaf => 1
  | .node l r => l.leafCount + r.leafCount

@[simp] theorem SubdivTree.leafCount_leaf : SubdivTree.leafCount .leaf = 1 := by
  rw [SubdivTree.leafCount]

@[simp] theorem SubdivTree.leafCount_node (l r : SubdivTree) :
    SubdivTree.leafCount (.node l r) = l.leafCount + r.leafCount := by
  rw [SubdivTree.leafCount]

theorem SubdivTree.one_le_leafCount : ∀ t : SubdivTree, 1 ≤ t.leafCount
  | .leaf => le_rfl
  | .node l r => by have := l.one_le_leafCount; have := r.one_le_leafCount; simp; omega

private def subdivTreeOneEquiv : {t : SubdivTree // t.leafCount = 1} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨.leaf, SubdivTree.leafCount_leaf⟩
  left_inv := by
    rintro ⟨t, ht⟩; rcases t with _ | ⟨l, r⟩
    · rfl
    · have := l.one_le_leafCount; have := r.one_le_leafCount; simp at ht; omega
  right_inv _ := rfl

private def subdivTreeSplitEquiv (k : ℕ) :
    {t : SubdivTree // t.leafCount = k + 2} ≃
      Σ p : Finset.antidiagonal k,
        {l : SubdivTree // l.leafCount = p.1.1 + 1} ×
          {r : SubdivTree // r.leafCount = p.1.2 + 1} where
  toFun
    | ⟨.leaf, ht⟩ => absurd ht (by simp)
    | ⟨.node l r, ht⟩ =>
      have hl := l.one_le_leafCount; have hr := r.one_le_leafCount
      ⟨⟨(l.leafCount - 1, r.leafCount - 1), Finset.mem_antidiagonal.mpr (by simp at ht; omega)⟩,
        ⟨l, by dsimp; omega⟩, ⟨r, by dsimp; omega⟩⟩
  invFun p := ⟨.node p.2.1.1 p.2.2.1, by
    have hp := Finset.mem_antidiagonal.mp p.1.2; simp [p.2.1.2, p.2.2.2]; omega⟩
  left_inv | ⟨.leaf, ht⟩ => absurd ht (by simp) | ⟨.node _ _, _⟩ => rfl
  right_inv := by
    rintro ⟨⟨⟨i, j⟩, _⟩, ⟨l, hl⟩, ⟨r, hr⟩⟩; dsimp only at hl hr
    obtain rfl : i = l.leafCount - 1 := by omega
    obtain rfl : j = r.leafCount - 1 := by omega
    rfl

private lemma subdivTree_zero_empty : IsEmpty {t : SubdivTree // t.leafCount = 0} :=
  ⟨fun ⟨t, ht⟩ ↦ by have := t.one_le_leafCount; omega⟩

instance instFiniteSubdivTreeLeafCount (d : ℕ) : Finite {t : SubdivTree // t.leafCount = d} := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rcases d with _ | _ | k
    · have _ := subdivTree_zero_empty; infer_instance
    · exact Finite.of_equiv _ subdivTreeOneEquiv.symm
    · have _ : ∀ p : Finset.antidiagonal k, Finite ({l : SubdivTree // l.leafCount = p.1.1 + 1} ×
          {r : SubdivTree // r.leafCount = p.1.2 + 1}) := fun p ↦ by
        have hp := Finset.mem_antidiagonal.mp p.2
        have _ := ih (p.1.1 + 1) (by omega); have _ := ih (p.1.2 + 1) (by omega); infer_instance
      exact Finite.of_equiv _ (subdivTreeSplitEquiv k).symm

theorem natCard_subdivTree_leafCount (d : ℕ) :
    Nat.card {t : SubdivTree // t.leafCount = d} = if d = 0 then 0 else catalan (d - 1) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rcases d with _ | _ | k
    · have _ := subdivTree_zero_empty; simp [Nat.card_of_isEmpty]
    · rw [ite_eq_right (by omega), Nat.card_congr subdivTreeOneEquiv]; simp
    · rw [ite_eq_right (by omega), show k + 1 + 1 - 1 = k + 1 by omega,
        Nat.card_congr (subdivTreeSplitEquiv k), Nat.card_sigma]
      have hcongr : (∑ p : Finset.antidiagonal k,
          Nat.card ({l : SubdivTree // l.leafCount = p.1.1 + 1} ×
            {r : SubdivTree // r.leafCount = p.1.2 + 1})) =
          ∑ p : Finset.antidiagonal k, catalan p.1.1 * catalan p.1.2 := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hp := Finset.mem_antidiagonal.mp p.2
        rw [Nat.card_prod, ih (p.1.1 + 1) (by omega), ih (p.1.2 + 1) (by omega)]; simp
      rw [hcongr, Finset.sum_coe_sort (Finset.antidiagonal k) (fun p ↦ catalan p.1 * catalan p.2),
        ← catalan_succ']

/-- Forest of `k` subdivision trees with total leaf count `n`. -/
abbrev SubdivForest (k n : ℕ) : Type :=
  {f : List SubdivTree // f.length = k ∧ (f.map SubdivTree.leafCount).sum = n}

private lemma length_le_sum_leafCount : ∀ f : List SubdivTree,
    f.length ≤ (f.map SubdivTree.leafCount).sum
  | [] => le_rfl
  | t :: ts => by have := t.one_le_leafCount; have := length_le_sum_leafCount ts; simp; omega

private lemma subdivForest_empty {k n : ℕ} (h : n < k) : IsEmpty (SubdivForest k n) :=
  ⟨fun ⟨f, h1, h2⟩ ↦ by have := length_le_sum_leafCount f; omega⟩

private def subdivForestOneEquiv (n : ℕ) :
    SubdivForest 1 n ≃ {t : SubdivTree // t.leafCount = n} where
  toFun
    | ⟨[], hlen, _⟩ => absurd hlen (by simp)
    | ⟨t :: ts, hlen, hsum⟩ => ⟨t, by
        have : ts = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
        subst this; simpa using hsum⟩
  invFun t := ⟨[t.1], rfl, by simp [t.2]⟩
  left_inv
    | ⟨[], hlen, _⟩ => absurd hlen (by simp)
    | ⟨t :: ts, hlen, _⟩ => Subtype.ext (by
        have : ts = [] := List.length_eq_zero_iff.mp (by simpa using hlen); subst this; rfl)
  right_inv _ := rfl

private def subdivForestSuccEquiv {k n : ℕ} :
    SubdivForest (k + 1) n ≃
      Σ i : Finset.Icc 1 (n - k),
        {t : SubdivTree // t.leafCount = i.1} × SubdivForest k (n - i.1) where
  toFun
    | ⟨[], hlen, _⟩ => absurd hlen (by simp)
    | ⟨t :: ts, hlen, hsum⟩ =>
      have hts_len : ts.length = k := by simpa using hlen
      have hle : k ≤ (ts.map SubdivTree.leafCount).sum := by
        simpa [hts_len] using length_le_sum_leafCount ts
      ⟨⟨t.leafCount, Finset.mem_Icc.mpr ⟨t.one_le_leafCount, by simp at hsum; omega⟩⟩, ⟨t, rfl⟩,
        ⟨ts, hts_len, by simp at hsum; dsimp only; omega⟩⟩
  invFun p := ⟨p.2.1.1 :: p.2.2.1, by simp [p.2.2.2.1], by
    have hi := Finset.mem_Icc.mp p.1.2
    simp only [List.map_cons, List.sum_cons, p.2.1.2, p.2.2.2.2]; omega⟩
  left_inv | ⟨[], hlen, _⟩ => absurd hlen (by simp) | ⟨_ :: _, _, _⟩ => rfl
  right_inv := by
    rintro ⟨⟨i, _⟩, ⟨t, ht⟩, ⟨ts, _, _⟩⟩; obtain rfl : i = t.leafCount := ht.symm; rfl

instance instFiniteSubdivForest (k n : ℕ) : Finite (SubdivForest k n) := by
  induction k generalizing n with
  | zero =>
    have _ : Subsingleton (SubdivForest 0 n) := ⟨fun ⟨f₁, h₁, _⟩ ⟨f₂, h₂, _⟩ ↦
      Subtype.ext ((List.length_eq_zero_iff.mp h₁).trans (List.length_eq_zero_iff.mp h₂).symm)⟩
    infer_instance
  | succ k _ =>
    rcases k with _ | k
    · exact Finite.of_equiv _ (subdivForestOneEquiv n).symm
    · exact Finite.of_equiv _ (subdivForestSuccEquiv (k := k + 1) (n := n)).symm

/-- Number of forests of `k` subdivision trees with total leaf count `n` is `C(n, k)`. -/
theorem natCard_subdivForest (k n : ℕ) (hk : 1 ≤ k) :
    Nat.card (SubdivForest k n) = Nat.ballotTriangle n k := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · rcases n with _ | m
      · have _ := subdivForest_empty (n := 0) (k := 1) (by omega); simp [Nat.card_of_isEmpty]
      · rw [Nat.card_congr (subdivForestOneEquiv (m + 1)), natCard_subdivTree_leafCount,
          ite_eq_right_iff.mpr (by omega), Nat.ballotTriangle_one (by omega)]
    · by_cases hkn : k + 2 ≤ n
      · rw [Nat.card_congr (subdivForestSuccEquiv (k := k + 1) (n := n)),
          Nat.card_sigma]
        have hstep : (∑ i : Finset.Icc 1 (n - (k + 1)), Nat.card
            ({t : SubdivTree // t.leafCount = i.1} × SubdivForest (k + 1) (n - i.1))) =
            ∑ i ∈ Finset.Icc 1 (n - (k + 1)),
              catalan (i - 1) * Nat.ballotTriangle (n - i) (k + 1) := by
          rw [← Finset.sum_coe_sort (Finset.Icc 1 (n - (k + 1)))
            (fun i ↦ catalan (i - 1) * Nat.ballotTriangle (n - i) (k + 1))]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi : i.1 ≠ 0 := by have := Finset.mem_Icc.mp i.2; omega
          rw [Nat.card_prod, natCard_subdivTree_leafCount,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hi), ih (n - i.1) (by omega)]
        rw [hstep, show n - (k + 1) = n - (k + 2) + 1 by omega]
        simpa using Nat.sum_catalan_mul_ballotTriangle (n := n) (k := k + 2) (by omega) hkn
      · have _ := subdivForest_empty (n := n) (k := k + 2) (by omega)
        rw [Nat.card_of_isEmpty, Nat.ballotTriangle_of_lt (by omega)]

end SubdivTrees

/-! ### Left-minimum subsequence invariant and gap-tree arm expansion -/

section ArmSubdiv

private def leftMinAux (cur : ℕ) : List ℕ → List ℕ
  | [] => []
  | y :: ys => if y < cur then y :: leftMinAux y ys else leftMinAux cur ys

/-- Greedy strictly-decreasing left-minimum subsequence of a list of natural numbers. -/
def leftMinSubseq : List ℕ → List ℕ
  | [] => []
  | x :: xs => x :: leftMinAux x xs

private lemma leftMinAux_eq_self {cur : ℕ} : ∀ {xs : List ℕ},
    List.Pairwise (· > ·) (cur :: xs) → leftMinAux cur xs = xs
  | [], _ => rfl
  | _ :: _, hp => by
    rw [List.pairwise_cons] at hp
    simp [leftMinAux, hp.1 _ List.mem_cons_self, leftMinAux_eq_self hp.2]

private lemma leftMinSubseq_eq_self_of_pairwise : ∀ {xs : List ℕ},
    List.Pairwise (· > ·) xs → leftMinSubseq xs = xs
  | [], _ => rfl
  | _ :: _, hp => by simp [leftMinSubseq, leftMinAux_eq_self hp]

private lemma pairwise_ofFn_of_strictAnti {k : ℕ} {f : Fin k → ℕ} (hf : StrictAnti f) :
    List.Pairwise (· > ·) (List.ofFn f) :=
  List.pairwise_iff_getElem.mpr fun _ _ _ _ hij ↦ by simpa using hf (Fin.lt_def.mpr hij)

private lemma leftMinAux_eraseIdx : ∀ (k cur : ℕ) (ys : List ℕ) (hk : k < ys.length),
    (∀ (h0 : k = 0), cur ≤ ys[0]'(h0 ▸ hk)) →
      (1 ≤ k → ys[k - 1]'(by omega) ≤ ys[k]) →
      leftMinAux cur (ys.eraseIdx k) = leftMinAux cur ys
  | 0, cur, z :: zs, _, h0, _ => by
    simp [leftMinAux, Nat.not_lt.mpr (by simpa using h0 rfl : cur ≤ z)]
  | k + 1, cur, z :: zs, hk, _, h1 => by
    have hkz : k < zs.length := by simpa using hk
    have h0' : ∀ (hk0 : k = 0), z ≤ zs[0]'(hk0 ▸ hkz) := fun hk0 ↦ by
      subst hk0; simpa using h1 (by omega)
    have h1' : 1 ≤ k → zs[k - 1]'(by omega) ≤ zs[k]'hkz := fun hk1 ↦ by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk1; simpa using h1 (by omega)
    dsimp [List.eraseIdx, leftMinAux]; split_ifs
    · exact congrArg (z :: ·) (leftMinAux_eraseIdx k z zs hkz h0' h1')
    · exact leftMinAux_eraseIdx k cur zs hkz (fun hk0 ↦ by have := h0' hk0; omega) h1'

private lemma ArmSmoothStep.leftMinSubseq_eq {xs ys : List ℕ} (h : ArmSmoothStep xs ys) :
    leftMinSubseq ys = leftMinSubseq xs := by
  obtain ⟨i, hi1, hi, hsum, rfl⟩ := (armSmoothStep_def xs ys).mp h
  rcases xs with _ | ⟨a, tl⟩
  · simp at hi
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi1; simp only [Nat.add_sub_cancel] at hsum
    have hk_tl : k < tl.length := by simp at hi; omega
    have h0 : ∀ (hk0 : k = 0), a ≤ tl[0]'(hk0 ▸ hk_tl) := fun h ↦ by subst h; simp at hsum; omega
    have h1 : 1 ≤ k → tl[k - 1]'(by omega) ≤ tl[k]'hk_tl := fun hk1 ↦ by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk1; simp only [Nat.add_sub_cancel]
      have : tl[r + 1] = (a :: tl)[r + 1 + 1] := rfl
      have : tl[r] = (a :: tl)[r + 1] := rfl; omega
    change leftMinSubseq (a :: tl.eraseIdx k) = leftMinSubseq (a :: tl)
    rw [leftMinSubseq, leftMinSubseq, leftMinAux_eraseIdx k a tl hk_tl h0 h1]

private lemma IsAncestorArm.leftMinSubseq_eq {anc xs : List ℕ} (h : IsAncestorArm anc xs) :
    leftMinSubseq anc = leftMinSubseq xs := by
  rw [isAncestorArm_def] at h
  induction h with | refl => rfl | tail _ s ih => exact s.leftMinSubseq_eq.trans ih
private lemma isAncestorArm_length_le {anc xs : List ℕ} (h : IsAncestorArm anc xs) :
    anc.length ≤ xs.length := by
  rw [isAncestorArm_def] at h; induction h with
  | refl => rfl | tail _ s ih => have := s.length; omega
private lemma isAncestorArm_head_eq {anc xs : List ℕ} (h : IsAncestorArm anc xs) :
    anc.getD 0 0 = xs.getD 0 0 := by
  rw [isAncestorArm_def] at h; induction h with
  | refl => rfl | tail _ s ih => exact s.head_eq.trans ih
private lemma isAncestorArm_gcd {anc xs : List ℕ} (h : IsAncestorArm anc xs) :
    anc.foldr Nat.gcd 0 = xs.foldr Nat.gcd 0 := by
  rw [isAncestorArm_def] at h; induction h with
  | refl => rfl | tail _ s ih => exact s.gcd.trans ih
private lemma isAncestorArm_valid {front : ℕ} {anc xs : List ℕ} (h : IsAncestorArm anc xs)
    (hv : IsValidArm front xs) : IsValidArm front anc := by
  rw [isAncestorArm_def] at h; induction h with
  | refl => exact hv | tail _ s ih => exact s.valid ih
private lemma isAncestorArm_valid_rev {front : ℕ} {anc xs : List ℕ} (h : IsAncestorArm anc xs)
    (hv : IsValidArm front anc) : IsValidArm front xs := by
  rw [isAncestorArm_def] at h; induction h with
  | refl => exact hv | tail _ s ih => exact ih (s.valid_rev hv)

private lemma exists_smooth_ancestor_arm (front : ℕ) :
    ∀ n (xs : List ℕ), xs.length = n → IsValidArm front xs →
      ∃ anc : List ℕ, IsAncestorArm anc xs ∧ ¬ HasSmoothableArm anc := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro xs _ hv
    by_cases hs : HasSmoothableArm xs
    · obtain ⟨ys, hstep⟩ := (hasSmoothableArm_iff_exists xs).mp hs
      obtain ⟨anc, hanc, hno⟩ :=
        ih ys.length (by have := hstep.length; omega) ys rfl (hstep.valid hv)
      exact ⟨anc, (isAncestorArm_def _ _).mpr
        (Relation.ReflTransGen.head hstep ((isAncestorArm_def _ _).mp hanc)), hno⟩
    · exact ⟨xs, (isAncestorArm_def _ _).mpr Relation.ReflTransGen.refl, hs⟩

/-- Canonical gap expansion of a subdivision tree between boundary labels `u` and `v`. -/
def evalGap (u v : ℕ) : SubdivTree → List ℕ
  | .leaf => []
  | .node l r => evalGap u (u + v) l ++ [u + v] ++ evalGap (u + v) v r

/-- Expands a base arm `anc` by inserting the gap-tree subdivisions specified by `forest`. -/
def expandArm : List ℕ → List SubdivTree → List ℕ
  | x :: xs, t :: ts => x :: (evalGap x (xs.headD 0) t ++ expandArm xs ts)
  | _, _ => []

private lemma evalGap_length (u v : ℕ) (t : SubdivTree) :
    (evalGap u v t).length + 1 = t.leafCount := by
  induction t generalizing u v with
  | leaf => simp [evalGap]
  | node _ _ ihl ihr =>
    simp only [evalGap, List.length_append, List.length_singleton, SubdivTree.leafCount_node]
    have := ihl u (u + v); have := ihr (u + v) v; omega

private lemma evalGap_ge_add (u v : ℕ) (t : SubdivTree) : ∀ y ∈ evalGap u v t, u + v ≤ y := by
  induction t generalizing u v with
  | leaf => simp [evalGap]
  | node _ _ ihl ihr =>
    intro y hy; simp only [evalGap, List.mem_append, List.mem_singleton] at hy
    rcases hy with (hy | rfl) | hy
    · exact le_trans (by omega) (ihl u (u + v) y hy)
    · exact le_rfl
    · exact le_trans (by omega) (ihr (u + v) v y hy)

private lemma list_append_singleton_inj {x : ℕ} :
    ∀ {a₁ a₂ b₁ b₂ : List ℕ}, x ∉ a₁ → x ∉ a₂ →
      a₁ ++ [x] ++ b₁ = a₂ ++ [x] ++ b₂ → a₁ = a₂ ∧ b₁ = b₂
  | [], [], _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], _ :: _, _, _, _, hx2, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd h.1.symm (fun e ↦ hx2 (e ▸ List.mem_cons_self))
  | _ :: _, [], _, _, hx1, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd h.1 (fun e ↦ hx1 (e ▸ List.mem_cons_self))
  | _ :: _, _ :: _, _, _, hx1, hx2, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨ha, hb⟩ := list_append_singleton_inj (fun m ↦ hx1 (List.mem_cons_of_mem _ m))
      (fun m ↦ hx2 (List.mem_cons_of_mem _ m)) h.2
    exact ⟨congrArg₂ _ h.1 ha, hb⟩

private lemma evalGap_inj {u v : ℕ} (hu : 0 < u) : Function.Injective (evalGap u v) := by
  intro t₁; induction t₁ generalizing u v with
  | leaf => intro t₂ h; cases t₂ <;> simp [evalGap] at h ⊢
  | node l₁ r₁ ihl ihr =>
    intro t₂ h; cases t₂ with
    | leaf => simp [evalGap] at h
    | node l₂ r₂ =>
      obtain ⟨hL, hR⟩ := list_append_singleton_inj
        (fun hm ↦ by have := evalGap_ge_add u (u + v) l₁ (u + v) hm; omega)
        (fun hm ↦ by have := evalGap_ge_add u (u + v) l₂ (u + v) hm; omega) h
      rw [ihl hu hL, ihr (by omega) hR]

private lemma expandArm_length : ∀ (anc : List ℕ) (f : List SubdivTree),
    f.length = anc.length → (expandArm anc f).length = (f.map SubdivTree.leafCount).sum
  | [], [], _ => rfl
  | _ :: _, [], h | [], _ :: _, h => by simp at h
  | x :: xs, t :: ts, h => by
    have hts : ts.length = xs.length := by simpa using h
    simp only [expandArm, List.length_cons, List.length_append, List.map_cons, List.sum_cons]
    have := evalGap_length x (xs.headD 0) t; have := expandArm_length xs ts hts; omega

private lemma expandArm_headD : ∀ (anc : List ℕ) (f : List SubdivTree),
    f.length = anc.length → (expandArm anc f).headD 0 = anc.headD 0
  | [], [], _ => rfl
  | _ :: _, [], h | [], _ :: _, h => by simp at h
  | _ :: _, _ :: _, _ => rfl

private lemma expandArm_replicate_leaf : ∀ (anc : List ℕ),
    expandArm anc (List.replicate anc.length SubdivTree.leaf) = anc
  | [] => rfl
  | x :: xs => by
    simp only [List.length_cons, List.replicate_succ, expandArm, evalGap, List.nil_append,
      expandArm_replicate_leaf xs]

private lemma expandArm_inj : ∀ (anc : List ℕ),
    (∀ x ∈ anc, 0 < x) → List.Pairwise (· > ·) anc →
      ∀ {f₁ f₂ : List SubdivTree}, f₁.length = anc.length → f₂.length = anc.length →
        expandArm anc f₁ = expandArm anc f₂ → f₁ = f₂
  | [], _, _, f₁, f₂, h₁, h₂, _ => by
    rw [List.length_eq_zero_iff.mp h₁, List.length_eq_zero_iff.mp h₂]
  | _ :: _, _, _, [], _, h₁, _, _ | _ :: _, _, _, _ :: _, [], _, h₂, _ => by
    first | simp at h₁ | simp at h₂
  | x :: xs, hpos, hp, t₁ :: ts₁, t₂ :: ts₂, h₁, h₂, heq => by
    have hx : 0 < x := hpos x List.mem_cons_self
    have hts₁ : ts₁.length = xs.length := by simpa using h₁
    have hts₂ : ts₂.length = xs.length := by simpa using h₂
    have heq' := (List.cons.inj heq).2
    rcases xs with _ | ⟨y, rest⟩
    · rw [List.length_eq_zero_iff.mp hts₁, List.length_eq_zero_iff.mp hts₂] at heq' ⊢
      simp only [expandArm, List.append_nil, List.headD_nil] at heq'; rw [evalGap_inj hx heq']
    · rcases ts₁ with _ | ⟨t₁', ts₁'⟩
      · simp at hts₁
      · rcases ts₂ with _ | ⟨t₂', ts₂'⟩
        · simp at hts₂
        · have hp_cons := List.pairwise_cons.mp hp
          have hy : y < x := hp_cons.1 y List.mem_cons_self
          obtain ⟨hL, hR⟩ := list_append_singleton_inj
            (fun hm ↦ by have := evalGap_ge_add x y t₁ y hm; omega)
            (fun hm ↦ by have := evalGap_ge_add x y t₂ y hm; omega)
            (by simpa [expandArm, List.append_assoc] using heq')
          rw [evalGap_inj hx hL, expandArm_inj (y :: rest)
            (fun z hz ↦ hpos z (List.mem_cons_of_mem x hz)) hp_cons.2 hts₁ hts₂
            (by simpa [expandArm] using congrArg (List.cons y) hR)]

private lemma smoothStep_singleton_drop (p sfx : List ℕ) (u v : ℕ) (hsfx : sfx.headD 0 = v) :
    ArmSmoothStep (p ++ (u :: (u + v) :: sfx)) (p ++ (u :: sfx)) := by
  refine (armSmoothStep_def _ _).mpr ⟨p.length + 1, by omega, by simp, ?_, ?_⟩
  · have h3 : (p ++ (u :: (u + v) :: sfx)).getD (p.length + 2) 0 = v := by
      rw [getD_zero_eq]; rcases sfx with _ | ⟨w, ws⟩
      · simp only [List.headD_nil] at hsfx; simp [hsfx]
      · simp only [List.headD_cons] at hsfx; rw [dite_eq_left (by simp)]
        rw [List.getElem_append_right (by omega)]; simp [hsfx]
    simp only [Nat.add_sub_cancel, show p.length + 1 + 1 = p.length + 2 by omega, h3]
    rw [List.getElem_append_right (by omega), List.getElem_append_right (le_refl _)]; simp
  · rw [List.eraseIdx_append_of_length_le (by omega), Nat.add_sub_cancel_left]; rfl

private lemma smooth_evalGap (t : SubdivTree) : ∀ (p sfx : List ℕ) (u v : ℕ),
    sfx.headD 0 = v →
      Relation.ReflTransGen ArmSmoothStep (p ++ [u] ++ evalGap u v t ++ sfx) (p ++ [u] ++ sfx) := by
  induction t with
  | leaf => intro p sfx u v _; simpa [evalGap] using Relation.ReflTransGen.refl
  | node l r ihl ihr =>
    intro p sfx u v hsfx
    have hl := ihl p ([u + v] ++ evalGap (u + v) v r ++ sfx) u (u + v) rfl
    have hr := ihr (p ++ [u]) sfx (u + v) v hsfx
    have hs := Relation.ReflTransGen.single (smoothStep_singleton_drop p sfx u v hsfx)
    simpa [evalGap, List.append_assoc] using hl.trans
      (by simpa [List.append_assoc] using hr.trans (by simpa [List.append_assoc] using hs))

private lemma smooth_expandArm_prefix : ∀ (anc p : List ℕ) (f : List SubdivTree),
    f.length = anc.length →
      Relation.ReflTransGen ArmSmoothStep (p ++ expandArm anc f) (p ++ anc)
  | [], p, [], _ => by simpa [expandArm] using Relation.ReflTransGen.refl
  | _ :: _, _, [], h | [], _, _ :: _, h => by simp at h
  | x :: xs, p, t :: ts, h => by
    have hts : ts.length = xs.length := by simpa using h
    have hg := smooth_evalGap t p (expandArm xs ts) x (xs.headD 0) (expandArm_headD xs ts hts)
    have ih := smooth_expandArm_prefix xs (p ++ [x]) ts hts
    simpa [expandArm, List.append_assoc] using hg.trans (by simpa [List.append_assoc] using ih)

private lemma isAncestorArm_expandArm {anc : List ℕ} {f : List SubdivTree}
    (hf : f.length = anc.length) : IsAncestorArm anc (expandArm anc f) :=
  (isAncestorArm_def _ _).mpr (by simpa using smooth_expandArm_prefix anc [] f hf)

private lemma getLast_cons_append_cons {p r : List ℕ} {x q : ℕ} (h : x :: (p ++ q :: r) ≠ []) :
    (x :: (p ++ q :: r)).getLast h = (q :: r).getLast (List.cons_ne_nil q r) :=
  List.getLast_append_of_ne_nil (l := x :: p) (l' := q :: r) h (List.cons_ne_nil q r)

private lemma exists_insert_evalGap (u v : ℕ) :
    ∀ (t : SubdivTree) (a b : List ℕ), evalGap u v t = a ++ b →
      ∃ t' : SubdivTree,
        evalGap u v t' = a ++ [(u :: a).getLast (List.cons_ne_nil _ _) + b.headD v] ++ b
  | .leaf, a, b, h => by
    rcases a with _ | _ <;> rcases b with _ | _ <;> simp [evalGap] at h
    exact ⟨.node .leaf .leaf, by simp [evalGap]⟩
  | .node l r, a, b, h => by
    simp only [evalGap, List.append_assoc] at h
    rcases List.append_eq_append_iff.mp h with ⟨as, ha, hb⟩ | ⟨bs, hL, rfl⟩
    · rcases as with _ | ⟨z, as'⟩
      · obtain ⟨l', hl'⟩ := exists_insert_evalGap u (u + v) l (evalGap u (u + v) l) [] (by simp)
        have hb' : b = (u + v) :: evalGap (u + v) v r := by simpa using hb.symm
        subst hb'; refine ⟨.node l' r, ?_⟩
        simp only [evalGap, hl', ha, List.append_nil, List.headD_nil, List.headD_cons,
          List.cons_append, List.nil_append, List.append_assoc]
      · simp only [List.cons_append, List.cons.injEq] at hb; obtain ⟨rfl, hR⟩ := hb
        obtain ⟨r', hr'⟩ := exists_insert_evalGap (u + v) v r as' b hR
        subst ha; refine ⟨.node l r', ?_⟩
        dsimp only [evalGap]; rw [hr', getLast_cons_append_cons]; simp [List.append_assoc]
    · obtain ⟨l', hl'⟩ := exists_insert_evalGap u (u + v) l a bs hL
      have hhd : (bs ++ ([u + v] ++ evalGap (u + v) v r)).headD v = bs.headD (u + v) := by
        cases bs <;> rfl
      refine ⟨.node l' r, ?_⟩; dsimp only [evalGap]; rw [hl', hhd]; simp [List.append_assoc]

private lemma exists_insert_expandArm : ∀ (anc : List ℕ) (f : List SubdivTree),
    f.length = anc.length → ∀ (a b : List ℕ) (ha : a ≠ []), expandArm anc f = a ++ b →
      ∃ f' : List SubdivTree, f'.length = anc.length ∧
        expandArm anc f' = a ++ [a.getLast ha + b.headD 0] ++ b
  | [], _, _, a, _, ha, h => by cases a <;> simp [expandArm] at ha h
  | _ :: _, [], h, _, _, _, _ => by simp at h
  | x :: xs, t :: ts, hlen, a, b, ha, h => by
    have hts : ts.length = xs.length := by simpa using hlen
    cases a with
    | nil => exact absurd rfl ha
    | cons y a' =>
      simp only [expandArm, List.cons_append, List.cons.injEq] at h
      obtain ⟨hyx, hgt⟩ := h; subst hyx
      rcases List.append_eq_append_iff.mp hgt with ⟨as, ha', hb⟩ | ⟨bs, hg, rfl⟩
      · rcases as with _ | ⟨z, as'⟩
        · obtain ⟨t', ht'⟩ := exists_insert_evalGap x (xs.headD 0) t
            (evalGap x (xs.headD 0) t) [] (by simp)
          have hb' : b = expandArm xs ts := by simpa using hb.symm
          subst hb'; refine ⟨t' :: ts, by simpa, ?_⟩
          simp only [expandArm, ht', ha', List.append_nil, List.headD_nil,
            expandArm_headD xs ts hts, List.cons_append, List.append_assoc]
        · obtain ⟨ts', hts', hts'_eq⟩ :=
            exists_insert_expandArm xs ts hts (z :: as') b (List.cons_ne_nil _ _) hb
          subst ha'; refine ⟨t :: ts', by simpa, ?_⟩
          dsimp only [expandArm]; rw [hts'_eq, getLast_cons_append_cons]; simp [List.append_assoc]
      · obtain ⟨t', ht'⟩ := exists_insert_evalGap x (xs.headD 0) t a' bs hg
        have hhd : (bs ++ expandArm xs ts).headD 0 = bs.headD (xs.headD 0) := by
          rcases bs with _ | ⟨_, _⟩ <;> [simpa using expandArm_headD xs ts hts; rfl]
        refine ⟨t' :: ts, by simpa, ?_⟩; dsimp only [expandArm]; rw [ht', hhd]
        simp [List.append_assoc]

private lemma armSmoothStep_eq_split {xs ys : List ℕ} (h : ArmSmoothStep xs ys) :
    ∃ (a b : List ℕ) (ha : a ≠ []),
      ys = a ++ b ∧ xs = a ++ [a.getLast ha + b.headD 0] ++ b := by
  obtain ⟨i, hi1, hi, hsum, rfl⟩ := (armSmoothStep_def xs ys).mp h
  have ha : xs.take i ≠ [] := fun h0 ↦ by
    have := congrArg List.length h0; rw [List.length_take, List.length_nil] at this; omega
  refine ⟨xs.take i, xs.drop (i + 1), ha, @List.eraseIdx_eq_take_drop_succ _ xs i, ?_⟩
  have hgl : (xs.take i).getLast ha = xs[i - 1] := by
    rw [List.getLast_eq_getElem]; simp [show (xs.take i).length = i by simp; omega]
  have hhd : (xs.drop (i + 1)).headD 0 = xs.getD (i + 1) 0 := by
    rw [getD_zero_eq]; split_ifs with hlt
    · rw [List.drop_eq_getElem_cons hlt]; rfl
    · rw [List.drop_of_length_le (by omega)]; rfl
  rw [hgl, hhd, ← hsum]
  calc xs = xs.take i ++ xs.drop i := (List.take_append_drop i xs).symm
    _ = xs.take i ++ [xs[i]] ++ xs.drop (i + 1) := by rw [List.drop_eq_getElem_cons hi]; simp

private lemma exists_forest_of_isAncestorArm {anc xs : List ℕ} (h : IsAncestorArm anc xs) :
    ∃ f : List SubdivTree, f.length = anc.length ∧ xs = expandArm anc f := by
  rw [isAncestorArm_def] at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨List.replicate anc.length SubdivTree.leaf, List.length_replicate,
      (expandArm_replicate_leaf anc).symm⟩
  | @head _ _ hstep _ ih =>
    obtain ⟨f, hflen, rfl⟩ := ih
    obtain ⟨a, b, ha, heq, ha_eq⟩ := armSmoothStep_eq_split hstep
    obtain ⟨f', hf'len, hf'eq⟩ := exists_insert_expandArm anc f hflen a b ha heq
    exact ⟨f', hf'len, ha_eq.trans hf'eq.symm⟩

end ArmSubdiv

/-! ### Theorem 2.2 (`T:ancestors`) and Corollary 2.3 (`C:count`) -/

section Theorem22And23

private def mkArithCP {m n : ℕ} {xs ys : List ℕ} {frontA frontB : ℕ}
    (hm : xs.length = m) (hn : ys.length = n)
    (hx : IsValidArm frontA xs) (hy : IsValidArm frontB ys)
    (hfA : frontA = 2 * ys.getD 0 0) (hfB : frontB = 2 * xs.getD 0 0)
    (hgcd : Nat.gcd (xs.foldr Nat.gcd 0) (ys.foldr Nat.gcd 0) = 1) : ArithCP m n :=
  ⟨(fun i ↦ xs[i.1]'(hm.symm ▸ i.2), fun j ↦ ys[j.1]'(hn.symm ▸ j.2)), by
    obtain ⟨hx1, hxpos, hxdvd⟩ := (isValidArm_def _ _).mp hx
    obtain ⟨hy1, hypos, hydvd⟩ := (isValidArm_def _ _).mp hy
    rw [isArithCP_iff (hm ▸ hx1) (hn ▸ hy1)]
    have hofA : List.ofFn (fun i : Fin m ↦ xs[i.1]'(hm.symm ▸ i.2)) = xs :=
      List.ext_getElem (by simp [hm]) fun _ _ _ ↦ by simp
    have hofB : List.ofFn (fun j : Fin n ↦ ys[j.1]'(hn.symm ▸ j.2)) = ys :=
      List.ext_getElem (by simp [hn]) fun _ _ _ ↦ by simp
    refine ⟨fun _ ↦ hxpos _ (List.getElem_mem _), fun _ ↦ hypos _ (List.getElem_mem _),
      by simpa [finset_gcd_eq_list_foldr, hofA, hofB] using hgcd, fun i ↦ ?_, fun j ↦ ?_⟩
    · dsimp only; rw [armNeighborSum_eq_list, hofA, ← show ys.getD 0 0 = ys[0]'(by omega) from
        by rw [getD_zero_eq, dite_eq_left (by omega)], ← hfA]; exact hxdvd i.1 (hm.symm ▸ i.2)
    · dsimp only; rw [armNeighborSum_eq_list, hofB, ← show xs.getD 0 0 = xs[0]'(by omega) from
        by rw [getD_zero_eq, dite_eq_left (by omega)], ← hfB]; exact hydvd j.1 (hn.symm ▸ j.2)⟩

private lemma mkArithCP_ofFn {m n : ℕ} {xs ys : List ℕ} {frontA frontB : ℕ}
    (hm : xs.length = m) (hn : ys.length = n) (hx : IsValidArm frontA xs)
    (hy : IsValidArm frontB ys) (hfA : frontA = 2 * ys.getD 0 0) (hfB : frontB = 2 * xs.getD 0 0)
    (hgcd : Nat.gcd (xs.foldr Nat.gcd 0) (ys.foldr Nat.gcd 0) = 1) :
    List.ofFn (mkArithCP hm hn hx hy hfA hfB hgcd).1.1 = xs ∧
      List.ofFn (mkArithCP hm hn hx hy hfA hfB hgcd).1.2 = ys :=
  ⟨List.ext_getElem (by simp [hm]) fun _ _ _ ↦ by simp [mkArithCP],
   List.ext_getElem (by simp [hn]) fun _ _ _ ↦ by simp [mkArithCP]⟩

/-- **Theorem 2.2 (part 1)**: Every arithmetical structure on
$\mathcal{P}_{m,n}$ has a unique smooth ancestor on some $\mathcal{P}_{m',n'}$. -/
theorem existsUnique_smooth_ancestor {m n : ℕ} (p : ArithCP m n) :
    ∃! q : Σ k : ℕ × ℕ, SArithCP k.1 k.2, IsAncestorCP q.2.1 p := by
  obtain ⟨ancA, hancA, hnoA⟩ := exists_smooth_ancestor_arm
    (2 * (List.ofFn p.1.2).getD 0 0) m (List.ofFn p.1.1) (by simp) (isValidArm_left p)
  obtain ⟨ancB, hancB, hnoB⟩ := exists_smooth_ancestor_arm
    (2 * (List.ofFn p.1.1).getD 0 0) n (List.ofFn p.1.2) (by simp) (isValidArm_right p)
  have hvA : IsValidArm (2 * ancB.getD 0 0) ancA := by
    rw [isAncestorArm_head_eq hancB]; exact isAncestorArm_valid hancA (isValidArm_left p)
  have hvB : IsValidArm (2 * ancA.getD 0 0) ancB := by
    rw [isAncestorArm_head_eq hancA]; exact isAncestorArm_valid hancB (isValidArm_right p)
  have hgcd : Nat.gcd (ancA.foldr Nat.gcd 0) (ancB.foldr Nat.gcd 0) = 1 := by
    rw [isAncestorArm_gcd hancA, isAncestorArm_gcd hancB]
    obtain ⟨_, _, _, _, hg, _, _⟩ := (isArithCP_def _ _ _ _).mp p.2
    simpa [finset_gcd_eq_list_foldr] using hg
  let q0 := mkArithCP rfl rfl hvA hvB rfl rfl hgcd
  obtain ⟨hq0_l, hq0_r⟩ := mkArithCP_ofFn rfl rfl hvA hvB rfl rfl hgcd
  have hsm : IsSmoothCP q0 := (not_hasSmoothableVertex_iff_isSmoothCP q0).mp (by
    rw [hasSmoothableVertex_def, hq0_l, hq0_r]; exact not_or.mpr ⟨hnoA, hnoB⟩)
  refine ⟨⟨(ancA.length, ancB.length), ⟨q0, hsm⟩⟩,
    (isAncestorCP_iff_arm q0 p).mpr ⟨by rwa [hq0_l], by rwa [hq0_r]⟩, ?_⟩
  rintro ⟨⟨m', n'⟩, ⟨r, rsm⟩⟩ hr; rw [isAncestorCP_iff_arm] at hr
  have hsm' := (isSmoothCP_def q0).mp hsm; have rsm' := (isSmoothCP_def r).mp rsm
  have hL0 := leftMinSubseq_eq_self_of_pairwise (pairwise_ofFn_of_strictAnti hsm'.1)
  have hR0 := leftMinSubseq_eq_self_of_pairwise (pairwise_ofFn_of_strictAnti hsm'.2)
  have hEqA : List.ofFn r.1.1 = ancA :=
    (leftMinSubseq_eq_self_of_pairwise (pairwise_ofFn_of_strictAnti rsm'.1)).symm.trans
      ((hr.1.leftMinSubseq_eq.trans hancA.leftMinSubseq_eq.symm).trans (by rwa [← hq0_l]))
  have hEqB : List.ofFn r.1.2 = ancB :=
    (leftMinSubseq_eq_self_of_pairwise (pairwise_ofFn_of_strictAnti rsm'.2)).symm.trans
      ((hr.2.leftMinSubseq_eq.trans hancB.leftMinSubseq_eq.symm).trans (by rwa [← hq0_r]))
  have hm' : m' = ancA.length := by simpa using congrArg List.length hEqA
  have hn' : n' = ancB.length := by simpa using congrArg List.length hEqB
  subst hm' hn'
  have hreq : r = q0 := ArithCP.ext
    (fun i ↦ by simpa [q0] using congrArg (fun l : List ℕ ↦ l[i.1]?) (hEqA.trans hq0_l.symm))
    (fun j ↦ by simpa [q0] using congrArg (fun l : List ℕ ↦ l[j.1]?) (hEqB.trans hq0_r.symm))
  subst hreq; rfl

private def descOfForest {m' n' m n : ℕ} (q : SArithCP m' n')
    (fA : SubdivForest m' m) (fB : SubdivForest n' n) :
    {p : ArithCP m n // IsAncestorCP q.1 p} :=
  let ancA := List.ofFn q.1.1.1; let ancB := List.ofFn q.1.1.2
  have hfA : fA.1.length = ancA.length := by rw [List.length_ofFn]; exact fA.2.1
  have hfB : fB.1.length = ancB.length := by rw [List.length_ofFn]; exact fB.2.1
  have hxs : (expandArm ancA fA.1).length = m := (expandArm_length ancA fA.1 hfA).trans fA.2.2
  have hys : (expandArm ancB fB.1).length = n := (expandArm_length ancB fB.1 hfB).trans fB.2.2
  have hx := isAncestorArm_expandArm hfA; have hy := isAncestorArm_expandArm hfB
  have hvx : IsValidArm (2 * (expandArm ancB fB.1).getD 0 0) (expandArm ancA fA.1) := by
    rw [← isAncestorArm_head_eq hy]; exact isAncestorArm_valid_rev hx (isValidArm_left q.1)
  have hvy : IsValidArm (2 * (expandArm ancA fA.1).getD 0 0) (expandArm ancB fB.1) := by
    rw [← isAncestorArm_head_eq hx]; exact isAncestorArm_valid_rev hy (isValidArm_right q.1)
  have hgcd : Nat.gcd ((expandArm ancA fA.1).foldr Nat.gcd 0)
      ((expandArm ancB fB.1).foldr Nat.gcd 0) = 1 := by
    rw [← isAncestorArm_gcd hx, ← isAncestorArm_gcd hy]
    simpa [ancA, ancB, finset_gcd_eq_list_foldr] using
      ((isArithCP_def _ _ _ _).mp q.1.2).2.2.2.2.1
  ⟨mkArithCP hxs hys hvx hvy rfl rfl hgcd, (isAncestorCP_iff_arm q.1 _).mpr
    ⟨by rwa [(mkArithCP_ofFn hxs hys hvx hvy rfl rfl hgcd).1],
     by rwa [(mkArithCP_ofFn hxs hys hvx hvy rfl rfl hgcd).2]⟩⟩

private lemma descOfForest_ofFn {m' n' m n : ℕ} (q : SArithCP m' n')
    (fA : SubdivForest m' m) (fB : SubdivForest n' n) :
    List.ofFn (descOfForest q fA fB).1.1.1 = expandArm (List.ofFn q.1.1.1) fA.1 ∧
      List.ofFn (descOfForest q fA fB).1.1.2 = expandArm (List.ofFn q.1.1.2) fB.1 := by
  dsimp only [descOfForest]; exact mkArithCP_ofFn _ _ _ _ _ _ _

private noncomputable def descendantsOfSmoothEquivForest {m' n' m n : ℕ} (q : SArithCP m' n') :
    SubdivForest m' m × SubdivForest n' n ≃ {p : ArithCP m n // IsAncestorCP q.1 p} := by
  have hsm := (isSmoothCP_def q.1).mp q.2
  refine Equiv.ofBijective (fun p ↦ descOfForest q p.1 p.2) ⟨?_, ?_⟩
  · rintro ⟨fA1, fB1⟩ ⟨fA2, fB2⟩ heq
    have hval := congrArg Subtype.val heq
    have h1 := descOfForest_ofFn q fA1 fB1; have h2 := descOfForest_ofFn q fA2 fB2
    exact Prod.ext
      (Subtype.ext (expandArm_inj _ ((isValidArm_def _ _).mp (isValidArm_left q.1)).2.1
        (pairwise_ofFn_of_strictAnti hsm.1) (by simp [fA1.2.1]) (by simp [fA2.2.1])
        (by rw [← h1.1, ← h2.1]; exact congrArg (fun p : ArithCP m n ↦ List.ofFn p.1.1) hval)))
      (Subtype.ext (expandArm_inj _ ((isValidArm_def _ _).mp (isValidArm_right q.1)).2.1
        (pairwise_ofFn_of_strictAnti hsm.2) (by simp [fB1.2.1]) (by simp [fB2.2.1])
        (by rw [← h1.2, ← h2.2]; exact congrArg (fun p : ArithCP m n ↦ List.ofFn p.1.2) hval)))
  · rintro ⟨p, hp⟩; rw [isAncestorCP_iff_arm] at hp
    obtain ⟨fA, hfA_len, hfA_eq⟩ := exists_forest_of_isAncestorArm hp.1
    obtain ⟨fB, hfB_len, hfB_eq⟩ := exists_forest_of_isAncestorArm hp.2
    let fA' : SubdivForest m' m := ⟨fA, by simpa using hfA_len, by
      have h := (expandArm_length _ fA hfA_len).symm; rwa [← hfA_eq, List.length_ofFn] at h⟩
    let fB' : SubdivForest n' n := ⟨fB, by simpa using hfB_len, by
      have h := (expandArm_length _ fB hfB_len).symm; rwa [← hfB_eq, List.length_ofFn] at h⟩
    have ho := descOfForest_ofFn q fA' fB'
    refine ⟨(fA', fB'), Subtype.ext (ArithCP.ext
      (fun i ↦ by simpa using congrArg (fun l : List ℕ ↦ l[i.1]?) (ho.1.trans hfA_eq.symm))
      (fun j ↦ by simpa using congrArg (fun l : List ℕ ↦ l[j.1]?) (ho.2.trans hfB_eq.symm)))⟩

/-- **Theorem 2.2 (part 2)**: For any smooth arithmetical structure `q` on
$\mathcal{P}_{m',n'}$ with `1 ≤ m'` and `1 ≤ n'`, the number of arithmetical structures on
$\mathcal{P}_{m,n}$ having `q` as an ancestor is `C(m, m') * C(n, n')`. -/
theorem card_descendants_eq_mul_ballotTriangle {m' n' m n : ℕ} (hm' : 1 ≤ m')
    (hn' : 1 ≤ n') (q : SArithCP m' n') :
    Nat.card {p : ArithCP m n // IsAncestorCP q.1 p} =
      Nat.ballotTriangle m m' * Nat.ballotTriangle n n' := by
  rw [← Nat.card_congr (descendantsOfSmoothEquivForest q), Nat.card_prod,
    natCard_subdivForest m' m hm', natCard_subdivForest n' n hn']

/-- Unbundled-hypothesis form of `card_descendants_eq_mul_ballotTriangle` (Theorem 2.2 part 2):
for any `q : SArithCP m' n'`, the number of arithmetical structures on $\mathcal{P}_{m,n}$
having `q` as an ancestor equals `Nat.ballotTriangle m m' * Nat.ballotTriangle n n'`. -/
theorem card_descendants_eq_mul_ballotTriangle' {m' n' m n : ℕ} (q : SArithCP m' n') :
    Nat.card {p : ArithCP m n // IsAncestorCP q.1 p} =
      Nat.ballotTriangle m m' * Nat.ballotTriangle n n' :=
  let ⟨hm', hn', _⟩ := (isArithCP_def _ _ _ _).mp q.1.2
  card_descendants_eq_mul_ballotTriangle hm' hn' q

private lemma outer_sigma_eq {m n : ℕ} {Ix : Finset (ℕ × ℕ)} {x y : Σ k : ℕ × ℕ, SArithCP k.1 k.2}
    {hx : x.1 ∈ Ix} {hy : y.1 ∈ Ix} (h : x = y) (p : ArithCP m n) {ha : IsAncestorCP x.2.1 p}
    {hb : IsAncestorCP y.2.1 p} : (⟨⟨⟨x.1, hx⟩, x.2⟩, ⟨p, ha⟩⟩ : Σ a : Σ k : Ix,
      SArithCP k.1.1 k.1.2, {p : ArithCP m n // IsAncestorCP a.2.1 p}) =
    ⟨⟨⟨y.1, hy⟩, y.2⟩, ⟨p, hb⟩⟩ := by subst h; rfl

/-- **Corollary 2.3**: For all `m n : ℕ`,
`arithCount m n = ∑ m' ∈ Finset.Icc 1 m, ∑ n' ∈ Finset.Icc 1 n,
Nat.ballotTriangle m m' * Nat.ballotTriangle n n' * smoothArithCount m' n'`. -/
theorem arithCount_eq_sum_smoothArithCount {m n : ℕ} :
    arithCount m n = ∑ m' ∈ Finset.Icc 1 m, ∑ n' ∈ Finset.Icc 1 n,
      Nat.ballotTriangle m m' * Nat.ballotTriangle n n' * smoothArithCount m' n' := by
  classical
  let Ix := Finset.Icc 1 m ×ˢ Finset.Icc 1 n
  let e : ArithCP m n ≃
      Σ x : Σ k : Ix, SArithCP k.1.1 k.1.2, {p : ArithCP m n // IsAncestorCP x.2.1 p} :=
    { toFun := fun p ↦
        let q := Classical.choose (existsUnique_smooth_ancestor p)
        have hq := (Classical.choose_spec (existsUnique_smooth_ancestor p)).1
        have hanc := (isAncestorCP_iff_arm q.2.1 p).mp hq
        have hq_ar := (isArithCP_def _ _ _ _).mp q.2.1.2
        have hm1 : q.1.1 ≤ m := by simpa using isAncestorArm_length_le hanc.1
        have hn1 : q.1.2 ≤ n := by simpa using isAncestorArm_length_le hanc.2
        ⟨⟨⟨q.1, Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hq_ar.1, hm1⟩,
          Finset.mem_Icc.mpr ⟨hq_ar.2.1, hn1⟩⟩⟩, q.2⟩, ⟨p, hq⟩⟩
      invFun := fun y ↦ y.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨⟨k, _⟩, q⟩, ⟨p, hp⟩⟩ ↦ outer_sigma_eq
        ((Classical.choose_spec (existsUnique_smooth_ancestor p)).2 ⟨k, q⟩ hp).symm p }
  have _ : ∀ k : Ix, Fintype (SArithCP k.1.1 k.1.2) := fun _ ↦ Fintype.ofFinite _
  have _ : ∀ x : Σ k : Ix, SArithCP k.1.1 k.1.2,
      Finite {p : ArithCP m n // IsAncestorCP x.2.1 p} := fun _ ↦ inferInstance
  rw [arithCount_def, Nat.card_congr e, Nat.card_sigma, Fintype.sum_sigma]
  have hinner : ∀ k : Ix, (∑ q : SArithCP k.1.1 k.1.2,
      Nat.card {p : ArithCP m n // IsAncestorCP q.1 p}) = Nat.ballotTriangle m k.1.1 *
      Nat.ballotTriangle n k.1.2 * smoothArithCount k.1.1 k.1.2 := fun k ↦ by
    have hm' := Finset.mem_Icc.mp (Finset.mem_product.mp k.2).1
    have hn' := Finset.mem_Icc.mp (Finset.mem_product.mp k.2).2
    simp_rw [card_descendants_eq_mul_ballotTriangle hm'.1 hn'.1]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← smoothArithCount_def,
      smul_eq_mul, mul_comm]
  simp_rw [hinner]
  rw [Finset.sum_coe_sort Ix (fun k ↦ Nat.ballotTriangle m k.1 * Nat.ballotTriangle n k.2 *
    smoothArithCount k.1 k.2), Finset.sum_product]

end Theorem22And23

end Papers.arxiv_1903_01398
