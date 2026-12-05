module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, Daniel Valenzuela,
   Gonzalo Navarro, Simon J. Puglisi, "Lempel-Ziv-like Parsing in Small Space",
   arXiv:1903.01909, https://arxiv.org/abs/1903.01909. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1903_01909.MarkovEntropy

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Markov Entropy Characterization and Parsing Entropy Bounds (Lemmas 1--2)

This module proves **Lemma 1** (`lem:entropy-markov`, Gagie, Th. 1) and **Lemma 2**
(`lem:parsing-entropy`, Gańczorz / Ochoa--Navarro, Lm. 3) of Kosolobov, Valenzuela, Navarro,
and Puglisi, "Lempel--Ziv-like Parsing in Small Space" (`arXiv:1903.01909`, Section 4):

- `empiricalEntropy_isLeast_markov` (**Lemma 1**): `n H_k(T)` is the minimum of
  `log₂(1 / Pr(Q emits T))` over all `k`th-order Markov processes `Q`.
- `parsing_entropy_bound` (**Lemma 2**, repaired): sharp bound with the explicit `+ c / log 2`
  remainder term.
- `parsing_entropy_unadjusted_counterexample`: explicit counterexample demonstrating why the
  additive `Ω(c)` term is necessary when `k = 0` and `n = c + 1`.
-/

public section

namespace Papers.arxiv_1903_01909

/-! ## Lemma 1 (`lem:entropy-markov`, Gagie, Th. 1) -/

section Lemma1

private theorem log_two_pos : (0 : ℝ) < Real.log 2 :=
  Real.log_pos (by norm_num)

variable {α : Type*}

/-- Lower bound half of **Lemma 1** (`lem:entropy-markov`, `arXiv:1903.01909`, Section 4):
for every `k`th-order Markov process `Q` emitting `T` with positive probability,
`n H_k(T) ≤ log₂(1 / Pr(Q emits T))`. -/
theorem empiricalEntropy_le_neg_logb_emitProb [Fintype α] [DecidableEq α] {k : ℕ}
    (Q : MarkovProcess α k) (T : List α) (hpos : 0 < Q.emitProb T) :
    (T.length : ℝ) * empiricalEntropy k T ≤ Real.logb 2 (1 / Q.emitProb T) := by
  by_cases hk : k ≤ T.length
  · rw [Q.emitProb_of_le hk] at hpos ⊢
    set W₀ : Fin k → α := fun j => T[j.val]'(by omega)
    set ctx : Fin (T.length - k) → (Fin k → α) :=
      fun i j => T[i.val + j.val]'(by omega)
    set sym : Fin (T.length - k) → α := fun i => T[k + i.val]'(by omega)
    have hprod_nn : 0 ≤ ∏ i : Fin (T.length - k), Q.trans (ctx i) (sym i) :=
      Finset.prod_nonneg fun _ _ => Q.trans_nonneg _ _
    have hinit_pos : 0 < Q.init W₀ := by
      rcases eq_or_lt_of_le (Q.init_nonneg W₀) with h0 | hlt
      · rw [← h0, zero_mul] at hpos; exact absurd hpos (lt_irrefl 0)
      · exact hlt
    have hprod_pos : 0 < ∏ i : Fin (T.length - k), Q.trans (ctx i) (sym i) := by
      rcases eq_or_lt_of_le hprod_nn with h0 | hlt
      · rw [← h0, mul_zero] at hpos; exact absurd hpos (lt_irrefl 0)
      · exact hlt
    have hfac_pos : ∀ i : Fin (T.length - k), 0 < Q.trans (ctx i) (sym i) := by
      intro i
      rcases eq_or_lt_of_le (Q.trans_nonneg (ctx i) (sym i)) with h0 | hlt
      · have : ∏ j : Fin (T.length - k), Q.trans (ctx j) (sym j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) h0.symm
        linarith
      · exact hlt
    have hinit_le_one : Q.init W₀ ≤ 1 := by
      calc Q.init W₀ ≤ ∑ W, Q.init W :=
            Finset.single_le_sum (fun W _ => Q.init_nonneg W) (Finset.mem_univ W₀)
        _ = 1 := Q.sum_init
    have hlog_init_nn : 0 ≤ Real.logb 2 (1 / Q.init W₀) :=
      Real.logb_nonneg (by norm_num) ((one_le_div hinit_pos).2 hinit_le_one)
    have hlog_split : Real.logb 2 (1 / (Q.init W₀ *
        ∏ i : Fin (T.length - k), Q.trans (ctx i) (sym i))) =
        Real.logb 2 (1 / Q.init W₀) +
        ∑ i : Fin (T.length - k), Real.logb 2 (1 / Q.trans (ctx i) (sym i)) := by
      have hdiv : 1 / (Q.init W₀ * ∏ i : Fin (T.length - k), Q.trans (ctx i) (sym i)) =
          (1 / Q.init W₀) * (1 / ∏ i : Fin (T.length - k), Q.trans (ctx i) (sym i)) := by
        field_simp [hinit_pos.ne', hprod_pos.ne']
      rw [hdiv, Real.logb_mul (by positivity) (by positivity)]
      congr 1
      rw [one_div, ← Finset.prod_inv_distrib]
      simp_rw [← one_div]
      exact logb_two_prod Finset.univ _ fun i _ => div_pos zero_lt_one (hfac_pos i)
    rw [hlog_split, length_mul_empiricalEntropy]
    have hgroup : ∑ i : Fin (T.length - k), Real.logb 2 (1 / Q.trans (ctx i) (sym i)) =
        ∑ W : Fin k → α, ∑ c : α,
          ((contextFollowers k T W).count c : ℝ) * Real.logb 2 (1 / Q.trans W c) := by
      have h1 : ∑ i : Fin (T.length - k), Real.logb 2 (1 / Q.trans (ctx i) (sym i)) =
          ∑ p : (Fin k → α) × α,
            ∑ i ∈ Finset.univ.filter (fun i : Fin (T.length - k) => (ctx i, sym i) = p),
              Real.logb 2 (1 / Q.trans (ctx i) (sym i)) :=
        (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
      rw [h1, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun W _ => Finset.sum_congr rfl fun c _ => ?_
      have hcongr :
          ∑ i ∈ Finset.univ.filter (fun i : Fin (T.length - k) => (ctx i, sym i) = (W, c)),
            Real.logb 2 (1 / Q.trans (ctx i) (sym i)) =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin (T.length - k) => ctx i = W ∧ sym i = c),
            Real.logb 2 (1 / Q.trans W c) := by
        refine Finset.sum_congr ?_ fun i hi => ?_
        · ext i; simp [Prod.mk.injEq]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw [hi.1, hi.2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, count_contextFollowers_eq_card]
    rw [hgroup]
    have hsum_le : ∑ W : Fin k → α,
        ((contextFollowers k T W).length : ℝ) * empiricalEntropy0 (contextFollowers k T W) ≤
        ∑ W : Fin k → α, ∑ c : α,
          ((contextFollowers k T W).count c : ℝ) * Real.logb 2 (1 / Q.trans W c) := by
      refine Finset.sum_le_sum fun W _ => ?_
      rw [length_mul_empiricalEntropy0]
      have hsumc : ∑ c : α, ((contextFollowers k T W).count c : ℝ) =
          ((contextFollowers k T W).length : ℝ) := by
        exact_mod_cast sum_count_eq_length (contextFollowers k T W)
      rw [← hsumc]
      refine gibbs_inequality Finset.univ
        (fun c => ((contextFollowers k T W).count c : ℝ))
        (fun c => Q.trans W c)
        (fun _ _ => Nat.cast_nonneg _)
        (fun c _ => Q.trans_nonneg W c)
        (le_of_eq (Q.sum_trans W))
        (fun c _ hcnt => ?_)
      have hcnt_pos : 0 < (contextFollowers k T W).count c := by
        exact_mod_cast hcnt
      rw [count_contextFollowers_eq_card, Finset.card_pos] at hcnt_pos
      obtain ⟨i, hi⟩ := hcnt_pos
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [← hi.1, ← hi.2]
      exact hfac_pos i
    linarith
  · have hcf_nil : ∀ W : Fin k → α, contextFollowers k T W = [] :=
      contextFollowers_eq_nil_of_lt (Nat.lt_of_not_ge hk)
    have hH0 : (T.length : ℝ) * empiricalEntropy k T = 0 := by
      rw [length_mul_empiricalEntropy]
      refine Finset.sum_eq_zero fun W _ => ?_
      rw [hcf_nil W]; simp
    rw [hH0]
    exact Real.logb_nonneg (by norm_num) ((one_le_div hpos).2 (Q.emitProb_le_one T))

/-- Achievability half of **Lemma 1** (`lem:entropy-markov`, `arXiv:1903.01909`, Section 4):
for any string `T` over a finite nonempty alphabet and any `k : ℕ`, there exists a `k`th-order
Markov process `Q` emitting `T` with positive probability such that
`log₂(1 / Pr(Q emits T)) = n H_k(T)`. -/
theorem exists_markovProcess_achieve_empiricalEntropy [Fintype α] [DecidableEq α] [Nonempty α]
    (k : ℕ) (T : List α) :
    ∃ Q : MarkovProcess α k, 0 < Q.emitProb T ∧
      Real.logb 2 (1 / Q.emitProb T) = (T.length : ℝ) * empiricalEntropy k T := by
  let a₀ : α := Classical.arbitrary α
  let W₀ : Fin k → α := fun j => if hj : j.val < T.length then T[j.val] else a₀
  let Q : MarkovProcess α k := {
    init := fun W => if W = W₀ then 1 else 0
    init_nonneg := fun W => by split_ifs <;> norm_num
    sum_init := by simp
    trans := fun W c =>
      if (contextFollowers k T W).length = 0 then
        if c = a₀ then 1 else 0
      else
        ((contextFollowers k T W).count c : ℝ) / (contextFollowers k T W).length
    trans_nonneg := fun W c => by split_ifs <;> positivity
    sum_trans := fun W => by
      split_ifs with hlen
      · simp
      · rw [← Finset.sum_div]
        have hsum : ∑ c : α, ((contextFollowers k T W).count c : ℝ) =
            ((contextFollowers k T W).length : ℝ) := by
          exact_mod_cast sum_count_eq_length (contextFollowers k T W)
        rw [hsum, div_self (Nat.cast_ne_zero.2 hlen)]
  }
  refine ⟨Q, ?_⟩
  by_cases hk : k ≤ T.length
  · have hW₀ : (fun j : Fin k => T[j.val]'(by omega)) = W₀ := by
      funext j
      simp [W₀, show j.val < T.length by omega]
    set ctx : Fin (T.length - k) → (Fin k → α) := fun i j => T[i.val + j.val]'(by omega)
    set sym : Fin (T.length - k) → α := fun i => T[k + i.val]'(by omega)
    have hfac_pos : ∀ i : Fin (T.length - k), 0 < Q.trans (ctx i) (sym i) := by
      intro i
      have hcnt : 0 < (contextFollowers k T (ctx i)).count (sym i) := by
        rw [count_contextFollowers_eq_card, Finset.card_pos]
        exact ⟨i, by simp [ctx, sym]⟩
      have hlen : 0 < (contextFollowers k T (ctx i)).length :=
        lt_of_lt_of_le hcnt (List.count_le_length)
      simp only [Q, hlen.ne', ite_false]
      positivity
    have hemit : Q.emitProb T = ∏ i : Fin (T.length - k), Q.trans (ctx i) (sym i) := by
      rw [Q.emitProb_of_le hk, hW₀]
      simp [Q]; rfl
    have hpos : 0 < Q.emitProb T := by
      rw [hemit]
      exact Finset.prod_pos fun i _ => hfac_pos i
    refine ⟨hpos, ?_⟩
    rw [hemit, one_div, ← Finset.prod_inv_distrib]
    simp_rw [← one_div]
    rw [logb_two_prod Finset.univ _ fun i _ => div_pos zero_lt_one (hfac_pos i),
      length_mul_empiricalEntropy]
    have hgroup : ∑ i : Fin (T.length - k), Real.logb 2 (1 / Q.trans (ctx i) (sym i)) =
        ∑ W : Fin k → α, ∑ c : α,
          ((contextFollowers k T W).count c : ℝ) * Real.logb 2 (1 / Q.trans W c) := by
      have h1 : ∑ i : Fin (T.length - k), Real.logb 2 (1 / Q.trans (ctx i) (sym i)) =
          ∑ p : (Fin k → α) × α,
            ∑ i ∈ Finset.univ.filter (fun i : Fin (T.length - k) => (ctx i, sym i) = p),
              Real.logb 2 (1 / Q.trans (ctx i) (sym i)) :=
        (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
      rw [h1, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun W _ => Finset.sum_congr rfl fun c _ => ?_
      have hcongr :
          ∑ i ∈ Finset.univ.filter (fun i : Fin (T.length - k) => (ctx i, sym i) = (W, c)),
            Real.logb 2 (1 / Q.trans (ctx i) (sym i)) =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin (T.length - k) => ctx i = W ∧ sym i = c),
            Real.logb 2 (1 / Q.trans W c) := by
        refine Finset.sum_congr ?_ fun i hi => ?_
        · ext i; simp [Prod.mk.injEq]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw [hi.1, hi.2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, count_contextFollowers_eq_card]
    rw [hgroup]
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [length_mul_empiricalEntropy0]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hcnt0 : (contextFollowers k T W).count c = 0
    · simp [hcnt0]
    · have hlen0 : (contextFollowers k T W).length ≠ 0 := by
        intro h0
        have := List.count_le_length (l := contextFollowers k T W) (a := c)
        omega
      simp only [Q, hlen0, ite_false, one_div_div]
  · have hcf_nil : ∀ W : Fin k → α, contextFollowers k T W = [] :=
      contextFollowers_eq_nil_of_lt (Nat.lt_of_not_ge hk)
    have hH0 : (T.length : ℝ) * empiricalEntropy k T = 0 := by
      rw [length_mul_empiricalEntropy]
      refine Finset.sum_eq_zero fun W _ => ?_
      rw [hcf_nil W]; simp
    have hemit : Q.emitProb T = 1 := by
      rw [Q.emitProb_of_lt (Nat.lt_of_not_ge hk)]
      have hmem : W₀ ∈ Finset.univ.filter
          (fun W : Fin k → α => ∀ j : Fin T.length, W ⟨j.val, by omega⟩ = T[j.val]) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, W₀]
        intro j; simp [j.isLt]
      rw [Finset.sum_eq_single W₀ (fun W _ hne => by simp [Q, hne]) (fun h => absurd hmem h)]
      simp [Q]
    rw [hemit, hH0]
    simp

/-- **Lemma 1** (`lem:entropy-markov`, Gagie, Th. 1; `arXiv:1903.01909`, Section 4):
for any string `T` over a finite nonempty alphabet and any integer `k ≥ 0`,
`n H_k(T) = min { log₂(1 / Pr(Q emits T)) }`, where the minimum is taken over all `k`th-order
Markov processes `Q` emitting `T` with positive probability. -/
theorem empiricalEntropy_isLeast_markov [Fintype α] [DecidableEq α] [Nonempty α]
    (k : ℕ) (T : List α) :
    IsLeast { x : ℝ | ∃ Q : MarkovProcess α k, 0 < Q.emitProb T ∧
      x = Real.logb 2 (1 / Q.emitProb T) } ((T.length : ℝ) * empiricalEntropy k T) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨Q, hpos, heq⟩ := exists_markovProcess_achieve_empiricalEntropy k T
    exact ⟨Q, hpos, heq.symm⟩
  · rintro x ⟨Q, hpos, rfl⟩
    exact empiricalEntropy_le_neg_logb_emitProb Q T hpos

end Lemma1

/-! ## Lemma 2 (`lem:parsing-entropy`, Gańczorz / Ochoa--Navarro, Lm. 3) -/

section Lemma2

variable {α : Type*}

private theorem sum_pow_le_two_mul_pow {σ : ℕ} (hσ : 2 ≤ σ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), σ ^ j ≤ 2 * σ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h1 : 2 * σ ^ k ≤ σ ^ (k + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ hσ
    omega

private theorem list_count_eq_card_filter {β : Type*} [BEq β] [LawfulBEq β] [DecidableEq β]
    (l : List β) (x : β) :
    l.count x = (Finset.univ.filter fun j : Fin l.length => l[j.val] = x).card := by
  rw [List.count_eq_length_filter]
  have hmap : l = (List.finRange l.length).map fun j : Fin l.length => l[j.val] :=
    List.ext_getElem (by simp) (by simp)
  conv_lhs => rw [hmap, List.filter_map, List.length_map]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  congr 1; ext j; simp [beq_iff_eq]

private theorem parsing_entropy_fiber_gibbs [Fintype α] [DecidableEq α] {k : ℕ}
    (Q : MarkovProcess α k) (ws : List (List α)) (hne : ∀ P ∈ ws, P ≠ [])
    (hpos : 0 < Q.emitProb ws.flatten) (ℓ : ℕ) (u : List α) :
    let effCtx : Fin ws.length → List α :=
      fun i => (phrasePrefix ws i.val).drop ((phrasePrefix ws i.val).length - k)
    let fib := Finset.univ.filter fun i : Fin ws.length => (ws[i.val].length, effCtx i) = (ℓ, u)
    let c : ℝ := (ws.length : ℝ)
    let M : ℝ := ((Finset.univ.filter fun i : Fin ws.length =>
      ws[i.val].length = ℓ ∧ effCtx i = u).card : ℝ)
    ∑ i ∈ fib,
        Real.logb 2 (c / ((Finset.univ.filter fun j : Fin ws.length =>
          ws[j.val] = ws[i.val] ∧ effCtx j = effCtx i).card : ℝ)) ≤
      (∑ i ∈ fib, Real.logb 2 (1 / Q.condProb (phrasePrefix ws i.val) ws[i.val])) +
        M * Real.logb 2 (c / M) := by
  intro effCtx fib c M
  have hfib_eq : fib = Finset.univ.filter fun i : Fin ws.length =>
      ws[i.val].length = ℓ ∧ effCtx i = u := by
    ext i; simp [fib, Prod.mk.injEq]
  rcases fib.eq_empty_or_nonempty with hemp | ⟨i₀, hi₀⟩
  · have hM0 : M = 0 := by simp [M, ← hfib_eq, hemp]
    simp [hemp, hM0]
  have hc_pos : 0 < ws.length := Fin.pos i₀
  have hc_rpos : 0 < c := Nat.cast_pos.2 hc_pos
  have hMeq : M = (fib.card : ℝ) := by simp [M, ← hfib_eq]
  have hMpos : 0 < M := by
    rw [hMeq]
    exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨i₀, hi₀⟩)
  have hi₀_spec : ws[i₀.val].length = ℓ ∧ effCtx i₀ = u := by
    rw [hfib_eq, Finset.mem_filter] at hi₀; exact hi₀.2
  let countTriple : (Fin ℓ → α) → ℝ := fun v =>
    ((Finset.univ.filter fun i : Fin ws.length =>
      ws[i.val] = List.ofFn v ∧ effCtx i = u).card : ℝ)
  let toVec : Fin ws.length → (Fin ℓ → α) := fun i j =>
    if h : j.val < ws[i.val].length then ws[i.val][j.val]
    else ws[i.val][0]'(List.length_pos_of_ne_nil (hne _ (List.getElem_mem i.isLt)))
  have hset : ∀ v : Fin ℓ → α,
      fib.filter (fun i => toVec i = v) =
        Finset.univ.filter (fun i : Fin ws.length =>
          ws[i.val] = List.ofFn v ∧ effCtx i = u) := by
    intro v
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfib_eq]
    constructor
    · rintro ⟨⟨hlen, hctx⟩, rfl⟩
      refine ⟨?_, hctx⟩
      apply List.ext_getElem (by simp [hlen])
      intro m hm1 hm2
      rw [List.getElem_ofFn]
      simp [toVec, hm1]
    · rintro ⟨hweq, hctx⟩
      refine ⟨⟨by simp [hweq], hctx⟩, ?_⟩
      funext j
      simp [toVec, hweq]
  have hsumW : ∑ v : Fin ℓ → α, countTriple v = M := by
    have hpart := Finset.sum_card_fiberwise_eq_card_filter fib
      (Finset.univ : Finset (Fin ℓ → α)) toVec
    simp only [Finset.mem_univ, Finset.filter_true] at hpart
    rw [hMeq, ← hpart]
    push_cast
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [countTriple, hset v]
  have hlhs_split : ∑ i ∈ fib,
      Real.logb 2 (c / ((Finset.univ.filter fun j : Fin ws.length =>
        ws[j.val] = ws[i.val] ∧ effCtx j = effCtx i).card : ℝ)) =
      (∑ v : Fin ℓ → α, countTriple v * Real.logb 2 (M / countTriple v)) +
        M * Real.logb 2 (c / M) := by
    have hkey : ∑ i ∈ fib,
        Real.logb 2 (c / ((Finset.univ.filter fun j : Fin ws.length =>
          ws[j.val] = ws[i.val] ∧ effCtx j = effCtx i).card : ℝ)) =
        ∑ v : Fin ℓ → α, countTriple v * Real.logb 2 (c / countTriple v) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := fib) (t := Finset.univ) (g := toVec)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [hset v]
      have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin ws.length =>
          ws[i.val] = List.ofFn v ∧ effCtx i = u),
          Real.logb 2 (c / ((Finset.univ.filter fun j : Fin ws.length =>
            ws[j.val] = ws[i.val] ∧ effCtx j = effCtx i).card : ℝ)) =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin ws.length =>
            ws[i.val] = List.ofFn v ∧ effCtx i = u), Real.logb 2 (c / countTriple v) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [countTriple, hi.1, hi.2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hkey]
    have hsplit : ∑ v : Fin ℓ → α, countTriple v * Real.logb 2 (c / countTriple v) =
        ∑ v : Fin ℓ → α, (countTriple v * Real.logb 2 (M / countTriple v) +
          countTriple v * Real.logb 2 (c / M)) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) (Finset.univ.filter fun i : Fin ws.length =>
          ws[i.val] = List.ofFn v ∧ effCtx i = u).card) with hw0 | hwpos
      · have h0 : countTriple v = 0 := hw0.symm
        simp [h0]
      · have hw_pos : 0 < countTriple v := hwpos
        have hmul_eq : c / countTriple v = (M / countTriple v) * (c / M) := by
          field_simp [hMpos.ne', hw_pos.ne']
        rw [hmul_eq, Real.logb_mul (div_pos hMpos hw_pos).ne' (div_pos hc_rpos hMpos).ne', mul_add]
    rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, hsumW]
  have hi₀_emit_pos : 0 < Q.emitProb (phrasePrefix ws i₀.val) := by
    obtain ⟨rest, hrest⟩ := phrasePrefix_append_getElem_prefix ws i₀
    have h1 : 0 < Q.emitProb (phrasePrefix ws i₀.val ++ ws[i₀.val]) :=
      lt_of_lt_of_le hpos (by rw [← hrest]; exact Q.emitProb_append_le _ _)
    exact lt_of_lt_of_le h1 (Q.emitProb_append_le _ _)
  let q : (Fin ℓ → α) → ℝ := fun v => Q.condProb (phrasePrefix ws i₀.val) (List.ofFn v)
  have hq_nn : ∀ v ∈ (Finset.univ : Finset (Fin ℓ → α)), 0 ≤ q v := fun v _ =>
    Q.condProb_nonneg _ _
  have hq_sum : ∑ v : Fin ℓ → α, q v ≤ 1 := le_of_eq (Q.sum_condProb_ofFn hi₀_emit_pos ℓ)
  have hq_eq : ∀ i ∈ fib, Q.condProb (phrasePrefix ws i.val) ws[i.val] =
      Q.condProb (phrasePrefix ws i₀.val) ws[i.val] := by
    intro i hi
    have hi_emit_pos : 0 < Q.emitProb (phrasePrefix ws i.val) := by
      obtain ⟨rest, hrest⟩ := phrasePrefix_append_getElem_prefix ws i
      have h1 : 0 < Q.emitProb (phrasePrefix ws i.val ++ ws[i.val]) :=
        lt_of_lt_of_le hpos (by rw [← hrest]; exact Q.emitProb_append_le _ _)
      exact lt_of_lt_of_le h1 (Q.emitProb_append_le _ _)
    have hctx : effCtx i = effCtx i₀ := by
      rw [hfib_eq, Finset.mem_filter] at hi
      rw [hi.2.2, hi₀_spec.2]
    exact Q.condProb_eq_of_suffix_eq hi_emit_pos hi₀_emit_pos hctx ws[i.val]
  have hq_pos : ∀ v ∈ (Finset.univ : Finset (Fin ℓ → α)), 0 < countTriple v → 0 < q v := by
    intro v _ hwpos
    simp only [countTriple] at hwpos
    have hcard_pos : 0 < (Finset.univ.filter fun i : Fin ws.length =>
        ws[i.val] = List.ofFn v ∧ effCtx i = u).card := by exact_mod_cast hwpos
    obtain ⟨i, hi⟩ := Finset.card_pos.1 hcard_pos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hi_fib : i ∈ fib := by
      rw [hfib_eq, Finset.mem_filter]
      exact ⟨Finset.mem_univ i, by simp [hi.1], hi.2⟩
    have hcp := Q.condProb_pos_of_emitProb_flatten_pos ws hpos i
    rw [hq_eq i hi_fib, hi.1] at hcp
    exact hcp
  have hgibbs := gibbs_inequality Finset.univ countTriple q
    (fun _ _ => Nat.cast_nonneg _) hq_nn hq_sum hq_pos
  rw [hsumW] at hgibbs
  have hrhs_fib : ∑ v : Fin ℓ → α, countTriple v * Real.logb 2 (1 / q v) =
      ∑ i ∈ fib, Real.logb 2 (1 / Q.condProb (phrasePrefix ws i.val) ws[i.val]) := by
    symm
    rw [← Finset.sum_fiberwise_of_maps_to (s := fib) (t := Finset.univ) (g := toVec)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hset v]
    have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin ws.length =>
        ws[i.val] = List.ofFn v ∧ effCtx i = u),
        Real.logb 2 (1 / Q.condProb (phrasePrefix ws i.val) ws[i.val]) =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin ws.length =>
          ws[i.val] = List.ofFn v ∧ effCtx i = u), Real.logb 2 (1 / q v) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hi_fib : i ∈ fib := by
        rw [hfib_eq, Finset.mem_filter]
        exact ⟨Finset.mem_univ i, by simp [hi.1], hi.2⟩
      rw [hq_eq i hi_fib, hi.1]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hlhs_split, ← hrhs_fib]
  linarith

/-- **Lemma 2 (repaired)** (`lem:parsing-entropy`, Gańczorz / Ochoa--Navarro, Lm. 3;
`arXiv:1903.01909`, Section 4): for any `k`th-order Markov process `Q` and any parsing
`ws = [P_1, ..., P_c]` of `T = ws.flatten` into non-empty phrases with `0 < Q.emitProb T`,
`∑_{i=1}^c log₂(c / c_i) ≤ log₂(1 / Q.emitProb T) + 2 c k log₂ σ + c log₂(n / c) + c / log 2`.
The additive `+ c / log 2` term repairs the `k = 0`, `n = c + 1` edge case documented in
`parsing_entropy_unadjusted_counterexample` and `README.md`. -/
theorem parsing_entropy_bound [Fintype α] [DecidableEq α] {k : ℕ}
    (Q : MarkovProcess α k) (ws : List (List α))
    (hne : ∀ P ∈ ws, P ≠ []) (hpos : 0 < Q.emitProb ws.flatten) :
    ∑ i : Fin ws.length, Real.logb 2 ((ws.length : ℝ) / (ws.count ws[i.val] : ℝ)) ≤
      Real.logb 2 (1 / Q.emitProb ws.flatten) +
        2 * (ws.length : ℝ) * (k : ℝ) * Real.logb 2 (Fintype.card α) +
        (ws.length : ℝ) * Real.logb 2 ((ws.flatten.length : ℝ) / ws.length) +
        (ws.length : ℝ) / Real.log 2 := by
  by_cases hws : ws.length = 0
  · have hnil : ws = [] := List.eq_nil_of_length_eq_zero hws
    subst hnil
    simp
  have hc_pos : 0 < ws.length := Nat.pos_of_ne_zero hws
  have hα_pos : 0 < Fintype.card α := by
    have h0ne : ws[0] ≠ [] := hne ws[0] (List.getElem_mem hc_pos)
    cases h0 : ws[0] with
    | nil => exact absurd h0 h0ne
    | cons a _ => exact Fintype.card_pos_iff.2 ⟨a⟩
  set c : ℝ := (ws.length : ℝ)
  set n : ℝ := (ws.flatten.length : ℝ)
  -- Handle `Fintype.card α = 1` separately (`log₂ 1 = 0`, and phrases are determined by length).
  by_cases hσ1 : Fintype.card α = 1
  · have hsub : Subsingleton α := Fintype.card_le_one_iff_subsingleton.1 (le_of_eq hσ1)
    have hlog_nn : 0 ≤ Real.logb 2 (1 / Q.emitProb ws.flatten) :=
      Real.logb_nonneg (by norm_num) ((one_le_div hpos).2 (Q.emitProb_le_one _))
    let lenSet : Finset ℕ := Finset.univ.image fun i : Fin ws.length => ws[i.val].length
    let M : ℕ → ℝ := fun ℓ => ((Finset.univ.filter fun i : Fin ws.length =>
      ws[i.val].length = ℓ).card : ℝ)
    have hM_nn : ∀ ℓ ∈ lenSet, 0 ≤ M ℓ := fun _ _ => Nat.cast_nonneg _
    have hlen_pos : ∀ ℓ ∈ lenSet, 1 ≤ ℓ := by
      intro ℓ hℓ
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hℓ
      exact List.length_pos_of_ne_nil (hne ws[i.val] (List.getElem_mem i.isLt))
    have hsumM : ∑ ℓ ∈ lenSet, M ℓ = c := by
      have hcard : ∑ ℓ ∈ lenSet, (Finset.univ.filter fun i : Fin ws.length =>
          ws[i.val].length = ℓ).card = (Finset.univ : Finset (Fin ws.length)).card :=
        Finset.sum_card_fiberwise_eq_card_filter _ _ _ |>.trans (by simp [lenSet])
      simpa [M, c] using congrArg (Nat.cast (R := ℝ)) hcard
    have hsumlenM : ∑ ℓ ∈ lenSet, (ℓ : ℝ) * M ℓ = n := by
      have hflat : ∑ i : Fin ws.length, ws[i.val].length = ws.flatten.length := by
        rw [List.length_flatten, ← List.sum_ofFn]
        simp
      have hfib : ∑ i : Fin ws.length, (ws[i.val].length : ℝ) =
          ∑ ℓ ∈ lenSet, ∑ i ∈ Finset.univ.filter (fun i : Fin ws.length => ws[i.val].length = ℓ),
            (ws[i.val].length : ℝ) :=
        (Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i))
          _).symm
      have hrhs : ∑ ℓ ∈ lenSet, ∑ i ∈ Finset.univ.filter (fun i : Fin ws.length =>
          ws[i.val].length = ℓ), (ws[i.val].length : ℝ) = ∑ ℓ ∈ lenSet, (ℓ : ℝ) * M ℓ := by
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin ws.length => ws[i.val].length = ℓ),
            (ws[i.val].length : ℝ) =
            ∑ _i ∈ Finset.univ.filter (fun i : Fin ws.length => ws[i.val].length = ℓ), (ℓ : ℝ) :=
          Finset.sum_congr rfl fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            rw [hi]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [← hrhs, ← hfib]
      have hcast : (∑ i : Fin ws.length, (ws[i.val].length : ℝ)) = (ws.flatten.length : ℝ) := by
        exact_mod_cast hflat
      exact hcast
    have hcnt_eq : ∀ i : Fin ws.length, (ws.count ws[i.val] : ℝ) = M ws[i.val].length := by
      intro i
      have hlist_eq : ∀ u v : List α, u.length = v.length → u = v := fun u v h =>
        List.ext_getElem h fun _ _ _ => Subsingleton.elim _ _
      have hc_card : ws.count ws[i.val] =
          (Finset.univ.filter fun j : Fin ws.length => ws[j.val] = ws[i.val]).card :=
        list_count_eq_card_filter ws ws[i.val]
      rw [hc_card]
      congr 1; congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => congrArg List.length h, fun h => hlist_eq _ _ h⟩
    have hlhs : ∑ i : Fin ws.length, Real.logb 2 (c / (ws.count ws[i.val] : ℝ)) =
        ∑ ℓ ∈ lenSet, M ℓ * Real.logb 2 (c / M ℓ) := by
      simp_rw [hcnt_eq]
      rw [← Finset.sum_fiberwise_of_maps_to (t := lenSet)
        (g := fun i : Fin ws.length => ws[i.val].length)
        (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i))]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin ws.length => ws[i.val].length = ℓ),
          Real.logb 2 (c / M ws[i.val].length) =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin ws.length => ws[i.val].length = ℓ),
            Real.logb 2 (c / M ℓ) :=
        Finset.sum_congr rfl fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw [hi]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hle := length_entropy_le lenSet hlen_pos M hM_nn
    rw [hsumM, hsumlenM] at hle
    rw [hlhs, hσ1, Nat.cast_one, Real.logb_one, mul_zero, add_zero]
    linarith
  -- Main case: `2 ≤ Fintype.card α`.
  have hσ2 : 2 ≤ Fintype.card α := by omega
  let effCtx : Fin ws.length → List α := fun i =>
    (phrasePrefix ws i.val).drop ((phrasePrefix ws i.val).length - k)
  let lenSet : Finset ℕ := Finset.univ.image fun i : Fin ws.length => ws[i.val].length
  let ctxSet : Finset (List α) := Finset.univ.image effCtx
  let M : ℕ × List α → ℝ := fun p =>
    ((Finset.univ.filter fun i : Fin ws.length =>
      ws[i.val].length = p.1 ∧ effCtx i = p.2).card : ℝ)
  -- Express `ws.count ws[i]` as a Finset filter card so monotonicity is immediate.
  have hcount_eq_card : ∀ P : List α,
      ws.count P = (Finset.univ.filter fun j : Fin ws.length => ws[j.val] = P).card :=
    list_count_eq_card_filter ws
  -- Step 1: Refine by effective context `effCtx i`.
  have hstep1 : ∑ i : Fin ws.length, Real.logb 2 (c / (ws.count ws[i.val] : ℝ)) ≤
      ∑ i : Fin ws.length,
        Real.logb 2 (c / ((Finset.univ.filter fun j : Fin ws.length =>
          ws[j.val] = ws[i.val] ∧ effCtx j = effCtx i).card : ℝ)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hsub_pos : 0 < (Finset.univ.filter fun j : Fin ws.length =>
        ws[j.val] = ws[i.val] ∧ effCtx j = effCtx i).card :=
      Finset.card_pos.2 ⟨i, by simp⟩
    have hsub_le : (Finset.univ.filter fun j : Fin ws.length =>
        ws[j.val] = ws[i.val] ∧ effCtx j = effCtx i).card ≤ ws.count ws[i.val] := by
      rw [hcount_eq_card]
      exact Finset.card_le_card fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj.1
    have hpos1 : (0 : ℝ) < (Finset.univ.filter fun j : Fin ws.length =>
        ws[j.val] = ws[i.val] ∧ effCtx j = effCtx i).card := Nat.cast_pos.2 hsub_pos
    have hle1 : ((Finset.univ.filter fun j : Fin ws.length =>
        ws[j.val] = ws[i.val] ∧ effCtx j = effCtx i).card : ℝ) ≤ (ws.count ws[i.val] : ℝ) :=
      Nat.cast_le.2 hsub_le
    have hpos2 : (0 : ℝ) < (ws.count ws[i.val] : ℝ) := lt_of_lt_of_le hpos1 hle1
    have hc_rpos : 0 < c := Nat.cast_pos.2 hc_pos
    exact Real.logb_le_logb_of_le (by norm_num) (div_pos hc_rpos hpos2)
      (div_le_div_of_nonneg_left hc_rpos.le hpos1 hle1)
  -- Step 2: Group the refined sum by `(ℓ, u) ∈ lenSet ×ˢ ctxSet` and apply Gibbs per fiber.
  have hstep2 : ∑ i : Fin ws.length,
        Real.logb 2 (c / ((Finset.univ.filter fun j : Fin ws.length =>
          ws[j.val] = ws[i.val] ∧ effCtx j = effCtx i).card : ℝ)) ≤
      Real.logb 2 (1 / Q.emitProb ws.flatten) +
        ∑ p ∈ lenSet ×ˢ ctxSet, M p * Real.logb 2 (c / M p) := by
    rw [Q.neg_logb_emitProb_flatten_eq_sum ws hpos]
    have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin ws.length)),
        (ws[i.val].length, effCtx i) ∈ lenSet ×ˢ ctxSet := fun i _ =>
      Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),
        Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps
        (fun i => Real.logb 2 (c / ((Finset.univ.filter fun j : Fin ws.length =>
          ws[j.val] = ws[i.val] ∧ effCtx j = effCtx i).card : ℝ))),
      ← Finset.sum_fiberwise_of_maps_to hmaps
        (fun i => Real.logb 2 (1 / Q.condProb (phrasePrefix ws i.val) ws[i.val])),
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p _ => parsing_entropy_fiber_gibbs Q ws hne hpos p.1 p.2
  -- Step 3: Bound joint `(length, effCtx)` entropy via subadditivity, `length_entropy_le`,
  -- and the cardinality bound `ctxSet.card ≤ σ^(2k)`.
  have hM_nn : ∀ p ∈ lenSet ×ˢ ctxSet, 0 ≤ M p := fun _ _ => Nat.cast_nonneg _
  have hsumM_prod : ∑ p ∈ lenSet ×ˢ ctxSet, M p = c := by
    have hcard : ∑ p ∈ lenSet ×ˢ ctxSet, (Finset.univ.filter fun i : Fin ws.length =>
        (ws[i.val].length, effCtx i) = p).card = (Finset.univ : Finset (Fin ws.length)).card := by
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      have hmem : ∀ i ∈ (Finset.univ : Finset (Fin ws.length)),
          (ws[i.val].length, effCtx i) ∈ lenSet ×ˢ ctxSet := fun i _ =>
        Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),
          Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      rw [Finset.filter_true_of_mem hmem]
    have heq : ∑ p ∈ lenSet ×ˢ ctxSet, M p =
        ((∑ p ∈ lenSet ×ˢ ctxSet, (Finset.univ.filter fun i : Fin ws.length =>
          (ws[i.val].length, effCtx i) = p).card : ℕ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [M]
      congr 2
    rw [heq, hcard]; simp [c]
  have hsub := entropy_subadditive lenSet ctxSet M hM_nn
  dsimp only at hsub
  rw [hsumM_prod] at hsub
  -- Identify the two marginals `w₁ ℓ = ∑ u ∈ ctxSet, M (ℓ, u)` and `w₂ u = ∑ ℓ ∈ lenSet, M (ℓ, u)`.
  let w₁ : ℕ → ℝ := fun ℓ => ∑ u ∈ ctxSet, M (ℓ, u)
  let w₂ : List α → ℝ := fun u => ∑ ℓ ∈ lenSet, M (ℓ, u)
  have hw₁_eq : ∀ ℓ ∈ lenSet, w₁ ℓ =
      ((Finset.univ.filter fun i : Fin ws.length => ws[i.val].length = ℓ).card : ℝ) := by
    intro ℓ _
    simp only [w₁, M]
    norm_cast
    have hpart := Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ.filter fun i : Fin ws.length => ws[i.val].length = ℓ) ctxSet effCtx
    have hmem : ∀ i ∈ (Finset.univ.filter fun i : Fin ws.length => ws[i.val].length = ℓ),
        effCtx i ∈ ctxSet := fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [Finset.filter_true_of_mem hmem] at hpart
    rw [← hpart]
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1; ext i; simp
  have hw₁_nn : ∀ ℓ ∈ lenSet, 0 ≤ w₁ ℓ := fun _ _ =>
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hlen_pos : ∀ ℓ ∈ lenSet, 1 ≤ ℓ := by
    intro ℓ hℓ
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hℓ
    exact List.length_pos_of_ne_nil (hne ws[i.val] (List.getElem_mem i.isLt))
  have hsum_w₁ : ∑ ℓ ∈ lenSet, w₁ ℓ = c := by
    rw [← hsumM_prod, Finset.sum_product]
  have hsum_len_w₁ : ∑ ℓ ∈ lenSet, (ℓ : ℝ) * w₁ ℓ = n := by
    have hflat : ∑ i : Fin ws.length, ws[i.val].length = ws.flatten.length := by
      rw [List.length_flatten, ← List.sum_ofFn]
      simp
    have hfib : ∑ i : Fin ws.length, (ws[i.val].length : ℝ) =
        ∑ ℓ ∈ lenSet, ∑ i ∈ Finset.univ.filter (fun i : Fin ws.length => ws[i.val].length = ℓ),
          (ws[i.val].length : ℝ) :=
      (Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i))
        _).symm
    have hrhs : ∑ ℓ ∈ lenSet, ∑ i ∈ Finset.univ.filter (fun i : Fin ws.length =>
        ws[i.val].length = ℓ), (ws[i.val].length : ℝ) = ∑ ℓ ∈ lenSet, (ℓ : ℝ) * w₁ ℓ := by
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      rw [hw₁_eq ℓ hℓ]
      have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin ws.length => ws[i.val].length = ℓ),
          (ws[i.val].length : ℝ) =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin ws.length => ws[i.val].length = ℓ), (ℓ : ℝ) :=
        Finset.sum_congr rfl fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw [hi]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [← hrhs, ← hfib]
    have hcast : (∑ i : Fin ws.length, (ws[i.val].length : ℝ)) = (ws.flatten.length : ℝ) := by
      exact_mod_cast hflat
    exact hcast
  have hlen_bound := length_entropy_le lenSet hlen_pos w₁ hw₁_nn
  rw [hsum_w₁, hsum_len_w₁] at hlen_bound
  have hw₂_nn : ∀ u ∈ ctxSet, 0 ≤ w₂ u := fun _ _ =>
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hsum_w₂ : ∑ u ∈ ctxSet, w₂ u = c := by
    rw [← hsumM_prod, Finset.sum_product_right]
  have hctx_bound := sum_mul_logb_div_le_mul_logb_card ctxSet w₂ hw₂_nn
  rw [hsum_w₂] at hctx_bound
  -- Bound `ctxSet.card` via injection into `Σ j : Fin (k + 1), Fin j.val → α`.
  have hctx_card_le : ctxSet.card ≤ ∑ j ∈ Finset.range (k + 1), (Fintype.card α) ^ j := by
    let emb : List α → Σ j : Fin (k + 1), Fin j.val → α := fun u =>
      if hu : u.length ≤ k then
        ⟨⟨u.length, by omega⟩, fun j => u[j.val]⟩
      else
        ⟨⟨0, by omega⟩, fun j => absurd j.isLt (Nat.not_lt_zero _)⟩
    have hinj : Set.InjOn emb (ctxSet : Set (List α)) := by
      intro u₁ hu₁ u₂ hu₂ heq
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.1 hu₁
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.1 hu₂
      have h1 : (effCtx i₁).length ≤ k := by simp only [effCtx, List.length_drop]; omega
      have h2 : (effCtx i₂).length ≤ k := by simp only [effCtx, List.length_drop]; omega
      simp only [emb, dite_eq_left h1, dite_eq_left h2] at heq
      have hlen : (effCtx i₁).length = (effCtx i₂).length := by
        have := congrArg (fun p => p.1.val) heq
        simpa using this
      apply List.ext_getElem hlen
      intro m hm1 hm2
      have haux : ∀ {n₁ n₂ : ℕ} (f₁ : Fin n₁ → α) (f₂ : Fin n₂ → α) (hn : n₁ = n₂),
          HEq f₁ f₂ → ∀ (j : ℕ) (h₁ : j < n₁) (h₂ : j < n₂), f₁ ⟨j, h₁⟩ = f₂ ⟨j, h₂⟩ := by
        rintro n₁ _ f₁ f₂ rfl hheq j h₁ h₂
        cases eq_of_heq hheq
        rfl
      exact haux _ _ hlen (Sigma.mk.inj heq).2 m hm1 hm2
    calc ctxSet.card
        = (ctxSet.image emb).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card (Σ j : Fin (k + 1), Fin j.val → α) := Finset.card_le_univ _
      _ = ∑ j : Fin (k + 1), (Fintype.card α) ^ j.val := by
          simp [Fintype.card_sigma, Fintype.card_pi]
      _ = ∑ j ∈ Finset.range (k + 1), (Fintype.card α) ^ j := by
          rw [Fin.sum_univ_eq_sum_range]
  have hctx_log : Real.logb 2 (ctxSet.card : ℝ) ≤
      2 * (k : ℝ) * Real.logb 2 (Fintype.card α) := by
    have hctx_pos : 0 < ctxSet.card :=
      Finset.card_pos.2 ⟨effCtx ⟨0, hc_pos⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    rcases eq_or_ne k 0 with rfl | hk_ne
    · have hle1 : ctxSet.card ≤ 1 := by simpa using hctx_card_le
      have h1 : ctxSet.card = 1 := by omega
      simp [h1]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk_ne
      have hpow_le : ctxSet.card ≤ (Fintype.card α) ^ (2 * k) := by
        calc ctxSet.card
            ≤ ∑ j ∈ Finset.range (k + 1), (Fintype.card α) ^ j := hctx_card_le
          _ ≤ 2 * (Fintype.card α) ^ k := sum_pow_le_two_mul_pow hσ2 k
          _ ≤ (Fintype.card α) * (Fintype.card α) ^ k := Nat.mul_le_mul_right _ hσ2
          _ = (Fintype.card α) ^ (k + 1) := (pow_succ' _ _).symm
          _ ≤ (Fintype.card α) ^ (2 * k) := Nat.pow_le_pow_right hα_pos (by omega)
      have hle_r : (ctxSet.card : ℝ) ≤ ((Fintype.card α : ℝ) ^ (2 * k)) := by
        exact_mod_cast hpow_le
      calc Real.logb 2 (ctxSet.card : ℝ)
          ≤ Real.logb 2 ((Fintype.card α : ℝ) ^ (2 * k)) :=
            Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.2 hctx_pos) hle_r
        _ = (2 * k : ℕ) * Real.logb 2 (Fintype.card α) := Real.logb_pow _ _ _
        _ = 2 * (k : ℝ) * Real.logb 2 (Fintype.card α) := by push_cast; ring
  have hctx_final : ∑ u ∈ ctxSet, w₂ u * Real.logb 2 (c / w₂ u) ≤
      2 * c * (k : ℝ) * Real.logb 2 (Fintype.card α) := by
    calc ∑ u ∈ ctxSet, w₂ u * Real.logb 2 (c / w₂ u)
        ≤ c * Real.logb 2 (ctxSet.card : ℝ) := hctx_bound
      _ ≤ c * (2 * (k : ℝ) * Real.logb 2 (Fintype.card α)) :=
          mul_le_mul_of_nonneg_left hctx_log (Nat.cast_nonneg _)
      _ = 2 * c * (k : ℝ) * Real.logb 2 (Fintype.card α) := by ring
  linarith

/-- **Counterexample to the unadjusted form of Lemma 2** (`main.tex:361-367`, `arXiv:1903.01909`):
without an additive `Ω(c)` remainder term, no universal constant `C` suffices for all
`k`th-order Markov processes `Q` (even strictly positive) and all LZ-like parsings `ws`.

Explicit witness: over `Fin 2` (`σ = 2`) with `k = 0`, take `T = replicate (c + 1) 0`,
`ws = [[0], [0, 0]] ++ replicate (c - 2) [0]`, and the strictly positive i.i.d. Bernoulli source
`Q` emitting `0` with probability `1 - 1 / (2 (c + 1))`. -/
theorem parsing_entropy_unadjusted_counterexample :
    ∀ C : ℝ, ∃ (k : ℕ) (Q : MarkovProcess (Fin 2) k) (ws : List (List (Fin 2))),
      IsLzLike [] ws ∧ (∀ P ∈ ws, P ≠ []) ∧ 0 < Q.emitProb ws.flatten ∧
      (∀ W a, 0 < Q.trans W a) ∧
      Real.logb 2 (1 / Q.emitProb ws.flatten) +
        C * ((ws.length : ℝ) * (k : ℝ) * Real.logb 2 (Fintype.card (Fin 2)) +
          (ws.length : ℝ) * Real.logb 2 ((ws.flatten.length : ℝ) / ws.length)) <
        ∑ i : Fin ws.length, Real.logb 2 ((ws.length : ℝ) / (ws.count ws[i.val] : ℝ)) := by
  intro C
  set m : ℕ := Nat.ceil (1 + 2 * max C 0) + 2
  set c : ℕ := 2 ^ m
  have hm2 : 2 ≤ m := by omega
  have hc4 : 4 ≤ c := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm2
  let ws : List (List (Fin 2)) := [[0], [0, 0]] ++ List.replicate (c - 2) [0]
  have hws_len : ws.length = c := by simp [ws]; omega
  have hws_flat : ws.flatten = List.replicate (c + 1) 0 := by
    have hrep : (List.replicate (c - 2) [(0 : Fin 2)]).flatten = List.replicate (c - 2) 0 := by
      induction (c - 2) with
      | zero => rfl
      | succ t iht => simp [List.replicate_succ, iht]
    have hhead : ([[(0 : Fin 2)], [0, 0]]).flatten = List.replicate 3 0 := rfl
    rw [show ws.flatten = ([[(0 : Fin 2)], [0, 0]]).flatten ++
        (List.replicate (c - 2) [(0 : Fin 2)]).flatten by simp [ws],
      hhead, hrep, ← List.replicate_add]
    congr 1; omega
  have hws_ne : ∀ P ∈ ws, P ≠ [] := by
    intro P hP
    simp only [ws, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_replicate] at hP
    rcases hP with (rfl | rfl) | ⟨_, rfl⟩ <;> simp
  have hws_lz : IsLzLike [] ws := by
    have hrep_lz : ∀ (h : List (Fin 2)) (t : ℕ), IsLzLike h (List.replicate t [(0 : Fin 2)]) := by
      intro h t
      induction t generalizing h with
      | zero => simp
      | succ t iht =>
        rw [List.replicate_succ, isLzLike_cons]
        exact ⟨by simp, Or.inl rfl, iht _⟩
    change IsLzLike [] ([(0 : Fin 2)] :: [0, 0] :: List.replicate (c - 2) [0])
    rw [isLzLike_cons]
    refine ⟨by simp, Or.inl rfl, ?_⟩
    rw [List.nil_append, isLzLike_cons]
    refine ⟨by simp, Or.inr ?_, hrep_lz _ _⟩
    rw [hasPrevOcc_iff]
    exact Or.inr ⟨1, by omega, by simp, ⟨[(0 : Fin 2)], rfl⟩⟩
  let p : ℝ := 1 - 1 / (2 * ((c + 1 : ℕ) : ℝ))
  have hc1_pos : (0 : ℝ) < ((c + 1 : ℕ) : ℝ) := by positivity
  have hp_pos : 0 < p := by
    simp only [p]
    have hle : 1 / (2 * ((c + 1 : ℕ) : ℝ)) ≤ 1 / 2 := by
      have h1 : (2 : ℝ) ≤ 2 * ((c + 1 : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ ((c + 1 : ℕ) : ℝ) := Nat.one_le_cast.2 (Nat.succ_pos c)
        linarith
      exact one_div_le_one_div_of_le (by norm_num) h1
    linarith
  have h1mp_pos : 0 < 1 - p := by
    simp only [p, sub_sub_cancel]
    positivity
  let Q : MarkovProcess (Fin 2) 0 := {
    init := fun _ => 1
    init_nonneg := fun _ => by norm_num
    sum_init := by simp
    trans := fun _ a => if a = 0 then p else 1 - p
    trans_nonneg := fun _ a => by split_ifs <;> linarith
    sum_trans := fun _ => by simp [Fin.sum_univ_two]
  }
  have hQ_trans_pos : ∀ W a, 0 < Q.trans W a := fun W a => by
    simp only [Q]; split_ifs <;> assumption
  have hemit : Q.emitProb ws.flatten = p ^ (c + 1) := by
    rw [hws_flat, Q.emitProb_of_le (Nat.zero_le _)]
    simp only [Q, List.length_replicate, Nat.sub_zero, one_mul, Nat.zero_add,
      List.getElem_replicate, ite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hemit_ge : (1 / 2 : ℝ) ≤ Q.emitProb ws.flatten := by
    rw [hemit]
    have hbern := one_add_mul_le_pow (a := -(1 / (2 * ((c + 1 : ℕ) : ℝ)))) (by
      have : 1 / (2 * ((c + 1 : ℕ) : ℝ)) ≤ 1 / 2 := by
        have h1 : (2 : ℝ) ≤ 2 * ((c + 1 : ℕ) : ℝ) := by
          have : (1 : ℝ) ≤ ((c + 1 : ℕ) : ℝ) := Nat.one_le_cast.2 (Nat.succ_pos c)
          linarith
        exact one_div_le_one_div_of_le (by norm_num) h1
      linarith) (c + 1)
    have hlhs : 1 + ((c + 1 : ℕ) : ℝ) * -(1 / (2 * ((c + 1 : ℕ) : ℝ))) = 1 / 2 := by
      field_simp [hc1_pos.ne']
      ring
    have hrhs : 1 + -(1 / (2 * ((c + 1 : ℕ) : ℝ))) = p := by simp [p]; ring
    rw [hlhs, hrhs] at hbern
    exact hbern
  have hpos : 0 < Q.emitProb ws.flatten := lt_of_lt_of_le (by norm_num) hemit_ge
  have hlog_Q_le : Real.logb 2 (1 / Q.emitProb ws.flatten) ≤ 1 := by
    have hinv_le : 1 / Q.emitProb ws.flatten ≤ 2 := by
      rw [div_le_iff₀ hpos]; linarith
    calc Real.logb 2 (1 / Q.emitProb ws.flatten)
        ≤ Real.logb 2 2 := Real.logb_le_logb_of_le (by norm_num) (by positivity) hinv_le
      _ = 1 := Real.logb_self_eq_one (by norm_num)
  have hclog_nn : 0 ≤ (ws.length : ℝ) * Real.logb 2 ((ws.flatten.length : ℝ) / ws.length) := by
    refine mul_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg (by norm_num) ?_)
    rw [hws_len, hws_flat, List.length_replicate]
    have hc_rpos : (0 : ℝ) < c := by positivity
    rw [one_le_div hc_rpos]
    push_cast; linarith
  have hclog_le : (ws.length : ℝ) * Real.logb 2 ((ws.flatten.length : ℝ) / ws.length) ≤ 2 := by
    rw [hws_len, hws_flat, List.length_replicate]
    have hc_rpos : (0 : ℝ) < c := by positivity
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h1 : Real.log (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by norm_num)
      rw [one_div, Real.log_inv] at h1
      linarith
    calc (c : ℝ) * Real.logb 2 (((c + 1 : ℕ) : ℝ) / c)
        ≤ (c : ℝ) * ((((c + 1 : ℕ) : ℝ) / c - 1) / Real.log 2) :=
          mul_le_mul_of_nonneg_left (logb_two_le_div_log_two (by positivity)) hc_rpos.le
      _ = 1 / Real.log 2 := by push_cast; field_simp [hc_rpos.ne', log_two_pos.ne']; ring
      _ ≤ 2 := by rw [div_le_iff₀ log_two_pos]; linarith
  -- Lower bound the LHS sum by the single `ws[1] = [0, 0]` term, which equals `log₂ c = m`.
  have hcnt1 : ws.count (ws[1]'(by rw [hws_len]; omega)) = 1 := by
    have hget1 : ws[1]'(by rw [hws_len]; omega) = [(0 : Fin 2), 0] := by simp [ws]
    rw [hget1]
    simp [ws, List.count_replicate]
  have hlhs_ge : (m : ℝ) ≤
      ∑ i : Fin ws.length, Real.logb 2 ((ws.length : ℝ) / (ws.count ws[i.val] : ℝ)) := by
    have hidx1 : 1 < ws.length := by rw [hws_len]; omega
    have hterm_nn : ∀ i : Fin ws.length,
        0 ≤ Real.logb 2 ((ws.length : ℝ) / (ws.count ws[i.val] : ℝ)) := by
      intro i
      have hcnt_pos : 0 < ws.count ws[i.val] :=
        List.count_pos_iff.2 (List.getElem_mem i.isLt)
      have hcnt_le : ws.count ws[i.val] ≤ ws.length := List.count_le_length
      refine Real.logb_nonneg (by norm_num) ?_
      rw [one_le_div (Nat.cast_pos.2 hcnt_pos)]
      exact Nat.cast_le.2 hcnt_le
    have hsingle := Finset.single_le_sum (fun i _ => hterm_nn i) (Finset.mem_univ ⟨1, hidx1⟩)
    have hval1 : Real.logb 2 ((ws.length : ℝ) / (ws.count ws[1] : ℝ)) = (m : ℝ) := by
      rw [hcnt1, hws_len]
      simp [c, Real.logb_pow, Real.logb_self_eq_one]
    linarith
  refine ⟨0, Q, ws, hws_lz, hws_ne, hpos, hQ_trans_pos, ?_⟩
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
  have hm_gt : 1 + 2 * max C 0 < (m : ℝ) := by
    have hceil : 1 + 2 * max C 0 ≤ (Nat.ceil (1 + 2 * max C 0) : ℝ) := Nat.le_ceil _
    have hm_cast : (m : ℝ) = (Nat.ceil (1 + 2 * max C 0) : ℝ) + 2 := by simp [m]
    linarith
  have hC_le : C * ((ws.length : ℝ) * Real.logb 2 ((ws.flatten.length : ℝ) / ws.length)) ≤
      2 * max C 0 := by
    calc C * ((ws.length : ℝ) * Real.logb 2 ((ws.flatten.length : ℝ) / ws.length))
        ≤ max C 0 * ((ws.length : ℝ) * Real.logb 2 ((ws.flatten.length : ℝ) / ws.length)) :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) hclog_nn
      _ ≤ max C 0 * 2 := mul_le_mul_of_nonneg_left hclog_le (le_max_right C 0)
      _ = 2 * max C 0 := by ring
  linarith

end Lemma2

end Papers.arxiv_1903_01909
